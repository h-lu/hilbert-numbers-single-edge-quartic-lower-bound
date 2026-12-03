"""Finite window certificates with a scaled moment system for the common polynomial."""
from dataclasses import dataclass
from fractions import Fraction
from math import comb, floor, pi, prod, tan

import sympy as sp
from flint import acb, arb, arb_mat, ctx, fmpq

Q = sp.Rational
x = sp.Symbol("x", real=True)
ANGLE_BITS = 4096
SCALE_BITS = 16_000_000
TAIL_BITS = 16_384


def ball(value):
    value = Q(value)
    return arb(fmpq(int(value.p), int(value.q)))


def inverse_power_integrals(b):
    """Integrals of (1+x^2)^(-j) for j=0..b, enclosed by Arb."""
    result = [arb(2), arb.pi()/2]
    for j in range(2, b+1):
        result.append(ball(Q(1, (j-1)*2**(j-1)))+ball(Q(2*j-3, 2*(j-1)))*result[-1])
    return result


def gram_entry(poly, b, inverse):
    def integral_power(k):
        if k < 0:
            return inverse[-k]
        return ball(sum(Q(2*comb(k, i), 2*i+1) for i in range(k+1)))

    total = arb(0)
    for (d,), coefficient in poly.terms():
        if d % 2 == 0:
            h = d//2
            total += ball(coefficient)*sum((-1)**(h-i)*comb(h, i)*integral_power(i-b)
                                           for i in range(h+1))
    return total


def check_top(b):
    Z = sp.Poly(x, x, domain=sp.QQ)
    with ctx.workprec(4096):
        inverse = inverse_power_integrals(b)
        fields = [sp.Poly((1+x*x)**(b-1-j)*sp.im((x+sp.I)**(j+1)).expand(complex=True),
                          x, domain=sp.QQ) for j in range(b)]
        moments = [gram_entry(Z**i, b, inverse) for i in range(3*b-2)]
        matrix = arb_mat([[sum(ball(a)*moments[k+d] for (d,), a in f.terms())
                           for k in range(b)] for f in fields])
        assert matrix.det().abs_lower() > 0
        inv = matrix.inv()
        assert max(sum(inv[i, j].abs_upper() for j in range(b)) for i in range(b)) < 2**512
    print(f"Top kernel at xi=1: {b} certified moments, inverse infinity norm below 2^512.")


def real_power(at, degree):
    """Return Re((at+i)^degree) using Gaussian integers."""
    num, den = at.numerator, at.denominator
    br, bi = num, den
    re, im = 1, 0
    power = degree
    while power:
        if power % 2:
            re, im = re*br-im*bi, re*bi+im*br
        br, bi = br*br-bi*bi, 2*br*bi
        power //= 2
    return Fraction(re, den**degree)


def check_brackets(degree):
    step = 2**30
    previous = Fraction(-256)
    for i in range(degree, 0, -1):
        # Only the proposal uses floating point. All acceptance tests are rational.
        cell = floor(step/tan((2*i-1)*pi/(2*degree)))
        lo, hi = Fraction(cell-1, step), Fraction(cell+2, step)
        assert previous < lo < hi < 256
        f0, f1 = real_power(lo, degree), real_power(hi, degree)
        assert f0*f1 < 0 and min(abs(f0), abs(f1)) > Fraction(1, 2**60)
        center, half = (lo+hi)/2, (hi-lo)/2
        slope = abs(degree*real_power(center, degree-1))
        rad_sq = 1+(abs(center)+half)**2
        error_sq = (degree*(degree-1)*half)**2*rad_sq**(degree-2)
        assert slope > Fraction(1, 2) and 4*error_sq < slope*slope
        previous = hi
    return degree


@dataclass(frozen=True)
class Window:
    center: int
    active: int
    degree: int
    pole: bool
    multiplicity: int

    @property
    def order(self):
        return self.degree+(1-self.multiplicity)*int(self.pole)


def passive(n):
    return frozenset(range(n-1, 1, -2))


def platform(n):
    shared = passive(n)
    heights = [Fraction(1, 8**(n-len(shared)))]
    for i in range(1, n+1):
        heights.append(heights[-1]*(1 if i in shared else 8))
    assert heights[-1] == 1
    return [Fraction(1, 4**(n+1-i)) for i in range(n+1)], heights


def layout(n, q, multiplicity, removed):
    shared = passive(n)
    Q = q+multiplicity*n+len(shared)-removed
    first = n-removed+1
    result = []
    for k in range(n+1):
        h = k+1 if k < n and k+1 not in shared else k
        assert 1 <= h <= n and h not in shared
        d = Q-(multiplicity+1)*(h-1)-sum(i < h for i in shared)
        d += max(0,h-first)
        result.append(Window(k, h, d, h == k, multiplicity-int(h >= first)))
    return result


def check_sides(n, windows):
    lam, b = platform(n)
    shared = passive(n)
    eta = Fraction(1, 2**ANGLE_BITS)
    previous = Fraction(0)
    for win in windows:
        k = win.center
        delta = eta*b[k]
        lo, hi = lam[k]-256*delta, lam[k]+256*delta
        assert previous < lo < hi < Fraction(1, 2)
        for h in range(1, n+1):
            c = -4 if h in shared else 4
            def imaginary_numerator(t):
                return c*((b[h]-b[h-1])*t+b[h-1]*lam[h]-b[h]*lam[h-1])
            assert imaginary_numerator(0) < 0
            expected = h not in shared and h <= k+1
            for endpoint in (lo, hi):
                signed = imaginary_numerator(endpoint)
                assert signed and (signed > 0) == expected
        previous = hi


def finite_bounds(n, s, q, multiplicity, removed, windows):
    """Uniform Rouché, residue and Cauchy bounds over every complex window."""
    two = arb(2)
    eta, gamma, tau = two**-ANGLE_BITS, two**-TAIL_BITS, two**-SCALE_BITS
    Q = q+multiplicity*n+len(passive(n))-removed
    p = max(w.order for w in windows)
    assert n <= 23 and s <= 7 and Q <= 190 and p <= 191 and multiplicity <= 4
    lam, height = platform(n)
    base = min(ball(x) for x in lam)
    delta_min = eta*min(ball(x) for x in height)
    assert base >= two**-48 and delta_min >= two**-4165
    assert 260*eta < base/16 and delta_min/2 > two**-4200
    lower, upper = two**-4211, two**4211
    wide, disk = two**-4215, two**-8_000_000
    assert 4*two**-4200/2-wide > lower and 8*two**4200+wide < upper
    assert 4*(3*base)/2-wide > two**-52
    err = two**20700*tau
    Esmall = 2*4*tau/(lower-4*tau)
    Elarge = 2*tau*upper/(4-tau*upper)
    assert n*(Esmall+Elarge)+2*tau*upper/gamma < err
    assert (1+tau*upper)**(s-1) < 2
    assert err/(wide/2) < two**25000*tau
    assert (upper+4)*err < two**-4200*disk
    assert err+(upper+4)*two**25000*tau < two**29400*tau
    assert tau*upper < lower/2 and tau*upper < arb(1)/16
    assert 4*eta*min(ball(b) for b in height)*base/4 > two**-4350
    assert two**-4350-disk > two**-4351
    assert upper*two**4351 < two**8700
    # Nonlocal roots: one near gamma*(t-Z_n), the rest in |w+i|<1/4.
    assert 2*gamma*4*s*gamma+gamma*n*8*tau/(gamma*eta/2-4*tau) < gamma*eta/4
    assert gamma*(1+n*8*tau/(arb(3)/4-4*tau)) < arb(3)/4**s
    assert n*8*tau/(arb(3)/4-4*tau) < eta/2
    assert n*8*tau/(arb(3)/4-4*tau)**2 < eta/5
    # The product of the speed factor A and the Hermite divisor has multiplicity at most six.
    one = max(4*tau/lower, tau*upper/4)
    assert 12*n*one < two**4230*tau
    rel_u = disk/lower
    rel_d = two**33600*tau
    assert 8*(Q*rel_u+multiplicity*disk*two**52+rel_d+two**4230*tau) < two**-7_900_000
    # Each finite active term is compared before adding all smaller ones.
    relative_phase = 260*eta/(3*base)
    assert 4*(Q+multiplicity+2)*relative_phase < two**-4000
    normalized_model = two**(9*p)
    inactive = n*tau*two**(4211*Q+4202+52*multiplicity+4200*Q+18*p)
    assert inactive < two**-10_000_000
    error = normalized_model*(two**-4000+3*two**-7_900_000)+2*inactive
    assert error < two**-2200 and 4*error < two**-2197
    assert 16*p*3 < 2**30  # derivative also bounded away from zero after unweighting


def moment_enclosure(nodes, platforms, n, s, q, L, k, gamma, gauged):
    """Enclose the actual moment polynomial through its partial fractions at the outer k nodes."""
    if not k:
        return []
    boundaries = passive(n)
    Q = q+L*n+len(boundaries)
    weights = []
    for i,a in enumerate(nodes):
        h = i+1
        Ap = prod((a-v for j,v in enumerate(nodes) if j != i),start=arb(1))
        Cp = prod((a-v for j,v in enumerate(nodes) if j+1 in boundaries and j != i),start=arb(1))
        jump = platforms[h]-platforms[h-1]
        at = jump*a*Ap
        if h in boundaries:
            regular_im = platforms[0].imag
            for j,v in enumerate(nodes):
                if j+1 not in boundaries:
                    regular_im += (platforms[j+1]-platforms[j]).imag*a/(a-v)
            regular_im += (a*acb(1,-a)**(s-1)/gamma).imag
            assert regular_im.abs_lower() > 0
            coefficient = -L*regular_im/(at.real**(L+1)*Cp)
        else:
            coefficient = (at**(-L)).imag/(Ap*Cp)
        weights.append(coefficient*a**(Q-k))
        assert weights[-1].abs_lower() > 0
    inner = range(n-k)
    outer = range(n-k,n)
    # The top numerator in w uses the ordinary mean of the pole coefficients.
    assert all(abs(a)<arb(1)/8 for a in nodes)
    assert max(x.abs_upper() for x in weights)<arb(1)/4
    divisor_values = [prod((nodes[i]-nodes[j] for j in outer),start=arb(1)) for i in inner]
    divisor_sum = sum(divisor_values)
    assert divisor_sum.abs_lower() > 0
    norm = arb(0)
    for j in outer:
        cardinal = [prod(((nodes[i]-nodes[h])/(nodes[j]-nodes[h]) for h in outer if h != j),
                         start=arb(1)) for i in inner]
        adjusted = cardinal
        if gauged:
            adjusted = [ell-(1+sum(cardinal))*dv/divisor_sum
                        for ell,dv in zip(cardinal,divisor_values)]
        size = arb(0)
        for i in inner:
            entry = -weights[i]/weights[j]*cardinal[i]*adjusted[i]*(nodes[i]-nodes[j])/nodes[j]
            size += entry.abs_upper()
        norm = max(norm,size.abs_upper())
    coupling = max(sum((nodes[j]/(nodes[i]-nodes[j])).abs_upper() for j in outer) for i in inner)
    assert norm*coupling < arb(1)/2
    radius = 2*norm
    assert k*arb(2)**4264*radius < arb(2)**-8_000_000
    print(f"The scaled moment system of order {k} encloses the polynomial/suffix ratio within 2^-8000000 on all root disks.")
    return [arb(0,radius) for j in outer]


def direct_residues(n, s, q, multiplicity, removed, windows, gauged):
    """Independently evaluate P'=A*(F/A)' over the true-root disks at u=1/4."""
    with ctx.workprec(32768):
        two = arb(2)
        eta, gamma = two**-ANGLE_BITS, two**-TAIL_BITS
        ts = [two**(-SCALE_BITS*i) for i in range(n+1)]
        lam, height = platform(n)
        shared = passive(n)
        Q = q+multiplicity*n+len(shared)-removed
        Z = [acb(ball(a), eta*ball(b)) for a, b in zip(lam, height)]
        signs = [0]+[-4 if i in shared else 4 for i in range(1, n+1)]
        v = [0]+[multiplicity+1+int(i in shared)-int(i > n-removed) for i in range(1,n+1)]
        nodes = [signs[i]*ts[n+1-i] for i in range(1,n+1)]
        correction = moment_enclosure(nodes,Z,n,s,q,multiplicity,removed,gamma,gauged)
        def mass_order(h):
            return (n+1-h)*(Q+1)-sum(v[i]*min(n+1-h,n+1-i) for i in range(1,n+1))
        radius = arb(0, two**-8_000_000)
        box = acb(radius, radius)
        u = arb(1)/4
        for win in windows:
            k, h = win.center, win.active
            delta = eta*ball(height[k])
            t = ball(lam[k])+delta*u
            total = acb(0)
            for j in range(1, h+1):
                if j in shared:
                    continue
                root = signs[j]*(t-Z[j-1])/(t-Z[j])+box
                e = ts[n+1-j]
                tail = 1-acb(0,1)*e*root
                derivative = e/gamma*tail**(s-2)*(1-acb(0,s)*e*root)
                product = acb(1)
                for i in range(1, n+1):
                    slope = ts[i-j] if i > j else arb(1)
                    shift = ts[j-i] if i < j else arb(1)
                    factor = slope*root-signs[i]*shift
                    product *= factor**v[i]
                    derivative -= (Z[i]-Z[i-1])*signs[i]*shift*slope/factor**2
                assert product.abs_lower() > 0 and derivative.abs_lower() > 0
                ratio = two**(-SCALE_BITS*(mass_order(j)-mass_order(h)))
                weight = 1+sum(x*node/(e*root-node) for node,x in zip(nodes[n-removed:],correction))
                total += ratio*root**Q*weight/(product*derivative)
            for i in range(h+1,n+1):
                total *= (-signs[i])**v[i]
            local = win.multiplicity
            gap = ball(lam[h]-lam[h-1])
            if win.pole:
                total *= -arb(4)**(local-win.degree)*gap**(local-win.degree)
                total *= delta**win.order*(1+u*u)**win.order
                model = acb(u,1)**win.order
            else:
                pole_power = win.degree+1-local
                total *= -arb(4)**(local-win.degree)*gap**local
                total *= (-gap)**pole_power/delta**win.degree
                model = acb(u,-1)**win.order
            assert (total-model).abs_upper() < two**-2200, (k,h)
    print(f"At u=1/4 the differentiated rational pencil independently encloses the residue sum in all {len(windows)} windows.")


def check_windows(D, n, s, b, q, multiplicity, removed, expected, gauged):
    windows = layout(n, q, multiplicity, removed)
    check_sides(n, windows)
    with ctx.workprec(256):
        finite_bounds(n, s, q, multiplicity, removed, windows)
    direct_residues(n, s, q, multiplicity, removed, windows, gauged)
    counts = [check_brackets(w.order) for w in windows]
    assert sum(counts) == expected
    Q = q+multiplicity*n+len(passive(n))
    mu_bits = SCALE_BITS*n*(Q+1)+4240*(Q+1)+256
    E = SCALE_BITS*n*(n+1)//2+4352*n+20500+2*s
    M_bits = mu_bits+(b+2)*(E+6*n+2*Q+40)+6
    print(f"D={D} crossings in energy order: "+", ".join(map(str, counts))+f". Total {sum(counts)}.")
    print("On all brackets the normalized finite sum and its derivative have errors <2^-2200 and <2^-2197.")
    print(f"One unweighted t margin is 2^-{mu_bits}. A common real-axis cutoff is 2^{M_bits}.")
