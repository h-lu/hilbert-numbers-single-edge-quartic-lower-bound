#!/usr/bin/env python3
"""Interval and exact arithmetic for the polynomial pencil and the planar field."""

from functools import cache
from math import comb, factorial, prod

import sympy as sp
from flint import acb, acb_poly, arb, ctx, fmpq


if not __debug__:
    raise SystemExit("Run without -O so every certificate assertion is enabled.")

Q = sp.Rational
x, y, v = sp.symbols("x y v", real=True)


def gamma_for(q):
    a = Q(1, 1024*(q+1))
    return (1-a*a+2*sp.I*a)/(1+a*a)


def ball(value):
    value = Q(value)
    return arb(fmpq(int(value.p), int(value.q)))


def gaussian_ball(value):
    real, imag = value.as_real_imag()
    return acb(ball(real), ball(imag))


def derivatives(poly, degree):
    result = [poly]
    for unused in range(degree):
        result.append(result[-1].derivative())
    return result


def scaled_pencil(n, s, tau, gamma, j, h):
    """The two coefficient polynomials in F(U,v)=A(U)+v*B(U), in the reciprocal input xi."""
    X = acb_poly([0, 1])
    A = acb_poly([1])
    B = acb_poly([1])
    radius = tau**(n+1-h)
    for i in range(1, n+1):
        if i <= h:
            A *= X-4*ball(tau**(h-i))
            B *= X-ball(tau**(h-i))
        else:
            A *= ball(tau**(i-h))*X-4
            B *= ball(tau**(i-h))*X-1
    B *= (1-ball(radius)*X)**s*(-gaussian_ball(gamma)*4**(n-j))
    return derivatives(A, n+s), derivatives(B, n+s)


def root_disk(pencil, gamma, j, h, low, high):
    """For every v in [low,high], a uniform Rouche disk for one simple root."""
    A, B = pencil
    midpoint = (low+high)/2
    parameter = arb(ball(midpoint), ball((high-low)/2))
    ratio = gaussian_ball(gamma)*ball(Q(4)**(h-j)*midpoint)
    guess = (4-ratio)/(1-ratio)
    center = acb(guess.real.mid(), guess.imag.mid())  # exact dyadic point
    coeffs = [(a(center)+parameter*b(center))/factorial(i)
              for i, (a, b) in enumerate(zip(A, B))]
    slope = coeffs[1].abs_lower()
    assert slope > 0
    radius = max((4*coeffs[0].abs_upper()/slope).upper(), ball(Q(1, 2**200)))
    rest = sum(c.abs_upper()*radius**i for i, c in enumerate(coeffs[2:], 2))
    assert coeffs[0].abs_upper()+rest < slope*radius
    return center+acb(arb(0, radius), arb(0, radius)), parameter


def residue_and_derivative(pencil, U, parameter, q):
    """The actual residue up to a nonzero real constant independent of v."""
    A, B = pencil
    Fu = A[1](U)+parameter*B[1](U)
    assert Fu.abs_lower() > 0
    Up = -B[0](U)/Fu
    Fuu = A[2](U)+parameter*B[2](U)
    moment = acb(1, -1)*U**q/Fu
    derivative = acb(1, -1)*(q*U**(q-1)*Up/Fu-U**q*(Fuu*Up+B[1](U))/Fu**2)
    # The positive reciprocal input xi=4^(n-j)*v supplies the v factor.
    return (parameter*moment).real, (moment+parameter*derivative).real


def phase_brackets(ell, gamma, endpoints):
    """Propose dyadic boxes by exact real-root isolation of the limiting residue."""
    pol = sp.Poly(4-gamma*v, v, domain=sp.QQ_I)**ell
    pol *= sp.Poly(1-sp.conjugate(gamma)*v, v, domain=sp.QQ_I)**(ell+1)
    real = sp.Poly.from_dict({i: sp.re(c*(1-sp.I)) for i, c in pol.terms()},
                             v, domain=sp.QQ)
    assert real.gcd(real.diff()).degree() == 0
    left, right = endpoints
    roots = real.intervals(eps=Q(1, 2**50), inf=left, sup=right)
    brackets = []
    for (a, b), multiplicity in roots:
        assert multiplicity == 1
        cell = sp.floor((a+b)*2**39)
        low, high = Q(cell-1, 2**40), Q(cell+2, 2**40)
        assert left < low < a <= b < high < right
        assert not brackets or brackets[-1][1] < low
        brackets.append((low, high))
    return brackets


def check_finite_pencil():
    ctx.prec = 384
    n, q, s = 2, 12, 6
    tau = Q(1, 2**96)
    gamma = gamma_for(q)
    b = sp.im(gamma)
    left, right = 1+b/32, 1+32*b
    flanks = ((left, right), (4/right, 4/left))
    # The substitution v -> 4/v gives the same angular range on the second passage.
    def cotangent(u):
        return (u+4/u-5*sp.re(gamma))/(3*b)
    assert -48 < cotangent(right) < cotangent(left) < -Q(1, 48)
    assert Q(22, 7*16*(q+1)) < Q(1, 64)
    assert Q(1, 64)/(1-Q(1, 2*64**2)) < Q(1, 48)

    # Rouche on |w|=cut gives exactly n inner roots. For Re(w)<=0 and
    # |w|>=cut the same bound excludes every outer root in the left half-plane.
    cut = Q(1, 2**32)
    radii = [tau**(n+1-h) for h in range(1, n+1)]
    assert all(radius < cut for radius in radii)
    assert (1-cut)**s*prod(cut-a for a in radii) > prod(cut+4*a for a in radii)/left
    margin = Q(1, 2**2600)
    counts = []
    for j in range(1, n+1):
        pencils = [scaled_pencil(n, s, tau, gamma, j, h) for h in (1, 2)]
        ell = q-j+1
        scale = radii[j-1]**ell/prod(radii[j:])
        by_flank = []
        for endpoints in flanks:
            brackets = phase_brackets(ell, gamma, endpoints)
            for low, high in brackets:
                for h, pencil in enumerate(pencils, 1):
                    U, parameter = root_disk(pencil, gamma, j, h, low, high)
                    assert ball(radii[h-1])*U.abs_upper() < ball(cut)
                    assert U.real.abs_lower() > ball(Q(1, 2**32))
                    if h == j:
                        assert U.real < 0 and U.imag.abs_upper() < 32*(q+1)*(-U.real).lower()
                        _, slope = residue_and_derivative(pencil, U, parameter, q)
                        assert slope.abs_lower()*ball(scale) > ball(margin)
                    else:
                        assert U.real > 0
                signs = []
                for at in (low, high):
                    pencil = pencils[j-1]
                    U, parameter = root_disk(pencil, gamma, j, j, at, at)
                    value, _ = residue_and_derivative(pencil, U, parameter, q)
                    assert value.abs_lower()*ball(scale) > ball(margin)
                    signs.append(1 if value > 0 else -1)
                assert signs[0]*signs[1] == -1
            by_flank.append(len(brackets))
        counts.append(tuple(by_flank))
    assert counts == [(7, 6), (6, 6)]
    # At |u|<=cut/2 each outer root is at least cut/2 away.
    # Each inner root has distance at least r_h*2^-32 from the axis.
    P_lower = prod(radii)*Q(1, 2**64)*(cut/2)**s
    F_lower = prod(radii)
    assert P_lower == Q(1, 2**550) and F_lower == Q(1, 2**288)
    global_bound = 2**1120
    assert 16/min(P_lower*F_lower, P_lower**2) <= global_bound
    # At |u|>=cut/2, |P|>=2^-20 |F|, |G_1|<=2*|u|^n and
    # |F|>=|u|^n*(1+u^2)^(s/2). Here q-n=2(s-1).
    product_bound = prod(1+8*a/cut for a in radii)
    assert product_bound < 2 and 1-product_bound/left > Q(1, 2**20)
    assert q-n == 2*(s-1) and 2**42 <= global_bound
    length = 2**3730
    assert 4*global_bound*Q(1, length) < margin/4
    print("At n=2, s=6, q=12 and tau=2^-96, a circle separates two inner roots from six right-half-plane roots.")
    print("On 25 disjoint boxes the real part of the finite-pencil residue has opposite endpoint signs and nonzero derivative.")
    print("Counts on the four flanks are (7,6) and (6,6). Each selected teardrop and half-plane contain one root.")
    check_common_offset(radii, s, q, gamma, length, margin)


def reference_integral(power, poles, length):
    """Imaginary part of the integral of w^power/F from -iM to iM, with real F."""
    den = prod(sp.Poly(x-a, x, domain=sp.QQ)**mult for a, mult in poles)
    num = sp.Poly(x**power, x, domain=sp.QQ)
    quotient = num.div(den)[0]
    check = quotient*den
    M = ball(length)
    result = arb(0)
    for (j,), coefficient in quotient.terms():
        if j % 2 == 0:
            result += 2*ball(coefficient)*(-1)**(j//2)*M**(j+1)/(j+1)
    for a, mult in poles:
        linear = sp.Poly(x-a, x, domain=sp.QQ)
        regular_den = den.exquo(linear**mult).shift(a)
        shifted_num = num.shift(a)
        coefficients = []
        # Taylor coefficients of the regular part at the pole.
        for j in range(mult):
            previous = sum(regular_den.nth(k)*coefficients[j-k] for k in range(1, j+1))
            coeff = (shifted_num.nth(j)-previous)/regular_den.nth(0)
            coefficients.append(coeff)
            k = mult-j
            check += den.exquo(linear**k).mul_ground(coeff)
            if k == 1:
                result -= 2*ball(coeff)*(M/ball(a)).atan()
            else:
                endpoint = acb(-ball(a), M)**(1-k)
                result += 2*ball(coeff)*endpoint.imag/(1-k)
    assert check == num
    return result


def check_common_offset(radii, s, q, gamma, length, margin):
    poles = [(a, 1) for a in radii]+[(Q(1), s)]
    assert s % 2 == 0   # F is monic in this certificate
    with ctx.workprec(24000):
        # The real weighting 1-u^2/M^2 along w=iu becomes 1+w^2/M^2.
        integral = reference_integral(q, poles, length)
        integral += reference_integral(q+2, poles, length)/ball(length)**2
        I0 = integral*ball(sp.re(-sp.conjugate(gamma)*(1-sp.I)))
        grid = 2**2610
        numerator = (I0*3*ball(grid)/4).mid().floor().unique_fmpz()
        assert numerator is not None
        shift = Q(int(numerator), grid)
        assert (I0-4*ball(shift)/3).abs_upper() < ball(margin)/8
    print("Before truncation the moment and its input derivative have endpoint and slope margins above 2^-2600.")
    print("The common cutoff M=2^3730 bounds the C^1 truncation error by less than a quarter of this margin.")
    print("The zero-input finite integral gives one dyadic shift on the 2^-2610 grid with error below 2^-2603 in the moment.")


def parts(poly):
    return tuple(sp.Poly.from_dict({powers: c.as_real_imag()[i] for powers, c in poly.terms()},
                                   *poly.gens, domain=sp.QQ) for i in (0, 1))


def pencil_on_edge(n, s, tau, gamma, w):
    radii = [tau**(n+1-h) for h in range(1, n+1)]
    return ((1-w)**s*prod(w-a for a in radii),
            prod(w-4*a for a in radii).mul_ground(-sp.conjugate(gamma)))


def check_reference():
    F, G, t, c = sp.symbols("F G t c")
    assert sp.cancel(c/(F-t*G)-c/F-c*t*G/(F*(F-t*G))) == 0
    assert sp.cancel(sp.diff(c/(F-t*G), t)-c*G/(F-t*G)**2) == 0
    assert sp.integrate(1-x**2, (x, -1, 1)) == Q(4, 3)
    n, s, q, M = 2, 6, 12, 8
    gamma = gamma_for(q)
    w = sp.Poly(sp.I*M*x, x, domain=sp.QQ_I)
    f0, f1 = pencil_on_edge(n, s, Q(1, 4), gamma, w)
    assert (f0.degree(), f1.degree()) == (n+s, n)
    # The individual integrand grows as w^4. Both the difference and derivative
    # decay as w^-2, with their leading coefficients nonzero for t=1/3.
    assert q-f0.degree() == 4 and q+f1.degree()-2*f0.degree() == -2
    cstar = -sp.conjugate(gamma)*(1-sp.I)
    wr, wi = parts((w**q).mul_ground(sp.expand(cstar*sp.I*M)))
    (a0, b0), (a1, b1) = parts(f0), parts(f1)
    speed = (a0**2+b0**2, 2*(a0*a1+b0*b1), a1**2+b1**2)
    numerator = (wi*a0-wr*b0, wi*a1-wr*b1)
    assert [p.degree() for p in speed] == [16, 10, 4]
    assert [p.degree() for p in numerator] == [20, 14]
    at, t0 = Q(2, 7), Q(1, 3)
    f = f0.eval(at)+t0*f1.eval(at)
    quotient = (numerator[0].eval(at)+t0*numerator[1].eval(at))/sum(
        p.eval(at)*t0**i for i, p in enumerate(speed))
    assert quotient == sp.im(sp.cancel(cstar*sp.I*M*(sp.I*M*at)**q/f))
    print("The individual differential grows as w^4, while the reference difference and input derivative decay as w^-2.")
    print("Exact independent trace degrees are (16,10,4) for speed and (20,14) for forcing.")
    return speed, numerator


def all_nodes(m, p):
    return tuple(m*h+a for h in range(p+1) for a in range(min(m, p-h+1)))


def alternating(m, r):
    nodes = []
    for h in range(r):
        length = min(m, r-h)
        nodes.extend(m*h+a for a in range(length-length % 2))
    return tuple(nodes+[m*(r-1)])


def barrier(nodes):
    L = len(nodes)-1
    return sp.Poly.from_dict({(e,): Q(factorial(L), prod(e-h for h in nodes if h != e))
                              for e in nodes}, x, domain=sp.QQ)


@cache
def weights(nodes, power):
    product = prod(power-h for h in nodes)
    return tuple(Q(product, (power-e)*prod(e-h for h in nodes if h != e)) for e in nodes)


def jet(poly, nodes):
    """Interpolate z^power in the exponent, preserving the jet at z=1."""
    coeffs = dict.fromkeys(nodes, 0)
    for (power,), c in poly.terms():
        if power in coeffs:
            coeffs[power] += c
        else:
            for e, a in zip(nodes, weights(nodes, power)):
                coeffs[e] += c*a
    return sp.Poly.from_dict({(e,): c for e, c in coeffs.items()}, x, domain=sp.QQ)


def positive_on_axis(poly):
    return poly.eval(0) > 0 and (poly.degree() == 0 or poly.count_roots(-sp.oo, sp.oo) == 0)


def check_mixed_barrier():
    base = sp.Poly(x-1, x, domain=sp.QQ)
    m, r, E = 4, 8, 5
    quotients = []
    errors = []
    for ri in (r+2*E, r+E, r):
        nodes = alternating(m, ri)
        L = len(nodes)-1
        assert L == m*ri-m*m//2 and nodes[-1] == m*(ri-1)
        assert all(e % 2 == i % 2 for i, e in enumerate(nodes))
        divisor = base**L
        quotient = barrier(nodes).exquo(divisor)
        assert quotient.degree() == 4 and quotient.eval(1) == 1 and positive_on_axis(quotient)
        quotients.append(quotient)
        residuals = []
        for j in range(L-1):
            target = base**j
            residual = (jet(target, nodes[:-1])-target).exquo(divisor)
            if not residual.is_zero:
                assert residual.degree() < quotient.degree()
                residuals.append(residual)
        assert residuals
        errors.append(residuals)
    # The mixed off-diagonal error is tested against the actual two diagonal
    # barriers, including every real z and the removable value at z=1.
    bound = 1
    while not (all(positive_on_axis(bound*quotients[i]+sign*e)
                   for i in (0, 2) for e in errors[i] for sign in (-1, 1))
               and all(positive_on_axis(bound**2*quotients[0]*quotients[2]-e**2)
                       for e in errors[1])):
        bound *= 2
    print("For (r0,r1,r2)=(18,13,8) the three barrier quotients have degree 4 and are positive on R.")
    print(f"All 63,43,23 basis errors meet the diagonal or geometric-mean bound with constant {bound}.")


def plane(expr):
    return sp.Poly(expr, x, y, domain=sp.QQ)


def lift_powers(poly, m, lam):
    terms = {}
    for (e,), c in poly.terms():
        h, a = divmod(e, m)
        for k in range(a+1):
            key = k, h
            terms[key] = terms.get(key, 0)+c*comb(a, k)*lam**k
    return sp.Poly.from_dict(terms, x, y, domain=sp.QQ)


def lift_target(target, nodes, m, lam):
    z_target = target.compose(sp.Poly((x-1)/lam, x, domain=sp.QQ))
    return lift_powers(jet(z_target, nodes), m, lam)


def trace(poly, graph):
    rows = {}
    for (i, j), c in poly.terms():
        rows.setdefault(j, {})[(i,)] = c
    return sum((sp.Poly.from_dict(row, x, domain=sp.QQ)*graph**j for j, row in rows.items()),
               sp.Poly(0, x, domain=sp.QQ))


def top(poly):
    degree = poly.total_degree()
    return sp.Poly.from_dict({e: c for e, c in poly.terms() if sum(e) == degree},
                             x, y, domain=sp.QQ)


def full_field(raw_speed, raw_force):
    m, r, E, q, d, n = 2, 4, 3, 12, 8, 2
    lam, rho, sigma = Q(1, 1024), Q(1, 4), Q(1, 8)
    graph = sp.Poly((1+lam*x)**m, x, domain=sp.QQ)
    budgets = (r+2*E, r+E, r)
    U = []
    for i, (ri, target) in enumerate(zip(budgets, raw_speed)):
        nodes = alternating(m, ri)
        J = target.degree()
        L = J+2
        assert nodes == tuple(range(L+1))
        physical = lift_target(target, nodes[:-1], m, lam)
        assert trace(physical, graph) == target
        if i != 1:
            B = barrier(nodes)
            assert B == sp.Poly((x-1)**L, x, domain=sp.QQ)
            physical += lift_powers(B, m, lam).mul_ground(lam**(-J))
        assert physical.total_degree() <= ri-1
        U.append(physical)
    # Here the matched traces are exact and C'=1 suffices. Bound the whole
    # coefficient matrix outside one box and its first Y derivative inside.
    mass = 1+2*sum(abs(c) for poly in U for c in poly.coeffs())
    width = 2+2*mass/rho
    derivative = (budgets[0]-1)*mass*max(1, width, (1+lam*width)**m)**(budgets[0]-2)
    C1 = sp.ceiling(1+derivative**2/(2*rho))
    assert rho-derivative**2/(4*C1) > rho/2
    gap_square = (plane(y-graph.as_expr())**2).mul_ground(C1)
    for i in (0, 2):
        U[i] += gap_square+(plane(1+x*x+y*y)**(budgets[i]//2)).mul_ground(rho)
        lead = (plane(x*x+y*y)**(budgets[i]//2)).mul_ground(rho)
        if budgets[i] == 2*m:
            lead += plane(x**(2*m)).mul_ground(C1*lam**(2*m))
        assert top(U[i]) == lead

    D0 = r+3*E-1
    p = D0-1
    V = []
    for target, budget, order in zip(raw_force, (p, p-E), (q+d, q+n)):
        nodes = all_nodes(m, budget)
        assert len(nodes) >= order+2
        physical = lift_target(target, nodes[:order+1], m, lam)
        assert trace(physical, graph) == target and physical.total_degree() <= budget
        assert physical.nth(0, budget) == 0
        V.append(physical)

    chord = ((1-x)*graph.eval(-1)+(1+x)*graph.eval(1))/2
    scale = lam**2
    g = sp.Poly((graph.as_expr()-chord)/scale, x, domain=sp.QQ)
    assert g == sp.Poly(x*x-1, x, domain=sp.QQ)
    Y = sp.expand(chord+scale*y)
    pulled_speed = [plane(poly.as_expr().subs(y, Y)) for poly in U]
    pulled_force = [plane(poly.as_expr().subs(y, Y)) for poly in V]
    for original, pulled in zip((*U, *V), (*pulled_speed, *pulled_force)):
        assert trace(pulled, g) == trace(original, graph)
    H = plane(g.as_expr()*y-y*y)
    Hs = H.mul_ground(1/sigma)
    S = pulled_speed[0]+Hs*(pulled_speed[1]+Hs*pulled_speed[2])
    assert top(S) == top(pulled_speed[0])+top(Hs)**2*top(pulled_speed[2])
    assert H.total_degree() == E and S.total_degree() == r+2*E
    hx, hy = H.diff(x), H.diff(y)
    assert hx.total_degree() == hy.total_degree() == E-1
    assert hy**2 == plane(g.as_expr()**2)-4*H
    assert (S*hx).total_degree() == (S*hy).total_degree() == D0

    # A rational sample for the reference shift tests its placement and degree.
    # The small parameters for the advertised cycles are selected in the proof.
    delta, reference_shift = Q(1, 64), Q(1, 3)
    Vhat = pulled_force[0]+Hs*pulled_force[1]
    centerline = g.mul_ground(Q(1, 2))
    nu = 1+m*(p-1)
    assert trace(Vhat, centerline).degree() < nu and trace(S, centerline).degree() < nu
    W = Vhat-S.mul_ground(reference_shift)+plane(x*y**(p-1)).mul_ground(delta)
    reduced = trace(W, centerline)
    assert reduced.degree() == nu and nu % 2 == 1 and reduced.LC() > 0
    R = plane(-y)*W
    assert R.total_degree() <= D0 and R.eval(y, 0).is_zero
    assert trace(-S*hx+R, centerline) == -centerline*(trace(S, centerline)*g.diff()+reduced)
    pad = hy*plane(x**(D0+1-(E-1)))
    assert (-S*hx+R+pad).total_degree() == D0+1 and trace(pad, centerline).is_zero
    determinant = H.diff((x, 2))*H.diff((y, 2))-hx.diff(y)**2
    eps = Q(1, 2**64)
    critical_equation = trace(S, centerline)*g.diff()+reduced.mul_ground(eps)
    isolators = critical_equation.intervals()
    assert len(isolators) == 1 and isolators[0][1] == 1
    assert critical_equation.eval(-1) < 0 < critical_equation.eval(1)
    dx, dy = S*hy, -S*hx+(R+pad).mul_ground(eps)
    assert S*(hx*dx+hy*dy) == ((R+pad)*dx).mul_ground(eps)
    for side in (-1, 1):
        point = {x: side, y: 0}
        assert all(poly.eval(point) == 0 for poly in (hx, hy, R, pad))
        assert determinant.eval(point) < 0
        assert dx.diff(x).eval(point)*dy.diff(y).eval(point)-dx.diff(y).eval(point)*dy.diff(x).eval(point) < 0
    print("Separate rational field sample with tau=1/4, M=8 and reference shift 1/3.")
    print(f"Its degrees (H,S,R,SH_y,SH_x) are ({E},{S.total_degree()},{R.total_degree()},{D0},{D0}).")
    print(f"The odd padded degree is {D0+1}. The midline correction has odd degree {nu} and positive leading term.")
    print("At epsilon=2^-64 the sample has one simple interior equilibrium and saddles at both lens endpoints.")


def schedule(D, k):
    C = 2*(D//2)-2
    assert 1 <= k <= C//10
    m = 2*k
    E, r = m+1, C-3*m
    s = m*E
    n = k*C-7*k*k-1
    q = n+2*s-2-max(0, k-2)
    assert r >= 2*m and r % 2 == 0 and q >= n >= 2
    assert r+3*E-1 == D-D % 2 and 2*n+2 == m*r-m*m//2
    d = n+s
    assert q+n-2*d <= -2
    for ri, J in zip((r+2*E, r+E, r), (2*d, d+n, 2*n)):
        assert m*ri-m*m//2 == J+2
    for p, J in zip((r+3*E-2, r+2*E-2), (q+d, q+n)):
        excess = m*(p+1)-m*(m-1)//2-J-1
        assert excess == 3-k+max(0, k-2) >= 1
    return n*(2*q+3-n)//2


def guarantee(D):
    return max(schedule(D, k) for k in range(1, (2*(D//2)-2)//10+1))


def check_degree_counts():
    z = sp.Symbol("z", real=True)
    total = z*(1-3*z/2)
    cap = z*(1-7*z/2)/2
    f = cap*(total-3*cap/2)
    assert sp.expand(f-z**2*(1-7*z/2)*(1+9*z/2)/8) == 0
    assert sp.solve(cap-total/3, z) == [0, Q(2, 15)]
    assert sp.expand(sp.diff(f, z)-z*(2+3*z-63*z**2)/8) == 0
    # The quadratic is concave, hence its minimum on the segment is at an end.
    assert all(2+3*a-63*a**2 > 0 for a in (0, Q(1, 5)))
    coefficient = f.subs(z, Q(1, 5))
    assert coefficient == Q(57, 20000)
    for D in range(12, 129, 2):
        assert guarantee(D) == guarantee(D+1)
    selected = {D: guarantee(D) for D in (12, 14, 28, 40)}
    assert selected == {12: 25, 14: 54, 28: 1173, 40: 5375}
    print("Counts at actual D=12,14,28,40 are 25,54,1173,5375.")
    print("The graded budget reaches 57/20000 at m/D=1/5.")


if __name__ == "__main__":
    check_finite_pencil()
    speed_traces, forcing_traces = check_reference()
    check_mixed_barrier()
    full_field(speed_traces, forcing_traces)
    check_degree_counts()
