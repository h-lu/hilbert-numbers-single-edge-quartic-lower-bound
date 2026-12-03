"""Exact short-arc one-forms, speed lifts and actual polynomial fields."""
from math import comb, factorial, prod

import sympy as sp
from flint import fmpq, fmpq_mat, fmpq_mpoly_ctx, fmpq_poly

PLANE = fmpq_mpoly_ctx.get(("x", "y"))
X, Y = PLANE.gens()
Z = fmpq_poly([0, 1])


def trace_rank(m, d, p):
    """Number of distinct limit monomials available when p >= m-1."""
    assert p >= m-1
    gap = max(0, m+d-p-3)
    full = m*p+m*(m-1)//2+1+(d-m+1)*(m-1)
    return full-gap*(gap+1)//2


def secant(power, lam):
    left, right = (1-lam)**power, (1+lam)**power
    slope = (right-left)/(2*lam)
    return slope, (left+right)/2-slope


def powers_at_one(exponents, target, lam):
    """Prescribe every Taylor coefficient through order len(exponents)-1."""
    N = len(exponents)
    rhs = fmpq_mat(N, 1, [target[j]/lam**j for j in range(N)])
    jets = fmpq_mat([[comb(e, j) for e in exponents] for j in range(N)])
    weights = jets.solve(rhs)
    assert jets*weights == rhs
    return weights


def gaussian_product(left, right):
    a, b = left
    c, d = right
    return (a*c-b*d, a*d+b*c)


def jet(poly, center, order):
    values = []
    for k in range(order):
        values.append(poly(center)/factorial(k))
        poly = poly.derivative()
    return fmpq_poly(values)


def inverse_jet(poly, order):
    coeff = [1/poly[0]]
    for k in range(1,order):
        coeff.append(-sum(poly[i]*coeff[k-i] for i in range(1,k+1))/poly[0])
    result = fmpq_poly(coeff)
    assert (poly*result).truncate(order) == 1
    return result


def shifted(poly, center):
    value = fmpq_poly([])
    for c in reversed(poly.coeffs()):
        value = value*(Z-center)+c
    return value


def trace_basis(m, d, p):
    """For each limiting monomial choose a bounded-degree one-form generator."""
    basis = {(a,h):"scalar" for a in range(m) for h in range(p-a+1)}
    for h in range(p+1):
        basis.setdefault((m-1,h),"vertical")
    if d > 1:
        for a in range(m-1):
            for h in range(p-a):
                basis.setdefault((a,h+d),"shifted")
    assert len(basis) == trace_rank(m,d,p)
    return sorted(basis.items(),key=lambda item:item[0][0]+m*item[0][1])


def form_certificate(row, lam, theta, targets):
    m, d = row.m, row.power
    j1,j0 = secant(m*d,lam)
    curve = Y+theta*Y**d-X**m-theta*(j1*X+j0)
    Pc, Gc = curve.derivative(1), -curve.derivative(0)
    forms, sizes = [], []
    for i, target in enumerate(targets):
        p = row.p-i*(m+1)
        basis = trace_basis(m,d,p)
        sizes.append(len(basis))
        indices = [a+m*h for (a,h),kind in basis]
        assert len(set(indices)) == len(indices) and len(indices) > target.degree()
        weights = powers_at_one(indices,target,lam).entries()
        A, B, exact_target = [PLANE.constant(0) for _ in range(3)]
        for ((a,h),kind),coeff in zip(basis,weights):
            monomial = X**a*Y**h
            if kind == "scalar":
                first, second = monomial, PLANE.constant(0)
                correction = d*Y**(d-1)*monomial
            elif kind == "vertical":
                first, second = PLANE.constant(0), Y**h/m
                correction = j1*second
            else:
                start = X**a*Y**(h-d)
                low = ((1-m)*j1*X-m*j0)*start
                factor = m*(1-d)
                first = (-m*Y*start/theta-low)/factor
                second = X*start/(theta*factor)
                correction = -d*Y**(d-1)*low/factor
            A += coeff*first
            B += coeff*second
            exact_target += coeff*(monomial+theta*correction)
        assert not (Pc*A+Gc*B-exact_target) % curve
        assert max(A.total_degree(), B.total_degree()) <= p
        forms.append((A,B))
    print("Limit jet ranks by energy power: "+", ".join(map(str,sizes))+". All lifted one-form identities verified modulo the curve.")
    return forms


def sympoly(poly):
    t = sp.Symbol("t")
    return sp.Poly.from_dict({(i,): sp.Rational(int(v.numerator), int(v.denominator))
                              for i, v in enumerate(poly.coeffs()) if v}, t, domain=sp.QQ)


def real_count(poly):
    return sympoly(poly).sqf_part().count_roots(-sp.oo, sp.oo)


def check_geometry(m, d, lam, theta):
    l, c = secant(m, lam)
    j1, j0 = secant(m*d, lam)
    L = l*Z+c
    top = L+theta*L**d-Z**m-theta*(j1*Z+j0)
    assert top(1-lam) == top(1+lam) == 0 and real_count(top) == 2
    assert top(1) > 0 and top.derivative()(1-lam)*top.derivative()(1+lam) < 0
    # Away from the top the stationary equations give z^(m-1)=K and z=num/den.
    P = Z+theta*Z**d
    Pp = P.derivative()
    K = (l*Pp-theta*j1)/m
    den = K+theta*j1+l*Pp
    num = P+(Z-c)*Pp-theta*j0
    assert den(0) > 0 and all(a >= 0 for a in den.coeffs())
    critical = num**(m-1)-K*den**(m-1)
    if d < m:
        assert all(not den[i] for i in range(1, den.degree()+1, 2))
        assert real_count(critical) == 1 and critical.gcd(critical.derivative()).degree() == 0
        region = "plane"
    else:
        # The positive real branch and its chord lie in this closed Y range.
        lo, hi = (1-lam)**m, (1+lam)**m
        roots = sympoly(critical)
        endpoints = [sp.Rational(int(a.numerator), int(a.denominator)) for a in (lo, hi)]
        assert critical(lo) and critical(hi) and roots.count_roots(*endpoints) == 1
        assert roots.gcd(roots.diff()).count_roots(*endpoints) == 0
        region = "lens"
    print(f"m={m}, vertical power {d}: two transverse top intersections, "
          f"one off-top critical point in the {region} (exact Sturm counts).")


def barrier(m, ri):
    exponents = []
    for h in range(ri):
        length = min(m, ri-h)
        exponents.extend(m*h+a for a in range(length-length % 2))
    exponents.append(m*(ri-1))
    L = len(exponents)-1
    assert L == m*ri-m*m//2 and all((e-j) % 2 == 0 for j, e in enumerate(exponents))
    weights = [fmpq(factorial(L), prod(e-f for f in exponents if f != e)) for e in exponents]
    full = sum((w*Z**e for w, e in zip(weights, exponents)), fmpq_poly([]))
    quotient, rem = divmod(full, (Z-1)**L)
    assert not rem and quotient(1) == 1 and quotient.degree() == m*m//2-m
    assert quotient(0) > 0 and (not quotient.degree() or real_count(quotient) == 0)
    return exponents, weights


def lift_speed_sample(row, raw, lam):
    blocks = []
    for i, target in enumerate(raw):
        ri = row.r+(2-i)*(row.m+1)
        exponents, weights = barrier(row.m, ri)
        matched = powers_at_one(exponents[:-1], target, lam).entries()
        coeff = list(matched)+[0]
        if i != 1:
            coeff = [c+w for c, w in zip(coeff, weights)]
        indices = [(e % row.m, e//row.m) for e in exponents]
        blocks.append(PLANE.from_dict(dict(zip(indices, coeff))))
        assert blocks[-1].total_degree() <= ri-1
    return blocks


def algebra_field(row, nu, D, lam, theta, forms, raw):
    """Assemble an algebraic sample using a large positive radial term."""
    m = row.m
    j1, j0 = secant(m*row.power, lam)
    l, c = secant(m, lam)
    z = 1+lam*X
    L = l*z+c
    beta = comb(m, 2)*lam**2
    plane_y = L+beta*Y
    delta = (plane_y+theta*plane_y**row.power-z**m-theta*(j1*z+j0))/beta
    H = -Y*delta
    hx, hy = H.derivative(0), H.derivative(1)
    Sblocks = [v.compose(z, Y) for v in lift_speed_sample(row, raw, lam)]
    base_gap = Y-z**m
    Sblocks[0] += base_gap**nu
    Sblocks[2] += base_gap**nu
    rho = 1+sum(abs(v) for block in Sblocks for v in block.coeffs())
    radial = 1+X*X+Y*Y
    Sblocks[0] += rho*radial**((row.r+2*m+2)//2)
    Sblocks[2] += rho*radial**(row.r//2)
    t = 8*H
    speed = sum((v.compose(X, plane_y)*t**i for i, v in enumerate(Sblocks)), 0)
    speed += delta**nu*(1+(X-t)**2)
    A = sum((pair[0].compose(z,plane_y)*t**i for i,pair in enumerate(forms)),PLANE.constant(0))
    B = sum((pair[1].compose(z,plane_y)*t**i for i,pair in enumerate(forms)),PLANE.constant(0))
    assert max(A.total_degree(),B.total_degree()) <= row.p
    a0, b0 = A+l*B, (beta/lam)*B
    top_force = 1+X**(row.b-1)
    u, v = -b0, a0+delta**nu*top_force
    ds = row.r+2*(m+1)
    k = row.p-ds
    if nu == 2 or D % 2:
        assert k % 2 == 1
        u -= speed*Y**k
        v -= speed*X**k
    if nu == 1:
        u += 1
    dx, dy = speed*hy+u, -speed*hx+v
    assert H.total_degree() == m+1 and speed.total_degree() == ds
    assert max(dx.total_degree(), dy.total_degree()) == D
    assert (speed*hy).total_degree() == (speed*hx).total_degree() == ds+m
    assert speed*(hx*dx+hy*dy) == v*dx-u*dy
    assert all(delta(i, 0) == 0 and speed(i, 0) > 0 for i in (-1, 1))
    print(f"Exact rational assembly at D={D}, nu={nu}: degrees (H,S,X)=({m+1},{ds},{D}), "
          "both saddle speeds positive, displacement identity exact.")
