#!/usr/bin/env python3
"""Check the contour, energy levels and count from the formulas in the paper."""
from math import comb

import sympy as sp


if not __debug__:
    raise SystemExit("Run without -O to enable all checks.")


def check_contour_and_phase():
    x, a, v = sp.symbols("x a v", real=True)
    K, h = sp.symbols("K h", positive=True)
    u = (x**2-1)/4
    z = 4*K*x*u
    assert sp.expand(z**2-16*K**2*u**2*(1+4*u)) == 0
    assert sp.integrate((u*z.diff(x)-z*u.diff(x))/2, (x, -1, 1)) == 2*K/15
    for end in (-1, 1):
        assert u.subs(x, end) == z.subs(x, end) == 0
        assert (z.diff(x)/u.diff(x)).subs(x, end) == 4*K*end
    assert u.subs(x, 0) == -sp.Rational(1, 4) and z.diff(x).subs(x, 0) == -K
    assert sp.expand(z.diff(x)-K*(3*x**2-1)) == 0
    assert u.subs(x, 1/sp.sqrt(3)) == -sp.Rational(1, 6)

    gamma = (1-a*a+2*sp.I*a)/(1+a*a)
    c, b = gamma.as_real_imag()
    def denominator(h):
        return h*h-2*h*c*v+v*v

    # d arg(h-gamma*v)/dv = Im(-gamma/(h-gamma*v)).
    imaginary = sp.im(-gamma*(h-sp.conjugate(gamma)*v))
    assert sp.simplify(imaginary+h*b) == 0
    U_num = (4-gamma*v)*(1-sp.conjugate(gamma)*v)
    real, imag = U_num.as_real_imag()
    assert sp.simplify(real-((v-1)*(v-4)+5*v*(1-c))) == 0
    assert sp.simplify(imag-3*b*v) == 0
    cot = (v+4/v-5*c)/(3*b)
    assert sp.simplify(cot.subs(v, 3)+(1-14*a*a)/(9*a)) == 0
    assert sp.simplify(denominator(4)-4*denominator(1)-3*(4-v*v)) == 0
    assert sp.simplify(denominator(4)-2*denominator(1)-(14-4*c*v-v*v)) == 0
    print("Contour orientation, the cotangent at v=3 and both residue phase derivative tests agree.")


def check_lens():
    x, y, lam = sp.symbols("x y lambda", real=True)
    for m in (2, 4, 6, 8):
        graph = (1+lam*x)**m
        chord = ((1-x)*graph.subs(x, -1) + (1+x)*graph.subs(x, 1))/2
        g = sp.cancel((graph-chord)/(comb(m, 2)*lam**2))
        assert g.subs(lam, 0) == x*x-1
        assert sp.expand(g.diff(x, 2)-2*(1+lam*x)**(m-2)) == 0
        assert g.subs(x, -1) == g.subs(x, 1) == 0
        H = g*y-y*y
        hx, hy = H.diff(x), H.diff(y)
        assert sp.expand(hy**2-(g*g-4*H)) == 0
        assert sp.expand(H.subs(y, g/2)-g*g/4) == 0
        assert all(sp.Poly(field, x, y).total_degree() == m for field in (hx, hy))
        for edge in (-1, 1):
            det = sp.hessian(H, (x, y)).det().subs({x: edge, y: 0})
            assert sp.expand(det+g.diff(x).subs(x, edge)**2) == 0

    # At m=2 the substitution x=sqrt(1-2*sqrt(h))*v removes both tip
    # singularities. The remaining factor is >= 4*sqrt(h) for |v|<=1.
    root_h, v = sp.symbols("root_h v", real=True)
    width_squared = 1-2*root_h
    tips = width_squared*(1-v*v)
    assert sp.expand((width_squared*v*v-1)**2 - 4*root_h**2
                     - tips*(4*root_h+tips)) == 0
    h, g = sp.symbols("h g", real=True)
    root = sp.sqrt(g*g-4*h)
    for sign in (-1, 1):
        branch = (g+sign*root)/2
        assert sp.simplify(branch.diff(h)*root) == -sign
    print("Chord, Hessian and vertical-slice identities agree for m=2,4,6,8. The m=2 tip factor is exact.")
    print("The lower and upper branches have energy derivatives +1/sqrt(g^2-4h) and -1/sqrt(g^2-4h), respectively.")


def trace_dimension(m, budget):
    return sum(min(m, budget-h+1) for h in range(budget+1))


def budget_counts(D):
    """Recover n and q from the graph dimensions and the decay constraint."""
    even_degree = D-D % 2
    rows = []
    for m in range(2, even_degree, 2):
        E = m+1
        r = even_degree-3*E+1
        if r < 2*m:
            break
        p = even_degree-1
        # Degrees matched in the quadratic speed block, from the nodes themselves.
        lengths = [min(m, r-h) for h in range(r)]
        L2 = sum(length-length % 2 for length in lengths)
        n, remainder = divmod(L2-2, 2)
        assert remainder == 0
        s = m*E
        d = n+s
        q = min(2*d-n-2,
                trace_dimension(m, p)-d-2,
                trace_dimension(m, p-E)-n-2)
        # Count the half-integers on each passage through its angular interval.
        # In units of pi the reference endpoints, apart from an integer shift,
        # are h/2-1/4 and h-1/4.
        def crossings(order):
            return (order+1)//2

        count = sum(crossings(q-j+2) + crossings(q-j+1) for j in range(1, n+1))
        rows.append((m//2, n, q, count))
    return rows


def check_integer_bounds():
    m, r = sp.symbols("m r", integer=True)
    E = m+1
    p = r+3*E-2
    nu = 1+m*(p-1)
    assert sp.expand(m*(p-E)+2*m-m*(r+2*E)) == 0
    assert sp.expand(nu-m*(r+2*E)-(m-1)**2) == 0
    for D in range(12, 129):
        C = 2*(D//2)-2
        rows = budget_counts(D)
        assert len(rows) == C//10
        for k, n, q, count in rows:
            assert n == k*C-7*k*k-1
            assert q == n+4*k*(2*k+1)-2-max(0, k-2)
            assert count == n*(2*q+3-n)//2
    assert budget_counts(12) == budget_counts(13) == [(1, 2, 12, 25)]
    assert budget_counts(28) == budget_counts(29) == [(1, 18, 28, 369), (2, 23, 61, 1173)]
    # Check the two parities in the elementary angular lattice count without
    # using the closed count. Endpoints are multiplied by four.
    for order in range(1, 128):
        count = sum(2*order < 4*j+3 < 4*order for j in range(order))
        assert count == (order+1)//2
    z = sp.Symbol("z", real=True)
    n_lead = z*(1-7*z/2)/2
    q_lead = n_lead+2*z*z
    f = sp.expand(n_lead*(2*q_lead-n_lead)/2)
    assert sp.expand(f.diff(z)-z*(2+3*z-63*z*z)/8) == 0
    assert f.subs(z, sp.Rational(1, 5)) == sp.Rational(57, 20000)
    print("Direct block dimensions and phase sums recover every admissible choice in degrees 12 through 128.")
    print("Degree 12: (n,q)=(2,12) gives 25. Degree 28: (18,28) gives 369 and (23,61) gives 1173.")
    print("The leading coefficient is f(1/5) = 57/20000.")
    print("The degree gap on the equilibrium graph is (m-1)^2 for both upper bounds.")


if __name__ == "__main__":
    check_contour_and_phase()
    check_lens()
    check_integer_bounds()
