#!/usr/bin/env python3
"""Real-node moment cancellation, degree tables and exact physical certificates."""
from dataclasses import dataclass
from math import prod

import sympy as sp
from flint import fmpq, fmpq_mat, fmpq_poly

from pencil import check_top, check_windows, layout, passive, platform
from physical import (Z, algebra_field, check_geometry, form_certificate, gaussian_product,
                      inverse_jet, jet, shifted, trace_rank)

if not __debug__:
    raise SystemExit("Run without -O so all certificate assertions are enabled.")


@dataclass(frozen=True)
class Row:
    m: int
    r: int
    n: int
    b: int
    s: int
    q: int
    p: int
    power: int
    mult: int
    removed: int
    gauged: bool

    @property
    def qstar(self):
        gain = self.s % 2 == 1 and self.q-self.n+3 <= (self.b+1)*self.s
        return self.q+int(gain)

    @property
    def exponent(self):
        return self.qstar+self.mult*self.n+(self.n-1)//2

    @property
    def count(self):
        n, k = self.n, self.removed
        half = n//2
        old_gain = self.q+(half*half-1 if n % 2 == 0 else half*(half+1)+1)
        base = n*self.q-n*(n-1)//2+old_gain+(n+1)*(self.qstar-self.q)
        return base+self.mult*n*(n+1)//2-k*(2*n-k+1)//2


def row_at(D, m, nu, L, moments):
    r = D-D % 2-3*m-2
    p = D-int(nu == 2 and D % 2 == 0)
    E, d = m+1, m+1-nu
    last = p-(L+1)*E
    if r < nu*m or last < m-1:
        return None
    capacity = (m*r-m*m//2-2)//2
    T = trace_rank(m,d,last)
    n = capacity if moments else min(capacity,T//2)
    gauged = moments and 2*n > T
    k = max(0,2*n-int(gauged)-T)
    if n < 2 or k >= n-1:
        return None
    W = trace_rank(m,d,p)
    b, U = p+1-nu*m, W-1-2*n
    s = (U+b+3)//(b+2)
    q = U-s+n
    if k > q-n or b < L+1:
        return None
    for i in range(1,L+1):
        if 2*n+min(2,L+1-i)*s > trace_rank(m,d,p-i*E):
            return None
    row = Row(m,r,n,b,s,q,p,d,L,k,gauged)
    assert moments or not k
    assert 2*n-k-int(gauged) <= T and q+n+s == W-1 and row.qstar-n+2 <= (b+1)*s
    assert s <= 2*m and q-n >= 4*m*m-2*m
    for i in range(3):
        assert 2*n+(2-i)*s+2 <= m*(r+(2-i)*E)-m*m//2
    return row


def choices(D, nu, moments):
    orders = (3,4) if moments else (2,3)
    return [row for m in range(2,(D-2)//(3+nu)+1,2) for L in orders
            if (row := row_at(D,m,nu,L,moments)) is not None]


def best(D, nu, extended=True):
    rows = choices(D,nu,False)
    if extended:
        rows += choices(D,nu,True)
    return max(rows,key=lambda row:(row.count,row.mult,-row.removed,row.m))


def moment_numerator(row, length, nodes, A, passive_factor, fr, fi):
    """Solve the centered moment equations over Q in the coordinate w=length*x."""
    k, L, Q = row.removed, row.mult, row.exponent
    shared = passive(row.n)
    pole_coeffs = []
    for h,a in enumerate(nodes,1):
        real, imag = fr(a),fi(a)
        if h in shared:
            assert not imag and real
            weight = -L*fi.derivative()(a)/(real**(L+1)*A.derivative()(a)*passive_factor.derivative()(a))
        else:
            norm = real*real+imag*imag
            inverse = (real/norm,-imag/norm)
            power = (fmpq(1),fmpq(0))
            for _ in range(L):
                power = gaussian_product(power,inverse)
            weight = power[1]/(A.derivative()(a)*passive_factor(a))
        assert weight
        pole_coeffs.append((a,weight))
    extra = int(row.gauged)
    degree = Q-k
    rows = []
    for power in range(extra,k+extra):
        average = sum(a**power for a in nodes)/len(nodes) if extra else 0
        rows.append([sum(c*a**(degree+j)*(a**power-average) for a,c in pole_coeffs)
                     for j in range(k+1)])
    monic = Z**k
    if k:
        matrix = fmpq_mat([v[:-1] for v in rows])
        rhs = fmpq_mat(k,1,[-v[-1] for v in rows])
        coefficients = matrix.solve(rhs)
        assert matrix*coefficients == rhs
        monic += fmpq_poly(coefficients.entries())
        outer = nodes[-k:]
        inner = nodes[:-k]
        suffix = prod((Z-a for a in outer),start=fmpq_poly([1]))
        weights = {a:c*a**degree for a,c in pole_coeffs}
        divisor_sum = sum(suffix(a) for a in inner)
        for b in outer:
            cardinal = (suffix//(Z-b))/suffix.derivative()(b)
            test = cardinal
            if row.gauged:
                test -= suffix*sum(cardinal(a) for a in nodes)/divisor_sum
            x = monic(b)/(b*suffix.derivative()(b))
            alternate = sum(-weights[a]/weights[b]*cardinal(a)*test(a)*(a-b)/b
                            *monic(a)/suffix(a) for a in inner)
            assert alternate == x
    R = length**Q*Z**degree*monic
    assert all(R(a) for a in nodes)
    mean = sum(c*R(a) for a,c in pole_coeffs)/len(nodes) if extra else fmpq(0)
    for j in range(k+extra+1):
        assert bool(sum((c*R(a)-mean)*a**j for a,c in pole_coeffs)) == (j == k+extra)
    print(f"Exact real-node moments 0 through {k+extra-1} vanish. Moment {k+extra} is nonzero.")
    if L == 4:
        divisor = prod((Z-a for a in nodes),start=fmpq_poly([1]))
        lowest = Q-len(nodes)+1
        interpolant = sum((divisor//(Z-a))/(c*a**lowest*divisor.derivative()(a))
                          for a,c in pole_coeffs)
        assert interpolant.degree() == len(nodes)-1
        assert all(c*a**lowest*interpolant(a)==1 for a,c in pole_coeffs)
        print("At the endpoint k=n-1 all pole coefficients can be equalized, erasing the top block exactly.")
    return R,pole_coeffs,mean


def pencil_targets(row, length=2):
    """Hermite reconstruction at rational nodes and coefficientwise identities in t."""
    n, s, L = row.n, row.s, row.mult
    shared = passive(n)
    w = length*Z
    tau, eta, gamma = fmpq(1,2), fmpq(1,64), fmpq(1,256)
    nodes = [4*(-1 if i in shared else 1)*tau**(n+1-i) for i in range(1,n+1)]
    A = prod((w-a for a in nodes), start=fmpq_poly([1]))
    passive_factor = prod((w-nodes[i-1] for i in shared), start=fmpq_poly([1]))
    divisor = A**L*passive_factor
    lam, b = platform(n)
    def rat(x):
        return fmpq(x.numerator,x.denominator)
    fr, fi = rat(lam[0])*A, eta*rat(b[0])*A
    for i, a in enumerate(nodes,1):
        term = w*(A//(w-a))
        fr += rat(lam[i]-lam[i-1])*term
        fi += eta*rat(b[i]-b[i-1])*term
    tail = A*w/gamma, fmpq_poly([])
    for _ in range(s-1):
        tail = gaussian_product(tail,(fmpq_poly([1]),-w))
    fr, fi = fr+tail[0], fi+tail[1]
    R, pole_coeffs, mean = moment_numerator(
        row,length,[v/length for v in nodes],A,passive_factor,fr,fi)
    zeros = fmpq_poly([])
    cr = [zeros for _ in range(L+1)]
    ci = [zeros for _ in range(L+1)]
    for i, node in enumerate(nodes,1):
        a = node/length
        order = L+int(i in shared)
        cof = divisor//((Z-a)**order)
        re, im = jet(fr,a,order), jet(fi,a,order)
        norm_inv = inverse_jet((re*re+im*im).truncate(order),order)
        inv = (re*norm_inv).truncate(order), (-im*norm_inv).truncate(order)
        arg = jet(A,a,order)
        ratio = (inv[0]*arg).truncate(order), (inv[1]*arg).truncate(order)
        scale = (jet(R,a,order)*inverse_jet(jet(cof,a,order),order)).truncate(order)
        local = (scale*inv[0]).truncate(order), (scale*inv[1]).truncate(order)
        for k in range(order):
            cr[k] += cof*shifted(local[0],a)
            ci[k] += cof*shifted(local[1],a)
            prod_re, prod_im = gaussian_product(local,ratio)
            local = prod_re.truncate(order), prod_im.truncate(order)
    assert not ci[L] and all(c.degree() < divisor.degree() for c in [*cr,*ci])
    blocks = fr*fr+fi*fi, -2*A*fr, A*A
    # Compute the regular differential and its projected numerator independently.
    projected = [zeros for _ in range(L+3)]
    for k in range(L+2):
        re, im = gaussian_product((fr,fi),(cr[k],ci[k])) if k <= L else (zeros,zeros)
        nr = (R if k == 0 else A*cr[k-1])-re
        ni = (zeros if k == 0 else A*ci[k-1])-im
        nr, ar = divmod(nr,divisor)
        ni, ai = divmod(ni,divisor)
        assert not ar and not ai
        projected[k] += length*(ni*fr-nr*fi)
        projected[k+1] -= length*ni*A
    assert not projected.pop()
    for k, actual in enumerate(projected):
        other = -R*fi if k == 0 else zeros
        for j in range(3):
            if 0 <= k-j <= L:
                other -= blocks[j]*ci[k-j]
        assert actual*divisor == length*other
        bound = trace_rank(row.m,row.power,row.p)-1 if k == 0 else 2*n+min(2,L+1-k)*s-1
        assert actual.degree() <= bound
    # The pole coefficients are residues in x, so the logarithmic coefficient in w is length*mean.
    log_projection = (fr.derivative()*fr+fi.derivative()*fi,
                      -fr.derivative()*A-fr*A.derivative(),A*A.derivative())
    for j,block in enumerate(blocks):
        assert 2*log_projection[j] == block.derivative()
        projected[L-1+j] += length*mean*block.derivative()/2
    for t in (-1,0,1):
        real = fr-t*A
        first = gaussian_product((real.derivative(),fi.derivative()),(fr,fi))
        second = gaussian_product((fr.derivative(),fi.derivative()),(real,fi))
        assert [a-b for a,b in zip(first,second)] == [t*(A*f.derivative()-A.derivative()*f)
                                                       for f in (fr,fi)]
    for i,actual in enumerate(projected):
        limit = trace_rank(row.m,row.power,row.p-i*(row.m+1))
        assert actual.degree() < limit
    top = -length*sum(((weight*R(a)-mean)*(A*A//(Z-a)) for a,weight in pole_coeffs), zeros)
    assert projected[-1] == top
    assert top.degree() == 2*n-1-row.removed-int(row.gauged)
    print(f"Complex Hermite conditions verified coefficientwise at {n} real nodes (divisor degree {divisor.degree()}).")
    print("Projected spatial degrees by energy power: "+", ".join(str(x.degree()) for x in projected)+".")
    return blocks, projected


def check_budgets():
    z = sp.Symbol("z")
    a, w = z*(1-7*z/2)/2, z+z**2/2
    u = (6*z-1)**2/2
    full = a*(w+a/4)
    corrected = sp.expand(full-u*a+u**2/2)
    cubic = 12377*z**3-6213*z**2+1006*z-52
    assert sp.expand(64*corrected-(12377*z**4-8284*z**3+2012*z**2-208*z+8)) == 0
    assert sp.expand(16*corrected.diff(z)-cubic) == 0
    lo, hi = sp.Rational(1,6), sp.Rational(1,5)
    assert sp.Poly(cubic,z).count_roots(lo,hi) == 1 and cubic.subs(z,lo)>0>cubic.subs(z,hi)
    left = sp.Rational(17863610610977945354,10**20)
    right = left+sp.Rational(1,10**20)
    assert cubic.subs(z,left)>0>cubic.subs(z,right)
    value = corrected.subs(z,left)
    assert sp.Rational(67108967366808,10**16)<value-1300*(right-left)
    assert value+1300*(right-left)<sp.Rational(67108967366810,10**16)
    slope = sp.Rational(5,28)
    witness = sp.Rational(263993,39337984)
    assert corrected.subs(z,slope)==witness and a.subs(z,slope)==sp.Rational(15,448)
    assert u.subs(z,slope)==sp.Rational(1,392)
    # Enclose the uniform-row maximum independently of its printed decimal value.
    old = sp.factor((35*z*z-30*z+1)*(43*z*z-14*z+1)/64)
    old_cubic = sp.Poly(sp.expand(old.diff(z)*16),z)
    old_lo = sp.Rational(1718887064734516936,10**19)
    old_hi = old_lo+sp.Rational(1,10**19)
    assert old_cubic.count_roots(lo,hi)==1 and old_cubic.eval(old_lo)>0>old_cubic.eval(old_hi)
    old_upper=old.subs(z,old_lo)+200*(old_hi-old_lo)
    assert old_upper < sp.Rational(66342517,10**10)<witness
    assert witness-old_upper > sp.Rational(200,3_000_000)
    assert sp.expand(full.diff(z)-z*(18-93*z-7*z*z)/16)==0
    for low,high,cost in ((0,sp.Rational(1,7),z**2),
                          (sp.Rational(1,7),lo,z**2+(7*z-1)**2/2)):
        fourth=sp.expand(a*(w+3*a/4)-cost*a+cost**2/2)
        gap=sp.Poly(sp.Rational(331,50000)-fourth,z)
        assert gap.count_roots(low,high)==0 and gap.eval(low)>0
    x=sp.Rational(3,20)
    assert fourth.subs(z,x)==sp.Rational(12559,2048000)
    assert fourth.subs(z,x)-full.subs(z,x)==sp.Rational(361,5120000)
    assert (1-5*slope)**2 < a.subs(z,slope)
    print("Uniform-row coefficient below 0.0066342517. Combined-row coefficient strictly between 0.0067108967366808 and 0.0067108967366810.")
    print("At m/D -> 5/28, n/D^2 -> 15/448 and k/D^2 -> 1/392, the exact coefficient is 263993/39337984.")
    print("At m/D -> 3/20 fourth multiplicity improves the triple row there by 361/5120000.")
    print("D     uniform-G  combined-G uniform-L combined-L")
    for D in (12,16,18,20,22,25,26,28,29,32,36,40,60,80,100):
        counts=[x.count for nu in (2,1) for x in (best(D,nu,False),best(D,nu))]
        print(f"{D:<5} {counts[0]:<10} {counts[1]:<10} {counts[2]:<9} {counts[3]}")
    for n in range(2,45):
        q = n+81
        for L in (3,4):
            uniform=layout(n,q,L,0)
            for k in range(n):
                shaped=layout(n,q,L,k)
                differences=[u.order-v.order for u,v in zip(uniform,shaped)]
                assert differences==[min(k,n-j) for j in range(n+1)]
                assert sum(differences)==k*(2*n-k+1)//2


def main():
    check_budgets()
    lam,theta=fmpq(1,16),fmpq(1,2**20)
    cases=((28,2,best(28,2),2611),(28,1,best(28,1),2946),
           (25,1,row_at(25,2,1,4,True),882))
    for D,nu,row,count in cases:
        assert row.count == count
        print(f"Actual degree {D}, positivity case {nu}, multiplicity {row.mult}, {row.n} nodes, {row.removed} polynomial coefficients and {int(row.gauged)} logarithmic coefficient.")
        raw,targets=pencil_targets(row)
        forms=form_certificate(row,lam,theta,targets)
        check_geometry(row.m,row.power,lam,theta)
        algebra_field(row,nu,D,lam,theta,forms,raw)
        check_top(row.b)
        check_windows(D,row.n,row.s,row.b,row.qstar,row.mult,row.removed,row.count,row.gauged)
    print("Small rational assemblies verify physical degrees and the displacement identity. One common genuine first-return argument supplies each family's cycles.")


if __name__ == "__main__":
    main()
