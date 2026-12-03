"""Checks of the formalized finite statements of DilateRule, independent of the Lean proofs.
Complex quantities are computed in floating point with tolerance 1e-9; coincidence conditions exactly in integers."""
import cmath, math, itertools, random
random.seed(20261203)
from fractions import Fraction as Fr
def e(x): return cmath.exp(2j*math.pi*x)
def chi4(n): return 0 if n%2==0 else (1 if n%4==1 else -1)
def prim_root(p):
    fs=[q for q in range(2,p) if (p-1)%q==0 and all(q%d for d in range(2,q))]
    return next(g for g in range(2,p) if all(pow(g,(p-1)//q,p)!=1 for q in fs))
bad={}; cnt={}
def chk(name,ok):
    cnt[name]=cnt.get(name,0)+1
    if not ok: bad[name]=bad.get(name,0)+1
TOL=1e-9
for p in [5,7,11,13,17,19,23,29,31,37,41,43]:
    M=(p-1)//2; inv2=pow(2,p-2,p); g=prim_root(p); ind={pow(g,k,p):k for k in range(p-1)}
    psi=lambda x: e((x%p)/p)
    rho=lambda x: 0 if x%p==0 else (1 if ind[x%p]%2==0 else -1)
    S=lambda a: sum((-1)**n*psi(inv2*a*n*n) for n in range(1,M+1))
    for h in range(1,4*p,2):
        if h%p==0: continue
        chk("sign form", abs(sum(e(h*n*n/(2*p)) for n in range(1,M+1))-S(h))<TOL)
    chk("S(-a) = conj S(a)", all(abs(S(-a)-S(a).conjugate())<TOL for a in range(p)))
    chars=[(lambda r: (lambda x: 0 if x%p==0 else cmath.exp(2j*math.pi*r*ind[x%p]/(p-1))))(r) for r in range(p-1)]
    tau=lambda c: sum(c(x)*psi(x) for x in range(p))
    for c in chars:
        ci=lambda x,c=c: 0 if x%p==0 else c(x).conjugate()
        c2=lambda x,c=c: c(x)**2
        H=sum((-1)**n*c2(n) for n in range(1,M+1))
        chk("Fourier coefficients", abs(sum(S(a)*ci(a) for a in range(p))-ci(2)*tau(ci)*H)<1e-7)
    for Z in range(p):
        chk("kernel", abs(sum(psi(pow(a,p-2,p)*Z) for a in range(1,p))-((p-1) if Z==0 else -1))<TOL)
    odd=[c for c in chars if abs(c(p-1)+1)<1e-9]
    for t in range(1,p):
        chk("odd orthogonality", abs(sum(c(t) for c in odd)-(p-1)/2*((t==1)-(t==p-1)))<1e-7)
    for a in range(1,p):
        for b in range(1,p):
            X=b*b*pow(8*a,p-2,p)
            lhs=sum(c(8)*tau(lambda x,c=c: c(x)*rho(x))*(c(pow(b,p-2,p))**2)*c(a) for c in odd)
            chk("dual kernel", abs(lhs-(p-1)/2*rho(2*a)*(psi(X)-rho(-1)*psi(-X)))<1e-6)
    for k in (2,4):
        for _ in range(30):

            js=[random.randrange(1,p) for _ in range(k)]; bs=[random.randrange(p) for _ in range(k)]; ss=[random.choice([1,p-1]) for _ in range(k)]
            lhs=sum(math.prod(rho(2*jj*a)*psi(s*b*b*pow(8*jj*a,p-2,p)) for jj,b,s in zip(js,bs,ss)) for a in range(1,p))
            Z=sum(s*b*b*pow(jj,p-2,p) for jj,b,s in zip(js,bs,ss))%p
            chk("dilate mechanism", abs(lhs-rho(math.prod(js))*((p-1) if Z==0 else -1))<1e-7)
# 2-adic constraint, k = 4, odd j <= 15, odd b <= 31 (exhaustive over signs)
for js in itertools.product(range(1,16,2),repeat=4):
    if js!=tuple(sorted(js)): continue
    for ss in itertools.product([1,-1],repeat=4):
        L=math.lcm(*js)
        for bs in itertools.product(range(1,32,2),repeat=3):
            # solve for b4 from the equation: s4 b4^2/j4 = -sum_{i<4} s_i b_i^2/j_i
            r=-sum(Fr(s*b*b,j) for s,b,j in zip(ss[:3],bs,js[:3]))*js[3]*ss[3]
            if r.denominator!=1 or r<=0: continue
            b4=math.isqrt(int(r))
            if b4*b4!=r or b4%2==0: continue
            c=sum(1 for j in js if j%4==3); n=sum(1 for s in ss if s==-1)
            chk("2-adic constraint (solutions found)", sum(s*j for s,j in zip(ss,js))%8==0 and (4-2*c+2*n)%4==0)
# vanishing of (1,1,1,q), q = 5 mod 8: no solutions with b_i odd <= 41
for q in range(5,62,8):
    found=0
    for ss in itertools.product([1,-1],repeat=4):
        for bs in itertools.product(range(1,42,2),repeat=3):
            r=-(ss[0]*bs[0]**2+ss[1]*bs[1]**2+ss[2]*bs[2]**2)*q*ss[3]
            if r>0 and math.isqrt(r)**2==r and math.isqrt(r)%2==1: found+=1
    chk("c(1,1,1,q) = 0 for q = 5 mod 8 (no coincidences)", found==0)
# second order: no coincidences of (1, j) for nonsquare j; partial sums of the constant for square j
for jj in range(1,200,2):
    sq=math.isqrt(jj)**2==jj
    sols=[(b1,b2) for b1 in range(1,200,2) for b2 in range(1,200,2) if jj*b1*b1==b2*b2]
    chk("coincidences of (1,j)", (len(sols)==0)==(not sq) and all(b2==math.isqrt(jj)*b1 for b1,b2 in sols))
for m in (1,3,5,7,9,11):
    Bmax=200001
    s=sum(2/math.pi**2*chi4(b)*chi4(m*b)/(b*m*b) for b in range(1,Bmax,2))
    chk("second-order constant (partial sum, tail < 1e-5)", abs(s-chi4(m)/(4*m))<1e-5)
for k in cnt: print(f"{k}: {cnt[k]} cases, failures {bad.get(k,0)}")
