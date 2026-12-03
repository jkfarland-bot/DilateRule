"""Checks of the dual formula for y(h) = Im S(h)/sqrt p, S(h) = sum_{n<=(p-1)/2} e(h n^2/2p), h odd.
(i)  hatS(chi) = chibar(2) tau(chibar) H(chi^2)/(p-1), H(eta) = sum_{n<=M} (-1)^n eta(n)      (exact, all chi)
(ii) Q(eta) = sum_{n<p/4} eta(n) = tau(eta) L(1, etabar chi_{-4})/pi for even eta != 1      (L by partial sums)
(iii) exact truncated dual identity: for odd chi put yhat_Y(chi) = (2i/(pi eps (p-1))) chi(8) tau(chi rho) L_Y(chibar^2 chi_{-4});
      then sum_{chi odd} yhat_Y(chi) chi(h) = (i/(pi eps)) rho(2h) sum_{b<=Y odd} chi4(b)/b [e(X) - rho(-1) e(-X)], X = b^2 (8h)^{-1}/p.
(iv) yhat(chi) = Shat(chi)/(i sqrt p) equals (2i/(pi eps (p-1))) chi(8) tau(chi rho) L(1, chibar^2 chi_{-4}) for odd chi, chi^2 != 1.
"""
import cmath, math
def e(x): return cmath.exp(2j*math.pi*x)
def chi4(n): return 0 if n%2==0 else (1 if n%4==1 else -1)
def prim_root(p):
    fs=[q for q in range(2,p) if (p-1)%q==0 and all(q%d for d in range(2,q))]
    return next(g for g in range(2,p) if all(pow(g,(p-1)//q,p)!=1 for q in fs))
def run(p, Y=5, Lterms=400000):
    g=prim_root(p); ind={pow(g,k,p):k for k in range(p-1)}; n1=p-1; M=(p-1)//2
    ch=lambda t: (lambda n: 0 if n%p==0 else cmath.exp(2j*math.pi*t*ind[n%p]/n1))
    tau=lambda c: sum(c(x)*e(x/p) for x in range(1,p))
    rho=ch(n1//2); eps=tau(rho)/math.sqrt(p)
    hs=[h for h in range(1,2*p,2) if h%p]
    S={h: sum(e(h*n*n/(2*p)) for n in range(1,M+1)) for h in hs}
    err=[0,0,0,0]
    for t in range(n1):
        c=ch(t); cb=ch(-t%n1); c2=ch(2*t%n1)
        Sh=sum(S[h]*cb(h) for h in hs)/n1   # h odd lift of each residue: each residue once
        H=sum((-1)**n*c2(n) for n in range(1,M+1))
        err[0]=max(err[0],abs(Sh-cb(2)*tau(cb)*H/n1))
        odd=abs(c(p-1)+1)<1e-9
        if (2*t)%n1 and t%n1:  # chi^2 != 1
            eta=c2
            if abs(eta(p-1)-1)<1e-9:   # even eta
                Q=sum(eta(n) for n in range(1,(p-1)//4+1))
                etab=ch(-2*t%n1)
                L=sum(etab(m)*chi4(m)/m for m in range(1,Lterms))
                err[1]=max(err[1],abs(Q-tau(eta)*L/math.pi))
            if odd:
                c2b=ch(-2*t%n1)
                L=sum(c2b(m)*chi4(m)/m for m in range(1,Lterms))
                yh=Sh/(1j*math.sqrt(p))
                pred=2j/(math.pi*eps*n1)*c(8)*tau(lambda x: c(x)*rho(x))*L
                err[3]=max(err[3],abs(yh-pred))
    # (iii)
    for h in hs[:6]:
        lhs=0
        for t in range(1,n1,2):
            c=ch(t); c2b=ch(-2*t%n1)
            LY=sum(c2b(b)*chi4(b)/b for b in range(1,Y+1))
            lhs+=2j/(math.pi*eps*n1)*c(8)*tau(lambda x: c(x)*rho(x))*LY*c(h)
        inv8h=pow(8*h,-1,p)
        rhs=1j/(math.pi*eps)*rho(2*h)*sum(chi4(b)/b*(e(b*b*inv8h/p)-rho(p-1)*e(-b*b*inv8h/p)) for b in range(1,Y+1,2))
        err[2]=max(err[2],abs(lhs-rhs))
    return err
for p in (13,29,31,43):
    print(p, ["%.1e"%x for x in run(p)])
