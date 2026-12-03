"""Direct moments M_j(p) = E_h prod y_{j_i}(h), y_j(h) = Im S(j h)/sqrt p, over odd h prime to p, for consecutive primes,
and the regression M_j(p) = U + c (p/q(j))."""
import numpy as np, math, sys
def isprime(n): return n>1 and all(n%d for d in range(2,int(n**.5)+1))
def S_all(p):
    M=(p-1)//2; n=np.arange(1,M+1,dtype=np.int64)
    cnt=np.bincount((n*n)%(2*p),minlength=2*p).astype(float)
    return np.conj(np.fft.fft(cnt))
def jac(a,n):
    a%=n; r=1
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5): r=-r
        a,n=n,a
        if a%4==3 and n%4==3: r=-r
        a%=n
    return r if n==1 else 0
def sqfree(P):
    q=1; l=3
    while l*l<=P or P>1:
        if l>P: break
        e=0
        while P%l==0: P//=l; e+=1
        if e%2: q*=l
        l+=2
    return q
tuples=[(1,1,1,3),(1,1,1,5),(1,1,1,7),(1,1,1,11),(1,1,1,13),(1,1,1,17),(1,1,1,33),(1,1,3,3),(1,3,5,15),(1,3,7,21),
        (1,1,1,1),(1,3,3,3),(1,1,3,9),(1,1,1,1,1,3),(1,1,1,1,3,3),(1,1,1,1,1,1),(1,1,1,3,3,3)]
if __name__=="__main__":
    p0=int(sys.argv[1]); count=int(sys.argv[2])
    rows=[]; p=p0|1
    while len(rows)<count:
        p+=2
        if not isprime(p): continue
        S=S_all(p); h=np.arange(1,2*p,2); h=h[h%p!=0]; Y={}
        def y(j):
            if j not in Y: Y[j]=np.imag(S[(j*h)%(2*p)])/math.sqrt(p)
            return Y[j]
        rows.append([p]+[np.mean(np.prod([y(j) for j in t],axis=0)) for t in tuples])
    R=np.array(rows); ps=R[:,0].astype(np.int64)
    print(f"{count} primes after {p0}")
    for c,t in enumerate(tuples):
        v=R[:,1+c]; P=int(np.prod(t)); q=sqfree(P)
        if q==1:
            print(f"{t} q=1: U = {v.mean():+.6f} (se {v.std()/math.sqrt(len(v)):.6f})")
        else:
            s=np.array([jac(int(pp),q) for pp in ps],dtype=float)
            X=np.vstack([np.ones_like(s),s]).T; coef,res,_,_=np.linalg.lstsq(X,v,rcond=None)
            r=v-X@coef; se=r.std()/math.sqrt(len(v))
            print(f"{t} q={q}: constant {coef[0]:+.6f}, c = {coef[1]:+.6f} (se {se:.6f}), residual sd {r.std():.6f}")
