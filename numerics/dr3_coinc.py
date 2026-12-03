"""Coincidence constants for the dilate rule.
c(j) = (-1)^c pi^{-k} sum_{s in {+-1}^k} C_s(j),  C_s(j) = sum_{b_i odd} prod chi4(b_i)/b_i [sum s_i b_i^2/j_i = 0],
c = #{i: j_i = 3 mod 4}.  For k = 4, computed with b_i <= B by meet in the middle (exact integer keys).
"""
import numpy as np, math, itertools, sys
from math import lcm
def half(B, s1, j1, s2, j2, L):
    b=np.arange(1,B+1,2,dtype=np.int64); w=np.where(b%4==1,1.0,-1.0)/b
    k1=s1*(b*b)*(L//j1); k2=s2*(b*b)*(L//j2)
    K=(k1[:,None]+k2[None,:]).ravel(); W=(w[:,None]*w[None,:]).ravel()
    u,inv=np.unique(K,return_inverse=True)
    return u, np.bincount(inv,weights=W)
def ck(j, B):
    L=lcm(*j); tot=0.0; cache={}
    for s in itertools.product((1,-1),repeat=4):
        if abs(sum(s))==4: continue
        a=(s[0],j[0],s[1],j[1]); c_=(-s[2],j[2],-s[3],j[3])
        if a not in cache: cache[a]=half(B,*a,L)
        if c_ not in cache: cache[c_]=half(B,*c_,L)
        u1,w1=cache[a]; u2,w2=cache[c_]
        common,i1,i2=np.intersect1d(u1,u2,assume_unique=True,return_indices=True)
        tot+=float(np.sum(w1[i1]*w2[i2]))
    c=sum(1 for x in j if x%4==3)
    return (-1)**c*tot/math.pi**4
if __name__=="__main__":
    tuples=[(1,1,3,3),(1,3,7,21),(1,3,5,15),(1,1,1,3),(1,1,1,15),(1,15,15,15),(1,1,3,5),(1,1,1,7),(1,3,3,5),(1,1,1,5),(1,1,1,21),
            (1,1,1,11),(1,1,1,13),(1,1,1,17),(1,1,1,33),(1,1,1,1),(1,3,3,3),(1,1,3,9)]
    Bs=[int(x) for x in sys.argv[1:]] or [500,1000,2000]
    print("j, q, c(j) at B =",Bs)
    for j in tuples:
        P=1
        for x in j: P*=x
        q=1; t=P
        for l in range(3,40,2):
            e_=0
            while t%l==0: t//=l; e_+=1
            if e_%2: q*=l
        vals=[ck(j,B) for B in Bs]
        print(j, q, " ".join("%+.6f"%v for v in vals)); sys.stdout.flush()
