"""Sixth-order coincidence constants c(j) = (-1)^c pi^{-6} sum_s C_s(j), b_i odd <= B, by meet in the middle on triples."""
import numpy as np, math, itertools, sys
from math import lcm
def half3(B, ss, js, L):
    b=np.arange(1,B+1,2,dtype=np.int64); w=np.where(b%4==1,1.0,-1.0)/b
    k=[s*(b*b)*(L//j) for s,j in zip(ss,js)]
    K=(k[0][:,None,None]+k[1][None,:,None]+k[2][None,None,:]).ravel()
    W=(w[:,None,None]*w[None,:,None]*w[None,None,:]).ravel()
    u,inv=np.unique(K,return_inverse=True)
    return u,np.bincount(inv,weights=W)
def c6(j,B):
    L=lcm(*j); tot=0.0; cache={}
    for s in itertools.product((1,-1),repeat=6):
        if abs(sum(s))==6: continue
        a=(s[:3],j[:3]); c_=(tuple(-x for x in s[3:]),j[3:])
        for key in (a,c_):
            if key not in cache: cache[key]=half3(B,key[0],key[1],L)
        u1,w1=cache[a]; u2,w2=cache[c_]
        _,i1,i2=np.intersect1d(u1,u2,assume_unique=True,return_indices=True)
        tot+=float(np.sum(w1[i1]*w2[i2]))
    c=sum(1 for x in j if x%4==3)
    return (-1)**c*tot/math.pi**6
for j in [(1,1,1,1,1,3),(1,1,1,1,3,3),(1,1,1,3,3,3),(1,1,1,1,1,1)]:
    print(j, " ".join("%+.6f"%c6(j,B) for B in (61,121,181,301,421))); sys.stdout.flush()
