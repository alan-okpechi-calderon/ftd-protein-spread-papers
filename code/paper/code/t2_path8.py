import numpy as np, math
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
from mysolver import *
fou=lambda u:1-u
n=8; P=np.zeros((n,n))
for i in range(n-1): P[i,i+1]=P[i+1,i]=1
A=math.log(2)
for L in [100,300,1000,3000,10000]:
    tau,d,sol=simulate(P,{0:.5},fou,1.0,L,.5)
    Wc=chain_weight(P,[0],{0:A},d)
    print(L,' '.join(f"d{d[i]}:{tau[i]-thm1(d[i],Wc[i],L,1.0,0.0):+.4f}" for i in sorted(tau)),flush=True)
