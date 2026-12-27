import numpy as np, math
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
from mysolver import *
rng=np.random.default_rng(7)
n=8; W=np.zeros((n,n))
edges=[(0,1),(0,2),(1,3),(2,3),(2,4),(3,5),(4,5),(5,6),(4,6),(6,7),(1,4)]
for a,b in edges:
    W[a,b]=rng.uniform(0.3,2.0); W[b,a]=rng.uniform(0.3,2.0)
W[7,6]=0.8; W[6,7]=0.0
np.save('W8.npy',W)
cases=[
 ('logistic',lambda u:u*(1-u),lambda u:1-u,1.0,0.5,0.5),
 ('pushed',lambda u:u*(1-u)*(1+5*u),lambda u:(1-u)*(1+5*u),1.0,0.05,0.9),
 ('a=2',lambda u:2*u*(1-u*u),lambda u:2*(1-u*u),2.0,0.9,0.1),
 ('nonconvex',lambda u:u*(1-u)*(1-1.8*u+1.2*u*u),lambda u:(1-u)*(1-1.8*u+1.2*u*u),1.0,0.5,0.3),
]
for name,f,fou,a,chi,th in cases:
    A=A_amp(f,a,chi); hth=h_of(f,a,th)
    for L in [100,1000,3000]:
        tau,d,sol=simulate(W,{0:chi},fou,a,L,th)
        Wc=chain_weight(W,[0],{0:A},d)
        r={i:tau[i]-thm1(d[i],Wc[i],L,a,hth) for i in sorted(tau)}
        print(name,f"A={A:.5f} h={hth:.5f}",L,sol.used,'max|res|=%.4f'%max(abs(v) for v in r.values()),' '.join(f"n{i}d{d[i]}:{v:+.4f}" for i,v in r.items()),flush=True)
# linear model and Corollary 3
for L in [100,1000,3000]:
    taul,d,_=simulate(W,{0:.5},None,1.0,L,.5,linear=True)
    Wx=chain_weight(W,[0],{0:.5},d)
    r={i:taul[i]-thm2(d[i],Wx[i],L,1.0,.5) for i in sorted(taul)}
    print('linear',L,'max|res|=%.4f'%max(abs(v) for v in r.values()),' '.join(f"n{i}d{d[i]}:{v:+.4f}" for i,v in r.items()),flush=True)
