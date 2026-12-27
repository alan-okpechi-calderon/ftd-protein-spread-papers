import sys, math; sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import numpy as np
from arrival import *
rng=np.random.default_rng(7)
# asymmetric weighted 8-node graph, several shortest paths
n=8; W=np.zeros((n,n))
edges=[(0,1),(0,2),(1,3),(2,3),(2,4),(3,5),(4,5),(5,6),(4,6),(6,7),(1,4)]
for a,b in edges:
    W[a,b]=rng.uniform(0.3,2.0); W[b,a]=rng.uniform(0.3,2.0)
W[7,6]=0.0; W[6,7]=1.3   # one-way edge into 7? (W[i,j]: flux into i from j) -> 7 receives from 6 only if W[7,6]>0
W[7,6]=0.8; W[6,7]=0.0
cases=[
 ('KPP logistic a=1', lambda u:u*(1-u),1.0,0.5,0.5),
 ('pushed u(1-u)(1+5u)', lambda u:u*(1-u)*(1+5*u),1.0,0.05,0.9),
 ('a=2, 2u(1-u^2)', lambda u:2*u*(1-u*u),2.0,0.9,0.1),
 ('nonconvex dip', lambda u:u*(1-u)*(1-1.8*u+1.2*u*u),1.0,0.5,0.3),
]
for name,f,a,chi,th in cases:
    hth,A=constants(f,a,chi,th)
    print('##',name,'h(theta)=%.5f A=%.5f'%(hth,A))
    for L in [100,1000,3000]:
        d,Wt,tau=simulate(W,0,f,a,L,chi,th)
        res=[tau[i]-predict(d[i],Wt[i],L,a,hth,A) for i in sorted(tau)]
        print(L,' '.join(f"n{i}(d{d[i]}):{r:+.4f}" for i,r in zip(sorted(tau),res)),flush=True)
# linear law
print('## linear system, logistic graph W')
for L in [100,1000,3000]:
    d,Wt,tau=simulate(W,0,None,1.0,L,0.5,0.5,linear=True)
    print(L,' '.join(f"n{i}:{tau[i]-predict_lin(d[i],Wt[i],L,1.0,0.5,0.5):+.4f}" for i in sorted(tau)),flush=True)
