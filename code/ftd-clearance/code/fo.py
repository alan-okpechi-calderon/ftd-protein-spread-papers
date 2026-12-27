import numpy as np
import os as _os; _HERE=_os.path.dirname(_os.path.abspath(__file__))
exec(open(_os.path.join(_HERE,'check.py')).read().split('smax =')[0]); smax=lambda M: np.linalg.eigvalsh(M).max()
# first-order term
for t in range(5):
    n=30; W,L=graph(n); r=rng.normal(0,1,n); rb=r.mean(); Lp=np.linalg.pinv(L); c=(r-rb)@Lp@(r-rb)/n
    for rho in [10,100,1000]:
        l0=smax(-rho*L+np.diag(r)); print(t,rho, (l0-rb)*rho, c)
# H counterexample rho_p = rho
k0=np.array([10,.01]);k1=np.ones(2);k3=np.ones(2);k2=np.array([.01,1.]);L=np.array([[1,-1],[-1,1.]])
for rho in [0,.1,.5,2,100]:
    ps=np.linalg.solve(rho*L+np.diag(k1),k0); print('H',rho, smax(-rho*L+np.diag(k2*ps-k3)))
# clearance-unevenness counterexample
for kap in [(1,1),(2,0)]:
    print('K', smax(-L+np.diag(np.array([2,0])-np.array(kap))))
