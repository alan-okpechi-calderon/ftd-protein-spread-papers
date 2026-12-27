import numpy as np, scipy.optimize as so
import os as _os; _HERE=_os.path.dirname(_os.path.abspath(__file__))
exec(open(_os.path.join(_HERE,'check1.py')).read().split("W=two_hemi")[0])
W=two_hemi(mirror=False,pert=0.3); L=lap(W); n=L.shape[0]
mu,Phi=np.linalg.eigh(L)
def g(m,T): return np.where(m<1e-12,T,(1-np.exp(-m*T))/np.maximum(m,1e-300))
G=lambda T: Phi@np.diag(g(mu,T))@Phi.T
s=0
for T in [1,4,16,64]:
    a=G(T)[:,s]
    dk=min(np.linalg.norm((G(T)[:,s]-G(T)[:,j])) for j in range(n) if j!=s)
    best=np.inf
    for j in range(n):
        if j==s: continue
        for t0 in np.geomspace(0.05,400,200):
            f=lambda t:(lambda y: np.linalg.norm(a-max(0,a@y/(y@y))*y))(G(t)[:,j])
            r=so.minimize_scalar(f,bounds=(t0*0.95,t0*1.05),method='bounded'); best=min(best,r.fun)
    print('T',T,'known-T dist',dk,'unknown-T inf',best,'norm a',np.linalg.norm(a), 'rel unknown',best/np.linalg.norm(a))
