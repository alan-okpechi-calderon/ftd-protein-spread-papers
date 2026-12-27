import numpy as np
from scipy.optimize import fsolve
rng=np.random.default_rng(11)
worst=0;info=None
for t in range(400):
    n=rng.integers(2,15)
    while True:
        W=np.triu((rng.random((n,n))<rng.uniform(.2,1))*rng.lognormal(0,1.5,(n,n)),1);W=W+W.T;L=np.diag(W.sum(1))-W
        if np.linalg.eigvalsh(L)[1]>1e-8: break
    rho=10**rng.uniform(-2,1); r=rng.normal(0,1,n); b=rng.lognormal(0,rng.uniform(0,2),n)
    A=-rho*L+np.diag(r); ev,V=np.linalg.eigh(A); l0,l1=ev[-1],ev[-2]; phi=np.abs(V[:,-1]); gap=l0-l1
    B3=b@phi**3
    q=None
    for eps in np.geomspace(gap/2*1e-4,gap/2,25):
        d=l0-eps
        F=lambda x:(A-d*np.eye(n))@x-b*x*x
        J=lambda x:(A-d*np.eye(n))-np.diag(2*b*x)
        x0=eps*phi/B3 if q is None else q*(1+0)
        x=x0
        for it in range(100):
            dx=np.linalg.solve(J(x),-F(x)); x=x+dx
            if np.linalg.norm(dx)<1e-15*(1+np.linalg.norm(x)): break
        if np.any(x<=0) or np.linalg.norm(F(x))>1e-10*np.linalg.norm(x): 
            # fallback integrate
            continue
        q=x
        err=np.linalg.norm(x-eps*phi/B3); scale=eps**2*b.max()/(gap*B3**2)
        ratio=err/scale
        if ratio>worst: worst=ratio; info=(n,eps/gap,gap,b.max()/B3,ratio)
print('worst ratio',worst,info)
