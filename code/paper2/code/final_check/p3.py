import numpy as np
from scipy.integrate import solve_ivp
rng=np.random.default_rng(9)
bad=0; worst=0
for t in range(150):
    n=rng.integers(3,10)
    while True:
        W=np.triu((rng.random((n,n))<.5)*rng.lognormal(0,1,(n,n)),1);W=W+W.T;L=np.diag(W.sum(1))-W
        ev,V=np.linalg.eigh(L)
        if ev[1]>1e-6: break
    beta=rng.lognormal(); al=rng.lognormal(); c=rng.uniform(0.01,1); T=rng.uniform(0.1,3); s=rng.integers(n)
    x0=np.zeros(n); x0[s]=c
    sol=solve_ivp(lambda t,x:-beta*L@x+al*x*(1-x),(0,T),x0,rtol=1e-11,atol=1e-13)
    lin=c*np.exp(al*T)*(V*np.exp(-beta*T*ev))@V[s]
    err=np.linalg.norm(sol.y[:,-1]-lin); bd=c*c*np.exp(al*T)*(np.exp(al*T)-1)
    worst=max(worst,err/bd)
    if err>bd*(1+1e-6): bad+=1
print('II.10 bad',bad,'worst ratio',worst)
# II.7
bad=0
for t in range(300):
    n=rng.integers(3,10)
    while True:
        W=np.triu((rng.random((n,n))<.5)*rng.lognormal(0,1,(n,n)),1);W=W+W.T;L=np.diag(W.sum(1))-W
        ev,V=np.linalg.eigh(L)
        if ev[1]>1e-6 and np.min(np.diff(ev))>1e-8: break
    beta=rng.lognormal(); T=10**rng.uniform(-3,3)
    g=np.where(ev>1e-12,(1-np.exp(-beta*ev*T))/(beta*np.where(ev>1e-12,ev,1)),T)
    G=(V*g)@V.T
    s,sp=rng.choice(n,2,replace=False)
    us,up=G[:,s],G[:,sp]
    lam=max(us@up/(up@up),0); dl=np.linalg.norm(us-lam*up); dd=np.linalg.norm(us-up)
    g2,gr=g[1],g[-1]
    lo=np.sqrt(2)*gr/np.sqrt(1+(n-1)*g2**2/T**2)
    if not (lo<=dl*(1+1e-8) and dl<=dd*(1+1e-8) and dd<=np.sqrt(2)*g2*(1+1e-8) and g2<=1/(beta*ev[1])*(1+1e-12)): bad+=1; print(lo,dl,dd,np.sqrt(2)*g2)
    if G.min()<=0: print('nonpos G')
print('II.7 bad',bad)
