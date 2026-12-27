import numpy as np
from scipy.integrate import solve_ivp
rng=np.random.default_rng(5)
def randgraph(n,p):
    while True:
        W=np.triu((rng.random((n,n))<p)*rng.uniform(0.1,2,(n,n)),1); W=W+W.T
        L=np.diag(W.sum(1))-W
        if np.linalg.eigvalsh(L)[1]>1e-8: return L
# b2 exceptional set off-diagonal: one sensor, ratio r(theta)=f_s/f_s' non-monotone?
found=0
for trial in range(200):
    n=8; L=randgraph(n,0.4); mu,Phi=np.linalg.eigh(L)
    o,s,sp=rng.choice(n,3,replace=False)
    th=np.linspace(0.01,10,4000)
    f=lambda j: (Phi[o]*Phi[j])@np.exp(-np.outer(mu,th))
    r=f(s)/f(sp); d=np.diff(r)
    if np.any(d[:-1]*d[1:]<0): found+=1
print('one-sensor cases with non-monotone ratio (=> off-diagonal exceptional pairs exist):',found,'/200')
# Prop 10 random
worst=0
for trial in range(60):
    n=int(rng.integers(3,25)); L=randgraph(n,0.3); beta=np.exp(rng.normal()); alpha=np.exp(rng.normal())
    mu,Phi=np.linalg.eigh(L); s=int(rng.integers(n)); c=rng.uniform(0.01,1); T=rng.uniform(0.1,4)
    x0=np.zeros(n); x0[s]=c
    sol=solve_ivp(lambda t,x: -beta*L@x+alpha*x*(1-x),(0,T),x0,rtol=1e-10,atol=1e-13)
    x=sol.y[:,-1]; lin=c*np.exp(alpha*T)*(Phi@(np.exp(-beta*T*mu)*Phi[s]))
    err=np.linalg.norm(x-lin); b=c**2*np.exp(alpha*T)*(np.exp(alpha*T)-1)
    worst=max(worst,err/b)
    mn=sol.y[:,1:].min()
    if mn<=0: print("min x",mn,"at t",sol.t[1+np.argmin(sol.y[:,1:].min(0))])
print('Prop10 max err/bound',worst)
