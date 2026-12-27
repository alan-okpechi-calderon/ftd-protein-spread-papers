import numpy as np, scipy.optimize as so
from scipy.integrate import solve_ivp
import os as _os; _HERE=_os.path.dirname(_os.path.abspath(__file__))
exec(open(_os.path.join(_HERE,'check1.py')).read().split("W=two_hemi")[0])
W=two_hemi(mirror=True); L=lap(W); n=L.shape[0]; m=n//2
mu,Phi=np.linalg.eigh(L)
Pi=np.zeros((n,n)); 
for i in range(m): Pi[i,i+m]=Pi[i+m,i]=1
assert np.allclose(Pi@L@Pi,L)
K=lambda th: Phi@np.diag(np.exp(-th*mu))@Phi.T
# antisym projector per eigenvalue (assume simple)
anti=[k for k in range(n) if np.allclose(Pi@Phi[:,k],-Phi[:,k],atol=1e-8)]
print('mu2 antisym?',1 in anti,'first antisym idx',anti[0],'mu_a',mu[anti[0]])
s=3; sb=s+m
def infD(th,s,sp):
    x=K(th)[:,s]; best=np.inf
    for t0 in np.linspace(0.01,th+8,161):
        f=lambda t: (lambda y: np.linalg.norm(x-max(0,(x@y/(y@y)))*y))(K(t)[:,sp])
        r=so.minimize_scalar(f,bounds=(max(1e-3,t0-0.05),t0+0.05),method='bounded'); best=min(best,r.fun)
    return best
ka=[k for k in anti if abs(Phi[s,k])>1e-10][0]
for th in [1,3,6]:
    d=infD(th,s,sb); print('th',th,'inf',d,'lb',abs(Phi[s,ka])*np.exp(-th*mu[ka]),'ub',np.sqrt(2)*np.exp(-th*mu[ka]))
# KPP small amplitude transfer bound
beta,alpha=1.0,0.5
def f(t,x): return -beta*L@x+alpha*x*(1-x)
for c in [0.01,0.1,0.5]:
    for T in [1,3]:
        x0=np.zeros(n); x0[s]=c
        xs=solve_ivp(f,(0,T),x0,rtol=1e-11,atol=1e-13).y[:,-1]
        lin=c*np.exp(alpha*T)*K(beta*T)[:,s]
        print('c',c,'T',T,'err',np.linalg.norm(xs-lin),'bound',c**2*np.exp(alpha*T)*(np.exp(alpha*T)-1), 'min x',xs.min())
