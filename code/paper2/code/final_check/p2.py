import numpy as np
from scipy.optimize import minimize_scalar
rng=np.random.default_rng(5)
def rg(n):
    while True:
        W=np.triu((rng.random((n,n))<rng.uniform(.25,.8))*rng.lognormal(0,1,(n,n)),1);W=W+W.T;L=np.diag(W.sum(1))-W
        ev,V=np.linalg.eigh(L)
        if ev[1]>1e-6 and np.min(np.diff(ev))>1e-6: return W,L,ev,V
def D(ev,V,s,sp,th):
    u=(V*np.exp(-th*ev))@V[s]
    def g(lt):
        v=(V*np.exp(-np.exp(lt)*ev))@V[sp]; lam=max(u@v/(v@v),0); return np.linalg.norm(u-lam*v)
    xs=np.linspace(-8,np.log(th*50+50),400); vals=[g(x) for x in xs]; i=int(np.argmin(vals))
    res=minimize_scalar(g,bounds=(xs[max(i-1,0)],xs[min(i+1,len(xs)-1)]),method='bounded')
    v=(V*0)[:,0]
    # t->inf limit
    lim=np.linalg.norm(u-np.ones(len(u))/len(u))
    return min(min(vals),res.fun,lim)
bad=0;cnt=0;ratios=[]
for trial in range(300):
    n=rng.integers(4,12); W,L,ev,V=rg(n); f=V[:,1]
    s,sp=rng.choice(n,2,replace=False)
    mu2,mu3=ev[1],ev[2]
    for th in [0.5,2,5,10]:
        Dv=D(ev,V,s,sp,th)
        if f[s]*f[sp]<=0:
            lo=abs(f[s])*np.exp(-th*mu2); hi=np.sqrt(sum(np.exp(-2*th*ev[k])*V[s,k]**2 for k in range(1,n)))
            if Dv<lo*(1-1e-6) or Dv>hi*(1+1e-6): bad+=1; print('a',Dv,lo,hi)
        else:
            chi=f[s]/f[sp]; nu=mu3/mu2
            R=V[:,2]*V[s,2]-chi**nu*V[:,2]*V[sp,2]
            if th>max(0,np.log(chi)/mu2) and Dv>(1+chi**nu)*np.exp(-th*mu3)*(1+1e-6): bad+=1; print('b1')
            Ln=nu*3**nu
            th0=np.log(max(1,np.sqrt(n)/2*(1+chi**nu),(1+chi**nu)/(2*abs(f[s])),Ln*chi**nu/2*(np.sqrt(n)+1/abs(f[s]))))/(mu3-mu2)
            if th0<60:
                for t2 in [th0,th0*1.5]:
                    Dv2=D(ev,V,s,sp,t2); cnt+=1; ratios.append(Dv2/(np.linalg.norm(R)*np.exp(-t2*mu3)))
                    if Dv2<0.25*np.linalg.norm(R)*np.exp(-t2*mu3)*(1-1e-6): bad+=1; print('b2',Dv2)
print('bad',bad,'b2 tests',cnt, 'min ratio', min(ratios) if ratios else None)
