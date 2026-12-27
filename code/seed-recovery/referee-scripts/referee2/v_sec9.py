import numpy as np, scipy.optimize as so
import os as _os
src=open(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)),'scripts','check1.py')).read().split("W=two_hemi")[0]
exec(src)
W=two_hemi(mirror=False,pert=0.3); L=lap(W); n=L.shape[0]
mu,Phi=np.linalg.eigh(L); mu[0]=0
print('eig gaps min',np.min(np.diff(mu)))
K=lambda th: Phi@np.diag(np.exp(-th*mu))@Phi.T
phi2=Phi[:,1]; s=0
same=[j for j in range(n) if j!=0 and phi2[j]*phi2[0]>0]
# which same-side seed attains min, and Theorem 4(b) constants
def infD(th,s,sp,lo=None,hi=None):
    x=K(th)[:,s]; best=np.inf;bt=None
    for t0 in np.linspace(max(0.01,th-10),th+10,401):
        f=lambda t: (lambda y: np.linalg.norm(x-max(0,x@y/(y@y))*y))(K(t)[:,sp])
        r=so.minimize_scalar(f,bounds=(max(1e-3,t0-0.03),t0+0.03),method='bounded',options={'xatol':1e-10})
        if r.fun<best: best,bt=r.fun,r.x
    return best,bt
P3=np.outer(Phi[:,2],Phi[:,2]); gam=mu[2]/mu[1]
for sp in same[:6]:
    rho=phi2[s]/phi2[sp]; R=P3[:,s]-rho**gam*P3[:,sp]; nR=np.linalg.norm(R)
    Cp=1+max(rho**gam,rho**(mu[-1]/mu[1]))
    Lg=gam*3**gam
    th0=np.log(max(1,np.sqrt(n)/2*(1+rho**gam),(1+rho**gam)/(2*abs(phi2[s])),Lg*rho**gam/2*(np.sqrt(n)+1/abs(phi2[s]))))/(mu[2]-mu[1])
    out=[]
    for th in [2,4,6,8,12]:
        D,bt=infD(th,s,sp)
        out.append((th,D*np.exp(th*mu[2]),bt-(th-np.log(rho)/mu[1])))
    print('sp',sp,'rho',round(rho,3),'|R|/4',nR/4,'C+',Cp,'theta0',th0,'b1 valid for th>',max(0,np.log(rho)/mu[1]))
    for o in out: print('   th %g  D e^{th mu3}=%.3e  t*-tpred=%.2e'%o)
# opposite side 2% claim
opp=[j for j in range(n) if phi2[j]*phi2[0]<0]
for th in [2,4,6,8]:
    do=min(infD(th,0,j)[0] for j in opp[:6]); lb=abs(phi2[0])*np.exp(-th*mu[1])
    print('opp th',th,'D/lb',do/lb, 'ub/lb', np.sqrt(sum(np.exp(-2*th*mu[k])*Phi[0,k]**2 for k in range(1,n)))/lb)
