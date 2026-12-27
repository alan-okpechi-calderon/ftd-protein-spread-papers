import numpy as np, scipy.optimize as so
from scipy.linalg import eigh
import os as _os
src=open(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)),'..','..','..','seed-recovery','scripts','check1.py')).read().split("W=two_hemi")[0]; exec(src)
W=two_hemi(mirror=False,pert=0.3); L=lap(W); n=40
mu,Phi=eigh(L); print('mu2,mu3,max',mu[1],mu[2],mu[-1])
phi2=Phi[:,1]; s=0
def Kc(t,j): return Phi@(np.exp(-t*mu)*Phi[j])
def D(th,s,sp):
    u=Kc(th,s); ts=np.geomspace(1e-3,1e4,6000)
    f=lambda t:(lambda v: np.linalg.norm(u-max(0,u@v/(v@v))*v))(Kc(t,sp))
    vals=np.array([f(t) for t in ts]); k=vals.argmin()
    r=so.minimize_scalar(lambda lt:f(np.exp(lt)),bounds=(np.log(ts[max(k-1,0)]),np.log(ts[min(k+1,5999)])),method='bounded')
    return min(vals[k],r.fun)
same=[j for j in range(n) if j!=s and phi2[j]*phi2[s]>0]; opp=[j for j in range(n) if phi2[j]*phi2[s]<0]
nu=mu[2]/mu[1]
Rn={j:np.linalg.norm(Phi[s,2]*Phi[:,2]-(phi2[s]/phi2[j])**nu*Phi[j,2]*Phi[:,2]) for j in same}
jmin=min(same[:6],key=lambda j:D(8,s,j))
print('same-side min over first 6 at theta=8: j',jmin,'|R|',Rn[jmin],' all |R| first6',[f'{Rn[j]:.2e}' for j in same[:6]])
for th in [2,4,8,12]:
    print(' th',th,'D e^{th mu3}',D(th,s,jmin)*np.exp(th*mu[2]))
lb=lambda th: abs(phi2[s])*np.exp(-th*mu[1])
for th in [2,4,6,8]:
    do=min(D(th,s,j) for j in opp[:6]); ub=np.linalg.norm(Kc(th,s)-1/n)
    print(' opp th',th,'D/lb',do/lb(th),'ub/lb',ub/lb(th))
# T5 example: two regions weakly coupled slightly asymmetric
for (r1,r2,rho) in [(1,0.998,0.0005),(1,0.999,0.001),(1,1-0.002,0.0001)]:
    A=np.array([[r1-rho,rho],[rho,r2-rho]]); ev,V=eigh(A); l0=ev[-1]; gap=ev[1]-ev[0]; phi=np.abs(V[:,-1]); b=np.ones(2)
    out=[]
    for eps in [0.1,1e-4]:
        d=l0-eps; F=lambda q:(A-d*np.eye(2))@q-b*q*q
        q=so.fsolve(F,eps/np.sum(b*phi**3)*phi*1.0,xtol=1e-15)
        # make sure positive equilibrium: try several starts
        for st in [np.array([eps,eps]),np.array([eps,eps/10]),np.array([1.,1.])*0.1]:
            qq=so.fsolve(F,st,xtol=1e-15)
            if qq.min()>0 and np.linalg.norm(F(qq))<1e-12: q=qq
        pred=eps/np.sum(b*phi**3)*phi
        out.append(f'eps={eps}: rel err {np.linalg.norm(q-pred)/np.linalg.norm(pred):.3g}')
    print('T5 two-region r',r1,r2,'rho',rho,'gap',round(gap,5),out)
# path of 20, coefficient (1/n)(r-rbar)^T L^+ (r-rbar)
m=20; Wp=np.zeros((m,m))
for i in range(m-1): Wp[i,i+1]=Wp[i+1,i]=1
Lp=np.diag(Wp.sum(1))-Wp; Lpi=np.linalg.pinv(Lp)
def coef(bad):
    r=-np.ones(m); r[bad]=1; d=r-r.mean(); return d@Lpi@d/m
print('path contiguous middle',coef([8,9,10,11]),'alt at end',coef([0,2,4,6]),'alt',coef([1,3,5,7]))
