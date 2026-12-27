import numpy as np
import os as _os
exec(open(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)),'p2.py')).read().split('bad=0;cnt=0')[0])
bad=0;cnt=0;ratios=[];nb1=0
for trial in range(400):
    n=rng.integers(4,12); W,L,ev,V=rg(n); W=W/W.sum(1).mean(); L=np.diag(W.sum(1))-W; ev,V=np.linalg.eigh(L); f=V[:,1]
    s,sp=rng.choice(n,2,replace=False); mu2,mu3=ev[1],ev[2]
    for th in [0.5,2,5,10]:
        if np.exp(-th*mu3)<1e-7: continue
        Dv=D(ev,V,s,sp,th)
        if f[s]*f[sp]<=0:
            lo=abs(f[s])*np.exp(-th*mu2)
            if Dv<lo*(1-1e-5): bad+=1; print('a',Dv,lo)
        else:
            chi=f[s]/f[sp]; nu=mu3/mu2
            if th>max(0,np.log(chi)/mu2):
                nb1+=1
                b=(1+chi**nu)*np.exp(-th*mu3)
                if Dv>b*(1+1e-5): bad+=1; print('b1',Dv,b,chi,th,np.log(chi)/mu2)
            R=V[:,2]*V[s,2]-chi**nu*V[:,2]*V[sp,2]; Ln=nu*3**nu
            th0=np.log(max(1,np.sqrt(n)/2*(1+chi**nu),(1+chi**nu)/(2*abs(f[s])),Ln*chi**nu/2*(np.sqrt(n)+1/abs(f[s]))))/(mu3-mu2)
            if np.exp(-th0*mu3)*np.linalg.norm(R)>1e-9 and th==0.5:
                Dv2=D(ev,V,s,sp,th0); cnt+=1; ratios.append(Dv2/(np.linalg.norm(R)*np.exp(-th0*mu3)))
                if ratios[-1]<0.25: bad+=1; print('b2',ratios[-1])
print('bad',bad,'b1',nb1,'b2',cnt,'min',min(ratios) if ratios else None)
