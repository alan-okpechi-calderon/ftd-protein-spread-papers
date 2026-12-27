import numpy as np
from scipy.optimize import minimize_scalar
import os,sys
d=(sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','..','paper','data'))+os.sep
A=np.loadtxt(d+'hcp_dk82_struct.csv',delimiter=',')
lab=[x.strip() for x in open(d+'hcp_dk82_labels.csv').read().strip().split(',')]
idx={l:i for i,l in enumerate(lab)}; n=len(lab)
for mode in ['log','exp']:
    W=np.where(A>0,np.exp(A),0.0) if mode=='exp' else A.copy()
    print(mode,'raw mean degree',W.sum(1).mean())
    W=W/W.sum(1).mean(); L=np.diag(W.sum(1))-W
    ev,V=np.linalg.eigh(L)
    print(' max norm degree',W.sum(1).max(),'min',W.sum(1).min(), 'min over k of lamD(V\\{k})...')
    # largest lambda_D over proper S is attained at S=V\{k}: lamD=d_k
    f=V[:,1]
    hemi=np.array(['L' if l.startswith('L') else 'R' for l in lab])
    side=np.sign(f)
    lside = np.sign(f[hemi=='L'].mean())
    print(' right regions on left side:',[lab[i] for i in range(n) if hemi[i]=='R' and side[i]==lside])
    def K(t): return (V*np.exp(-t*ev))@V.T
    def Dth(s,sp,th):
        u=K(th)[:,s]
        def g(logt):
            v=K(np.exp(logt))[:,sp]; lam=max(u@v/(v@v),0); return np.linalg.norm(u-lam*v)
        best=min(g(x) for x in np.linspace(-6,7,300))
        res=minimize_scalar(g,bounds=(-8,9),method='bounded')
        return min(best,res.fun), np.linalg.norm(u)
    def delta(s,sp,th):
        u=K(th)[:,s]; v=K(th)[:,sp]; lam=max(u@v/(v@v),0); return np.linalg.norm(u-lam*v)
    for a,b in [('R_insula','L_temporalpole'),('R_insula','R_temporalpole'),('L_insula','L_temporalpole')]:
        s,sp=idx[a],idx[b]
        out=[]
        for th in [1,3,10,30]:
            D,nu=Dth(s,sp,th); out.append(f"th={th}: D={D:.2e} delta={delta(s,sp,th):.2e} D/|u|={D/nu:.2e}")
        print(' ',a,'vs',b,'phi2',round(f[s],3),round(f[sp],3)); print('    ','; '.join(out))
        if f[s]*f[sp]>0:
            mu2,mu3=ev[1],ev[2]; nu_=mu3/mu2; rho=f[s]/f[sp]
            P3=np.outer(V[:,2],V[:,2]); R=P3[:,s]-rho**nu_*P3[:,sp]
            Lnu=nu_*3**nu_
            th0=np.log(max(1,np.sqrt(n)/2*(1+rho**nu_),(1+rho**nu_)/(2*abs(f[s])),Lnu*rho**nu_/2*(np.sqrt(n)+1/abs(f[s]))))/(mu3-mu2)
            print('     |R|=%.3e theta0=%.1f  e^{-theta0 mu2}=%.1e'%(np.linalg.norm(R),th0,np.exp(-th0*mu2)))
