import numpy as np
import os as _os
src=open(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)),'scripts','check1.py')).read().split("W=two_hemi")[0]
exec(src)
W=two_hemi(mirror=False,pert=0.3); L=lap(W); n=L.shape[0]
mu,Phi=np.linalg.eigh(L); mu[0]=0
def g(m,T): return np.where(m<1e-12,T,(1-np.exp(-m*T))/np.maximum(m,1e-300))
for T in [1,4,16,64]:
    G=Phi@np.diag(g(mu,T))@Phi.T; s=0; us=G[:,s]
    de=min(np.linalg.norm(us-(us@G[:,j]/(G[:,j]@G[:,j]))*G[:,j]) for j in range(n) if j!=s)
    da=min(np.linalg.norm(us-G[:,j]) for j in range(n) if j!=s)
    # all seeds
    allmin=min(min(np.linalg.norm(G[:,a]-(G[:,a]@G[:,j]/(G[:,j]@G[:,j]))*G[:,j]) for j in range(n) if j!=a) for a in range(n))
    g2=g(mu[1:2],T)[0]; gr=g(mu[-1:],T)[0]
    lb=np.sqrt(2)*gr/np.sqrt(1+n*g2**2/T**2)
    print('T',T,'d^a(s=0)',round(da,5),'delta^a(s=0)',round(de,5),'min over all seeds delta^a',round(allmin,5),'Thm7 lb',round(lb,5),'ub sqrt2 g2',round(np.sqrt(2)*g2,4),'|a|',round(np.linalg.norm(us),4))
