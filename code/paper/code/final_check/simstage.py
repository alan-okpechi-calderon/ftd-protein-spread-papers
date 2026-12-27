import sys, math, numpy as np
exec(open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'indep62.py')).read().split("for g in gams:")[0])
from scipy.stats import spearmanr
P2=[p+c for c in ['rostralmiddlefrontal','caudalmiddlefrontal','rostralanteriorcingulate','caudalanteriorcingulate','entorhinal','temporalpole','parahippocampal','superiortemporal','middletemporal','insula'] for p in ('L_','R_')]+['Lhippo','Rhippo','Lput','Rput','Laccumb','Raccumb','Lthal','Rthal']
P3=[p+c for c in ['precentral','postcentral','inferiorparietal'] for p in ('L_','R_')]; P4=[p+c for c in ['pericalcarine','cuneus','lingual','lateraloccipital'] for p in ('L_','R_')]
staged=P2+P3+P4; st=np.array([2]*28+[3]*6+[4]*8); Ul=list(U)
for g in gams:
    L=-math.log(g); t0=1e-6
    l0=np.empty(n); l0[S]=math.log(chi)
    for k,i in enumerate(U): l0[i]=math.log(Wchi[k])+d[i]*math.log(g*t0)-math.lgamma(d[i]+1)
    def rhs(t,l):
        inp=np.exp(np.minimum(logsumexp(logW+l[None,:],axis=1)-l,700))*g
        return (1-np.exp(np.minimum(l,0)))+inp-g*delta
    sol=solve_ivp(rhs,[t0,(d.max()+2)*L+40],l0,method='LSODA',rtol=1e-10,atol=1e-10,dense_output=True)
    lt=math.log(0.5); tau={}
    for i in U:
        y=sol.y[i]-lt; j=np.where((y[:-1]<0)&(y[1:]>=0))[0][0]; tau[i]=brentq(lambda t: sol.sol(t)[i]-lt, sol.t[j], sol.t[j+1])
    ts=np.array([tau[ix[r]] for r in staged])
    print(f"[{mode}] gamma={g:g}: Spearman(simulated arrival time, pattern) = {spearmanr(ts,st)[0]:.3f}")
