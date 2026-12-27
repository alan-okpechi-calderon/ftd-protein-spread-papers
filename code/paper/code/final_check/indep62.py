"""Independent re-implementation of Section 6.2 (referee). Log-variable LSODA/BDF solver, brentq arrival times,
csgraph hop distances, path weights by matrix powers, linear model by eigendecomposition + brentq."""
import sys, math, numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.sparse.csgraph import shortest_path
from scipy.special import logsumexp
from scipy.stats import spearmanr
A=np.loadtxt(sys.argv[1],delimiter=','); lab=[x.strip() for x in open(sys.argv[2]).read().strip().split(',')]
mode=sys.argv[3]; gams=[float(x) for x in sys.argv[4].split(',')]
n=len(lab); ix={l:i for i,l in enumerate(lab)}
seedn=[p+c for p in ('L_','R_') for c in ('lateralorbitofrontal','medialorbitofrontal','parsorbitalis','parstriangularis','parsopercularis')]+['Lamyg','Ramyg']
S=np.array([ix[s] for s in seedn])
assert np.allclose(A,A.T)
W=np.where(A>0,np.exp(A),0.0) if mode=='exp' else A.copy()
W=W/W.sum(1).mean(); delta=W.sum(1)
# hop distance from S (edge j->i if W[i,j]>0); symmetric here
D=shortest_path((W>0).astype(float),unweighted=True,directed=True,indices=S)  # D[s,i] dist s->i (W symmetric)
d=D.min(0).astype(int)
U=np.array([i for i in range(n) if i not in S])
chi=0.5; Aamp=math.log(2.0); th=0.5
Wp=[np.eye(n)]
for k in range(1,5): Wp.append(Wp[-1]@W)
Wcal=np.array([Aamp*Wp[d[i]][i,S].sum() for i in U])
Wchi=np.array([chi*Wp[d[i]][i,S].sum() for i in U])
Wd1=np.array([chi*Wp[d[i]+1][i,S].sum() for i in U])
cd=lambda k:float(k)**(int(k)-2)/math.factorial(k-1)
logW=np.where(W>0,np.log(np.where(W>0,W,1)),-np.inf)
for g in gams:
    L=-math.log(g); t0=1e-6
    l0=np.empty(n); l0[S]=math.log(chi)
    for k,i in enumerate(U): l0[i]=math.log(Wchi[k]/chi*chi)+d[i]*math.log(g*t0)-math.lgamma(d[i]+1)
    def rhs(t,l):
        inp=np.exp(np.minimum(logsumexp(logW+l[None,:],axis=1)-l,700))*g
        u=np.exp(np.minimum(l,0))
        return (1-u)+inp-g*delta
    T=(d.max()+2)*L+40
    sol=solve_ivp(rhs,[t0,T],l0,method='LSODA',rtol=1e-11,atol=1e-11,dense_output=True)
    lt=math.log(th); tau=np.empty(len(U))
    for k,i in enumerate(U):
        y=sol.y[i]-lt; j=np.where((y[:-1]<0)&(y[1:]>=0))[0][0]
        tau[k]=brentq(lambda t: sol.sol(t)[i]-lt, sol.t[j], sol.t[j+1], xtol=1e-12)
    # linear model
    Lam=np.diag(delta)-W; ev,Q=np.linalg.eigh(Lam); u0=np.zeros(n); u0[S]=chi; c=Q.T@u0
    def ulin(t,i): return math.exp(t)*float((Q[i]*c*np.exp(-g*t*ev)).sum())
    tl=np.empty(len(U))
    for k,i in enumerate(U):
        a=1e-3; b=0.5
        while ulin(b,i)<th: a=b; b*=1.3
        tl[k]=brentq(lambda t: ulin(t,i)-th,a,b,xtol=1e-12)
    dd=d[U]
    p1=dd*L-(dd-1)*math.log(L)-np.log(Wcal)-np.log([cd(k) for k in dd])
    p2=dd*L-dd*math.log(L)-dd*np.log(dd)+np.log(th*np.array([math.factorial(k) for k in dd])/Wchi)
    e1=tau-p1; e2=tl-p2; gs=tau-tl; gp=np.log(dd*L)+math.log(2)+math.log(chi/Aamp); e3=gs-gp
    rho=g*L*Wd1/Wchi
    print(f"[{mode}] g={g:g} hops={np.bincount(dd)[1:].tolist()} Thm1 {e1.mean():+.3f}/{abs(e1).max():.3f}  Thm2(lin sim) {e2.mean():+.3f}/{abs(e2).max():.3f}  Cor3 {e3.mean():+.3f}/{abs(e3).max():.3f}  gap mean {gs.mean():.3f}  max rho {rho.max():.3g}  sp(rho,|e1|) {spearmanr(rho,abs(e1)).correlation:.2f}  d2 mean e1 {e1[dd==2].mean():+.3f}  worst {[lab[U[k]] for k in np.argsort(-abs(e1))[:4]]}",flush=True)
