"""Section 6 (revised): HCP DK-82 group connectome (ENIGMA toolbox; weights are natural-log streamline strengths).
Two weightings: 'log' (as distributed) and 'exp' (log undone). Weights divided by mean weighted degree.
Seeds = Brettschneider pattern I regions. (a) accuracy of Theorems 1 and 2 against the full model;
(b) predicted order vs pattern number, with pair-level (left/right) permutation and seed-specificity tests."""
import sys, math, numpy as np
from scipy.integrate import solve_ivp
from scipy.stats import spearmanr
A=np.loadtxt(sys.argv[1],delimiter=','); lab=[x.strip() for x in open(sys.argv[2]).read().strip().split(',')]
mode=sys.argv[3]; part=sys.argv[4]
n=len(lab); idx={l:i for i,l in enumerate(lab)}
def both(c): return ['L_'+c,'R_'+c]
stage={}
for r in both('lateralorbitofrontal')+both('medialorbitofrontal')+both('parsorbitalis')+both('parstriangularis')+both('parsopercularis')+['Lamyg','Ramyg']: stage[r]=1
for r in (both('rostralmiddlefrontal')+both('caudalmiddlefrontal')+both('rostralanteriorcingulate')+both('caudalanteriorcingulate')
          +both('entorhinal')+both('temporalpole')+both('parahippocampal')+both('superiortemporal')+both('middletemporal')+both('insula')
          +['Lhippo','Rhippo','Lput','Rput','Laccumb','Raccumb','Lthal','Rthal']): stage[r]=2
for r in both('precentral')+both('postcentral')+both('inferiorparietal'): stage[r]=3
for r in both('pericalcarine')+both('cuneus')+both('lingual')+both('lateraloccipital'): stage[r]=4
def pairkey(r): return r[2:] if r[:2] in ('L_','R_') else r[1:]
W0=np.where(A>0,np.exp(A),0.0) if mode=='exp' else A.copy()
W0=W0/W0.sum(axis=1).mean()
S=[idx[r] for r,s in stage.items() if s==1]
def layers(W,S,amp):
    INF=10**9; d=np.full(n,INF); d[S]=0; Wt=np.zeros(n); Wt[S]=amp; fr=list(S); k=0
    while fr:
        k+=1; new=[]
        for i in range(n):
            if d[i]==INF:
                pr=[j for j in fr if W[i,j]>0]
                if pr: d[i]=k; Wt[i]=sum(W[i,j]*Wt[j] for j in pr); new.append(i)
        fr=new
    return d,Wt
cd=lambda k: float(k)**(k-2)/math.factorial(k-1)
if part=='accuracy':
    chi=th=0.5; a=1.0; Aamp=math.log(2); hth=0.0
    W=W0; delta=W.sum(axis=1)
    d,WA=layers(W,S,Aamp); _,Wchi=layers(W,S,chi)
    # chain sums of length d and d+1 from S (amplitude chi): criterion gamma*(L/a)*W^(d+1)/W^(d)
    u0=np.zeros(n); u0[S]=chi
    Wd=np.array([np.linalg.matrix_power(W,int(d[i]))[i,S].sum()*chi if i not in S else np.nan for i in range(n)])
    Wd1=np.array([np.linalg.matrix_power(W,int(d[i])+1)[i,S].sum()*chi if i not in S else np.nan for i in range(n)])
    for g in [0.1,0.01,1e-3,1e-4]:
        L=-math.log(g)
        rhs=lambda t,u: g*(W@u-delta*u)+u*(1-u)
        jac=lambda t,u: g*(W-np.diag(delta))+np.diag(1-2*u)
        T=(d[d<10**6].max()+1.5)*L+30
        sol=solve_ivp(rhs,[0,T],u0,method='Radau',jac=jac,rtol=1e-10,atol=1e-16,dense_output=True)
        ts=np.linspace(0,T,400001); U=sol.sol(ts)
        tau=np.array([np.nan if i in S else ts[np.argmax(U[i]>=th)] for i in range(n)])
        un=[i for i in range(n) if i not in S]
        p1=np.array([(d[i]/a)*L-((d[i]-1)/a)*math.log(L)-math.log(WA[i])/a+hth-math.log(cd(d[i]))/a for i in un])
        p2=np.array([(d[i]/a)*L-(d[i]/a)*math.log(L)-(d[i]/a)*math.log(d[i]/a)+math.log(th*math.factorial(int(d[i]))/Wchi[i])/a for i in un])
        t=tau[un]; dd=d[un]; e1=t-p1; e2=t-p2; crit=g*(L/a)*Wd1[un]/Wd[un]
        # linear model simulated exactly (W symmetric): u_lin(t)=e^{at} Q e^{-g t D} Q^T u0
        Lam=np.diag(delta)-W; Dv,Q=np.linalg.eigh(Lam); c=Q.T@u0
        tl=np.full(n,np.nan); tg=np.linspace(0,T,200001); 
        for i in un:
            ul=np.exp(a*tg)*((Q[i,:]*c)[None,:]*np.exp(-g*np.outer(tg,Dv))).sum(axis=1)
            j=np.argmax(ul>=th); tl[i]=tg[j]
        gap_sim=t-tl[un]; gap_pred=np.log(dd*L/a)+math.log(2)+math.log(chi/Aamp)
        eg=gap_sim-gap_pred; el=tl[un]-p2
        from scipy.stats import spearmanr as _sp
        print(f"   [{mode}] gamma={g:g} Thm2 vs simulated linear: mean {el.mean():+.3f} max|.| {np.abs(el).max():.3f}; Cor3 gap: simulated mean {gap_sim.mean():.3f}, Cor3 error mean {eg.mean():+.3f} max|.| {np.abs(eg).max():.3f}; d=2 Thm1 mean err {e1[dd==2].mean():+.3f}; Spearman(crit,|e1|) {_sp(crit,np.abs(e1)).correlation:.2f}; worst4 {[lab[un[k]] for k in np.argsort(-np.abs(e1))[:4]]}; degree range {delta.min():.3f}-{delta.max():.3f}",flush=True)
        h1=dd==1
        print(f"[{mode}] gamma={g:g} hops={np.bincount(dd)[1:].tolist()}  Thm1 err: mean {e1.mean():+.3f} max|.| {np.abs(e1).max():.3f} (1-hop mean {e1[h1].mean():+.3f})"
              f"  Thm2 err: mean {e2.mean():+.3f} max|.| {np.abs(e2).max():.3f}  crit max {crit.max():.2g} median {np.median(crit):.2g}  worst Thm1 region {lab[un[int(np.argmax(np.abs(e1)))]]}",flush=True)
else:
    regs=[r for r,s in stage.items() if s>1]; st=np.array([stage[r] for r in regs])
    pk=[pairkey(r) for r in regs]; upairs=sorted(set(pk)); pidx=np.array([upairs.index(p) for p in pk])
    pstage=np.array([stage[[r for r in regs if pairkey(r)==p][0]] for p in upairs])
    def order_key(W,SS):
        d,Wt=layers(W,SS,1.0)
        dd=np.array([min(d[idx[r]],99) for r in regs]); ww=np.array([Wt[idx[r]] for r in regs])
        return dd, dd*1e6-np.log(np.maximum(ww,1e-300))
    vals=np.sort(W0[np.triu_indices(n,1)][W0[np.triu_indices(n,1)]>0])[::-1]
    rng=np.random.default_rng(0)
    pool=[i for i in range(n) if lab[i] not in stage or stage[lab[i]]==1]
    for frac in [1.0,0.5,0.25,0.15,0.10]:
        W=W0 if frac==1.0 else np.where(W0>=vals[int(frac*len(vals))-1],W0,0.0)
        dd,key=order_key(W,S)
        rh=spearmanr(dd,st).correlation; rk=spearmanr(key,st).correlation
        null=[spearmanr(key,pstage[rng.permutation(len(upairs))][pidx]).correlation for _ in range(20000)]
        p=(np.sum(np.array(null)>=rk)+1)/(len(null)+1)
        sn=np.nan_to_num(np.array([spearmanr(order_key(W,list(rng.choice(pool,len(S),replace=False)))[1],st).correlation for _ in range(2000)]),nan=-1)
        unreach=int(np.sum(dd>=99))
        print(f"[{mode}] edges kept {frac:.2f} ({int((W>0).sum()/2)}): rho hop {rh:.2f}  rho order {rk:.2f}  pair-perm p {p:.4f}  random seeds>=obs {np.mean(sn>=rk)*100:.1f}%  unreachable {unreach}  stage-IV hops {sorted(dd[st==4].tolist())}  stage-II hops>=2: {int(np.sum(dd[st==2]>=2))}/{int(np.sum(st==2))}",flush=True)
