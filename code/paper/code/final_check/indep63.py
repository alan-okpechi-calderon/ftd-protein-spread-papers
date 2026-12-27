"""Independent re-implementation of Section 6.3 (referee)."""
import sys, math, numpy as np
from scipy.sparse.csgraph import shortest_path
from scipy.stats import spearmanr, rankdata
A=np.loadtxt(sys.argv[1],delimiter=','); lab=[x.strip() for x in open(sys.argv[2]).read().strip().split(',')]
n=len(lab); ix={l:i for i,l in enumerate(lab)}
def bi(cs): return [p+c for c in cs for p in ('L_','R_')]
P1=bi(['lateralorbitofrontal','medialorbitofrontal','parsorbitalis','parstriangularis','parsopercularis'])+['Lamyg','Ramyg']
P2=bi(['rostralmiddlefrontal','caudalmiddlefrontal','rostralanteriorcingulate','caudalanteriorcingulate','entorhinal','temporalpole','parahippocampal','superiortemporal','middletemporal','insula'])+['Lhippo','Rhippo','Lput','Rput','Laccumb','Raccumb','Lthal','Rthal']
P3=bi(['precentral','postcentral','inferiorparietal']); P4=bi(['pericalcarine','cuneus','lingual','lateraloccipital'])
print(len(P1),len(P2),len(P3),len(P4))
staged=P2+P3+P4; st=np.array([2]*len(P2)+[3]*len(P3)+[4]*len(P4)); R=np.array([ix[r] for r in staged])
def pk(r): return r[2:] if r[1]=='_' else r[1:]
keys=sorted(set(pk(r) for r in staged)); pid=np.array([keys.index(pk(r)) for r in staged]); pst=np.array([st[list(pid).index(k)] for k in range(len(keys))])
S=np.array([ix[r] for r in P1])
def order(W,S):
    D=shortest_path((W>0).astype(float),unweighted=True,directed=False,indices=S).min(0)
    d=np.where(np.isinf(D),99,D).astype(int)
    Wc=np.zeros(n)
    Wp=np.eye(n)
    pw={0:np.eye(n)}
    for k in range(1,8): pw[k]=pw[k-1]@W
    for i in range(n):
        if d[i]<99: Wc[i]=pw[d[i]][i,S].sum()
    dr=d[R]; wr=Wc[R]
    # rank: by hop then decreasing W (unreachable last, tied)
    key=np.lexsort((-np.where(dr<99,wr,0),dr))
    rk=np.empty(len(R)); 
    # build ranks with ties among unreachable
    comp=[(dr[i], -wr[i] if dr[i]<99 else 0) for i in range(len(R))]
    rk=rankdata([c[0]*1e9+c[1]*0 for c in comp])  # placeholder
    vals=np.array([dr[i]*1e3 + (-np.log(wr[i]) if dr[i]<99 else 0) for i in range(len(R))])
    return dr,vals
rng=np.random.default_rng(12345)
for mode in ('log','exp'):
    W0=np.where(A>0,np.exp(A),0.0) if mode=='exp' else A.copy(); W0=W0/W0.sum(1).mean()
    up=W0[np.triu_indices(n,1)]; up=np.sort(up[up>0])[::-1]; m=len(up)
    out=[]
    for frac in (1.0,0.5,0.25,0.15,0.10):
        k=int(round(frac*m)); W=W0 if frac==1 else np.where(W0>=up[k-1],W0,0.0)
        dr,vals=order(W,S)
        rh=spearmanr(dr,st)[0]; ro=spearmanr(vals,st)[0]
        null=np.array([spearmanr(vals,pst[rng.permutation(len(keys))][pid])[0] for _ in range(20000)])
        p=(1+np.sum(null>=ro-1e-12))/(1+len(null))
        # pair permutation for hop-only too
        nullh=np.array([spearmanr(dr,pst[rng.permutation(len(keys))][pid])[0] for _ in range(5000)])
        ph=(1+np.sum(nullh>=rh-1e-12))/(1+len(nullh))
        out.append(p)
        print(f"[{mode}] frac {frac}: edges {int((W>0).sum()//2)} rho_hop {rh:.3f} (pair-perm p {ph:.4f}) rho_order {ro:.3f} pair-perm p {p:.4f} unreachable {int((dr==99).sum())} hops by stage: II {np.bincount(dr[st==2],minlength=6)[:6].tolist()} III {sorted(dr[st==3].tolist())} IV {sorted(dr[st==4].tolist())}",flush=True)
    ps=np.array(out); o=np.argsort(ps); holm=np.maximum.accumulate(np.minimum(1,ps[o]*(len(ps)-np.arange(len(ps)))))
    hp=np.empty(5); hp[o]=holm; print(f"[{mode}] Holm-adjusted p by threshold: {np.round(hp,4).tolist()}")
