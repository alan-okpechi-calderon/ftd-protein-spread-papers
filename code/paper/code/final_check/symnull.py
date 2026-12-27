import sys, itertools, numpy as np
from scipy.sparse.csgraph import shortest_path
from scipy.stats import spearmanr
A=np.loadtxt(sys.argv[1],delimiter=','); lab=[x.strip() for x in open(sys.argv[2]).read().strip().split(',')]
n=len(lab); ix={l:i for i,l in enumerate(lab)}
def bi(cs): return [p+c for c in cs for p in ('L_','R_')]
P1=bi(['lateralorbitofrontal','medialorbitofrontal','parsorbitalis','parstriangularis','parsopercularis'])+['Lamyg','Ramyg']
P2=bi(['rostralmiddlefrontal','caudalmiddlefrontal','rostralanteriorcingulate','caudalanteriorcingulate','entorhinal','temporalpole','parahippocampal','superiortemporal','middletemporal','insula'])+['Lhippo','Rhippo','Lput','Rput','Laccumb','Raccumb','Lthal','Rthal']
P3=bi(['precentral','postcentral','inferiorparietal']); P4=bi(['pericalcarine','cuneus','lingual','lateraloccipital'])
staged=P2+P3+P4; st=np.array([2]*28+[3]*6+[4]*8); R=np.array([ix[r] for r in staged])
def pk(r): return r[2:] if r[1]=='_' else r[1:]
pool=[l for l in lab if l not in staged]; pairs=sorted(set(pk(l) for l in pool)); print(len(pool),len(pairs))
members={p:[ix[l] for l in pool if pk(l)==p] for p in pairs}
for mode in ('log','exp'):
  W0=np.where(A>0,np.exp(A),0.0) if mode=='exp' else A.copy(); W0=W0/W0.sum(1).mean()
  up=W0[np.triu_indices(n,1)]; up=np.sort(up[up>0])[::-1]
  for frac in [float(x) for x in sys.argv[3].split(",")]:
    W=W0 if frac==1 else np.where(W0>=up[int(frac*len(up))-1],W0,0.0)
    Dall=shortest_path((W>0).astype(float),unweighted=True,directed=False)
    pw=[np.eye(n)]
    for k in range(12): pw.append(pw[-1]@W)
    def rho(S):
        d=Dall[S].min(0); d=np.where(np.isinf(d),99,d).astype(int)
        v=np.array([d[i]*1e3-(np.log(pw[d[i]][i,S].sum()) if d[i]<99 else 0) for i in R])
        return spearmanr(v,st)[0]
    obs=rho([ix[r] for r in P1])
    vals=[]
    for comb in itertools.combinations(pairs,6):
        S=sum((members[p] for p in comb),[])
        vals.append(rho(S))
    vals=np.nan_to_num(np.array(vals),nan=-1)
    print(f"[{mode}] frac {frac}: observed {obs:.3f}; bilateral 6-pair seed sets: {len(vals)}, number >= observed {int((vals>=obs-1e-12).sum())}, top5 {np.sort(vals)[-5:].round(3).tolist()}",flush=True)
