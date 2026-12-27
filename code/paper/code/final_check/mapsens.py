import sys, numpy as np
from scipy.sparse.csgraph import shortest_path
from scipy.stats import spearmanr
A=np.loadtxt(sys.argv[1],delimiter=','); lab=[x.strip() for x in open(sys.argv[2]).read().strip().split(',')]
n=len(lab); ix={l:i for i,l in enumerate(lab)}
def bi(cs): return [p+c for c in cs for p in ('L_','R_')]
P1=bi(['lateralorbitofrontal','medialorbitofrontal','parsorbitalis','parstriangularis','parsopercularis'])+['Lamyg','Ramyg']
base2=['rostralmiddlefrontal','caudalmiddlefrontal','rostralanteriorcingulate','caudalanteriorcingulate','entorhinal','temporalpole','parahippocampal','superiortemporal','middletemporal','insula']
sub2=['Lhippo','Rhippo','Lput','Rput','Laccumb','Raccumb','Lthal','Rthal']
base3=['precentral','postcentral','inferiorparietal']; base4=['pericalcarine','cuneus','lingual','lateraloccipital']
variants={
 'paper':(base2,sub2,base3),
 'cMFG->III':([x for x in base2 if x!='caudalmiddlefrontal'],sub2,base3+['caudalmiddlefrontal']),
 'cMFG->III,+paracentral III':([x for x in base2 if x!='caudalmiddlefrontal'],sub2,base3+['caudalmiddlefrontal','paracentral']),
 '+caudate II':(base2,sub2+['Lcaud','Rcaud'],base3),
 '-parahipp,-temporalpole':([x for x in base2 if x not in('parahippocampal','temporalpole')],sub2,base3),
}
rng=np.random.default_rng(7)
def pk(r): return r[2:] if r[1]=='_' else r[1:]
for mode in ('log','exp'):
  W0=np.where(A>0,np.exp(A),0.0) if mode=='exp' else A.copy(); W0=W0/W0.sum(1).mean()
  up=W0[np.triu_indices(n,1)]; up=np.sort(up[up>0])[::-1]
  for frac in (1.0,0.5,0.25):
    W=W0 if frac==1 else np.where(W0>=up[int(frac*len(up))-1],W0,0.0)
    S=[ix[r] for r in P1]; d=shortest_path((W>0).astype(float),unweighted=True,directed=False,indices=S).min(0)
    d=np.where(np.isinf(d),99,d).astype(int); pw=[np.eye(n)]
    for k in range(6): pw.append(pw[-1]@W)
    v=np.array([d[i]*1e3-(np.log(pw[d[i]][i,S].sum()) if d[i]<99 else 0) for i in range(n)])
    row=[]
    for name,(b2,s2,b3) in variants.items():
      staged=bi(b2)+s2+bi(b3)+bi(base4); st=np.array([2]*(2*len(b2)+len(s2))+[3]*(2*len(b3))+[4]*8)
      R=[ix[r] for r in staged]; keys=sorted(set(pk(r) for r in staged)); pid=np.array([keys.index(pk(r)) for r in staged])
      pst=np.array([st[list(pid).index(k)] for k in range(len(keys))])
      ro=spearmanr(v[R],st)[0]; rh=spearmanr(d[R],st)[0]
      null=np.array([spearmanr(v[R],pst[rng.permutation(len(keys))][pid])[0] for _ in range(4000)])
      row.append(f"{name}: order {ro:.2f} (p {(1+np.sum(null>=ro-1e-12))/4001:.4f}) hop {rh:.2f}")
    print(f"[{mode}] {frac}: "+' | '.join(row),flush=True)
