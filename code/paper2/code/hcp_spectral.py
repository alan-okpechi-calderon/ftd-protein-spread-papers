"""Connectome checks for paper 2 on the HCP DK-82 group connectome (ENIGMA toolbox; log weights as distributed
and strength weights exp(w)), each normalised to mean weighted degree 1.
Part I: Dirichlet eigenvalue lambda_D(S)=lambda_min(L_NN) for targeted clearance on S (uniform net growth r0:
targeted dose feasible iff r0 < rho*lambda_D(S)); exact dose for an example.
Part II: mu2, mu3, Fiedler-vector sides vs hemisphere; FTD epicentre pairs same/opposite side."""
import sys, numpy as np
A=np.loadtxt(sys.argv[1],delimiter=','); lab=[x.strip() for x in open(sys.argv[2]).read().strip().split(',')]
n=len(lab); idx={l:i for i,l in enumerate(lab)}
hemi=np.array(['L' if (l.startswith('L_') or (l[0]=='L' and l[1].islower())) else 'R' for l in lab])
def both(c): return ['L_'+c,'R_'+c]
sets={
 'single R insula':['R_insula'],
 'single R medial OFC':['R_medialorbitofrontal'],
 'pattern I (12: OFC, IFG, amygdala)':both('lateralorbitofrontal')+both('medialorbitofrontal')+both('parsorbitalis')+both('parstriangularis')+both('parsopercularis')+['Lamyg','Ramyg'],
 'frontal lobe (DK frontal, 22)':sum([both(c) for c in ['lateralorbitofrontal','medialorbitofrontal','parsorbitalis','parstriangularis','parsopercularis','rostralmiddlefrontal','caudalmiddlefrontal','superiorfrontal','frontalpole','precentral','paracentral']],[]),
 'one hemisphere (41)':[l for l in lab if hemi[idx[l]]=='L'],
}
for mode in ['log','exp']:
    W=np.where(A>0,np.exp(A),0.0) if mode=='exp' else A.copy(); W=W/W.sum(axis=1).mean()
    Lp=np.diag(W.sum(axis=1))-W
    ev,V=np.linalg.eigh(Lp)
    print(f"== {mode} weights: mu2={ev[1]:.4f} mu3={ev[2]:.4f} mu4={ev[3]:.4f} mu_max={ev[-1]:.3f} gap mu3-mu2={ev[2]-ev[1]:.4f}")
    f=V[:,1]; pos=f>0
    print(f"   Fiedler sides: positive side has {np.sum(pos&(hemi=='L'))} L / {np.sum(pos&(hemi=='R'))} R; negative side {np.sum(~pos&(hemi=='L'))} L / {np.sum(~pos&(hemi=='R'))} R")
    for a,b in [('R_insula','L_temporalpole'),('R_insula','R_temporalpole'),('L_insula','L_temporalpole'),('R_medialorbitofrontal','L_temporalpole'),('L_parsopercularis','L_temporalpole')]:
        print(f"   {a} vs {b}: Fiedler {f[idx[a]]:+.3f} / {f[idx[b]]:+.3f} -> {'same side' if f[idx[a]]*f[idx[b]]>0 else 'opposite sides'}")
    for name,S in sets.items():
        Si=[idx[r] for r in S]; N=[i for i in range(n) if i not in Si]
        lamD=np.linalg.eigvalsh(Lp[np.ix_(N,N)])[0]
        print(f"   targeted clearance on {name}: lambda_D = {lamD:.4f}  (feasible iff r0/rho < {lamD:.4f})")
    # example exact dose: uniform r0, rho=1, S=pattern I; theta*(S)=lambda_max(A_SS + rho^2 W_SN (-A_NN)^{-1} W_NS)
    rho=1.0; Si=[idx[r] for r in sets['pattern I (12: OFC, IFG, amygdala)']]; N=[i for i in range(n) if i not in Si]
    lamD=np.linalg.eigvalsh(Lp[np.ix_(N,N)])[0]
    for r0 in [0.25*lamD,0.5*lamD,0.9*lamD]:
        Amat=-rho*Lp+r0*np.eye(n)
        ANN=Amat[np.ix_(N,N)]; ASS=Amat[np.ix_(Si,Si)]; WSN=rho*W[np.ix_(Si,N)]
        Sch=ASS+WSN@np.linalg.solve(-ANN,WSN.T)
        th=max(0,np.linalg.eigvalsh(Sch)[-1])
        # verify: lambda_max(A - th*1_S) = 0
        Ad=Amat.copy(); Ad[Si,Si]-=th
        print(f"   pattern-I dose, rho=1, r0={r0:.4f}: theta*={th:.4f}  check lambda_max after dose={np.linalg.eigvalsh(Ad)[-1]:+.2e}; uniform dose would be {r0:.4f}")
