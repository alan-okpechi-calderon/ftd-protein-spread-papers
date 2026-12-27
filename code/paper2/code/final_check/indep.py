import numpy as np, csv
from scipy.linalg import eigh, expm
from scipy.optimize import minimize_scalar
import os,sys
D=(sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','..','paper','data'))+os.sep
A=np.array([[float(x) for x in row] for row in csv.reader(open(D+'hcp_dk82_struct.csv'))])
lab=open(D+'hcp_dk82_labels.csv').read().strip().split(',')
n=len(lab); ix={l:i for i,l in enumerate(lab)}
print('n',n,'symmetric',np.allclose(A,A.T),'diag0',np.all(np.diag(A)==0),'neg entries',(A<0).sum(),'edges',int((np.triu(A,1)>0).sum()),'min pos',A[A>0].min(),'max',A.max())
hem=np.array(['L' if l[0]=='L' else 'R' for l in lab])
assert (hem=='L').sum()==41
for mode in ['log','str']:
    W=A.copy() if mode=='log' else np.where(A>0,np.exp(A),0)
    dbar=W.sum(1).mean(); W=W/dbar; deg=W.sum(1); L=np.diag(deg)-W
    mu,V=eigh(L)
    print(f'\n{mode}: raw dbar={dbar:.4g} deg range {deg.min():.4f}-{deg.max():.4f}; mu2..4 {mu[1]:.4f} {mu[2]:.4f} {mu[3]:.4f} ratio {mu[2]/mu[1]:.4f}; mu2 simple gap {mu[2]-mu[1]:.4f}')
    f=V[:,1]
    if f[ix['L_insula']]<0: f=-f
    lsideR=[lab[i] for i in range(n) if hem[i]=='R' and f[i]>0]; rsideL=[lab[i] for i in range(n) if hem[i]=='L' and f[i]<0]
    print(' R regions on L side',len(lsideR),lsideR,' L on R side',rsideL)
    print(' near-zero fiedler entries', sorted([(round(f[i],4),lab[i]) for i in range(n)],key=lambda x:abs(x[0]))[:5])
    # D_theta via dense search over t in log-grid + refine; lambda>=0 optimal
    def Kcol(t,j): return V@(np.exp(-t*mu)*V[j])
    def dist(u,v):
        lam=max(u@v/(v@v),0); return np.linalg.norm(u-lam*v)
    def Dth(s,sp,th):
        u=Kcol(th,s); ts=np.geomspace(1e-4,1e5,4000)
        vals=[dist(u,Kcol(t,sp)) for t in ts]; k=int(np.argmin(vals))
        lo,hi=ts[max(k-1,0)],ts[min(k+1,len(ts)-1)]
        r=minimize_scalar(lambda lt: dist(u,Kcol(np.exp(lt),sp)),bounds=(np.log(lo),np.log(hi)),method='bounded')
        # t->inf limit
        tinf=np.linalg.norm(u-u.mean())
        return min(vals[k],r.fun,tinf)/np.linalg.norm(u), ts[k], tinf/np.linalg.norm(u)
    for a,b in [('R_insula','L_temporalpole'),('R_insula','R_temporalpole'),('L_insula','L_temporalpole')]:
        s,sp=ix[a],ix[b]; row=[]
        for th in [3,10,30]:
            d,targ,tinf=Dth(s,sp,th); row.append(f'{d:.3g}(t*={targ:.3g})')
        print(f' {a} vs {b} sides {"same" if f[s]*f[sp]>0 else "opp"}:', ' / '.join(row))
        # also reversed role
        row=[]
        for th in [3,10,30]:
            d,targ,_=Dth(sp,s,th); row.append(f'{d:.3g}')
        print('    reversed roles:',' / '.join(row))
    # lambda_D
    def lamD(S):
        N=[i for i in range(n) if i not in S]; return eigh(L[np.ix_(N,N)],eigvals_only=True)[0]
    two=lambda c:[ix['L_'+c],ix['R_'+c]]
    pat=sum([two(c) for c in ['lateralorbitofrontal','medialorbitofrontal','parsorbitalis','parstriangularis','parsopercularis']],[])+[ix['Lamyg'],ix['Ramyg']]
    fr=sum([two(c) for c in ['lateralorbitofrontal','medialorbitofrontal','parsorbitalis','parstriangularis','parsopercularis','rostralmiddlefrontal','caudalmiddlefrontal','superiorfrontal','frontalpole','precentral','paracentral']],[])
    lh=[i for i in range(n) if hem[i]=='L']
    for name,S in [('RmOFC',[ix['R_medialorbitofrontal']]),('Rins',[ix['R_insula']]),('patI',pat),('frontal',fr),('lefthemi',lh),('righthemi',[i for i in range(n) if hem[i]=='R'])]:
        print(f' lamD {name} (|S|={len(S)}): {lamD(S):.4f}')
    singles=[lamD([k]) for k in range(n)]
    print(f' single-region lamD range {min(singles):.4f} ({lab[int(np.argmin(singles))]}) - {max(singles):.4f} ({lab[int(np.argmax(singles))]})')
    # doses by brute force bisection on lambda_max(A - d 1_S)
    lD=lamD(pat)
    for frac in [0.25,0.5,0.9]:
        r0=frac*lD; Am=-L+r0*np.eye(n)
        def Lam(d):
            B=Am.copy(); B[pat,pat]-=d; return eigh(B,eigvals_only=True)[-1]
        lo,hi=0,1.0
        while Lam(hi)>0: hi*=2
        for _ in range(200):
            mid=(lo+hi)/2
            if Lam(mid)>0: lo=mid
            else: hi=mid
        N=[i for i in range(n) if i not in pat]
        M=Am[np.ix_(pat,pat)]+W[np.ix_(pat,N)]@np.linalg.solve(-Am[np.ix_(N,N)],W[np.ix_(N,pat)])
        sch=eigh(M,eigvals_only=True)[-1]
        print(f'  frac {frac}: r0={r0:.5f} bisection dose={hi:.5f} schur={sch:.5f} total={12*sch:.3f} uniform total={n*r0:.3f} ratio={12*sch/(n*r0):.2f}; Lam(dose-1e-3)={Lam(sch-1e-3):+.2e}, Lam(dose)={Lam(sch):+.1e}')
        # lower/upper bound of Thm I.3(c)3
        phi=np.ones(n)/np.sqrt(n); lb=r0/(len(pat)/n); muN=eigh(Am[np.ix_(N,N)],eigvals_only=True)[-1]
        ub=eigh(Am[np.ix_(pat,pat)],eigvals_only=True)[-1]+np.linalg.norm(W[np.ix_(pat,N)],2)**2/abs(muN)
        print(f'    bounds {lb:.4f} <= {sch:.4f} <= {ub:.4f}')
