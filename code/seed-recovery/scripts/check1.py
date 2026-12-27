import numpy as np, scipy.optimize as so
rng=np.random.default_rng(1)
def two_hemi(m=20,p_in=0.3,p_x=0.03,mirror=True,pert=0.0):
    A=np.zeros((m,m))
    for i in range(m):
        for j in range(i+1,m):
            if rng.random()<p_in: A[i,j]=A[j,i]=rng.uniform(0.5,1.5)
    B=np.zeros((m,m))
    for i in range(m):
        B[i,i]=rng.uniform(0.2,0.6)
        for j in range(m):
            if i!=j and rng.random()<p_x: B[i,j]=rng.uniform(0.05,0.3)
    B=(B+B.T)/2
    if mirror: A2=A.copy()
    else:
        A2=A*np.exp(pert*rng.standard_normal(A.shape)); A2=(A2+A2.T)/2
    return np.block([[A,B],[B.T,A2]])
def lap(W): return np.diag(W.sum(1))-W
W=two_hemi(mirror=False,pert=0.3); L=lap(W); n=L.shape[0]
mu,Phi=np.linalg.eigh(L); print('n',n,'mu2..4',mu[1:4],'mumax',mu[-1],'connected',mu[1]>1e-9)
K=lambda th: Phi@np.diag(np.exp(-th*mu))@Phi.T
for trial in range(2000):
    h1=np.exp(rng.standard_normal(n)*3); h2=np.exp(rng.standard_normal(n)*3)
    s,sp=rng.choice(n,2,replace=False)
    x=Phi@(h1*Phi[s]); y=Phi@(h2*Phi[sp])
    c=x@y/(y@y); assert np.linalg.norm(x-c*y)>1e-12*np.linalg.norm(x)
print('T1 ok (random)')
for th in [0.5,1,2,4,8]:
    Kt=K(th); s=0
    D=min(np.linalg.norm(Kt[:,s]-Kt[:,j]) for j in range(n) if j!=s)
    print('th',th,'Delta',D,'ratio to e^{-th mu2}',D/np.exp(-th*mu[1]))
def infD(th,s,sp):
    x=K(th)[:,s]; best=np.inf
    f=lambda t: (lambda y: np.linalg.norm(x-(x@y/(y@y))*y))(K(t)[:,sp])
    grid=np.geomspace(1e-3,th+1e4,600)
    for t0 in grid:
        r=so.minimize_scalar(f,bounds=(max(1e-3,t0*0.98),t0*1.02),method='bounded')
        best=min(best,r.fun)
    # limit t -> infinity: K(t)e_sp -> (1/n)1
    one=np.ones(len(x)); best=min(best,np.linalg.norm(x-(x@one/(one@one))*one))
    return best
phi2=Phi[:,1]
same=[j for j in range(n) if j!=0 and phi2[j]*phi2[0]>0]; opp=[j for j in range(n) if phi2[j]*phi2[0]<0]
print('#same',len(same),'#opp',len(opp))
for th in [2,4,6,8]:
    ds=min(infD(th,0,j) for j in same[:6]); do=min(infD(th,0,j) for j in opp[:6])
    print('th',th,'same',ds,'/e3',ds/np.exp(-th*mu[2]),'opp',do,'/e2',do/np.exp(-th*mu[1]), 'thm lb', abs(phi2[0])*np.exp(-th*mu[1]))
