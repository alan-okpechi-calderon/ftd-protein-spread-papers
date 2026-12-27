import numpy as np
rng=np.random.default_rng(7)
def rgraph(n,p=0.3):
    while True:
        W=np.triu((rng.random((n,n))<p)*rng.lognormal(0,1,(n,n)),1); W=W+W.T
        L=np.diag(W.sum(1))-W
        if np.linalg.eigvalsh(L)[1]>1e-9: return W,L
lmax=lambda M: np.linalg.eigvalsh(M)[-1]
bad=0;feas=0;tot=0
for trial in range(3000):
    n=rng.integers(2,12); W,L=rgraph(n,rng.uniform(0.2,0.9)); rho=rng.lognormal(0,1)
    r=rng.normal(0,1.5,n)
    A=-rho*L+np.diag(r); ev,V=np.linalg.eigh(A); l0=ev[-1]
    if l0<=0: continue
    phi=np.abs(V[:,-1])
    k=rng.integers(1,n); S=list(rng.choice(n,k,replace=False)); N=[i for i in range(n) if i not in S]
    ANN=A[np.ix_(N,N)]; ASS=A[np.ix_(S,S)]; WSN=W[np.ix_(S,N)]
    muN=lmax(ANN); tot+=1
    Lam=lambda d: lmax(A-np.diag(d*np.isin(np.arange(n),S)))
    # item 1 strict / item 4
    for d in [0,1,10,1e3]:
        if Lam(d)<=muN-1e-12: bad+=1; print('item1 fail',Lam(d),muN)
    if muN<0:
        feas+=1
        M=ASS+rho**2*WSN@np.linalg.solve(-ANN,WSN.T); ds=lmax(M)
        if ds<=0: print('ds<=0'); bad+=1
        if abs(Lam(ds))>1e-8*max(1,ds): print('not zero',Lam(ds)); bad+=1
        if Lam(ds*(1-1e-6))<=0 and ds>1e-6: print('not minimal'); bad+=1
        lb=l0/np.sum(phi[S]**2); ub=lmax(ASS)+rho**2*np.linalg.norm(WSN,2)**2/abs(muN)
        if lb>ds*(1+1e-9)+1e-12 or ub<ds*(1-1e-9)-1e-12: print('bound fail',lb,ds,ub); bad+=1
        if k==1:
            kk=S[0]; ds1=r[kk]-rho*W[kk].sum()+rho**2*WSN[0]@np.linalg.solve(-ANN,WSN[0])
            if abs(ds1-ds)>1e-8*max(1,abs(ds)): print('single fail'); bad+=1
        # item 5 non-uniform random dose on S
        dS=rng.exponential(ds,k)
        ok1=lmax(A-np.diag(np.zeros(n)+np.isin(np.arange(n),S)*0))  # dummy
        D=np.zeros(n); D[S]=dS
        stops=lmax(A-np.diag(D))<=1e-10
        psd=np.linalg.eigvalsh(np.diag(dS)-M)[0]>=-1e-10
        if stops!=psd: print('item5 mismatch',lmax(A-np.diag(D)),np.linalg.eigvalsh(np.diag(dS)-M)[0]); bad+=1
    # (b) bounds
    D=rng.exponential(1,n); 
    D=D*(l0/ (phi**2@D))*rng.uniform(0.5,3)
    if lmax(A-np.diag(D))<=0:
        if phi**2@D<l0-1e-9 or D.sum()<l0/np.max(phi**2)-1e-9: print('b fail'); bad+=1
print('tot',tot,'feasible',feas,'bad',bad)
