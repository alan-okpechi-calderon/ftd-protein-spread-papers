import numpy as np
from scipy.linalg import eigh
rng=np.random.default_rng(2026)
lmax=lambda M: eigh(M,eigvals_only=True)[-1]
viol={}; cnt={'feas':0,'infeas':0,'I4':0}
def bump(k): viol[k]=viol.get(k,0)+1
for trial in range(600):
    n=int(rng.integers(3,30)); p=rng.uniform(0.15,0.8)
    while True:
        M=np.triu(rng.random((n,n))<p,1)*rng.exponential(1,(n,n)); W=M+M.T; L=np.diag(W.sum(1))-W
        if eigh(L,eigvals_only=True)[1]>1e-8: break
    rho=np.exp(rng.normal(0,1)); r=rng.normal(rng.normal(0,0.5),1,n); A=-rho*L+np.diag(r)
    ev,V=eigh(A); l0=ev[-1]; phi=np.abs(V[:,-1])
    # I.4 bounds
    rb=r.mean(); sig=np.sqrt(((r-rb)**2).mean()); mu2=eigh(L,eigvals_only=True)[1]; v=(r-rb)/np.linalg.norm(r-rb)
    h=rb-v@(r*v)+rho*v@L@v; g=rho*mu2-(r.max()-rb)
    lo=(np.sqrt(h*h+4*sig**2)-h)/2; hi=(np.sqrt(g*g+4*sig**2)-g)/2; cnt['I4']+=1
    if not (lo-1e-10<=l0-rb<=hi+1e-10): bump('I4')
    if l0<=0: continue
    k=int(rng.integers(1,n)); S=np.sort(rng.choice(n,k,replace=False)); N=np.setdiff1d(np.arange(n),S)
    muN=lmax(A[np.ix_(N,N)])
    def Lam(d): B=A.copy(); B[S,S]-=d; return lmax(B)
    if muN>=0:
        cnt['infeas']+=1
        if not Lam(1e6)>muN-1e-9: bump('item1')
        dd=rng.exponential(5,len(S)); B=A.copy(); B[S,S]-=dd
        if lmax(B)<=muN: bump('item1-nonuniform')
        continue
    cnt['feas']+=1
    MS=A[np.ix_(S,S)]+rho**2*W[np.ix_(S,N)]@np.linalg.solve(-A[np.ix_(N,N)],W[np.ix_(N,S)])
    ds=lmax(MS)
    if abs(Lam(ds))>1e-8 or Lam(ds*(1-1e-6))<=0: bump('item2')
    lb=l0/np.sum(phi[S]**2); ub=lmax(A[np.ix_(S,S)])+rho**2*np.linalg.norm(W[np.ix_(S,N)],2)**2/abs(muN)
    if not (lb-1e-9<=ds<=ub+1e-9): bump('item3')
    L7=Lam(1e7)
    if not (muN-1e-9<=L7<=muN+1e-4): bump('slow_item4'); print('slow_item4',muN,L7,Lam(1e9),Lam(1e11))
    dd=rng.exponential(ds,len(S)); B=A.copy(); B[S,S]-=dd
    stops=lmax(B)<=1e-12; psd=eigh(np.diag(dd)-MS,eigvals_only=True)[0]>=-1e-12
    if stops!=psd: bump('item5')
    if len(S)==1:
        kk=S[0]; wk=W[kk,N]; f=r[kk]-rho*W[kk].sum()+rho**2*wk@np.linalg.solve(-A[np.ix_(N,N)],wk)
        if abs(f-ds)>1e-8*max(1,abs(ds)): bump('single')
print(cnt,'violations',viol)
