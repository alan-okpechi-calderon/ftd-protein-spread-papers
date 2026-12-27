import numpy as np
rng=np.random.default_rng(3)
lmax=lambda M: np.linalg.eigvalsh(M)[-1]
bad=0
for t in range(20000):
    n=rng.integers(2,10)
    while True:
        W=np.triu((rng.random((n,n))<rng.uniform(.2,1))*rng.lognormal(0,1.5,(n,n)),1);W=W+W.T;L=np.diag(W.sum(1))-W
        ev=np.linalg.eigvalsh(L)
        if ev[1]>1e-8: break
    r=rng.normal(rng.normal(),rng.lognormal(),n); rho=10**rng.uniform(-3,3)
    rb=r.mean(); sig=np.sqrt(((r-rb)**2).mean())
    if sig<1e-9: continue
    v=(r-rb)/np.linalg.norm(r-rb)
    l0=lmax(-rho*L+np.diag(r))
    h=rb-v@(r*v)+rho*v@L@v; g=rho*ev[1]-(r.max()-rb)
    lo=(np.sqrt(h*h+4*sig**2)-h)/2; hi=(np.sqrt(g*g+4*sig**2)-g)/2
    if not (lo-1e-9*(1+abs(l0))<=l0-rb<=hi+1e-9*(1+abs(l0))): bad+=1; print(lo,l0-rb,hi)
print('I.4 bound bad',bad)
# path example
n=20; W=np.diag(np.ones(n-1),1); W=W+W.T; L=np.diag(W.sum(1))-W; Lp=np.linalg.pinv(L)
def coef(poor):
    r=-np.ones(n); r[poor]=1; x=r-r.mean(); return x@Lp@x, x@Lp@x/n
print('contig middle',coef([8,9,10,11]),'alt end',coef([0,2,4,6]),'alt end2',coef([1,3,5,7]))
for rho in [1,3,10,100,1e4]:
    for poor in ([8,9,10,11],[0,2,4,6]):
        r=-np.ones(n); r[poor]=1
        print(rho,poor[0],(lmax(-rho*L+np.diag(r))-r.mean())*rho)
# model H example
for rho in [0,0.1,0.5,2]:
    Lh=np.array([[1.,-1],[-1,1]]); k0=np.array([10,.01]); k1=np.ones(2); k3=np.ones(2); k2=np.array([.01,1])
    ps=np.linalg.solve(rho*Lh+np.diag(k1),k0)
    print('H rho',rho,lmax(-rho*Lh+np.diag(k2*ps-k3)))
# two regions example
print(lmax(np.array([[0,1],[1,-2.]])))
