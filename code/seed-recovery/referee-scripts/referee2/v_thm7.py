import numpy as np
rng=np.random.default_rng(7)
def randgraph(n,p):
    while True:
        W=np.triu((rng.random((n,n))<p)*rng.uniform(0.1,2,(n,n)),1); W=W+W.T
        L=np.diag(W.sum(1))-W; mu=np.linalg.eigvalsh(L)
        if mu[1]>1e-8: return L
def gfun(m,T,beta): 
    out=np.empty_like(m); z=m<1e-12; out[z]=T; out[~z]=(1-np.exp(-beta*m[~z]*T))/(beta*m[~z]); return out
worst=[]; viol=0; nonmono=0; cnt=0
for trial in range(300):
    n=int(rng.integers(3,30)); L=randgraph(n,rng.uniform(0.15,0.8)); beta=float(np.exp(rng.normal()))
    mu,Phi=np.linalg.eigh(L); mu[0]=0
    mus=np.unique(np.round(mu,9)); mu2=mu[1]; mur=mu[-1]
    Ts=np.geomspace(1e-3,1e3,60); prevmin=None
    for T in Ts:
        g=gfun(mu,T,beta); G=Phi@np.diag(g)@Phi.T
        g2=(1-np.exp(-beta*mu2*T))/(beta*mu2); gr=(1-np.exp(-beta*mur*T))/(beta*mur)
        lb=np.sqrt(2)*gr/np.sqrt(1+n*g2**2/T**2)
        mins=[]
        for s in range(n):
            us=G[:,s]; row=[]
            for sp in range(n):
                if sp==s: continue
                up=G[:,sp]; lam=max(0,us@up/(up@up)); de=np.linalg.norm(us-lam*up); da=np.linalg.norm(us-up)
                cnt+=1
                if not (lb<=de*(1+1e-9) and de<=da*(1+1e-9) and da<=np.sqrt(2)*g2*(1+1e-9) and g2<=1/(beta*mu2)*(1+1e-12)):
                    viol+=1
                row.append(de)
                if beta*mur*T>=1:
                    lbc=np.sqrt(2)*(1-np.exp(-1))/(beta*mur)/np.sqrt(1+n/(beta*mu2*T)**2)
                    if lbc>de*(1+1e-9): viol+=1
            mins.append(min(row))
        if prevmin is not None and np.any(np.array(mins)<np.array(prevmin)*(1-1e-9)): nonmono+=1
        prevmin=mins
        worst.append(min(mins)/lb)
print('pairs checked',cnt,'violations',viol,'T-steps where some seed threshold decreased',nonmono,'min ratio delta/lb',min(worst))
