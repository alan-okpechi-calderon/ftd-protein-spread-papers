import numpy as np, math
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
from mysolver import *
rng=np.random.default_rng(2026)
# Case A: multi-seed, different chi, directed asymmetric graph (some one-way edges)
n=10; W=np.zeros((n,n))
E=[(0,2),(1,2),(0,3),(1,4),(2,5),(3,5),(4,6),(5,7),(6,7),(7,8),(6,9),(8,9),(3,6)]
for a,b in E:
    W[b,a]=rng.uniform(0.2,3.0)            # a -> b
    if rng.random()<0.6: W[a,b]=rng.uniform(0.2,3.0)   # sometimes reverse
np.save('W10.npy',W)
logi=(lambda u:u*(1-u), lambda u:1-u)
chi={0:0.8,1:0.02}
d=hops(W,list(chi)); print('hops',d)
def run(name,f,fou,a,chi,th,Ls):
    Avals={s:A_amp(f,a,c) for s,c in chi.items()}; hth=h_of(f,a,th)
    for L in Ls:
        tau,d,sol=simulate(W,chi,fou,a,L,th)
        Wc=chain_weight(W,list(chi),Avals,d)
        r={i:tau[i]-thm1(d[i],Wc[i],L,a,hth) for i in sorted(tau)}
        print(name,L,sol.used,'max|res|=%.4f'%max(abs(v) for v in r.values()),' '.join(f"n{i}d{d[i]}:{v:+.4f}" for i,v in r.items()),flush=True)
    return Avals,hth
run('A multi-seed logistic chi=(0.8,0.02) th=0.5',*logi,1.0,chi,0.5,[100,300,1000,3000])
# Case B: alpha=0.5 pushed reaction f=0.5u(1-u)(1+4u), multi-seed, theta=0.7
fB=lambda u:0.5*u*(1-u)*(1+4*u); fouB=lambda u:0.5*(1-u)*(1+4*u)
run('B a=0.5 pushed multi-seed th=0.7',fB,fouB,0.5,{0:0.3,1:0.9},0.7,[100,300,1000,3000])
# Case C: alpha=3 Allee-free quartic-ish non-KPP, f(u)=3u(1-u)(1+u+3u^2)  (f>alpha u near 1/2)
fC=lambda u:3*u*(1-u)*(1+u+3*u*u); fouC=lambda u:3*(1-u)*(1+u+3*u*u)
run('C a=3 non-KPP single seed chi=0.01 th=0.95',fC,fouC,3.0,{0:0.01},0.95,[100,1000,3000])
