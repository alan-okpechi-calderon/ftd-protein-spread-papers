import sys, math; sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from arrival import *
f=lambda u:u*(1-u)
hth,A=constants(f,1.0,0.5,0.5); print('h(theta)',hth,'A',A,'(log2=',math.log(2),')')
P=[[0]*6 for _ in range(6)]
for i in range(5): P[i][i+1]=P[i+1][i]=1
for L in [30,100,300,1000,3000]:
    d,Wt,tau=simulate(P,0,f,1.0,L,0.5,0.5)
    print(L,' '.join(f"d{d[i]}:{tau[i]-predict(d[i],Wt[i],L,1.0,hth,A):+.4f}" for i in sorted(tau)))
