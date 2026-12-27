# phi2(s)=0: check proposed bound D <= 2 e^{-theta mu3} (lambda=1, t=theta*mu3/mu2)
import numpy as np, sys
import os as _os; sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
from lib import *
for n in [7, 9, 11]:
    W = np.diag(np.ones(n-1), 1); W = W + W.T; net = Net(W); m = n//2; mu = net.mu
    for sp in range(n):
        if sp == m: continue
        for th in [0.5, 2, 5]:
            v = np.linalg.norm(net.coef(th, m) - net.coef(th*mu[2]/mu[1], sp))
            assert v <= 2*np.exp(-th*mu[2])*(1+1e-12), (n, sp, th, v)
print('phi2(s)=0 bound D <= 2e^{-theta mu3} holds on path graphs')
