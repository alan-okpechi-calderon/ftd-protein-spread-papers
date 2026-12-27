import numpy as np, sys
import os as _os; sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
from lib import *
rng = np.random.default_rng(3)
print("=== Caveat: min gap of Fiedler entries vs n^{-3/2}; proven bound 3*sqrt(3)*n^{-3/2} approx")
for n in [20, 40, 80, 160, 320]:
    gaps = []; ranges = []
    for _ in range(10):
        W = rand_graph(n, min(1, 8/n), rng); ev, V = np.linalg.eigh(lap(W)); f = np.sort(V[:, 1])
        gaps.append(np.diff(f).min()); ranges.append(f[-1]-f[0])
    print(f' n={n}: median min gap*n^1.5={np.median(gaps)*n**1.5:.3e}  max={np.max(gaps)*n**1.5:.3e}; median range*sqrt(n)={np.median(ranges)*np.sqrt(n):.2f}')
# Chebyshev-pigeonhole bound check on random unit zero-sum vectors incl. localized
worst = 0
for n in [10, 50, 200, 1000]:
    for _ in range(2000):
        v = rng.standard_normal(n) * np.exp(rng.uniform(-6, 0)*rng.random(n)*5); v -= v.mean(); v /= np.linalg.norm(v)
        worst = max(worst, np.diff(np.sort(v)).min()*n**1.5)
print(' max over random unit zero-sum vectors of min_gap*n^1.5 =', worst)

print("=== Theorem 6 (a),(b) bounds")
viol = 0; tests = 0
for trial in range(40):
    n = 9; net = Net(rand_graph(n, 0.45, rng)); mu = net.mu
    if net.groups[1][1].shape[1] != 1: continue
    phi2 = net.groups[1][1][:, 0]
    th = rng.uniform(0.3, 2); k = int(rng.integers(2, 6)); h = rng.uniform(0.1, 1.0); taus = h*np.arange(k)
    s, sp = rng.choice(n, 2, replace=False)
    X = np.concatenate([net.coef(th+tj, s) for tj in taus]); Y = np.concatenate([net.coef(th+tj, sp) for tj in taus])
    lam = max(0, X@Y/(Y@Y)); dk = np.linalg.norm(X-lam*Y)
    ub = net.d(th, s, sp)*np.sqrt(np.sum(np.exp(-2*taus*mu[1])))
    tests += 1; viol += not (net.delta(th, s, sp)*(1-1e-9) <= dk <= ub*(1+1e-9))
    viol += not (np.sqrt(np.sum(np.exp(-2*taus*mu[1]))) < (1-np.exp(-2*h*mu[1]))**-0.5)
    if phi2[s]*phi2[sp] > 0:
        rho = phi2[s]/phi2[sp]; g = mu[2]/mu[1]
        if th > max(0, np.log(rho)/mu[1]):
            t = th - np.log(rho)/mu[1]
            Yt = np.concatenate([net.coef(t+tj, sp) for tj in taus])
            val = np.linalg.norm(X - Yt)
            Cp = 1+max(rho**g, rho**(mu[-1]/mu[1]))
            tests += 1; viol += val > Cp*np.exp(-th*mu[2])*np.sqrt(np.sum(np.exp(-2*taus*mu[2])))*(1+1e-9)
print(' Theorem 6 violations', viol, 'of', tests)
