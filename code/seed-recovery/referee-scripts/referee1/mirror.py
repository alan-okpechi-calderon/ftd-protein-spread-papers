# Theorem 5 bounds + test of the "which hemisphere" interpretation
import numpy as np, sys
import os as _os; sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
from lib import *
rng = np.random.default_rng(11)
def mirror_graph(m, cross_diag=0.0, homol=0.3):
    A = np.triu((rng.random((m, m)) < 0.5) * rng.uniform(0.5, 1.5, (m, m)), 1); A = A + A.T
    B = np.diag(np.full(m, homol))
    C = np.triu((rng.random((m, m)) < 0.3) * rng.uniform(0, cross_diag, (m, m)), 1); C = C + C.T
    B = B + C
    return np.block([[A, B], [B, A]])
found = False
for trial in range(400):
    m = 6
    W = mirror_graph(m, cross_diag=rng.choice([0, 1.0, 3.0]), homol=rng.choice([0.05, 0.3, 1.0]))
    net = Net(W); n = 2*m
    if net.mu[1] < 1e-8: continue
    Pi = np.zeros((n, n)); Pi[np.arange(m), np.arange(m)+m] = 1; Pi[np.arange(m)+m, np.arange(m)] = 1
    assert np.allclose(Pi@net.L@Pi, net.L)
    # Theorem 5 bound check for s=0
    s = 0; sb = m
    Pm = [net.Pk(k)@(np.eye(n)-Pi)/2 for k in range(len(net.mu))]
    a = [k for k in range(len(net.mu)) if np.linalg.norm(Pm[k][:, s]) > 1e-9][0]
    for th in [0.3, 1.0, 3.0]:
        D = net.D(th, s, sb); dl = net.delta(th, s, sb); d = net.d(th, s, sb)
        lo = np.linalg.norm(Pm[a][:, s])*np.exp(-th*net.mu[a]); hi = np.sqrt(2)*np.exp(-th*net.mu[a])
        assert lo*(1-1e-7) <= D <= dl*(1+1e-9) <= d*(1+1e-9) <= hi*(1+1e-9), (lo, D, dl, d, hi)
    # hemisphere interpretation: rival s' in the other hemisphere (indices m..2m-1), s' != sb
    if net.groups[1][1].shape[1] != 1: continue
    phi2 = net.groups[1][1][:, 0]
    anti2 = np.allclose(Pi@phi2, -phi2, atol=1e-8)
    if not anti2: continue
    # look for s in H, s' in Hbar, s' != mirror(s), same Fiedler sign
    for s in range(m):
        for sp in range(m, n):
            if sp == s+m or phi2[s]*phi2[sp] <= 0: continue
            ths = np.array([3., 6., 9.])
            Ds = np.array([net.D(t, s, sp) for t in ths]); Dm = np.array([net.D(t, s, s+m) for t in ths])
            print(f'antisymmetric Fiedler (mu_a=mu2={net.mu[1]:.3f}, mu3={net.mu[2]:.3f}); s={s} (H), rival s\'={sp} in other hemisphere, same Fiedler sign')
            print('  D(s,s\') =', Ds, ' rates', -np.diff(np.log(Ds))/3)
            print('  D(s,mirror) =', Dm, ' rates', -np.diff(np.log(Dm))/3)
            found = True; break
        if found: break
    if found: break
print('Theorem 5 chain of inequalities held on all tested mirror graphs; counterexample to hemisphere reading found:', found)
