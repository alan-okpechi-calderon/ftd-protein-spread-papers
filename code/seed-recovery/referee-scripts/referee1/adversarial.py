import numpy as np, sys
import os as _os; sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
from lib import *
rng = np.random.default_rng(5)
def rate(net, s, sp, ths, f=None):
    f = f or net.D
    v = np.array([f(t, s, sp) for t in ths])
    return -np.diff(np.log(v)) / np.diff(ths), v

print("=== 1. path graph, odd n: phi2(middle)=0 (Theorem 4 covers neither case)")
n = 9; W = np.diag(np.ones(n-1), 1); W = W + W.T
net = Net(W); phi2 = net.groups[1][1][:, 0]; m = n//2
print(' mu2,mu3,mu4 =', net.mu[1:4], ' phi2(mid)=', phi2[m])
ths = np.array([2., 4., 6., 8.])
for sp in [0, m+1]:
    r, v = rate(net, m, sp, ths)
    print(f'  s=mid, s\'={sp}: D={v}, local decay rates {r}')
# reverse: s on side, s' = mid (theorem 4(a) applies: phi2(s')=0)
r, v = rate(net, m+1, m, ths)
print(f'  s={m+1}, s\'=mid: rates {r}, lower bd |phi2(s)|e^-th mu2 / D =', abs(phi2[m+1])*np.exp(-ths*net.mu[1])/v)

print("=== 2. cycle graph: mu2 double, no Fiedler cut")
n = 10; W = np.diag(np.ones(n-1), 1); W[0, n-1] = 1; W = W + W.T
net = Net(W); print(' mult(mu2)=', net.groups[1][1].shape[1], 'mu2,mu3=', net.mu[1:3])
for sp in [1, 2, 5]:
    r, v = rate(net, 0, sp, ths)
    print(f'  s=0,s\'={sp}: D rates {r}  (mu2={net.mu[1]:.3f}, mu3={net.mu[2]:.3f})')

print("=== 3. rho>1 vs rho<1, small theta, C+ looseness")
for trial in range(4):
    net = Net(rand_graph(10, 0.4, rng)); phi2 = net.groups[1][1][:, 0]; mu = net.mu
    idx = np.argsort(phi2); pos = [i for i in idx if phi2[i] > 0]
    s, sp = pos[-1], pos[0]  # rho > 1 large
    for (a, b) in [(s, sp), (sp, s)]:
        rho = phi2[a]/phi2[b]; g = mu[2]/mu[1]
        th = max(0, np.log(rho)/mu[1]) + 0.05
        D = net.D(th, a, b)
        print(f'  rho={rho:.3f} th={th:.3f}: D e^(th mu3)={D*np.exp(th*mu[2]):.3e}  C+={1+max(rho**g, rho**(mu[-1]/mu[1])):.3e}  1+rho^g={1+rho**g:.3e}')
