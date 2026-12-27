# Theorem 3: is (c/2)*delta the exact threshold? Compare with angular threshold c*|u_s|*sin(alpha/2)
import numpy as np, sys
import os as _os; sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
from lib import *
rng = np.random.default_rng(0)
worst_ratio = 1
for trial in range(200):
    n = rng.integers(4, 15); net = Net(rand_graph(n, 0.4, rng)); th = rng.choice([0.05, 0.2, 0.5, 1, 3])
    s, sp = rng.choice(n, 2, replace=False)
    K = net.V @ np.diag(np.exp(-th * net.ev)) @ net.V.T
    us, up = K[:, s], K[:, sp]
    dl = net.delta(th, s, sp)
    cosa = us @ up / np.linalg.norm(us) / np.linalg.norm(up); a = np.arccos(cosa)
    ang = np.linalg.norm(us) * np.sin(a / 2)
    assert abs(dl - np.linalg.norm(us) * np.sin(a)) < 1e-10
    # adversary: worst noise of norm eps for the 2-seed ray decoder: push toward bisector
    c = 1.0
    e1 = us / np.linalg.norm(us); e2 = up / np.linalg.norm(up)
    b = (e1 + e2); b /= np.linalg.norm(b)
    ystar = c * np.linalg.norm(us) * np.cos(a / 2) * b  # foot of perpendicular from c u_s to bisector ray
    eps_star = np.linalg.norm(ystar - c * us)
    def ray_dist(y, u):
        lam = max(0, y @ u / (u @ u)); return np.linalg.norm(y - lam * u)
    # check: ystar equidistant from both rays (tie) and noise = ang
    tie = ray_dist(ystar, us) - ray_dist(ystar, up)
    # check that any eps slightly below eps_star cannot fool: sample many noises incl. adversarial directions
    eps = 0.999 * eps_star
    fooled = False
    for k in range(2000):
        if k < 1000:
            # in-plane directions
            ang_ = rng.uniform(0, 2*np.pi)
            q = up - (up @ e1) * e1; q /= np.linalg.norm(q)
            eta = eps * (np.cos(ang_) * e1 + np.sin(ang_) * q)
        else:
            eta = rng.standard_normal(n); eta *= eps / np.linalg.norm(eta)
        y = c * us + eta
        if ray_dist(y, up) <= ray_dist(y, us): fooled = True; break
    worst_ratio = max(worst_ratio, eps_star / (dl / 2))
    if trial < 8 or fooled:
        print(f"n={n} th={th} alpha={a:.3f} (c/2)delta={dl/2:.4e} true thr={eps_star:.4e} (=|u|sin(a/2) {ang:.4e}) ratio={eps_star/(dl/2):.4f} tie={tie:.1e} fooled_below={fooled}")
print('max ratio true/(c/2 delta) =', worst_ratio, ' (theory 1/cos(a/2) <= sqrt2)')
