import numpy as np, scipy.optimize as so

def lap(W): return np.diag(W.sum(1)) - W

def rand_graph(n, p=0.3, rng=None, wlo=0.2, whi=2.0):
    rng = rng or np.random.default_rng()
    while True:
        A = np.triu((rng.random((n, n)) < p) * rng.uniform(wlo, whi, (n, n)), 1)
        W = A + A.T
        L = lap(W)
        mu = np.linalg.eigvalsh(L)
        if mu[1] > 1e-8: return W

def spec(L, tol=1e-9):
    """distinct eigenvalues and orthonormal eigvecs grouped"""
    ev, V = np.linalg.eigh(L)
    groups = []
    i = 0
    while i < len(ev):
        j = i
        while j + 1 < len(ev) and ev[j+1] - ev[i] < tol * max(1, abs(ev[-1])): j += 1
        groups.append((ev[i:j+1].mean(), V[:, i:j+1]))
        i = j + 1
    return ev, V, groups

class Net:
    def __init__(self, W):
        self.W = W; self.L = lap(W); self.n = len(W)
        self.ev, self.V, self.groups = spec(self.L)
        self.mu = np.array([g[0] for g in self.groups])
    def coef(self, theta, s):
        # coordinates of K_theta e_s in eigenbasis V
        return np.exp(-theta * self.ev) * self.V[s]
    def Pk(self, k):
        U = self.groups[k][1]; return U @ U.T
    def resid(self, theta, s, t, sp, lam_nonneg=True):
        x = self.coef(theta, s); y = self.coef(t, sp)
        lam = (x @ y) / (y @ y)
        if lam_nonneg: lam = max(lam, 0.0)
        return np.linalg.norm(x - lam * y), lam
    def delta(self, theta, s, sp):
        return self.resid(theta, s, theta, sp)[0]
    def d(self, theta, s, sp):
        return np.linalg.norm(self.coef(theta, s) - self.coef(theta, sp))
    def D(self, theta, s, sp, tmin=1e-6, tmax=None, ngrid=400, realt=False):
        if tmax is None: tmax = theta + 60.0 / self.mu[1]
        lo = -20.0/self.ev[-1] if realt else tmin
        if realt:
            grid = np.linspace(lo, tmax, ngrid * 3)
        else:
            grid = np.unique(np.concatenate([np.geomspace(tmin, tmax, ngrid), np.linspace(tmin, tmax, ngrid)]))
        vals = np.array([self.resid(theta, s, t, sp)[0] for t in grid])
        best = vals.min(); i = vals.argmin()
        a = grid[max(i-1, 0)]; b = grid[min(i+1, len(grid)-1)]
        r = so.minimize_scalar(lambda t: self.resid(theta, s, t, sp)[0], bounds=(a, b), method='bounded',
                               options={'xatol': 1e-12})
        best = min(best, r.fun)
        # t -> infinity limit with lambda free
        x = self.coef(theta, s); y = np.zeros(self.n); y[0] = self.V[sp, 0]  # P1 only
        lam = max(0, x @ y / (y @ y)); best = min(best, np.linalg.norm(x - lam * y))
        return best
