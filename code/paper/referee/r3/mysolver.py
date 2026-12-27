"""Referee r3: independent solver for u_i' = gamma*sum_j w_ij (u_j - u_i) + f(u_i).
Convention: w[i,j] = rate from j into i.  Multi-seed with individual chi_s.
Variables: l_i = log u_i (reachable nodes only).  Integrator: scipy LSODA/BDF (not Radau),
start at t0 from the leading chain term, arrival times by brentq on dense output (not event detection).
Prediction of Theorem 1/2 coded from the paper's formulas, with A_s and h computed independently."""
import numpy as np, math
from scipy.integrate import solve_ivp, quad
from scipy.optimize import brentq
from scipy.special import logsumexp


def hops(w, S):
    n = len(w); d = np.full(n, -1); d[list(S)] = 0; frontier = list(S); k = 0
    while frontier:
        k += 1; new = []
        for i in range(n):
            if d[i] < 0 and any(w[i, j] > 0 for j in frontier):
                d[i] = k; new.append(i)
        frontier = new
    return d


def chain_weight(w, S, seedval, d):
    """sum over shortest chains of seedval[s]*prod w ; seedval dict s->value"""
    n = len(w); P = np.zeros(n)
    for s in S: P[s] = seedval[s]
    for k in range(1, d.max() + 1):
        for i in np.where(d == k)[0]:
            P[i] = sum(w[i, j] * P[j] for j in np.where(d == k - 1)[0])
    return P


def A_amp(f, a, chi):
    # A = int_0^inf e^{-a t} U(t) dt, U'=f(U), U(0)=chi.  Change variable t -> U: dt = dU/f(U)
    # A = int_chi^1 e^{-a t(U)} U / f(U) dU with t(U)=int_chi^U dv/f(v).  Do it by ODE in t instead (robust).
    sol = solve_ivp(lambda t, y: [f(y[0]), math.exp(-a * t) * y[0]], [0, 60 / a + 60], [chi, 0.0],
                    method='LSODA', rtol=1e-12, atol=1e-15)
    return sol.y[1, -1]


def h_of(f, a, th):
    # h(theta) = (1/a)log theta + int_0^theta (1/f - 1/(a v)) dv ; split near 0 for accuracy
    g = lambda v: 1.0 / f(v) - 1.0 / (a * v)
    val = quad(g, 0, th * 1e-3, limit=200, epsabs=1e-15)[0] + quad(g, th * 1e-3, th, limit=200, epsabs=1e-15)[0]
    return math.log(th) / a + val


def cd(d): d = int(d); return float(d) ** (d - 2) / math.factorial(d - 1)


def thm1(d, Wcal, L, a, hth):
    return (d / a) * L - ((d - 1) / a) * math.log(L) - math.log(Wcal) / a + hth + ((d - 1) / a) * math.log(a) - math.log(cd(d)) / a


def thm2(d, Wchi, L, a, th):
    return (d / a) * L - (d / a) * math.log(L) - (d / a) * math.log(d / a) + math.log(th * math.factorial(d) / Wchi) / a


def simulate(w, chi, f_over_u, a, L, th, t0=1e-4, method='BDF', rtol=1e-11, atol=1e-10, linear=False, tmax=None):
    """chi: dict seed->chi. f_over_u(u): f(u)/u. returns dict node->tau, d"""
    w = np.asarray(w, float); n = len(w); S = list(chi); d = hops(w, S)
    R = np.where(d >= 0)[0]; m = len(R); wr = w[np.ix_(R, R)]; dr = d[R]
    delta = w[R].sum(axis=1)                       # full in-degree (unreachable nodes contribute delta but not input)
    Wchi = chain_weight(w, S, chi, d)[R]
    l0 = np.empty(m)
    for k, i in enumerate(R):
        if dr[k] == 0: l0[k] = math.log(chi[i])
        else: l0[k] = math.log(Wchi[k]) + dr[k] * (-L + math.log(t0)) - math.lgamma(dr[k] + 1) + a * t0
    logw = np.where(wr > 0, np.log(np.where(wr > 0, wr, 1.0)), -np.inf)
    g = math.exp(-L)

    def rhs(t, l):
        # input term gamma*sum_j w_ij e^{l_j - l_i} computed as exp(logsumexp(logw_ij + l_j) - L - l_i)
        M = logw + l[None, :]
        lse = logsumexp(M, axis=1)
        inp = np.exp(np.minimum(lse - L - l, 700.0))
        if linear: react = np.full(m, a)
        else:
            u = np.exp(np.minimum(l, 0.0))
            react = np.array([f_over_u(x) for x in u])
        return react + inp - g * delta

    if tmax is None: tmax = (dr.max() + 2) * L / a + 60 / a
    for meth in [method, 'Radau', 'BDF']:
        sol = solve_ivp(rhs, [t0, tmax], l0, method=meth, rtol=rtol, atol=atol, dense_output=True)
        if sol.success and np.all(np.isfinite(sol.y)): break
    else: raise RuntimeError(sol.message)
    sol.used = meth
    lt = math.log(th); tau = {}
    ts = sol.t
    for k, i in enumerate(R):
        if dr[k] == 0: continue
        y = sol.y[k] - lt
        idx = np.where((y[:-1] < 0) & (y[1:] >= 0))[0]
        if len(idx) == 0: tau[i] = float('nan'); continue
        j = idx[0]
        tau[i] = brentq(lambda t: sol.sol(t)[k] - lt, ts[j], ts[j + 1], xtol=1e-13)
    return tau, d, sol
