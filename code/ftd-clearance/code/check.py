import numpy as np, scipy.linalg as sl
from scipy.integrate import solve_ivp
rng = np.random.default_rng(1)
def graph(n=83, p=0.15):
    # modular, lognormal weights, connected
    while True:
        blocks = rng.integers(0,4,n)
        P = np.where(blocks[:,None]==blocks[None,:], 2.5*p, 0.4*p)
        M = rng.random((n,n)) < P; M = np.triu(M,1); M = M|M.T
        W = M*rng.lognormal(0,1,(n,n)); W = np.triu(W,1); W = W+W.T
        L = np.diag(W.sum(1))-W
        if np.sort(np.linalg.eigvalsh(L))[1] > 1e-8: return W, L
smax = lambda M: np.linalg.eigvalsh(M).max()
fails = []
for trial in range(40):
    n = int(rng.integers(10,84)); W,L = graph(n); rho = rng.lognormal(-2,1)
    r = rng.normal(0,1,n); b = rng.uniform(0.5,2,n)
    A = -rho*L+np.diag(r); ev, V = np.linalg.eigh(A); l0 = ev[-1]; phi = np.abs(V[:,-1])
    # T4 bounds
    rbar = r.mean(); sig = np.linalg.norm(r-rbar)/np.sqrt(n); lam2 = np.sort(np.linalg.eigvalsh(L))[1]
    g = rho*lam2-(r.max()-rbar); ub = rbar+(np.sqrt(g*g+4*sig**2)-g)/2
    v = (r-rbar)/np.linalg.norm(r-rbar); h = rbar - v@np.diag(r)@v + rho*v@L@v; lb = rbar+(np.sqrt(h*h+4*sig**2)-h)/2
    if not (lb-1e-9 <= l0 <= ub+1e-9 and l0 <= r.max()+1e-12): fails.append(('T4',trial,lb,l0,ub))
    # T3 targeted: random S
    k = int(rng.integers(1,n)); S = np.sort(rng.choice(n,k,replace=False)); N = np.setdiff1d(np.arange(n),S)
    muN = smax(A[np.ix_(N,N)])
    if muN < 0 and l0 > 0:
        Ms = A[np.ix_(S,S)] + rho**2*W[np.ix_(S,N)]@np.linalg.solve(-A[np.ix_(N,N)], W[np.ix_(N,S)])
        globals()['nfeas']=globals().get('nfeas',0)+1
        th = max(0,smax(Ms)); d1 = np.zeros(n); d1[S]=1
        if abs(smax(A-th*np.diag(d1)))>1e-8: fails.append(('T3exact',trial,smax(A-th*np.diag(d1))))
        if smax(A-(th-1e-6)*np.diag(d1)) <= 0 and th>1e-6: fails.append(('T3min',trial))
        lo = l0/np.sum(phi[S]**2); up = max(0, smax(A[np.ix_(S,S)])+rho**2*np.linalg.norm(W[np.ix_(S,N)],2)**2/abs(muN))
        if not (lo-1e-8 <= th <= up+1e-8): fails.append(('T3bnd',trial,lo,th,up))
    elif l0>0:
        d1 = np.zeros(n); d1[S]=1
        if smax(A-1e8*np.diag(d1)) <= 0: fails.append(('T3inf',trial))
        if not smax(A-1e3*np.diag(d1)) > muN: fails.append(('T3gt',trial))
        ninf = globals().get('ninf',0)+1; globals()['ninf']=ninf
    # T1/T5 dynamics
    f = lambda t,q: A@q - b*q*q
    q0 = rng.random(n)*(rng.random(n)<0.1); q0[rng.integers(n)] = 0.5
    sol = solve_ivp(f,(0,4000),q0,rtol=1e-9,atol=1e-12,method='LSODA')
    qT = sol.y[:,-1]
    if l0 < -1e-3 and np.linalg.norm(qT)>1e-6: fails.append(('T1ext',trial,l0,np.linalg.norm(qT)))
    if l0 > 1e-3:
        # equilibrium check from different seed
        q1 = np.zeros(n); q1[rng.integers(n)] = 1e-3
        s2 = solve_ivp(f,(0,4000),q1,rtol=1e-9,atol=1e-12,method='LSODA').y[:,-1]
        if np.linalg.norm(qT-s2)>1e-5*max(1,np.linalg.norm(qT)) or qT.min()<=0: fails.append(('T1uniq',trial,np.linalg.norm(qT-s2)))
        # T5: near threshold
        for eps in [1e-2*abs(l0),1e-3*abs(l0)]:
            d = l0-eps; fd = lambda t,q: (A-d*np.eye(n))@q - b*q*q
            pred = eps/np.sum(b*phi**3)*phi
            qs = solve_ivp(fd,(0,40/eps),pred*1.3,rtol=1e-11,atol=1e-14,method='LSODA').y[:,-1]
            rel = np.linalg.norm(qs-pred)/np.linalg.norm(pred)
            if trial<6: print('T5', trial, f'eps={eps:.2e} rel err {rel:.2e}')
# heterodimer
for trial in range(25):
    n = int(rng.integers(8,40)); W,L = graph(n); rho = rng.lognormal(-2,1); rp = rng.lognormal(-2,1)
    k0,k1,k2 = rng.uniform(.5,2,n),rng.uniform(.5,2,n),rng.uniform(.5,2,n)
    B = rp*L+np.diag(k1); ps = np.linalg.solve(B,k0)
    k3base = k2*ps
    for target in [-0.3, 0.0, 0.3]:
        # choose k3 = k3base*u so lambda_H hits target via uniform shift c
        u = rng.uniform(0.7,1.3,n); AH0 = -rho*L+np.diag(k2*ps - k3base*u)
        c = smax(AH0) - target; k3 = k3base*u + c
        if k3.min() <= 0: continue
        AH = -rho*L+np.diag(k2*ps-k3); lH = smax(AH)
        def fh(t,y):
            p,q = y[:n],y[n:]
            return np.r_[-rp*L@p+k0-k1*p-k2*p*q, -rho*L@q-k3*q+k2*p*q]
        y0 = np.r_[rng.uniform(0,3,n), np.where(rng.random(n)<0.2, rng.uniform(0,1,n),0)+np.eye(n)[0]*0.2]
        T = 20000 if abs(target)<1e-12 else 3000
        sol = solve_ivp(fh,(0,T),y0,rtol=1e-9,atol=1e-12,method='LSODA'); y = sol.y[:,-1]; q = y[n:]
        if target<0 and np.linalg.norm(q)>1e-6: fails.append(('H-ext',trial,lH,np.linalg.norm(q)))
        if target==0.0 and np.linalg.norm(q)>5e-2: fails.append(('H-crit',trial,lH,np.linalg.norm(q)))
        if target>0:
            from scipy.optimize import fsolve
            ys = fsolve(lambda yy: fh(0,yy), y, xtol=1e-14)
            J = np.zeros((2*n,2*n)); h=1e-7
            for k in range(2*n):
                e=np.zeros(2*n); e[k]=h; J[:,k]=(fh(0,ys+e)-fh(0,ys-e))/(2*h)
            res=np.linalg.norm(fh(0,ys)); mre=np.linalg.eigvals(J).real.max()
            print('Hpers',trial,f'resid={res:.1e} minq={ys[n:].min():.2e} maxReJ={mre:.2e} |y(T)-y*|={np.linalg.norm(y-ys):.1e}')
            if ys[n:].min()<=0 or res>1e-9 or mre>=0: fails.append(('H-pers',trial,lH,ys[n:].min(),res,mre))
        if trial<3: print('H',trial,f'lamH={lH:+.3f} |q(T)|={np.linalg.norm(q):.3e} minq={q.min():.3e}')
print('feasible T3 cases', globals().get('nfeas'), 'infeasible', globals().get('ninf'))
print('FAILS:', fails)
