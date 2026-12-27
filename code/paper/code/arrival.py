"""Log-space solver for u_i' = gamma*sum_j w_ij (u_j-u_i) + f(u_i), seed chi0 at s.
Compares arrival times with the explicit law of Theorem 1."""
import numpy as np, math
from scipy.integrate import solve_ivp, quad
from collections import deque
METHOD='Radau'; MAXSTEP=1.0

def hop(W, s):
    n=len(W); d=[None]*n; d[s]=0; q=deque([s])
    while q:
        j=q.popleft()
        for i in range(n):
            if W[i][j]>0 and d[i] is None: d[i]=d[j]+1; q.append(i)
    return d

def pathweight(W, s, d):
    n=len(W); Wt=[0.0]*n; Wt[s]=1.0
    for k in range(1,max(x for x in d if x is not None)+1):
        for i in range(n):
            if d[i]==k: Wt[i]=sum(W[i][j]*Wt[j] for j in range(n) if d[j]==k-1)
    return Wt

def constants(f, fp0, chi0, theta):
    a=fp0
    # h(u) = (1/a) log u + int_0^u (1/f(v) - 1/(a v)) dv
    g=lambda v: 1.0/f(v)-1.0/(a*v)
    h=lambda u: math.log(u)/a + quad(g, 0, u, limit=200, epsabs=1e-13, epsrel=1e-12)[0]
    # U(t) solves U'=f(U), U(0)=chi0; A = int_0^inf e^{-a t} U dt
    sol=solve_ivp(lambda t,y:[f(y[0]), math.exp(-a*t)*y[0]], [0,80/a], [chi0,0.0], rtol=1e-12, atol=1e-14, method='DOP853')
    A=sol.y[1,-1]
    return h(theta), A

def cd(d): return float(d)**(d-2)/math.factorial(d-1)

def predict(d, Wm, L, a, hth, A):
    return (d/a)*L - ((d-1)/a)*math.log(L) - math.log(Wm)/a + hth - math.log(A)/a + ((d-1)/a)*math.log(a) - math.log(cd(d))/a

def predict_lin(d, Wm, L, a, chi0, theta):
    return (d/a)*L - (d/a)*math.log(L) + (math.log(theta*math.factorial(d)/(chi0*Wm)) - d*math.log(d/a))/a

def simulate(W, s, f, fp0, L, chi0, theta, t0=1e-5, linear=False):
    W=np.array(W,float); n=len(W); d=hop(W,s); Wt=pathweight(W,s,d)
    delta=W.sum(axis=1)
    F=(lambda u: fp0) if linear else (lambda u: (f(u)/u if u>1e-300 else fp0))
    reach=[i for i in range(n) if d[i] is not None]
    l0=np.full(n,-1e6)
    for i in reach:
        l0[i]= math.log(chi0) if i==s else math.log(chi0*Wt[i])+d[i]*(-L+math.log(t0))-math.lgamma(d[i]+1)
    def rhs(t,l):
        u=np.exp(np.minimum(l,50))
        D=np.minimum(l[None,:]-l[:,None]-L,700.0)
        c=(W*np.exp(D)).sum(axis=1)
        Fu=np.array([F(x) for x in u])
        return Fu-math.exp(-L)*delta+c
    tau={}
    T=(max(x for x in d if x is not None)+1.5)*L/fp0+50
    evs=[]
    for i in reach:
        if i==s: continue
        ev=(lambda i: (lambda t,l: l[i]-math.log(theta)))(i); ev.terminal=False; ev.direction=1; evs.append(ev)
    sol=solve_ivp(rhs,[t0,T],l0,method=METHOD,rtol=1e-11,atol=1e-9,max_step=MAXSTEP,events=evs)
    k=0
    for i in reach:
        if i==s: continue
        te=sol.t_events[k]; k+=1
        tau[i]=te[0] if len(te) else float('nan')
    return d,Wt,tau
