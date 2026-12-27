import numpy as np
from math import factorial, log
from scipy.integrate import solve_ivp
def logem1(t): return t+np.log1p(-np.exp(-t))
def run(L,D=5):
    lg=-L; lb=np.log(0.5)
    def le(lk,t):  # log of e^{-t} ptilde
        return lk-np.logaddexp(0.0, lk+logem1(t))
    def rhs(t,y):
        dy=np.zeros(D); prev=le(lb,t)
        for i in range(D):
            dy[i]=np.exp(lg+prev-y[i]); prev=le(y[i],t)
        return dy
    t0=1e-6
    y0=np.array([lb+i*(lg+np.log(t0))-np.log(factorial(i)) for i in range(1,D+1)])
    def mk(i):
        def e(t,y): return le(y[i],t)+t-np.log(0.5)
        e.direction=1; return e
    sol=solve_ivp(rhs,(t0,(D+1.5)*L),y0,method='Radau',rtol=1e-11,atol=1e-12,events=[mk(i) for i in range(D)])
    return [s[0] if len(s) else np.nan for s in sol.t_events]
A=log(2)
for L in [100,300,1000,3000]:
    ts=run(L); r=[]
    for d,t in enumerate(ts,1):
        c=d**(d-2)/factorial(d-1)
        r.append(round(t-(d*L-(d-1)*np.log(L)-np.log(A)-np.log(c)),4))
    print(L,r)
