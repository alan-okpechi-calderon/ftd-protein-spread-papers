from mpmath import mp, mpf, log, factorial, exp
mp.dps=200
def times(a,N):
    xs=[];ts=[]
    for n in range(1,N+1):
        if n==1: x=a/(1+a)
        else: x=-sum(xs[m]*(-a*ts[m])**(n-1-m)/factorial(n-1-m) for m in range(n-1))
        xs.append(x); ts.append(-log(x))
    return ts
for L in [50,200,1000,5000]:
    a=exp(-mpf(L))
    ts=times(a,6)
    row=[]
    for n,t in enumerate(ts,1):
        c=mpf(n)**(n-2)/factorial(n-1)
        pred=n*L-(n-1)*log(L)-log(c)
        row.append(float(t-pred))
    print(L,[round(r,5) for r in row])
