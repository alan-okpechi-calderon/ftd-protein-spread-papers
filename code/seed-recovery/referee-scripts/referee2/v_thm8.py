import numpy as np
rng=np.random.default_rng(11)
def randgraph(n,p):
    while True:
        W=np.triu((rng.random((n,n))<p)*rng.uniform(0.1,2,(n,n)),1); W=W+W.T
        L=np.diag(W.sum(1))-W
        if np.linalg.eigvalsh(L)[1]>1e-8: return L
def projs(L,tol=1e-8):
    mu,Phi=np.linalg.eigh(L); groups=[]; 
    i=0
    while i<len(mu):
        j=i
        while j+1<len(mu) and mu[j+1]-mu[i]<tol: j+=1
        groups.append((mu[i:j+1].mean(),Phi[:,i:j+1]@Phi[:,i:j+1].T)); i=j+1
    return groups
# (b1)/(b2) random graphs, random O
fails_b1=0; fails_b2=0; tested=0
for trial in range(200):
    n=int(rng.integers(4,12)); L=randgraph(n,0.4); gr=projs(L); r=len(gr)
    m=int(rng.integers(1,n)); O=rng.choice(n,m,replace=False); C=np.eye(n)[O]
    CP=[C@P for _,P in gr]
    sep=all(any(np.linalg.norm(CPk[:,s]-CPk[:,t])>1e-9 for CPk in CP) for s in range(n) for t in range(n) if s<t)
    if not sep: continue
    tested+=1
    # b1: r snapshots recover c*CP_k e_s
    th=np.sort(rng.uniform(0.05,2,r))[::-1]; s=int(rng.integers(n)); c=float(rng.uniform(0.5,2))
    V=np.array([[np.exp(-t*m_) for m_,_ in gr] for t in th])
    Y=np.array([sum(np.exp(-t*m_)*c*(C@P)[:,s] for m_,P in gr) for t in th])
    X=np.linalg.solve(V,Y)
    chat=X[0].mean()*n
    if abs(chat-c)>1e-5*c: fails_b1+=1
    # b2: two random ages -> check no other seed positively proportional
    t1,t2=rng.uniform(0.05,3,2)
    def w(j): 
        K1=sum(np.exp(-t1*m_)*P for m_,P in gr); K2=sum(np.exp(-t2*m_)*P for m_,P in gr)
        return np.concatenate([(C@K1)[:,j],(C@K2)[:,j]])
    for a in range(n):
        for b in range(a+1,n):
            wa,wb=w(a),w(b); res=np.linalg.norm(wa-(wa@wb/(wb@wb))*wb)/np.linalg.norm(wa)
            if res<1e-10: fails_b2+=1
print('source-separating cases tested',tested,'b1 failures',fails_b1,'b2 failures',fails_b2)
# (c) one region one snapshot trivially; (d): symmetric graph, measure axis region
# build mirror graph with an axis node
m=5; A=np.triu((rng.random((m,m))<0.6)*rng.uniform(0.1,1,(m,m)),1); A=A+A.T
n=2*m+1; W=np.zeros((n,n)); W[:m,:m]=A; W[m:2*m,m:2*m]=A
for i in range(m): W[i,2*m]=W[2*m,i]=W[i+m,2*m]=W[2*m,i+m]=rng.uniform(0.2,1)
L=np.diag(W.sum(1))-W; gr=projs(L); C=np.eye(n)[[2*m]]
print('(d) max |C P_k (e_s - e_pi(s))| over s,k:',max(abs(C@P@(np.eye(n)[i]-np.eye(n)[i+m])).max() for _,P in gr for i in range(m)))
