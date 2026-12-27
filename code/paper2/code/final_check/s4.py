import numpy as np
import os,sys
d=(sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','..','paper','data'))+os.sep
A=np.loadtxt(d+'hcp_dk82_struct.csv',delimiter=',')
print('edges',(np.triu(A,1)>0).sum(), 'sym',np.allclose(A,A.T), 'diag',np.abs(np.diag(A)).max(), 'neg',(A<0).sum())
for mode in ['log','exp']:
    W=np.where(A>0,np.exp(A),0.0) if mode=='exp' else A.copy()
    W=W/W.sum(1).mean(); L=np.diag(W.sum(1))-W; n=len(W)
    lam=[np.linalg.eigvalsh(np.delete(np.delete(L,k,0),k,1))[0] for k in range(n)]
    print(mode,'single lamD range',min(lam),max(lam))
    ev=np.linalg.eigvalsh(L); print(' mu',ev[:5], 'mult check', np.diff(ev[:6]))
