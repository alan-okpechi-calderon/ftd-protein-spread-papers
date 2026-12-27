import numpy as np
from scipy.linalg import eigh
import os,sys
D=(sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','..','paper','data'))+os.sep
A=np.loadtxt(D+'hcp_dk82_struct.csv',delimiter=',');lab=open(D+'hcp_dk82_labels.csv').read().strip().split(',');n=82
hem=np.array([l[0] for l in lab])
for name,W in [('10^A',np.where(A>0,10.0**A,0)),('exp(A)-1',np.where(A>0,np.expm1(A),0)),('binary',(A>0)*1.0)]:
    W=W/W.sum(1).mean(); L=np.diag(W.sum(1))-W; mu,V=eigh(L); f=V[:,1]
    if f[lab.index('L_insula')]<0: f=-f
    mis=[lab[i] for i in range(n) if (f[i]>0)!=(hem[i]=='L')]
    print(name,'mu2,mu3',mu[1].round(4),mu[2].round(4),'ratio',(mu[2]/mu[1]).round(3),'misassigned',len(mis),mis[:15])
