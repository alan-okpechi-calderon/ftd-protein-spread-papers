# Theorem 3(c),(d); Theorem 4(a),(b1),(b2) on random graphs
import numpy as np, sys
import os as _os; sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
from lib import *
rng = np.random.default_rng(1)
viol = {'3c_lo':0,'3c_hi':0,'3d_lo':0,'3d_hi':0,'4a_lo':0,'4a_hi':0,'4b1':0,'4b1_tight':0,'4b2':0}
cnt = {k:0 for k in viol}
ratios_b2 = []; ratios_b1 = []; b1_slack=[]
for trial in range(150):
    n = int(rng.integers(5, 13)); net = Net(rand_graph(n, 0.45, rng))
    if len(net.groups[1][1].T) != 1: continue
    mu = net.mu; phi2 = net.groups[1][1][:, 0]
    for th in [0.1, 0.5, 1.0, 2.0, 4.0]:
        s, sp = rng.choice(n, 2, replace=False)
        d = net.d(th, s, sp); dl = net.delta(th, s, sp)
        lo = d / np.sqrt(1 + (n-1)*np.exp(-2*th*mu[1]))
        cnt['3c_lo']+=1; viol['3c_lo'] += dl < lo*(1-1e-9)
        cnt['3c_hi']+=1; viol['3c_hi'] += dl > d*(1+1e-9)
        diff = np.zeros(n); diff[s]=1; diff[sp]=-1
        ks = [k for k in range(1,len(mu)) if np.linalg.norm(net.Pk(k)@diff) > 1e-9][0]
        cnt['3d_lo']+=1; viol['3d_lo'] += d < np.exp(-th*mu[ks])*np.linalg.norm(net.Pk(ks)@diff)*(1-1e-9)
        cnt['3d_hi']+=1; viol['3d_hi'] += d > np.sqrt(2)*np.exp(-th*mu[ks])*(1+1e-9)
        D = net.D(th, s, sp)
        if phi2[s]*phi2[sp] <= 0 and abs(phi2[s])>1e-12:
            Dr = net.D(th, s, sp, realt=True)
            mid = np.sqrt(sum(np.exp(-2*th*mu[k])*np.linalg.norm(net.Pk(k)[:,s])**2 for k in range(1,len(mu))))
            cnt['4a_lo']+=1; viol['4a_lo'] += min(D,Dr) < abs(phi2[s])*np.exp(-th*mu[1])*(1-1e-7)
            cnt['4a_hi']+=1; viol['4a_hi'] += D > mid*(1+1e-7)
        elif phi2[s]*phi2[sp] > 0:
            g = mu[2]/mu[1]; rho = phi2[s]/phi2[sp]
            R = net.Pk(2)[:,s] - rho**g*net.Pk(2)[:,sp]
            if th > max(0, np.log(rho)/mu[1]):
                Cp = 1+max(rho**g, rho**(mu[-1]/mu[1]))
                cnt['4b1']+=1; viol['4b1'] += D > Cp*np.exp(-th*mu[2])*(1+1e-7)
                cnt['4b1_tight']+=1; viol['4b1_tight'] += D > (1+rho**g)*np.exp(-th*mu[2])*(1+1e-7)
                b1_slack.append(Cp/(1+rho**g))
            Lg = g*3**g
            th0 = np.log(max(1, np.sqrt(n)/2*(1+rho**g), (1+rho**g)/(2*abs(phi2[s])), Lg*rho**g/2*(np.sqrt(n)+1/abs(phi2[s]))))/(mu[2]-mu[1])
            for thh in [th0, th0+1, th0+3]:
                if thh*mu[2] > 30: continue
                Dh = net.D(thh, s, sp, realt=True)
                cnt['4b2']+=1; viol['4b2'] += Dh < 0.25*np.linalg.norm(R)*np.exp(-thh*mu[2])*(1-1e-6)
                ratios_b2.append(Dh/(np.linalg.norm(R)*np.exp(-thh*mu[2])))
print('violations / tests:', {k:(viol[k],cnt[k]) for k in viol})
print('4b2: min D/(|R| e^{-th mu3}) =', min(ratios_b2) if ratios_b2 else None, ' (claimed >= 0.25)')
print('4b1: max C+ / (1+rho^gamma) =', max(b1_slack))
