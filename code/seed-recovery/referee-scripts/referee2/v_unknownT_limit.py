import numpy as np
import os as _os
src=open(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)),'scripts','check1.py')).read().split("W=two_hemi")[0]
exec(src)
W=two_hemi(mirror=False,pert=0.3); L=lap(W); n=L.shape[0]
Lp=np.linalg.pinv(L); s=0
best=min(np.linalg.norm(Lp[:,s]-(Lp[:,s]@Lp[:,j]/(Lp[:,j]@Lp[:,j]))*Lp[:,j]) for j in range(n) if j!=s)
print('min_j min_lambda ||L^+(e_s - lambda e_j)|| =',best)
