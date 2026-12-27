# q_1 = 1 on [0,1); q_k(s) = int_0^{min(s,k-1)} q_{k-1}; c_k = q_k(k-1). Check c_k = k^{k-2}/(k-1)!
import sympy as sp
s=sp.symbols('s',nonnegative=True)
q=sp.Piecewise((1, s<1),(0,True))
prev=[(sp.Integer(0),sp.Integer(1),sp.Integer(1))]  # pieces (a,b,expr) on [a,b)
pieces=prev
for k in range(2,10):
    # q_k(s)=int_0^{min(s,k-1)} q_{k-1}; q_{k-1} pieces cover [0,k-1)
    new=[]; acc=sp.Integer(0)
    for (a,b,e) in pieces:
        new.append((a,b,sp.expand(acc+sp.integrate(e,(s,a,s)))))
        acc=acc+sp.integrate(e,(s,a,b))
    new.append((sp.Integer(k-1),sp.Integer(k),acc))
    pieces=new
    ck=acc
    print(k, ck, sp.Integer(k)**(k-2)/sp.factorial(k-1), ck==sp.Integer(k)**(k-2)/sp.factorial(k-1))
