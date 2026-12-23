import sympy as s
from math import comb, lcm


def bernstein(expr, variables):
    P=s.Poly(s.cancel(expr),*variables,domain=s.QQ)
    dims=P.degree_list()
    values=dict(P.clear_denoms(convert=True)[1].terms())
    for d in dims:
        v={}
        factor=lcm(*(comb(d,j) for j in range(d+1)))
        for (j,*ix),coef in values.items():
            for i in range(j,d+1):
                key=(*ix,i)
                v[key]=v.get(key,0)+int(coef)*comb(i,j)*(factor//comb(d,j))
        values=v
    return min(values.values()),dims


q,a,r=s.symbols('q a r')
b,d,w,H=1-2*q,1-q,q*(1-q),1+a*r
g=s.Rational(7,10)
F=1+2*g*b*r*(1-r)
R=1+2*g*b*(1-r)**2
D=w*H*4*g*r*(1-r)
y=q*H*(r-r*r/5)
for m,lo in [(1,0), (1+s.Rational(9,8)*(a-s.Rational(1,4)),1)]:
    J=m*d*r-y
    deriv=b*H*F**2-R*J+D*F
    base=(w*(m*(1+r*H)-H**2*F)+b*H*y-m*d*b*a*r*r/2)*F**2+R*J**2/2-D*F*J
    for expr in [deriv+r*F**2/5,base-r*r*F**2/10]:
        low,degrees=bernstein(expr.subs({q:q/2,a:(a+lo)/4}),(q,r,a))
        print(lo,degrees,low)
        assert low>=0
