from math import comb
from fractions import Fraction as F
from sympy.polys.rings import ring
from sympy import QQ

R, r = ring('r', QQ)
L = 64
N = 128
end = F(4,5)
ell_ratio = sum(r**j/QQ(j+1) for j in range(12))

def exact(n, tau_ratio):
    x = QQ(1,n-1)
    c = x/2
    A = (1+x)/2
    beta = 1-c
    t = (2-c)/3
    tau = r*tau_ratio
    M0 = A*r**2+2*x*tau+x**2*tau_ratio**2
    value = R.one
    y = QQ(1)
    for l in range(2,n+1,2):
        D = (l*(n-l+1)-2*l*(n-l)*r+(n-l)*(l+1)*r**2)*x/2
        V = (n-l)*x**2*(tau*(l-(l+1)*r)**2+tau**2*QQ((l+1)**2,2*(n-l-1)))
        if l==2:
            value += beta/(1+c)*((1-D)*(1-t*D)+t*(V+M0))
        else:
            y *= QQ((l-1)*(n-l+2),l*(n-l+1))
            value += y*r**(l-2)*(2-2*beta*D+beta*t*(D**2+V))/(1+c)
    return ell_ratio**2*(1-QQ(3,4)*c**2*r**2)-value

def uniform(tau_ratio):
    x = QQ(1,N-1)
    c = x/2
    A = (1+x)/2
    t = (2-c)/3
    tau = r*tau_ratio
    M0 = A*r**2+2*x*tau+x**2*tau_ratio**2
    value = R.one
    y = QQ(1)
    for l in range(2,L,2):
        D = (l*(1-r)**2+r**2)/QQ(2)
        low = D-x*l*(l-2)*(1-r)**2/QQ(2)
        high = D+x*l*r
        V = x*tau*(l-(l+1)*r)**2+x**2*tau**2*(l+1)**2
        if l==2:
            value += (1-D)*(1-t*D)+QQ(2,3)*(V+M0)
        else:
            y *= QQ((l-1)*(N-l+2),l*(N-l+1))
            value += y*r**(l-2)*(2-2*(1-c)*low+QQ(2,3)*(high**2+V))
    value += 14*L**2*r**(L-2)
    return ell_ratio**2*(1-QQ(3,4)*c**2*r**2)-value

def verify(poly,a,b):
    # 清除分母，使用整数计算变换后的系数
    d = poly.degree()
    _, p = poly.clear_denoms()
    assert all(int(v)==v for v in p.values())
    left, right, den = a.numerator*b.denominator,b.numerator*a.denominator,a.denominator*b.denominator
    coefs = [int(p.get((d,),0))]
    for j in range(d-1,-1,-1):
        v = int(p.get((j,),0))*den**(d-j)
        coefs = [v*comb(d-j,i)+left*h+right*g for i,(h,g) in enumerate(zip(coefs+[0],[0]+coefs))]
    assert min(coefs)>=0 and coefs[1]>0 and coefs[-1]>0, (a,b, [i for i,v in enumerate(coefs) if v<0])
    assert coefs[0]>0 or a==0
    return d+1

if __name__=='__main__':
    count = 0
    var_gap = (1-r**2)*ell_ratio**2*(1-r**2/QQ(48))-1-r**2*(1-r**2)
    count += verify(var_gap,F(0),end)
    for n in range(4,N+1,2):
        for a,b,tau in [(F(0),F(1,3),2*r),(F(1,3),end,1-r)]:
            poly = exact(n,tau) if n<N else uniform(tau)
            count += verify(poly,a,b)
    assert count==8459
    print('coefficients', count)
