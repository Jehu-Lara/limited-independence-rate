"""Section 8, t = 2: are two adjacent sizes and n always optimal? Exact fractions, all bases of three sizes.
Expected: no failure if 1/p is an integer that divides n; failures for other p, the first at n = 3, p = 2/3."""
from fractions import Fraction as F
from itertools import combinations
def U(n,p):
    u=[F(1)]
    for l in range(n):u.append(max(F(0),1-1/(p*(n-l)))*u[-1])
    return u
def bases(n,p):
    u=U(n,p);m1=n*p;m2=n*(n-1)*p*p
    for a,b,c in combinations(range(n+1),3):
        # weights with total mass 1, mean m1 and E L(L-1) = m2 (Lagrange)
        M2=m2+m1
        w=lambda x,y,z:(M2-(y+z)*m1+y*z)/F((x-y)*(x-z))
        q=(w(a,b,c),w(b,a,c),w(c,a,b))
        if min(q)>=0:yield sum(k*u[i] for k,i in zip(q,(a,b,c))),(a,b,c),q
print('n=3 p=2/3',[(str(v),s) for v,s,_ in bases(3,F(2,3))])
outside=inside=bad=0;first=None
for n in range(3,13):
    for d in range(2,13):
        for k in range(1,d):
            p=F(k,d)
            if p.denominator!=d:continue
            L=list(bases(n,p));m=min(v for v,_,_ in L);adj=[v for v,(a,b,c),_ in L if b==a+1 and c==n];ok=bool(adj) and min(adj)==m
            if k==1 and n%d==0:inside+=1;bad+=not ok
            else:
                if not ok:outside+=1;first=first or (n,str(p),str(m),str(min(adj)) if adj else None)
print('1/p an integer that divides n:',inside,'cases, failures',bad);print('other p: failures',outside,'first',first)
assert bad==0 and outside>0
