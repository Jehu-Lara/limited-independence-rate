"""Laws that do not depend on the function, equal marginals p = 1/m, n = m*k.
min E U(L) over size laws L with the first t moments of Bin(n,p), where U(l) = C(n-m,l)/C(n,l).
Optimal bases: s pairs of adjacent sizes (t = 2s-1), and the size n in addition (t = 2s).
A basis is accepted only if all weights, computed with exact fractions, are nonnegative; by complete
monotonicity of U it is then optimal. Prints the gain divided by its predicted size."""
import sys, itertools, math
from fractions import Fraction as Q
import mpmath as mp
mp.mp.dps = 60
NOD = {1:[0.0], 2:[-1.0,1.0], 3:[-math.sqrt(3),0.0,math.sqrt(3)]}
def solve(A,b):
    n=len(A); M=[r[:]+[x] for r,x in zip(A,b)]
    for c in range(n):
        p=next(r for r in range(c,n) if M[r][c]!=0); M[c],M[p]=M[p],M[c]
        d=M[c][c]; M[c]=[x/d for x in M[c]]
        for r in range(n):
            if r!=c and M[r][c]!=0:
                f=M[r][c]; M[r]=[x-f*y for x,y in zip(M[r],M[c])]
    return [r[-1] for r in M]
def basis(n,p,t):
    s=(t+1)//2; lam=float(n*p); W=5 if s<3 else 4
    base=[math.floor(lam+x*math.sqrt(lam)) for x in NOD[s]]
    mom=[Q(1)]
    for j in range(t): mom.append(mom[-1]*(n-j)*p)
    for sh in sorted(itertools.product(range(-W,W+1),repeat=s),key=lambda v:sum(map(abs,v))):
        a=[b+d for b,d in zip(base,sh)]
        if a[0]<0 or any(a[i]+1>=a[i+1] for i in range(s-1)) or a[-1]+1>=n: continue
        pts=[x for c in a for x in (c,c+1)]+([n] if t%2==0 else [])
        A=[[Q(math.perm(x,j)) for x in pts] for j in range(t+1)]
        w=solve(A,mom)
        if min(w)>=0: return pts,w
    return None
def U(n,m,l):
    if l>n-m: return mp.mpf(0)
    return mp.binomial(n-l,m)/mp.binomial(n,m) if n<400 else mp.exp(mp.loggamma(n-l+1)-mp.loggamma(n-m-l+1)-mp.loggamma(n+1)+mp.loggamma(n-m+1))
def gain(n,m,t):
    pts,w=basis(n,Q(1,m),t)
    e=sum(mp.mpf(x.numerator)/x.denominator*U(n,m,l) for x,l in zip(w,pts))
    return pts,1-e-(1-1/mp.e), (1-mp.mpf(1)/m)**m-e
def K(s): return mp.mpf(s+1)/(2*s*mp.e)*(mp.mpf(2*s*math.factorial(s))/math.factorial(2*s))**(mp.mpf(1)/(s+1))
if __name__=='__main__':
    print('K_s',[mp.nstr(K(s),6) for s in (1,2,3,4)])
    for t in (2,3,4,5,6):
        s=(t+1)//2; a=mp.mpf(math.factorial(s))/math.factorial(2*s)
        print('t',t)
        for k in ((9,100,1000,10000,100000) if s<3 else (100,1000,10000,100000)):
            m=max(2*s+1,round(float(k**s/(2*s*a))))        # the balance p = 2 s a k^(-s)
            n=m*k; pts,g,d=gain(n,m,t)
            print('  k=%d m=%d sizes %s  excess %.8f  size part/(a/(e k^s)) = %s   total*n^(s/(s+1))/K = %s'%(k,m,pts if len(str(pts))<60 else '...',float(g),mp.nstr(d*mp.e*mp.mpf(k)**s/a,6),mp.nstr(g*mp.mpf(n)**(mp.mpf(s)/(s+1))/K(s),6)))
