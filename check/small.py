"""n = 6, p = 1/3 (m = 3, k = 2), t = 2. The optimal size law lives on sizes 1,2,6. For a reference law P (random vertices of
the laws with marginals 1/3, and the block law) one linear program gives the least E_Q f / E_P f over all monotone submodular f.
Claim: never below 1 - E U(L), attained at the block law. Controls: product law and another pairwise law fall below it.
(n = 4 is useless as a test: there m = 2, U is quadratic, and all pairwise laws give the same value.)"""
import numpy as np
from fractions import Fraction as Q
from math import comb
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
import sys; sys.path.insert(0,'.')
from oblivious import basis
n,m=6,3; N=1<<n; rng=np.random.default_rng(3)
G=[]
for S in range(N):
    for i in range(n):
        if not S>>i&1:
            r=np.zeros(N); r[S]=1; r[S|1<<i]=-1; G.append(r)
            for j in range(i+1,n):
                if not S>>j&1:
                    r=np.zeros(N); r[S]=1; r[S|1<<i|1<<j]=1; r[S|1<<i]=-1; r[S|1<<j]=-1; G.append(r)
G=csr_matrix(np.array(G)); U=[Q(comb(n-l,m),comb(n,m)) for l in range(n+1)]
pts,w=basis(n,Q(1,m),2); opt=dict(zip(pts,w)); print('optimal sizes',{a:str(b) for a,b in opt.items()})
other={0:None}
def law(d): return np.array([float(d.get(bin(S).count('1'),0))/comb(n,bin(S).count('1')) for S in range(N)])
binom={l:Q(comb(n,l)*2**(n-l),3**n) for l in range(n+1)}
# another law with the same two moments: sizes 0,3 and 2 ... solved exactly
from oblivious import solve
mom=[Q(1),Q(2),Q(n*(n-1),9)]
alt=dict(zip((0,2,3),solve([[Q(1)]*3,[Q(0),Q(2),Q(3)],[Q(0),Q(2),Q(6)]],mom))); assert min(alt.values())>=0
laws={'optimal':opt,'product':binom,'control sizes 0,2,3':alt}
inc=np.array([[1]+[S>>i&1 for i in range(n)] for S in range(N)],float).T; tgt=np.array([1]+[1/3]*n)
P=[np.array([1/3 if S in (3,12,48) else 0 for S in range(N)])]
for _ in range(150):
    r=linprog(rng.normal(size=N)*rng.choice([1,1,.1],size=N),A_eq=inc,b_eq=tgt,bounds=(0,None)); P.append(np.where(r.x>1e-9,r.x,0))
for name,d in laws.items():
    val=1-sum(d.get(l,0)*U[l] for l in range(n+1)); q=law(d)
    res=[linprog(q,A_ub=G,b_ub=np.zeros(G.shape[0]),A_eq=x[None,:],b_eq=[1],bounds=(0,None)).fun for x in P]
    print(name,'1-E U =',val,float(val),'least over all P %.9f'%min(res),'at the block law %.9f'%res[0],'P tried',len(res))
