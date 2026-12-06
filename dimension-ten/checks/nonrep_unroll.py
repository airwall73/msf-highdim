from functools import lru_cache
from itertools import product
from math import comb
from noble_arb_tables import I,K,hi,lo
from noble_arb_tables import walks

def polyadd(q,r,sgn):
 return tuple((q[i] if i<len(q) else 0)+sgn*(r[i] if i<len(r) else 0) for i in range(max(len(q),len(r))))
def polymul(q,r):
 return tuple(sum(q[t]*r[i-t] for t in range(max(0,i+1-len(r)),min(i+1,len(q)))) for i in range(len(q)+len(r)-1))
@lru_cache(None)
def nb(n):
 if n==0:return (1,)
 if n==1:return (0,1)
 return polyadd((0,)+nb(n-1),nb(n-2),-20 if n==2 else -19)
def parts(n,m=None):
 if not n:yield ();return
 if m is None:m=n
 for j in range(min(n,m),0,-1):
  for t in parts(n-j,j):yield (j,)+t
@lru_cache(None)
def counts(m,lim=16):
 k=len(m);f={(n,s):0 for n in range(sum(m),lim+1) for s in range(n+1)}
 for r in product(*(range(t,lim+1) for t in m)):
  n=sum(r)
  if n>lim:continue
  q=(1,)
  for j in r:q=polymul(q,nb(j))
  for i,v in enumerate(q):f[n,i]+=v
 return {x:tuple(sum(f.get((n,i),0)*walks(10,i,x) for i in range(n+1)) for n in range(lim+1)) for v in range(lim+1) for x in parts(v)}

def direct(p,g,m,origin_only=False,open_only=False):
 m=tuple(m);k=len(m);M=sum(m);z=20*p
 def estimate(at,lim):
  N=lim+2 if at==0 else lim+1;r=N-M
  short=hi(*[sum(v*p**n for n,v in enumerate(coeff)) for x,coeff in counts(m,lim).items() if bool(x)==bool(at)])
  return short+z**N*sum(comb(r+k-j-1,k-j)*g**j*(I(10,j,N,()) if not at else K(10,j,N,(1,))) for j in range(1,k+1))
 at0=lambda at:lo(*(estimate(at,n) for n in (6,8,10,12)))
 if origin_only:return at0(0)
 if open_only:return at0(1)
 return hi(at0(0),at0(1))
