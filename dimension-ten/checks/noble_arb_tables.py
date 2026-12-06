from functools import lru_cache
from collections import Counter
from itertools import combinations,product,permutations
from pathlib import Path
import sys,json
from ast import literal_eval
sys.path.insert(0,str(Path(__file__).with_name('arithdeps')))
from flint import arb,arb_mat,ctx
def inx(v):
 return tuple(j for j,k in reversed(list(enumerate(v,1))) for _ in range(int(k)))
def shifts(d,x,jump):
 c=list(x)+[0]*(d-len(x)); totals=Counter()
 for j in range(d):
  for q in [-jump,jump]:
   y=c.copy();y[j]+=q;totals[tuple(sorted((abs(t) for t in y if t),reverse=True))]+=1
 return totals
@lru_cache(None)
def walks(d,t,x):
 if not t:return int(not x)
 if sum(x)>t or (t-sum(x))%2:return 0
 return sum(m*walks(d,t-1,y) for y,m in shifts(d,x,1).items())
ctx.prec=180
G={literal_eval(k):arb(v) for k,v in json.loads(Path(__file__).with_name('srw_arb_balls.json').read_text()).items()}
def lo(*v): return _extrema('min',v)
def hi(*v): return _extrema('max',v)
def _extrema(name,v):
 z=arb(v[0])
 for w in v[1:]: z=getattr(z,name)(w)
 return z
@lru_cache(None)
def I(d,n,t,x):
 if not n:return arb(walks(d,t,x))/(2*d)**t
 if not t:return G[d,n,x]
 return I(d,n,t-1,x)-I(d,n-1,t-1,x)
@lru_cache(None)
def L(d,n,x):
 v=list(x)+[0]*(d-len(x));total=Counter()
 for perm in set(permutations(x)):
  for cs in combinations(range(d),len(x)):
   for ss in product([-1,1],repeat=len(x)):
    z=v.copy()
    for i,k in enumerate(cs):z[k]+=ss[i]*perm[i]
    total[tuple(sorted((abs(c) for c in z if c),reverse=True))]+=1
 return sum(I(d,n,0,y)*m for y,m in total.items())/sum(total.values())
@lru_cache(None)
def otherL(d,n):
 scale=2*d*(d-1);m=hi(I(d,n,0,(1,1)),I(d,n,0,(2,)))
 return hi(L(d,n,(2,)),I(d,n,0,())/scale+(1-arb(1)/scale)*m)
@lru_cache(None)
def K(d,n,t,x):
 if not x:return I(d,n,t,()) if not t%2 else (I(d,n,t-1,())*I(d,n,t+1,())).sqrt()
 if x==(1,): return hi(K(d,n,t+1,()),(I(d,n,2*t,())*otherL(d,n)).sqrt())
 if not t and x in [(2,),(1,1)] and n:
  return K(d,n-1,0,x)+(I(d,n-1,2,())*L(d,n-1,x)).sqrt()+(I(d,n,4,())*L(d,n,x)).sqrt()
 if t>10: return (I(d,n,18,())*L(d,n,x)).sqrt()
 return (I(d,n,2*t,())*L(d,n,x)).sqrt()
@lru_cache(None)
def AK(d,n,t,x):
 if x==(1,) or not x:return K(d,n,t,x)
 return (I(d,n,2*t,())*L(d,n,x)).sqrt()
@lru_cache(None)
def T(d,n,t,x):return K(d,n,t+1,x)+lo(4*K(d,n,t,x)/d,2*K(d,n+1,t,x)/d) if n<4 else K(d,n,t+1,x)+4*K(d,n,t,x)/d
@lru_cache(None)
def V(d,n,t):return ((1+arb(1)/(2*d))*I(d,n,t,())-2*I(d,n,t,(2,))+arb(d-1)/d*I(d,n,t,(2,2))+I(d,n,t,(4,))/(2*d))/(2*d)**2
@lru_cache(None)
def U(d,n,t,x):
 if not x:return K(d,n,t,x)/d if t%2 else (I(d,n,t,())-I(d,n,t,(2,)))/(2*d)
 a=(V(d,n,2*t)*L(d,n,x)).sqrt()
 return lo(a,U(d,n,t+1,())) if x==(1,) and t<6 else a
@lru_cache(None)
def IM(d,n,t,x):
 if 2*(n+3)>=d:return I(d,n+2,t+1,x)+4*I(d,n+2,t,())/d
 return I(d,n+2,t+1,x)-I(d,n+3,t,x)/d+sum(m*I(d,n+3,t,y) for y,m in shifts(d,x,2).items())/(2*d*d)
