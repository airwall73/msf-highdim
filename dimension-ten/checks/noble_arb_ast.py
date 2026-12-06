from pathlib import Path
import gzip,json,numpy as np,operator
from functools import reduce
from noble_arb_tables import I,T,U,K,IM,inx
def as_tuple(node):
 return tuple(as_tuple(child) for child in node) if isinstance(node,list) else node
def load_equations():
 path=Path(__file__).with_name('notebook_equations.json.gz')
 with gzip.open(path,'rt',encoding='utf-8') as fh:rows=json.load(fh)
 return {(name,cell):as_tuple(tree) for name,cell,tree in rows}
A=load_equations()

def arr(v):
 try:
  x=np.array(v)
  if x.dtype.kind in 'bcifu':return x.astype(float) if x.dtype.kind in 'iu' else x
 except ValueError:pass
 return v

def key(v):return tuple(key(t) for t in v) if isinstance(v,(np.ndarray,list,tuple)) else v

class Calc:
 def __init__(self,d):self.d=d;self.symbols={'d':d,'ComputedSteps':10,'MaxNumberOfSteps':20};self.cells={};self.func={}
 def run(self,x,env):
  if type(x)==str:return env.get(x,self.symbols.get(x,x))
  if type(x)!=tuple:return x
  op,*args=x; run=lambda t:self.run(t,env)
  if op=='CompoundExpression':
   r=None
   for t in args:r=run(t)
   return r
  if op=='SetDelayed':
   lhs,r=args;self.func.setdefault(lhs[0],[]).append((lhs[1:],r));return
  if op=='Set':
   lhs,r=args; v=run(r)
   if type(lhs)==str:
    if lhs in env:env[lhs]=v
    else:self.symbols[lhs]=v
   elif lhs[0]=='Part':
    a=run(lhs[1]);ix=int(run(lhs[2]))-1;a[ix]=v
   else:self.cells[(lhs[0],*[key(run(h)) for h in lhs[1:]])]=v
   return v
  if op=='Clear':
   for t in args:
    env.pop(t,None);self.symbols.pop(t,None)
    # Function keys are overwritten each use.
   return
  if op=='Module':
   defs,body=args; child=env.copy()
   for t in defs[1:]:
    if isinstance(t,tuple):child[t[1]]=run(t[2]);
    else:child[t]=t
   return self.run(body,child)
  if op=='If':return run(args[1]) if run(args[0]) else (run(args[2]) if len(args)>2 else None)
  if op=='ValueQ':
   assert args[0]==('T',2,0,('List',3));return True
  if op in ['Do','Sum','Table']:
   def loop(specs):
    if not specs:return run(args[0]);
    spec=specs[0][1:];name=spec[0]; stuff=[run(k) for k in spec[1:]]
    if len(stuff)==1:
     rng=stuff[0]; rng=rng if isinstance(rng,(np.ndarray,list,tuple)) else range(1,int(rng)+1)
    else:rng=range(int(stuff[0]),int(stuff[1])+1,int(stuff[2]) if len(stuff)>2 else 1)
    old=env.get(name); res=[]
    for i in rng:env[name]=i; res.append(loop(specs[1:]))
    if old is not None:env[name]=old
    else:env.pop(name,None)
    if op=='Table':return arr(res)
    if op=='Sum':return sum(res)
   return loop(args[1:])
  vals=[run(y) for y in args]
  if op=='List':return arr(vals)
  if op=='Plus':return sum(vals)
  if op=='Times':return None if all(t is None for t in vals) else reduce(operator.mul,vals)
  if op=='Dot':return reduce(np.dot,vals)
  if op=='Power':return vals[0]**float(vals[1]) if vals[1]<0 else vals[0]**vals[1]
  if op=='Span':return slice(int(vals[0])-1,int(vals[1]))
  if op=='Part':
   z=vals[0]
   for j in vals[1:]:z=z[j if isinstance(j,slice) else int(j)-1]
   return z
  if op=='Length':return len(vals[0])
  if op=='Total':return sum(vals[0])
  if op=='And':return all(vals)
  if op=='Abs':return abs(vals[0])
  if op=='EvenQ':return vals[0]%2==0
  if op in ['Max','Min']:
   return (max if op=='Max' else min)([z for t in vals for z in (t.flat if isinstance(t,np.ndarray) else [t])])
  if op=='Equal':return vals[0]==vals[1]
  if op=='LessEqual':return vals[0]<=vals[1]
  if op=='GreaterEqual':return vals[0]>=vals[1]
  if op=='Less':return vals[0]<vals[1]
  if op=='Greater':return vals[0]>vals[1]
  if op=='Inverse':raise RuntimeError('inversion requires validated arithmetic')
  if op=='Transpose':return np.transpose(vals[0])
  if op=='Eigensystem':
   raise RuntimeError('eigenvalues require validated arithmetic')
  if op in ('K','U','T','Ivalue','IM'):
   return {'K':K,'U':U,'T':T,'Ivalue':I,'IM':IM}[op](self.d,int(vals[0]),int(vals[1]),inx(vals[2]))
  full=(op,*[key(y) for y in vals]);
  if full in self.cells:return self.cells[full]
  if op in self.func:
   for pattern,body in self.func[op]:
    if len(pattern)!=len(vals):continue
    child=env.copy(); ok=True
    for k,v in zip(pattern,vals):
     if isinstance(k,tuple) and k[0]=='Pattern':child[k[1]]=v
     elif k!=v:ok=False;break
    if ok:return self.run(body,child)
  if op in ('nrSAW','nrBAW'):return 0
  raise Exception(('undefined',full))
 def init(self):
  for v in range(3):self.run(A['General',v],{})
  self.run(A['SRW',0],{})
