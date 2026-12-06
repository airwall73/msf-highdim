from flint import acb,arb,ctx
from pathlib import Path
from collections import Counter
from functools import lru_cache
from math import factorial
from multiprocessing import Pool
import json,sys,time
D=10
SCALE=10**25
PREC=144

def partitions(n,m=None):
 if not n:yield (); return
 if m is None:m=n
 for i in range(min(n,m),0,-1):
  for a in partitions(n-i,i):yield (i,)+a

def worker(args):
 d,r,x=args;ctx.prec=PREC
 counts=Counter(x);counts[0]=d-len(x); coef=arb(d)**r/factorial(r-1)
 def fn(t,_):
  val=t**(r-1)
  for j,m in counts.items():val*=t.bessel_i(j,scaled=True)**m
  return val
 val=acb(0); tol=arb(2)**(-122)
 for h in range(116):
  a=2**(h-1) if h else 0;b=2**h
  val+=acb.integral(fn,a,b,abs_tol=tol/(1+b),rel_tol=tol**arb('0.76'),eval_limit=100000)
 assert val.is_finite()
 val=val.real*coef;T=arb(2)**115;tail=coef*(arb.pi()/8)**(d//2)*T**(r-d//2)/(d//2-r)
 low=int((SCALE*val.lower()).floor().unique_fmpz());up=int((SCALE*(val.upper()+tail)).ceil().unique_fmpz());assert up-low<50,(d,r,x,up-low)
 return [r,x,str(low),str(up)]
if __name__=='__main__':
 tasks=[(10,n,x) for norm in range(7) for x in partitions(norm) for n in range(1,5)]+[(10,n,(2,2,1,1,1)) for n in range(1,5)];out=Path(__file__).with_name('srw10_cert.json');t=time.monotonic();
 with Pool(5) as pool:
  vals=[]
  for v in pool.imap_unordered(worker,tasks):
   vals.append(v)
   if len(vals)%15==0:print('tables',len(vals),'of',len(tasks),'seconds',time.monotonic()-t,flush=True)
 out.write_text(json.dumps({'denominator':str(SCALE),'rows':sorted(vals)}));print(out,flush=True)
