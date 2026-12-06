"""Verify all d=10 SRW base integrals in SRWIntegralsData.nb with Arb.

For Q-node Gauss quadrature on [a,a+h], the remainder in absolute value
is at most h^(2Q+1) sup|f^(2Q)|/( (2Q)! (2Q+1) binom(2Q,Q)^2 ).
For f(z)=z^(n-1) h_x(z)/(n-1)! and h_x(z)=E_k exp[-z(1-D(k))]exp[-ikx],
on |z-u|=a/2 with a<=u<=2a, |z|<=5a/2 and
|h_x(z)|<=h_0(a/2)<=(pi*d/(4*a))^(d/2), by 1-cos theta>=2theta^2/pi^2.
Cauchy's estimate and summing all dyadic panels gives the bound G below.
On [0,1], use radius 1 and |h_x(z)|<=exp(2). Beyond T=2^M,
the absolute bound is (pi*d/8)^(d/2)T^(n-d/2)/((n-1)!(d/2-n)).
Arb supplies certified quadrature nodes, weights, scaled Bessel values,
and arithmetic. The official table is only used to identify x and to compare.
"""
import sys,json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).with_name('arithdeps')))
from flint import arb,ctx
from math import factorial,comb
from collections import Counter
from decimal import Decimal, getcontext
import re
getcontext().prec=90
srw={}
for vec,n,d,v,h in re.findall(r'SRWIntegral\[\{([0-9, ]+)\}, (\d+), (\d+)\]\s*=\s*([0-9.]+)`[0-9.]+(?:\*\^(-?\d+))?',Path(__file__).with_name('SRWIntegralsData.nb').read_text()):
 x=tuple(j for j,c in reversed(list(enumerate(map(int,vec.split(',')),1))) for _ in range(c))
 srw[int(d),int(n),x]=Decimal(v)*Decimal(10)**int(h or 0)

d,q,m=10,48,100
ctx.prec=180
def partitions(budget,cap):
 yield ()
 for h in range(1,min(cap,budget)+1):
  for tail in partitions(budget-h,h):yield (h,)+tail
orbits=sorted(set(partitions(10,10)))
descs=[dict(Counter((0,)*(d-len(x))+x)) for x in orbits]
S=[[arb(0) for n in range(4)] for x in orbits]
nodes=[arb.legendre_p_root(q,j,True) for j in range(q)]
nodes=[((z+1)/2,w/2) for z,w in nodes]
for l in range(-1,m):
 a=0 if l==-1 else 2**l
 h=max(1,a)
 for z,w in nodes:
  t=a+h*z
  c=[(t/d).bessel_i(j,scaled=True) for j in range(11)]
  v=[{k:u**k for k in range(1,11)} for u in c]
  integ=[h*w*t**(n-1)/factorial(n-1) for n in range(1,5)]
  for j,desc in enumerate(descs):
   b=arb(1)
   for z,k in desc.items(): b*=v[z][k]
   for i in range(4): S[j][i]+=integ[i]*b
bounds=[None]
for n in range(1,5):
 GG=arb(1)/((2*q+1)*comb(2*q,q)**2)
 err0=GG*(2**(n-1))*arb(2).exp()/factorial(n-1)
 large=GG*(2**(2*q))*(arb(5)/2)**(n-1)*(arb.pi()*d/4)**5/factorial(n-1)/(1-arb(2)**(n-5))
 tail=(arb.pi()*d/8)**5*(arb(2)**(m*(n-5)))/factorial(n-1)/(5-n)
 bounds.append(err0+large+tail)
out={}
worst=arb(0)
for j,x in enumerate(orbits):
 for n in range(1,5):
  z=S[j][n-1]+arb(0,bounds[n]);
  if (d,n,x) in srw:
   diff=(z-arb(str(srw[d,n,x]))).abs_upper()
   if diff>worst: worst=diff
  assert z.is_finite() and z.rad()<arb('3e-22'),(n,x,z)
  out[str((d,n,x))]=z.str(50,radius=True)
print('maximum certified distance from official table',worst)
print('certified radius per n (before roundoff):',[str(x) for x in bounds[1:]])
Path(__file__).with_name('srw_arb_balls.json').write_text(json.dumps(out,indent=1)+'\n')
