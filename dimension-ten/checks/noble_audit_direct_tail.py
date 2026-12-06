"""Positive geometric sums from FvdH Prop 5.5-5.6; avoid spectral projectors and signed subtractions."""
import numpy as np
from noble_arb_tables import arb,hi,lo
ROWS=[('Xi',),('XiIota',),('Xi','Delta'),('XiIota','Delta','ei'),('XiIota','Delta',0)]
def apply_tail(z,cutoff=4,Nmax=49,show=False):
 c=z.cells
 for s in ['i','o']:
  def M(t):return c['Matrix',t,s]
  def v(t):return c['Vector',t,s]
  B,Bb,A,Ab,C1,C2,H2,H3=[M(t) for t in ['B','Bbar','Aiota','AiotaBar','C1','C2','H2','H3']]
  P,E,I,hS,hE,hI=[v(t) for t in ['PS','PE','Piota','hS','hE','hII']]
  eye=np.eye(3,dtype=object)
  for T in (B,Bb,A,Ab,C1,C2,H2,H3):assert all(arb(u)>=0 for u in T.flat)
  for t in (P,E,I,hS,hE,hI):assert all(arb(u)>=0 for u in t)
  powers=[]
  for T in [B,Bb]:
   Z=[eye]
   for i in range(Nmax):Z.append(Z[-1]@T)
   powers.append(Z)
   ones=np.array([arb(1)]*3)
   h=sum([Z[i]@ones*(4**i) for i in range(20)])
   assert lo(*h)>0 and all(a<=b/4 for a,b in zip(T@h,h))
   assert hi(*h)/lo(*h)<10000
  # each weighted summand is a product of at most three bounded intermediate matrices and endpoint vectors
  for T in (A,Ab,C1,C2,H2,H3):assert hi(*[sum(row) for row in T])<100
  for t in (P,E,I,hS,hE,hI):assert sum(t)<100
  b,bb=powers
  sums=[[arb(0) for _ in range(5)] for parity in range(2)]
  for N in range(2,Nmax+1):
   parity=N%2; tail = 'OddTail' if parity else 'EvenTail'
   H=H2 if parity else H3
   mass=P@b[N-1]@Ab@E
   mi=I@b[N-1]@Ab@E
   W1=hS@A.T@bb[N-1]@E+P@b[N-1]@(H@E+A@hE)
   Wi=hI@bb[N-1]@E+I@b[N-1]@(H@E+A@hE)
   Wie=Wi; Wio=Wi
   for j in range(N-1):
    C=C1 if j%2==0 else C2
    uk=b[j]@C@bb[N-2-j]@E
    W1+=P@uk
    if j>=1:Wie+=I@uk
    if j>=1 or parity:Wio+=I@uk
   ws=[mass,mi,(N+2)*W1,(N+1)*Wie,(N+2)*(Wio+mi)]
   for idx,(r,w) in enumerate(zip(ROWS,ws)):
    if N<cutoff:
     old=c[('Bound',r[0],N,*r[1:],s)]
     if show:print(s,r,N,'refined ratio',float(old/w))
     w=old
    sums[parity][idx]+=w
  # for N>Nmax, ≤ 1e16*(N+2)^2*(1/4)^(N-2).
  # Constant: |P|₁|E|∞ ≤1e4, C inf norm ≤1e2, two matrix constants ≤1e8, A transpose norm ≤300.
  rest=2*10**16*arb(Nmax+3)**2*arb(4)**(-(Nmax-1))
  for parity in (0,1):
   for r,t in zip(ROWS,sums[parity]):
    key=('Bound',r[0],['EvenTail','OddTail'][parity],*r[1:],s)
    if show:print(s,r,parity,'old/new/ratio',float(c[key]),float(t+rest),float(c[key]/(t+rest)))
    c[key]=t+rest
if __name__=='__main__':
 from noble_arb_run import Certified
 from noble_arb_box import x
 import sys
 import noble_run as nr
 z=Certified(10);z.evaluate(x,arb('16972096665/321732209477'))
 apply_tail(z,int(sys.argv[1]) if len(sys.argv)>1 else 4,show=True)
 for j in range(41,54):z.run(nr.A['Percolation',j],{})
 print('f2',[(s,z.cells['boundF2',s]) for s in ['i','o']])
