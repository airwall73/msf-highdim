"""Unweighted repulsive A and A-iota entries from FH Tables 8-9, without a dummy closing edge."""
from math import comb
from audited_walk_unroll import walks,orbits,choose_tail
from noble_arb_tables import lo,hi,arb
def install_A(c,report=False):
 for s in ('i','o'):
  p=c.cells['z',s];dp=2*c.d*p
  def val(*a):return c.cells[('Bound',*a,s)]
  def new(t,a,b,x):
   key=('Bound',t,a,b,s)
   if report and s=='o':print(t,a,b,round(float(c.cells[key]),6),round(float(x),6))
   c.cells[key]=x
  def raw(k,m,place):
   if place=='origin':return val(['','Line','Bubble','Triangle'][k],m)
   if place=='off':return val(['','OpenLine','OpenBubble','OpenTriangle'][k],m)
   # Odd endpoint: sum odd lengths through 9 and use an odd length-11 residual.
   ncut=11
   short=sum(comb(n-m+k-1,k-1)*walks.get((n,1),(0,0))[0]*p**n for n in range(m,ncut))
   u=sum(choose_tail(ncut-m,k-j)*c.unweighted_kernel(s,j,ncut,'neighbor') for j in range(1,k+1))
   return lo(dp**m*c.unweighted_kernel(s,k,m,'neighbor'),short+dp**ncut*u)
  for name,matrix in [('A',((0,3,4),(2,2,3),(1,2,3))),('Aiota',((3,3,4),(2,2,3),(2,2,3)))]:
   for a,ms in enumerate(matrix):
    place=('origin','neighbor','off')[a]
    for b,m in enumerate(ms):
     if m==0:continue
     n=2 if b<=1 else 3
     v=raw(n,m,place)
     new(name,a,b,v)
     if b==0:new(name+'NonRep',a,b,v)

def install_B2(c,report=False):
    """Each formula corresponds in order to the two cases in Table 10."""
    for s in ('i','o'):
        p=c.cells['z',s];Q=2*c.d
        pmin=arb('16972096665/321732209477') if s=='o' else p
        def val(*k):return c.cells[('Bound',*k,s)]
        # These are the complete fixed-neighbor trail sums installed by install_A.
        f2=val('A',1,0);f3=val('A',1,2)
        tr=val('Triangle',4);to=val('OpenTriangle',3)
        vals=[Q*p*f2*f3+tr*to,
              f2*f3+tr*to/(Q*pmin),
              f2*to+val('OpenBubble',2)*val('OpenSquare',4)]
        for a,v in enumerate(vals):
            key=('Bound','B2i',a,2,s)
            if report and s=='o':print('B2i',a,2,float(c.cells[key]),float(v))
            c.cells[key]=v
