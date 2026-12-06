"""Finite disjoint path bounds with their final (unrestricted) remaining lines continued from p2."""
from math import comb
from audited_walk_unroll import walks,orbits,choose_tail
from noble_arb_tables import hi,lo,I,K
def install(c):
 for s in ('i','o'):
  d=c.d;p=c.cells['z',s];g=c.cells['VarGamma2',s];dp=2*d*p
  def rem(j,m,x):
   if j<=3: return c.unweighted_kernel(s,j,m,'origin' if not x else 'off')
   return g**j*(I(d,j,m,()) if not x and m%2==0 else K(d,j,m,x))
  for k,name,end in [(2,'Bubble',8),(3,'Triangle',5),(4,'Square',4)]:
   for m in range(1,end+1):
    def short(sig):return sum(comb(n-m+k-1,k-1)*walks.get((n,sig),(0,0))[0]*p**n for n in range(m,11))
    def rt(jj,x):return dp**jj*sum(choose_tail(jj-m,k-b)*rem(b,jj,x) for b in range(1,k+1))
    if m>=2:c.cells['Bound',name,m,s]=short(0)+rt(12,())
    if m<=4:c.cells['Bound','Open'+name,m,s]=lo(hi(*(short(sig) for sig in orbits if sig))+rt(11,(1,)),dp**m*rem(k,m,(1,)))
