"""Conservative direct FvH Appendix C.4.1 bound, uniform in the two boundary labels."""
from nonrep_unroll import direct
from noble_arb_tables import arb,hi,lo,I,K
def install(c):
 for s in ('i','o'):
  def b(*idx):return c.cells[('Bound',*idx,s)]
  p=c.cells['z',s]; g=c.cells['VarGamma2',s];u=2*c.d*p
  sq=hi(b('Square',3),b('OpenSquare',3))
  tr=hi(b('Triangle',2),b('OpenTriangle',2))
  nt=u*u*g**3*I(c.d,3,2,())
  nb=u*g*g*K(c.d,2,1,(1,))
  # At x=0 the two nontrivial equal-length spatial displacements
  # allow peeling one step from EACH leg. Independently viable
  # positive-part majorant is available also if a loop is included.
  nb=hi(nb,u*g*g*(I(c.d,2,1,())+K(c.d,2,1,()))/2)
  nt=lo(nt,direct(p,g,(1,1,0)))
  nb=lo(nb,direct(p,g,(1,0)))
  bound=b('WeightedOpenLine',0)*sq*nt + b('WeightedBubble',1)*tr*nb
  for a in range(3):
   for k in range(3):
    c.cells['Bound','C3',a,k,s]=bound
