"""Bounds on N=1 coefficients by direct positive matrix estimates, FvdH (5.19)–(5.21), (6.25)."""
from noble_arb_tables import arb
import numpy as np
def after33(z,show=False):
 c=z.cells
 for s in ('i','o'):
  def M(k):return c['Matrix',k,s]
  def v(k):return c['Vector',k,s]
  def V(*k):return c[('Bound',*k,s)]
  def setb(*r):
   *k,val=r
   if show:print(s,*k,float(V(*k)),float(val))
   c[('Bound',*k,s)]=val
  H=M('H3');A=M('Aiota');u=np.array([arb(1),arb(0),arb(0)])
  P,E,hS,hE=v('PSNT'),v('PENT'),v('hS'),v('hE')
  # Cauchy-Schwarz weighted sum for 6.21–25; no contribution from an absent displacement.
  # Eq.6.19 involves A^{i,b,a}, i.e. transposed for the left-weight case, as in (5.10).
  W=arb(0)
  for l,L in ((0,u),(1,P)):
   for r,R in ((0,u),(1,E)):
    ms=[L@H@R]
    if r:ms.append(L@A@hE)
    if l:ms.append(hS@A.T@R)
    W+=sum(t.sqrt() for t in ms)**2
  setb('Xi',1,'Delta',W)
  # Remainders increase events on restoring all contributions; use same spatial weight.
  setb('Xi','R',1,'Delta',W)
  mu=c['mubOverMu',s]
  setb('Psi','RII',1,'Delta',mu*W)
  setb('Psi','RI',1,'Delta',mu*(W+V('Xi',1)))
  h,I,Ab=v('hi'),v('Piota'),M('AiotaBar')
  ws=h[0]+((h@E).sqrt()+(I@A@hE).sqrt())**2
  setb('XiIota',1,'Delta','ei',ws)
  setb('XiIota',1,'Delta',0,(ws.sqrt()+V('XiIota',1).sqrt())**2)
if __name__=='__main__':
 from noble_arb_run import Certified
 from noble_arb_box import x
 from noble_audit_direct_tail import apply_tail
 from noble_audit_refined import apply_refined
 from noble_audit_general import general_after42
 import noble_run as nr
 z=Certified(10);z.evaluate(x,arb('16972096665/321732209477'));after33(z,show=True)
 apply_refined(z);apply_tail(z)
 for j in range(41,54):
  z.run(nr.A['Percolation',j],{})
  if j==42:general_after42(z)
 for s in ('i','o'):print('f2',s,z.cells['boundF2',s])
def after33_explicit(z,show=False):
 """(5.10) directly, keeping only established repulsiveness / unrolling estimates."""
 from noble_arb_tables import K
 import audited_walk_unroll as wlk
 c=z.cells;D=2*z.d
 for s in ('i','o'):
  def V(*k):return c[('Bound',*k,s)]
  def M(k):return c['Matrix',k,s]
  def v(k):return c['Vector',k,s]
  p=c['z',s];g=c['VarGamma2',s]
  def U(m):
   a=sum((t-m+1)*wlk.walks.get((t,1),(0,0))[0]*p**t for t in range(m,11))
   return a+(D*p)**11*((11-m)*g*K(z.d,1,11,(1,))+g**2*K(z.d,2,11,(1,)))
  W=lambda j:V('WeightedBubble',j)
  o=lambda j:V('WeightedOpenBubble',j)
  B=lambda j:V('Bubble',j)
  T=lambda j:V('Triangle',j)
  a=M('Aiota');h=M('H3');P,E=v('PSNT'),v('PENT')
  # H_l(x!=0) <= o(l) by (C.12); U_2,U_3 bound the returning 2-line diagrams at e1, the latter with one marked edge.
  raw=h[0,0]+W(2)*B(2)+W(1)*B(3)+4*D*p*(o(2)*U(2)+o(1)*U(3))+o(2)*(B(2)/2+4*T(4))+4*o(1)*T(5)
  mats=[v('hS')@a.T@E,P@h@E,P@a@v('hE')]
  full=raw+3*sum(mats)
  # Phi terms have positive subdiagrams ≤Xi; PsiRI1 re-centers as (5.17).
  r=c['mubOverMu',s]
  for args,val in [(('Xi',1,'Delta'),full),(('Xi','R',1,'Delta'),full),(('Psi','RI',1,'Delta'),r*(full+V('Xi',1))),(('Psi','RII',1,'Delta'),r*full)]:
   key=('Bound',*args,s)
   if show:print(key,float(c[key]),float(val), 'Us',float(U(2)),float(U(3)))
   c[key]=val
  # Minkowski for (5.20); type 0 weighted endpoint is trivial, excluded using PE-u.
  h,I=v('hi'),v('Piota')
  ws=h[0]+2*((h@E)+(I@a@v('hE')))
  c['Bound','XiIota',1,'Delta','ei',s]=ws
  c['Bound','XiIota',1,'Delta',0,s]=2*(ws+V('XiIota',1))
  # (5.13): the first and last edges are fixed to length one. Pay p for the last,
  # and bound the length >=3 remaining open path to the unit endpoint, recording its first step.
  t3=sum(wlk.walks.get((t,1),(0,0))[0]*p**t for t in range(3,11))+(D*p)**11*g*K(z.d,1,11,(1,))
  # Remove exactly the (u,u) term from the chosen matrix polynomial, not a lower bound on A.
  Ab=M('AiotaBar')
  use=v('PSNT')@Ab@v('PE')+np.array([1,0,0])@Ab@v('PENT')+B(4)
  c['Bound','Xi','R',1,s]=use
  c['Bound','Psi','RII',1,s]=(D-1)*r*use/D
  c['Bound','Psi','RI',1,s]=(D-1)*r*(use+(D-2)*p*t3)/D
