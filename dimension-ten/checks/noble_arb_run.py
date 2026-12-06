"""Rerun FvdH finite equations at decimal/rational inputs, using Arb balls throughout."""
from pathlib import Path
import operator
from functools import reduce
import audited_walk_unroll as walk_unroll
import hvector_c
import improved_scalar
import primitive_matrices
import bbar_exceptions
import starred_table9
import cthree_c
import noble_audit_first as nfirst
import noble_audit_general as general_audit
import noble_audit_delta as delta_audit
import noble_audit_direct_tail as tail_audit
import noble_audit_34_35 as fix345
import numpy as np
from noble_arb_tables import arb,arb_mat,ctx,I,K,T,U,IM,AK,inx,hi,lo
import noble_arb_ast as nr
nr.arr=lambda vals:np.array(vals,dtype=object) if not any(isinstance(x,(np.ndarray,list)) for x in vals) or all(isinstance(x,np.ndarray) and x.shape==vals[0].shape for x in vals) else vals
# Notebook cell 10 prints multiplication rather than addition in two explicit-sum plus remainder estimates.
def correct(expr):
 if not isinstance(expr,tuple):return expr
 if expr[0]=='Times' and any(isinstance(e,tuple) and e[0]=='Max' for e in expr[1:]) and any(isinstance(e,tuple) and e[0]=='K' for e in expr[1:]):
  m,=[e for e in expr[1:] if isinstance(e,tuple) and e[0]=='Max']
  return ('Plus',m,('Times',*[e for e in expr[1:] if e!=m]))
 return tuple(correct(e) for e in expr)
nr.A['Percolation',10]=correct(nr.A['Percolation',10])
fix345.max=hi
walk_unroll.max=lambda *zs:hi(*(zs if len(zs)>1 else list(zs[0])))
walk_unroll.min=lambda *zs:lo(*(zs if len(zs)>1 else list(zs[0])))
def corrweighted(expr):
    if not isinstance(expr,tuple): return expr
    if expr[0]=='betaRpDelta':
        vals=list(expr); by=vals[7]; assert by[0]=='Plus'
        vals[7]=('Plus',*[(u[0],u[1],u[2],u[3],'Delta',u[4]) for u in by[1:]])
        return tuple(vals)
    if expr[0]=='betaRfDeltaLower':
        vals=list(expr); old=vals[24]; assert old==('Bound','XiIota','Odd','Delta',0,'s')
        vals[24]=('Bound','XiIota','Even','Delta',0,'s')
        return tuple(vals)
    return tuple(corrweighted(e) for e in expr)
nr.A['Percolation',42]=corrweighted(nr.A['Percolation',42])

walkdata={}
for line in Path(__file__).with_name('verified_walk_counts.txt').read_text().splitlines():
 s,v,b,a=map(int,line.split());walkdata[s,v]=(b,a)
class Certified(nr.Calc):
 def __init__(self,d):super().__init__(d);self.count_comparisons={}
 def run(self,x,env):
  if type(x)==float:return arb(str(x))
  if type(x)!=tuple:return super().run(x,env)
  op,*args=x
  ev=lambda a:self.run(a,env)
  if op=='Power':
   a,b=map(ev,args)
   if isinstance(b,int) and b<0 and env.get("s")=="o" and (repr(("z","s")) in repr(args[0])):
    model=("Times",2,"d",("z","s"))
    minimum=arb("16972096665/321732209477")
    if args[0]==model:a=2*self.d*minimum
    elif args[0]==("Power",model,2):a=(2*self.d*minimum)**2
    elif args[0]==("Times",("Power",("Times",2,"d"),2),("z","s")):a=(2*self.d)**2*minimum
    else:raise ValueError(args[0])
   if isinstance(b,arb):assert b.is_exact() and float(b).is_integer();b=int(float(b))
   if b<0:return arb(1)/(a**(-b))
   return a**b
  if op in ('Less','Greater','LessEqual','GreaterEqual','Equal'):
   a,b=map(ev,args)
   if isinstance(a,arb) or isinstance(b,arb):
    left,right=arb(a),arb(b)
    assert not left.overlaps(right) or (left.is_exact() and right.is_exact()), 'undecided Arb branch comparison'
   return {'Less':operator.lt,'Greater':operator.gt,'LessEqual':operator.le,'GreaterEqual':operator.ge,'Equal':operator.eq}[op](a,b)
  if op in ('K','Ivalue','IM','U','T'):
   n,l,v=map(ev,args);return {'K':K,'Ivalue':I,'IM':IM,'U':U,'T':T}[op](self.d,int(n),int(l),inx(v))
  if op in ['Max','Min']:
   z=[v for a in args for w in [ev(a)] for v in (w.flat if isinstance(w,np.ndarray) else [w])]
   if all(isinstance(c,(int,np.integer)) for c in z): return (max if op=='Max' else min)(z)
   return (hi if op=='Max' else lo)(*z)
  if op in ['nrSAW','nrBAW']:
   n,d,v=map(ev,args);n=int(n);v=tuple(v)
   assert 0<=n<=10
   sig=sum(int(vj)<<(4*j) for j,vj in enumerate(v)); orig=self.cells.get((op,n,d,v),0)
   val=walkdata.get((n,sig),(0,0))[int(op=='nrSAW')]
   if orig!=val:self.count_comparisons[(op,n,v)]=(orig,val)
   return walkdata.get((n,sig),(0,0))[0] if op=='nrSAW' else val
  if op in self.func:
   vals=list(map(ev,args))
   for patterns,body in self.func[op]:
    if len(patterns)!=len(vals):continue
    child=env.copy();ok=True
    for pat,val in zip(patterns,vals):
     if isinstance(pat,tuple) and pat[0]=="Pattern":child[pat[1]]=val
     elif pat!=val:ok=False;break
    if ok:return self.run(body,child)
   raise ValueError(op)
  result=super().run(x,env)
  if isinstance(result,arb) and result.is_exact() and result.is_integer():return int(result.unique_fmpz())
  return result
 def unweighted_kernel(self,s,n,l,where):
  # Pointwise initial majorant followed by BK/Russo from p2.
  # The heat kernel at a fixed positive walk length is largest at 0 (even parity)
  # or a nearest neighbor (odd parity). I is a positive sum of such kernels.
  d=self.d;rho=arb(18)/19;L=self.cells['VarGamma2',s]
  if where=='origin':initial=I(d,n,l,()); q=K(d,n+1,l+1,());direct=K(d,n,l,())
  elif where=='neighbor':initial=I(d,n,l,(1,));q=K(d,n+1,l+1,(1,));direct=K(d,n,l,(1,))
  else:
   initial=hi(I(d,n,l,()),I(d,n,l,(1,)))
   px=() if where=='all' else (1,)
   q=K(d,n+1,l+1,px);direct=K(d,n,l,px)
  width=getattr(self,'elapsed',arb('.00787')) if s=='o' else arb(0)
  return lo(L**n*direct,rho**n*initial+n*width*L**(n+1)*q)
 def main_weights(self):
  for ph in ("i","o"):
   p=self.cells["z",ph];d=self.d
   c10,c11=([arb(".090520"),arb(".037079")] if ph=="i" else [self.cells["c",1,u,1] for u in (0,1)])
   v=self.unweighted_kernel(ph,2,0,'origin')
   h2e=c11+v/(2*d); h2=hi(c10,h2e,c11+4*c10/d)
   h3=hi(c10,c11)
   for a in range(3):
    for b in range(3):
     if (a,b)==(0,0):continue
     neigh=(a,b) in [(0,1),(1,0)]
     self.cells["Bound","H1",a,b,ph]=hi(1,2*d*p)*c10
     self.cells["Bound","H2",a,b,ph]=2*d*p*(h2e if neigh else h2)
     self.cells["Bound","H3",a,b,ph]=2*d*p*(c11 if neigh else h3)
     if (a,b)==(0,1):
      extra=(2*d*p)**2*self.cells["Bound","G",(1,),3,ph]
      c00=arb(".056411") if ph=="i" else self.cells["c",0,0,1]
      self.cells["Bound","H2",a,b,ph]+=extra
      self.cells["Bound","H3",a,b,ph]+=extra*c00
 def last_endpoint(self):
  for s in ("i","o"):
   p=self.cells["z",s];pmin=arb("16972096665/321732209477") if s=="o" else p
   g=self.cells["VarGamma2",s]; cap=2*self.d*p*self.unweighted_kernel(s,2,1,"all")
   for target in ("AiotaBar","AiotabarNonRep"):
    self.cells["Bound",target,0,2,s]=(2*self.d*p)**2*self.unweighted_kernel(s,2,2,"off")
    self.cells["Bound",target,1,2,s]=cap
    self.cells["Bound",target,2,2,s]=cap
   for a in (1,2):
    for target,base in (("AiotaBar","Aiota"),("AiotabarNonRep","AiotaNonRep")):
     self.cells["Bound",target,a,1,s]=lo(cap,self.cells["Bound",base,a,1,s]/pmin)
 def nonrepulsive(self):
  for s in ("i","o"):
   p=self.cells["z",s];g=self.cells["VarGamma2",s];D=2*self.d
   a=self.cells["Matrix","ANonRep",s]
   a[0,1]=(D*p)**3*self.unweighted_kernel(s,2,3,"origin");a[0,2]=(D*p)**4*self.unweighted_kernel(s,3,4,"origin")
   for u in (1,2):
    a[u,1]=(D*p)**2*self.unweighted_kernel(s,2,2,"neighbor" if u==1 else "off")
    a[u,2]=(D*p)**3*self.unweighted_kernel(s,3,3,"neighbor" if u==1 else "off")
   a[2,0]=hi(a[2,0],D*p*self.unweighted_kernel(s,2,1,"off"))
 def initial_weights(self):
  initial=list(map(arb,'.006898 .056411 .090520 .037079 .024968 .01433'.split()))
  p=self.cells['z','i'];dp=2*self.d*p
  self.cells['Bound','WeightedBubble',6,'i']=dp**6*initial[0]
  self.cells['Bound','WeightedOpenLine',0,'i']=initial[1]
  for n in range(4):self.cells['Bound','WeightedOpenBubble',n,'i']=dp**n*initial[2+n]
 def short_weights(self):
  for s in ('i','o'):
   def val(*k):return self.cells[('Bound',*k,s)]
   p=self.cells['z',s];D=2*self.d
   b3=val('WeightedBubble',3)
   new=b3+4*D*p**2*val('G',(0,1),4)+2*D*(D-2)*p**4+2*D*(D-2)*p**2*val('G',(2,),4)
   self.cells['Bound','WeightedBubble',2,s]=new
   self.cells['Bound','WeightedBubble',1,s]=new+D*p*val('G',(1,),3)
   self.cells['Bound','WeightedBubble',0,s]=self.cells['Bound','WeightedBubble',1,s]
 def evaluate(self,x,initial_p=None):
  self.init();self.run(nr.A['Percolation',0],{})
  f,g,mu,*c=x;self.symbols.update(Gamma1=f,Gamma2=g,cmu=mu)
  self.cells.update(dict(zip([('c',1,6,0),('c',0,0,1),*[('c',1,i,1) for i in range(4)]],c)))
  for j in range(1,46):
   try:
    if j==30 or 36<=j<=40:
     if j==40:tail_audit.apply_tail(self,cutoff=2)
     continue
    self.run(nr.A['Percolation',j],{})
    if j==1 and initial_p is not None: self.cells['z','i']=initial_p
    if j==10:improved_scalar.install(self)
    if j==11:self.initial_weights()
    if j==13:
     walk_unroll.set_weighted(self,K);self.short_weights()
    if j==15:
     for s in ('i','o'):
      v=lambda *k:self.cells[('Bound',*k,s)]
      u=v('G',(1,),3);op3=v('OpenBubble',3)
      self.cells['Bound','Piota',1,s]=u*v('PS',1)+op3
      self.cells['Bound','Piota',2,s]=u*v('PS',2)+u+op3+(u+v('OpenBubble',2))*v('Bubble',2)/2
    if j==17:
     primitive_matrices.install_A(self)
     starred_table9.install(self)
    if j==18:self.last_endpoint()
    if j==19:primitive_matrices.install_B2(self)
    if j==20:bbar_exceptions.install(self)
    if j==21:self.main_weights()
    if j==22:cthree_c.install(self)
    if j==25:hvector_c.install(self,lo,hi)
    if j==27:self.nonrepulsive()
    if j==33:nfirst.after33_explicit(self)
    if j in (34,35):fix345.conservative_cells(self,j)
    if j==42:
     general_audit.general_after42(self)
     delta_audit.after_general(self)
   except Exception:
    print('cell',j);raise
  return self.cells
if __name__=='__main__':
 x=list(map(arb,'1.01050 1.20 1.00262 .017 .077 .150 .069 .047 .031'.split()))
 c=Certified(10);v=c.evaluate(x)
 for k in [('boundF2','o'),('beta','af','Upper','o')]:print(k,v[k])
 print('differences with official walk counts',c.count_comparisons)
