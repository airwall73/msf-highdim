"""Direct second moments from (D.6)–(D.7), retaining the two parities of each factor."""
def after_general(z,show=False):
 c=z.cells;Q=2*z.d
 for s in ('i','o'):
  def V(*k):return c[('Bound',*k,s)]
  def K(*k):return ('beta',*k,s)
  a=c['mu',s];p=c['mub',s];r=c['mubOverMu',s];u=1-a;v=1-a*a
  X=V('Xi','Absolut');I=V('XiIota','Absolut')
  Xd=V('Xi','Absolut','Delta');Ie=V('XiIota','Absolut','Delta','ei');Iz=V('XiIota','Absolut','Delta',0)
  q=Q*p*I/u; assert 0<=q<1
  E=Ie+a*Iz
  # The first factor and each averaged middle or last block are symmetric after removing the directional constraint (3.74).
  # In (D.7), there are n+1 similar blocks, n>=1.
  phiser=Q*a*r/u*Xd*I*q/(1-q)+Q*a/v*(1+r*X)*E*q*(1/(1-q)**2+1/(1-q))
  J=lambda *k:V('XiIota','Odd',*k)+V('XiIota','EvenTail',*k)
  Y=lambda *k:V('Xi','OddTail',*k)+V('Xi','EvenTail',*k)
  phi=V('Xi','R',0,'Delta')+V('Xi','R',1,'Delta')+Y('Delta')+phiser+Q*p/v*((1+a)*Xd*I+X*E)+Q*a/v*(V('XiIota','RI',0,'Delta','ei')+a*V('XiIota','RII',0,'Delta',0)+J('Delta','ei')+a*J('Delta',0))
  # In (D.6), n-1 ordinary blocks and one final block with an additional independent direction.
  fser=Q*a*r/u*Xd*q*q/(1-q)+(Q**2*a*p/(v*u))*(1+r*X)*(E*q/(1-q)**2+(E+I)*q/(1-q))
  pr=V('Pi','R',0,'Delta','eiek')
  psi0=lambda t,j:V('Psi',t,j,'Delta')
  full=fser+Q*a/v*(sum(psi0('RI',j)+a*psi0('RII',j) for j in (0,1))+r*((1+a)*Y('Delta')+Y()))
  full+=a/v**2*(pr+Q*Q*p*(J('Delta','ei')+J()))
  full+=Q**2*a*a*p/v**2*(Ie+Iz+I+a*Iz)
  full+=Q**2*a*p*r/v**2*((1+a)**2*Xd*I+(1+a)*X*(Ie+a*Iz+I))
  # For a lower bound on F(0)-F(k), only negatively signed terms are needed.
  neg=fser+Q*a/v*(psi0('RI',1)+a*psi0('RII',0)+r*(V('Xi','OddTail','Delta')+V('Xi','OddTail')+a*V('Xi','EvenTail','Delta')))
  neg+=a/v**2*(pr+Q**2*p*(V('XiIota','EvenTail','Delta','ei')+V('XiIota','EvenTail')))
  neg+=Q**2*a*a*p/v**2*(V('XiIota','Odd','Delta','ei')+V('XiIota','Odd','Delta',0)+V('XiIota','Odd')+a*V('XiIota','Even','Delta',0))
  prod=0
  for h,k in [('Odd','Even'),('Even','Odd')]:
   ih=V('XiIota',h);ik=V('XiIota',k)
   xh=V('Xi',h);dh=V('Xi',h,'Delta')
   prod+=dh*((1+a*a)*ih+2*a*ik)
   prod+=xh*(V('XiIota',h,'Delta','ei')+ih+a*a*V('XiIota',h,'Delta',0)+a*(V('XiIota',k,'Delta','ei')+V('XiIota',k,'Delta',0)+ik))
  neg+=Q**2*a*p*r/v**2*prod
  for key,new in [(K('Rp','Delta'),phi),(K('Rf','abs','Delta'),full),(K('Rf','Lower','Delta'),-neg)]:
   if show:print(key,float(c[key]),float(new), 'diff',float(new-c[key]))
   c[key]=new
