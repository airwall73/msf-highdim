"""Use General NoBLE Appendix D's unaveraged estimates at both pivot and continuation."""
def general_after42(z):
 c=z.cells;D=2*z.d
 for s in ('i','o'):
  def V(*k):return c[('Bound',*k,s)]
  def K(*k):return ('beta',*k,s)
  a=c['mu',s];p=c['mub',s];r=c['mubOverMu',s]
  X=V('Xi','Absolut');I=V('XiIota','Absolut');Y=V('Xi','EvenTail')+V('Xi','OddTail');J=V('XiIota','Odd')+V('XiIota','EvenTail')
  assert a>0 and a<1 and a*r>=p
  u=1-a;v=1-a*a
  q=D*p*I/u
  assert q>=0 and q<1
  # D.13, D.14, with unrestricted (not 19/20-averaged) mubar and mubar/mu.
  c[K('Rf')]=D*a/u*(1+r*X)/(1-q)*q*q+D/v*(a*(V('Psi','RI',0)+V('Psi','RI',1))+a*a*(V('Psi','RII',0)+V('Psi','RII',1))+p*(1+a)*Y)+D*a/v**2*(V('Pi','R',0)+D*p*J)+(D*a/v)**2*p*(2+a)*I+(D*p/u)**2*X*I
  c[K('Rp')]=V('Xi','R',0)+V('Xi','R',1)+Y+D*a*I/u*(1+r*X)*q/(1-q)+D*p/u*X*I+D*a/v*(V('XiIota','RI',0)+a*V('XiIota','RII',0)+(1+a)*J)
  # D.21, second term in the n>=1 series: sum_{n>=1}(n+1)q^n.
  Id=V('XiIota','Absolut','Delta','ei')+a*V('XiIota','Absolut','Delta',0)
  c[K('Rp','Delta')]+=D/v*q*(1/(1-q)**2+1/(1-q))*(a+a*r*X)*Id*a/(1+a)
  # D.32, last three lines include mubar^2. Original code uses mu*mubar.
  # Multiplication by r throughout leaves valid lower bound since all nine lines are nonpositive.
  assert r>=1
  c[K('Rf','Lower','Delta')]*=r
  # D.4 / D.5 without directional averaging.
  c[K('PiHat')]=D*p*V('XiIota','Even')-V('Pi',1,'Lower')
  c[K('PsiHat')]=r*V('Xi','Odd')-V('Psi','lower',0)
