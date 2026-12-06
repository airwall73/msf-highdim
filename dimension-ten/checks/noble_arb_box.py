from noble_arb_run import Certified,arb,hi,lo,AK

def calc(x,initial_p=None,quiet=False,width=None,start=None,elapsed=None,generic=True,checks=None):
 import builtins
 print=(lambda *args:None) if quiet else builtins.print
 assert generic, 'this certificate uses the positive geometric bounds at all orders'
 z=Certified(10)
 if elapsed is not None:z.elapsed=elapsed
 if width is None:width=arb('.00787')
 b=z.evaluate(x,initial_p)
 p='i' if initial_p is not None else 'o'
 g=x[1]*18/19
 bet=lambda *k:b[tuple(['beta',*k,p])]
 cp,af,ap,rp,md1,md2=bet('CPhi','Upper'),bet('af','Upper'),bet('ap'),bet('Rp'),bet('Rp','Delta'),bet('Rf','abs','Delta')
 kl=1/(bet('af','Lower')+bet('Rf','Lower','Delta'))
 s,t,M=af+md2,ap+md1,cp+ap+rp
 q=20*b['mub',p]*b['Bound','XiIota','Absolut',p]/(1-b['mu',p])
 numerator=bet('CPhi','Lower')-bet('ap')-bet('Rp')
 assert numerator>0 and 1/kl>0 and 0<=q<1
 print('phase',p,'f2',b['boundF2',p], 'afmin',bet('af','Lower'),'afmin+r',1/kl,'lower Phi',numerator,'q',q)
 print('overrides',z.count_comparisons)
 if checks is not None:checks.update(lower_phi=numerator,denominator=1/kl,geometric=q,af_min=bet("af","Lower"),f2=b["boundF2",p])
 if initial_p is not None:return b["boundF2",p]
 results=[]
 fi=[arb(s) for s in '.006898 .056411 .090520 .037079 .024968 .01433'.split()] if start is None else start
 for n,l,vs in [(1,6,[()]),(0,0,[(1,),(2,),(1,1)]),*((1,l,[(1,),(2,),(1,1)]) for l in range(4))]:
  estimates=[]
  for v in vs:
   I=lambda n,l:AK(10,n,l,v)
   N=n+1;h=l+1
   w=(t*kl*I(N+1,h)+M*kl**2*(af*I(N+2,h+1)+md2*I(N+2,h))+arb(4)/10*(kl**2*t*s*I(N+1,h)+kl**3*M*s**2*I(N+2,h)))*g**N
   u=g**(n+2)*I(n+2,l+1)
   c1=2*g**n*arb(2)/10*(t**2*kl**2*I(n+1,l+1)+2*t*M*s*kl**3*I(n+2,l+1)+M**2*s**2*kl**4*I(n+3,l+1))
   c2=4*g**(n+1)*arb(2)/10*(t*kl*I(n+1,l)+M*s*kl**2*I(n+2,l))
   estimates.append(lo((n+2)*w+u+c1+c2,(2*w.sqrt()+u.sqrt())**2+n*w))
  results.append(hi(*estimates))
 print('derivative', [w.str(14) for w in results])
 print('weighted_out',[(a+width*c).str(14) for a,c in zip(fi,results)])
 print('weighted_slack',[(w-a-width*c).str(14) for w,a,c in zip(x[3:],fi,results)])
 return b["boundF2",p],[a+width*c for a,c in zip(fi,results)]
x=list(map(arb,'1.0100 1.219 1.00262 .01514 .07062 .13626 .06375 .04356 .02946'.split()))
if __name__=='__main__':
 g,ws=calc(x)
 assert g < x[1] and all(a<b for a,b in zip(ws,x[3:]))
 calc(x,arb('16972096665/321732209477'))
