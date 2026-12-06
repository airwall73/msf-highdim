"""Verify the five prescribed NoBLE continuation boxes with exact inputs and Arb balls."""
from fractions import Fraction
from math import ceil
from noble_arb_box import arb,calc
from noble_arb_tables import hi,lo

PIVOT=Fraction(16972096665,321732209477)
WIDTH=Fraction(787,100000)
SCALE=20
PARAMETER=arb("1.00262")
INITIAL=list(map(arb,'.006898 .056411 .090520 .037079 .024968 .014330'.split()))
PRESCRIBED=[
 '1.003789 1.148340 .008290 .058751 .097015 .041010 .027810 .016699',
 '1.005285 1.161513 .009769 .061232 .104010 .045235 .030853 .019230',
 '1.006780 1.176780 .011354 .063881 .111614 .049820 .034141 .021960',
 '1.008275 1.196551 .013106 .066777 .120173 .054968 .037813 .025001',
 '1.009771 1.220102 .015054 .069968 .129853 .060779 .041936 .028407',
]
def rational(x):return arb(f'{x.numerator}/{x.denominator}')
def format_upper(ball,digits=7):
 # The use of binary floating point only proposes the displayed decimal.
 # The assertion verifies its relation to the enclosed quantity.
 k=ceil(float(ball)*10**digits)
 while not ball<arb(k)/10**digits:k+=1
 return f'{k//10**digits}.{k%10**digits:0{digits}d}'
def format_lower(ball,digits=7):
 k=int(float(ball)*10**digits)
 while not arb(k)/10**digits<ball:k-=1
 assert k>=0
 return f'{k//10**digits}.{k%10**digits:0{digits}d}'
def verify():
 if not __debug__:raise RuntimeError('run Python without -O; assertions certify the comparisons')
 span=WIDTH/len(PRESCRIBED)
 starts=INITIAL
 last_g=arb(0)
 for j,row in enumerate(PRESCRIBED,1):
  g1,g2,*ws=map(arb,row.split())
  x=[g1,g2,PARAMETER,*ws];t=span*j
  left=PIVOT+(t-span)/SCALE;right=PIVOT+t/SCALE
  if j==1:
   pivot_checks={};ip=calc(x,rational(PIVOT),quiet=True,generic=True,checks=pivot_checks)
   assert ip<g2 and all(a<b for a,b in zip(INITIAL,ws))
   print('Pivot f2 upper',format_upper(ip),'certified initial W caps .006898 .056411 .090520 .037079 .024968 .014330')
  assert last_g<g2 and g2<arb('1.25') and all(a<b for a,b in zip(starts,ws))
  detail={}
  f,w=calc(x,quiet=True,width=rational(span),start=starts,elapsed=rational(t),generic=True,checks=detail)
  true1=rational(19*right)
  assert true1<g1 and f<g2 and all(a<b for a,b in zip(w,ws))
  print(f'Bin {j} has p endpoints {left} and {right}')
  print('  inputs ',row,'fixed c_mu 1.00262')
  print('  outputs',*[format_upper(v) for v in [true1,f,*w]])
  print('  technical lower bounds','Phi >',format_lower(detail['lower_phi']), 'denominator >',format_lower(detail['denominator']),'q upper',format_upper(detail['geometric']))
  # Using the prescribed bounds at the right endpoint makes the next bin independent
  # of decimal display precision and provides strict slack at its left endpoint.
  starts=ws;last_g=g2
 print('All five strict inclusions passed.')
if __name__=='__main__':verify()
