from fractions import Fraction as F
from functools import lru_cache
from math import comb
import sys

D=20;v=D-1;q=F(1,v);H=v*(v-1);K=(17**2+1,18*17)
def L(K,s=0): return 1+F(K-s,v**4-H+s)
L1,L2=(L(k) for k in K)
p2=q*2*L1*L2/(L1+L2)
A=max(L(k)/L(k,36) for k in K)**2*max(L(k)/L(k,2) for k in K)**36
# d=10 edge-punctured NB matrix cube. Build rigorous small intervals from the 2*n^{-5} tail (n>=100).
N=160; previous=[1]+[0]*N
for dim in range(1,11):
    previous=[sum(comb(n,k)**2*previous[n-k] for k in range(n+1)) for n in range(N+1)]
P=[F(comb(2*n,n)*previous[n],D**(2*n)) for n in range(N+1)]
S=[F(1)]+[sum(comb(2*n+j-1,j-1)*a for n,a in enumerate(P)) for j in range(1,5)]
def E(j):
    # binom(2n+j-1,j-1) <= (2+(j-1)/N)^(j-1) n^(j-1)/(j-1)!
    from math import factorial
    return F(2,1)*(2+F(j-1,N))**(j-1)/(factorial(j-1)*(5-j)*N**(5-j)) if j else F(0)
W=lambda j,sg:(1-q)**j*((2*S[j]-S[j-1]) if sg==1 else S[j-1]);
def Wlo(j,sg): return W(j,sg)-((1-q)**j*E(j-1) if sg==1 else 0)
def Whi(j,sg): return W(j,sg)+(1-q)**j*(2*E(j) if sg==1 else E(j-1))
# parity sectors, endpoint quadratic forms for the cube. c+ and c- have opposite signs.
c=q/(1+q); sg=1
Pplus_hi=Whi(3,sg)/(1+c*Wlo(1,sg))**2 -c*Wlo(2,sg)**2/(1+c*Whi(1,sg))**3
c=-q/(1-q);sg=-1
Pminus_lo=Wlo(3,sg)/(1+c*Wlo(1,sg))**2 -c*Wlo(2,sg)**2/(1+c*Wlo(1,sg))**3
assert 1+c*Whi(1,sg)>0
punctured=(Pplus_hi-Pminus_lo)/2
assert punctured<F(31083,500000)
init=A**3*punctured
assert A<F(100111,100000) and init<F(63,1000)
I42=sum(comb(2*n+1,3)*a for n,a in enumerate(P) if n)+F(8,3*N)
assert I42<F(405,1000)
for g2,cap in [(F(5,4),F(787,100000)),(F(13,10),F(79,10000)),(F(7,5),F(793,100000))]:
    T=cap/D;g=g2*18/19
    M=1/(1+F(54,1000))**2-F(63,1000)
    B=3*D*g**4*I42
    assert p2+T<F(54,1000)
    margin=D*T*(M-B*T/2)-1/F('153.59')
    assert margin>0
    print(float(g2),' D delta p <',float(cap),'margin',float(margin))
cube_label = 'B_e³'
try:
    cube_label.encode(sys.stdout.encoding or 'utf-8')
except UnicodeEncodeError:
    cube_label = 'B_e^3'
print('A',float(A),cube_label,float(punctured),'triangle at p2',float(init),'I42',float(I42))
