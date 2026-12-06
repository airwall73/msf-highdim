"""Positive unrolling bounds. calc read/write uses existing notebook cell keys."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial
from pathlib import Path

walks={}
orbits={}
for line in Path(__file__).with_name('verified_walk_counts.txt').read_text().splitlines():
    n,sig,baw,saw=map(int,line.split())
    walks[n,sig]=(baw,saw)
    if sig not in orbits:
        shape=tuple(i for i in range(10,0,-1) for _ in range((sig>>(4*(i-1)))%16))
        mult=2**len(shape)*factorial(10)//factorial(10-len(shape))
        for count in Counter(shape).values():mult//=factorial(count)
        orbits[sig]=(shape,mult)

def choose_tail(r,j):
    return 1 if j==0 else (comb(r+j-1,j) if r else 0)

def closed_open_at(calc, which, k, m, integral, Ku):
    d=10
    z=calc.cells['z',which]; g=calc.cells['VarGamma2',which]
    # invariant full orbits, even step data for returning short paths
    M=12 if which is None else 0
    def short(sig):
        return sum(comb(n-m+k-1,k-1)*walks.get((n,sig),(0,0))[0]*z**n for n in range(m,11))
    def tail(M,at,op):
        return (2*d*z)**M * sum(choose_tail(M-m,k-j)*g**j *
               (Ku(d,j,M,(1,)) if op else integral(d,j,M,())) for j in range(1,k+1))
    closed=short(0)+tail(12,(),False)
    op= max(short(sig) for sig in orbits if sig) + tail(11,(1,),True)
    return closed, min(op,(2*d*z)**m*g**k*Ku(d,k,m,(1,)))

def set_simple(calc,integral,Ku):
    for which in ('i','o'):
        for k,name in ((2,'Bubble'),(3,'Triangle'),(4,'Square')):
            maxm={2:8,3:5,4:4}[k]
            for m in range(1,maxm+1):
                cl,op=closed_open_at(calc,which,k,m,integral,Ku)
                if m>=2:calc.cells['Bound',name,m,which]=cl
                if m<=4:calc.cells['Bound','Open'+name,m,which]=op

def set_weighted(calc,Ku):
    d=10
    for which in ('i','o'):
        z=calc.cells['z',which];g=calc.cells['VarGamma2',which]
        @lru_cache(None)
        def rest(sig):
            v,_=orbits[sig]
            M=11 if sum(v)%2 else 12
            short=sum(walks.get((n,sig),(0,0))[0]*z**n for n in range(1,11))
            return short+(2*d*z)**M*g*Ku(d,1,M,v)
        old={m:calc.cells['Bound','WeightedBubble',m,which] for m in range(7)}
        off=old[6]
        for t in (5,4,3):
            c=sum(z**t*walks[t,sig][0]*sum(a*a for a in v)*mult*rest(sig)
                  for sig,(v,mult) in orbits.items() if sig and (t,sig) in walks)
            off=off+c;calc.cells['Bound','WeightedBubble',t,which]=off
        for t in (2,1,0):
            calc.cells['Bound','WeightedBubble',t,which]=off+old[t]-old[3]
