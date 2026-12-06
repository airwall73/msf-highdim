"""Three cases in each row of Fitzner--van der Hofstad Tables 11--12."""
from pathlib import Path
from math import comb
from audited_walk_unroll import walks
from noble_arb_tables import arb,hi,lo

def install(c):
    for s in ('i','o'):
        p=c.cells['z',s]
        u=2*c.d*p
        p_min=(arb('16972096665/321732209477') if s=='o' else p)
        # All rows also remain valid on a smaller positive-p bin.
        umin=2*c.d*p_min
        def bound(*indices):
            return c.cells['Bound',*indices,s]
        def neighbor(k,m):
            # 0 or more specified exact steps are included in m and do
            # not add a variable split; all other k legs are free.
            short=sum(comb(n-m+k-1,k-1)*walks.get((n,1),(0,0))[0]*p**n for n in range(m,11))
            tail=u**11*sum(comb(11-m+k-j-1,k-j)*c.unweighted_kernel(s,j,11,'neighbor') for j in range(1,k+1))
            return lo(short+tail,u**m*c.unweighted_kernel(s,k,m,'neighbor'))
        def V(k,j):
            return c.unweighted_kernel(s,k,j,'all')
        mass=bound('Bubble',2)/2
        two=neighbor(2,2)
        three=neighbor(3,3)
        t4=bound('Triangle',4)
        op3=bound('OpenTriangle',3)
        op4=bound('OpenTriangle',4)
        b3=bound('OpenBubble',3)
        for b in range(3):c.cells['Bound','Bbar2i',0,b,s]=0
        c.cells['Bound','Bbar2i',1,0,s]=mass*b3
        c.cells['Bound','Bbar2i',1,1,s]=mass*b3/umin
        c.cells['Bound','Bbar2i',1,2,s]=mass*u**2*V(2,2)
        c.cells['Bound','Bbar2i',2,0,s]=mass*op4+two*t4+t4*op3
        c.cells['Bound','Bbar2i',2,1,s]=(mass*op4+t4*op3)/umin+two*three
        c.cells['Bound','Bbar2i',2,2,s]=mass*u**3*V(3,3)+two*hi(op3,bound('Triangle',3))+t4*u**2*V(3,2)
