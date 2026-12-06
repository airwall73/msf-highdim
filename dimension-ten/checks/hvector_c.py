"""FvH percolation, Appendix C.4.2, directly implementing (C.62)--(C.65)."""
def install(c, minimum=min, maximum=max):
    for s in ('i','o'):
        def b(*idx):
            return c.cells[('Bound',*idx,s)]
        p=c.cells['z',s]
        e=b('G',(1,),3)
        # (C.64), first factor is B_{2,exact1}(w,e): drop the last
        # exact bond by BK, sum w among the neighbors of e other than 0.
        # tau_2(0)=0 for self-avoiding paths; to cover bond-avoiding
        # nonempty loops at 0 also, use the uniformly valid open bubble.
        first = b('OpenBubble',3)
        second=b('OpenBubble',2)
        def A(a,k):
            return maximum(*[b(name,a,k) for name in ('Aiota','AiotaNonRep','AiotaBar','AiotabarNonRep')])
        def H(j,a,k):
            return b('H'+str(j),a,k)
        for k in range(3):
            c63=e*(H(2,0,k)+2*((b('PS',0)-1)*H(2,0,k)+sum(b('PS',a)*H(2,a,k) for a in (1,2)))+
                   2*sum(H(1,0,a)*A(a,k) for a in range(3)))
            c64=first*H(2,1,k)+second*H(2,2,k)+2*(first+second)*(
                A(0,0)*maximum(H(2,1,k),H(2,2,k))+
                H(1,0,0)*maximum(A(1,k),A(2,k)))
            c.cells['Bound','hi',k,s]=p*H(3,1,k)+c63+c64
        for k in range(3):
            c.cells['Bound','hII',k,s]=b('hi',k)+2*sum(b('hi',a)*A(a,k)
                 +sum(b('Piota',a)*A(a,j)*H(2,j,k) for j in range(3)) for a in range(3))
