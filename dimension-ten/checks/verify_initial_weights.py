"""Check the initial weighted diagram bounds on every lattice-site orbit."""
from functools import lru_cache
from noble_arb_tables import arb, I, shifts, hi

def partitions(n,limit):
    if n==0:
        yield ()
        return
    for j in range(1,min(limit,n)+1):
        for rest in partitions(n-j,j):
            yield (j,)+rest
def shell(n):
    return list(partitions(n,n))
@lru_cache(None)
def weighted(n,l,x):
    if l:return sum(m*weighted(n,l-1,y) for y,m in shifts(10,x,1).items())/20
    r=sum(k*k for k in x)
    if n==0:return r*I(10,1,0,x)
    return (I(10,3,0,x)+(r-1)*I(10,2,0,x))/3
A=arb(18)/19
spec=[(1,6,True),(0,0,False),*((1,l,False) for l in range(4))]
caps=list(map(arb,'.006898 .056411 .090520 .037079 .024968 .014330'.split()))
for (n,l,root),cap in zip(spec,caps):
    if root:
        upper=weighted(n,l,())
    else:
        far=hi(*(I(10,n+2,0,x) for x in shell(8)))+hi(*(I(10,n+3,0,x) for x in shell(6)))/10
        restricted=hi(*(weighted(n,l,x) for r in (1,2) for x in shell(r)))
        intermediate=hi(*(weighted(n,l,x) for r in range(3,8) for x in shell(r)))
        assert intermediate<restricted and far<restricted
        upper=restricted
    assert A**(n+1)*upper<cap
    print(n,l,A**(n+1)*upper,'<',cap)
