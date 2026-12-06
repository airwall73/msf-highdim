"""Explicit positive convolution majorants for FH Table 9 and B.1--B.5."""

def install(calc):
    for phase in ('i', 'o'):
        degree = 2 * calc.d
        p = calc.cells['z', phase]
        t = degree * p
        def kernel(n, l, place):
            return calc.unweighted_kernel(phase, n, l, place)
        def put(a, b, value):
            calc.cells['Bound', 'AiotaNonRep', a, b, phase] = value
        # The two Table 9 diagrams for (0,1) contain two prescribed single
        # bonds. In the first, the remaining path has length >=2. In the
        # second, there are two remaining paths, each with length >=1.
        put(0, 1, t**4 * (kernel(1, 4, 'origin') + kernel(2, 4, 'origin')))
        put(0, 2, t**4 * kernel(3, 4, 'origin'))
        for a, place in ((1, 'neighbor'), (2, 'off')):
            put(a, 1, t**2 * kernel(2, 2, place))
            put(a, 2, t**3 * kernel(3, 3, place))
