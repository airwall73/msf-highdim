"""Conservative wrappers for corrected comparison to Lemma 5.3-5.4; call just after notebook cells 34/35."""
def conservative_cells(z, j):
 c=z.cells;d=z.d;D=2*d
 for s in ['i','o']:
  if j==34:
   for k in [('Bound','Pi','alpha','lower',0,s),('Bound','Psi','lower',0,s),('Bound','Pi',1,'Lower',s)]:c[k]=0
  if j==35:
   b=lambda *a:c['Bound',*a,s];p=c['z',s];r=c['mubOverMu',s]
   u=b('G',(1,),3); w=b('G','ikNotUsingi',2); w4=b('G','ikNotUsingi',4); t=b('G','twoiNotusingi',2); t4=b('G','twoiNotusingi',4)
   th=max(t,w); th4=max(t4,w4)
   # (5.30): combine its first and last terms algebraically, making the coefficient nonnegative.
   assert 1-2*u-w>0 and 1-u-th>0
   c['Bound','Psi','alphaI','ZeroMinusOne','AroundEi',s]=r*p**2*(2*(D-2)*w4+t4+(2*D-3)*u**2)+(D-2)*r*p**4*2*(1-(1-2*u-w)*(1-u-th))
   # (5.31) use the printed 2 theta2 (the notebook uses w+t).
   c['Bound','Psi','alphaI','OneMinusZero','AroundEi',s]+=(D-2)*r*p**4*(2*th-w-t)
   # (5.32) uses u from the same p; pull vartheta from the explicit input formula when necessary.
   iv=z.run(('Ivalue',1,8,('List',0)),{});vt=d*d*(D*p)**5*c['VarGamma2',s]*iv/((d-1)*(d-2))
   assert 1-p-2*u-2*th4>0 and 1-u-th-vt>0
   c['Bound','Psi','alphaII','ZeroMinusOne','AroundZero',s]=(D-1)*p*b('G',(1,),5)+(D-1)*(D-2)*r*p**4*(1-(1-p-2*u-2*th4)*(1-u-th-vt))
