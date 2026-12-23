module

public import Insertion.PivotChecks
public import Insertion.Limits13

@[expose] public section


/-! N21–N24I, P04, P11–P15. Rational comparisons for the product rule
at lines 682–738, 769–792. Costs use the same six orbit bounds on every row. -/
noncomputable section
namespace C710.Continuation.Derivative
open NoBLE.Finite (val)
open scoped ENNReal

/-- The trace constants A,B,C, first derivative constants D,E and geometric cap q. -/
structure Parameters where
  A : ℕ
  B : ℕ
  C : ℕ
  D : ℕ
  E : ℕ
  q : ℕ

def params : Fin 5 → Parameters :=
  ![⟨260349835505964722,1214956357991951697,1022289930547824594,169387219541874734,1455583513274197409,6172554400886289⟩,
    ⟨294561275175420336,1244176128263460464,1106235913735886190,189761547611217681,1514176723835205429,6273978578006263⟩,
    ⟨335562838890177209,1278592695372142117,1208215275454064046,213721723630142212,1583860977037738145,6382377444504030⟩,
    ⟨386999562117927584,1320987533285411143,1338249933940441867,243121106218442310,1670587819767273341,6501274085180105⟩,
    ⟨453101536987702215,1374422578990971631,1508826367288528852,279905356308963418,1781139011359634763,6632520261679491⟩]

/-- Six costs relative to (n,l). Indices ab stand for (n+a,l+b). -/
structure Integrals where
  i10 : ℕ
  i11 : ℕ
  i20 : ℕ
  i21 : ℕ
  i31 : ℕ
  i32 : ℕ

def table : Fin 6 → Integrals :=
  ![⟨5469994910802493,3499420862239494,17685755734233365,12731117488482362,80551926944055930,66976881181319490⟩,
    ⟨251175647308495786,59543747888261072,322969260215502729,86519986463846778,156503214260054049,82041038807872073⟩,
    ⟨322969260215502729,86519986463846778,485833455098811305,156503214260054049,391946327549163539,254659369502965953⟩,
    ⟨86519986463846778,38836308505037686,156503214260054049,82041038807872073,254659369502965953,174237588884028091⟩,
    ⟨38836308505037686,18276708903801996,82041038807872073,43006989220621565,174237588884028091,144874129406115776⟩,
    ⟨18276708903801996,11692496514893443,43006989220621565,29561789955585090,144874129406115776,126278701559926102⟩]

def degree (i : Fin 6) : ℕ := ![1,0,1,1,1,1] i
def gamma (j : Fin 5) := alpha * outer j

def w (j : Fin 5) (i : Fin 6) :=
  let b := params j
  let t := table i
  gamma j ^ (degree i+1) * (val b.A * val t.i21 + val b.B * val t.i32 + val b.C * val t.i31)

def derivative (j : Fin 5) (i : Fin 6) :=
  let b := params j
  let t := table i
  let g := gamma j
  let n := degree i
  2*w j i + g^(n+2)*val t.i21 +
    2/5*g^n*((val b.D)^2*val t.i11 + 2*val b.D*val b.E*val t.i21 + (val b.E)^2*val t.i31) +
    4/5*g^(n+1)*(val b.D*val t.i10 + val b.E*val t.i20)

theorem geometric (j : Fin 5) : val (params j).q < 7/1000 := by
  fin_cases j <;> norm_num [params,val]

set_option maxHeartbeats 4000000 in
theorem margins (j : Fin 5) (i : Fin 6) :
    derivative j i + degree i * w j i ≤ allowance j i := by
  fin_cases j <;> fin_cases i <;>
    norm_num [derivative,degree,gamma,w,params,table,val,alpha,outer,allowance,smaller,seed,limits,initial]

end C710.Continuation.Derivative
