module

public import C710.Proofs.Exit
public import C710.Proofs.Integrated

@[expose] public section


/-! Exact rational entries in the two continuation tables. -/
noncomputable section
namespace C710.Continuation

open Numeric StartingPoint Bootstrap
open scoped ENNReal

variable {i j : Fin 5} {p q : unitInterval}

/-- P01, lines 768–772. The Γ₂ and six weighted columns, in millionths. -/
def outer (j : Fin 5) : ℝ :=
  ![1148340, 1161513, 1176780, 1196551, 1220102] j / 10^6

def limits (j : Fin 5) (i : Fin 6) : ℝ :=
  ![![8290, 58751, 97015, 41010, 27810, 16699],
    ![9769, 61232, 104010, 45235, 30853, 19230],
    ![11354, 63881, 111614, 49820, 34141, 21960],
    ![13106, 66777, 120173, 54968, 37813, 25001],
    ![15054, 69968, 129853, 60779, 41936, 28407]] j i / 10^6

/-- P11–P15, lines 776–780. The improved columns, in ten-millionths. -/
def inner (j : Fin 5) : ℝ :=
  ![11444476, 11576192, 11730404, 11918931, 12153793] j / 10^7

def smaller (j : Fin 5) (i : Fin 6) : ℝ :=
  ![![80184, 584776, 967921, 407620, 275524, 164365],
    ![94996, 609597, 1037996, 449949, 306003, 189722],
    ![110893, 636142, 1114294, 495943, 338983, 217098],
    ![128220, 664884, 1198796, 546788, 375265, 247155],
    ![147719, 696806, 1295713, 604964, 416540, 281255]] j i / 10^7

/-- N15, lines 566–569. Six initial bounds in billionths. -/
def initial (i : Fin 6) : ℝ :=
  ![6897477,56409867,90518644,37077718,24966347,14328973] i / 10^9

def left (j : Fin 5) : unitInterval :=
  ⟨endpoint j.val,by fin_cases j <;> constructor <;> norm_num [endpoint,pTwo,width]⟩

def right (j : Fin 5) := endpoint (j.val+1)

theorem first_left : left 0 = start := Subtype.ext (by simp [left,endpoint,start])

theorem last_right : right 4 = pTwo + width/20 := by norm_num [right,endpoint,width]

theorem range (j : Fin 5) : (left j : ℝ) ≤ right j := by
  change endpoint j.val ≤ endpoint (j.val+1)
  unfold endpoint
  push_cast
  linarith [show 0 < width by norm_num [width]]

theorem adjacent (h : i.val+1 = j.val) : right i = (left j : ℝ) :=
  congrArg endpoint h

/-- P11–P16, lines 768–780. All 35 improvements are strict and every Γ₂
is below 1.25. These are comparisons of the printed constants only. -/
theorem strict (j : Fin 5) :
    0 < outer j ∧ outer j < 5/4 ∧ inner j < outer j ∧
      ∀ i, 0 < limits j i ∧ smaller j i < limits j i := by
  fin_cases j <;> refine ⟨?_,?_,?_,fun i => ?_⟩
  all_goals try fin_cases i
  all_goals norm_num [outer,inner,smaller,limits]

/-- P02, lines 566–569 and 782. The initial data fit the first box. -/
theorem starts : 1126388/10^6 < outer 0 ∧ ∀ i, initial i < limits 0 i := by
  constructor
  · norm_num [outer]
  intro i
  fin_cases i <;> norm_num [initial,limits]

/-- P02, lines 782–787. The preceding outer box fits strictly in the next. -/
theorem nesting (h : i.val+1 = j.val) :
    outer i < outer j ∧ ∀ u, limits i u < limits j u := by
  fin_cases i <;> fin_cases j <;> norm_num at h
  all_goals refine ⟨?_,fun u => ?_⟩
  all_goals try fin_cases u
  all_goals norm_num [outer,limits]

end C710.Continuation
