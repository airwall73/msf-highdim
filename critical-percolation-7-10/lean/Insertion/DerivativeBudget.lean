module

public import Insertion.Quotient14

@[expose] public section


/-! N21 and P11–P15, lines 664–689 and 769–792. Directed rounding before substitution. -/
noncomputable section
namespace C710.Continuation.Derivative
open Orbit Numeric Spectral Criterion Lace Deconvolution Deconvolution.Endpt Symbol

open NoBLE.Finite (val)

/-- Entries in units of 10⁻²⁸. B is the absolute numerator moment,
M the numerator mass, a and r the linear and remaining denominator
moments. The last three entries bound e, a_F from below and S. -/
structure Budget where
  B : ℕ
  M : ℕ
  a : ℕ
  r : ℕ
  K : ℕ
  e : ℕ
  floor : ℕ
  S : ℕ

def budget : Fin 5 → Budget :=
  ![⟨1597743607664127161418406153,10226835405319721851924524108,10569934855915381330527918649,2093419520106269036472312769,10601652150529698945397644615,226835405319721851924524108,10468701767543199600673322216,1036209682335176727559749850⟩,
    ⟨1770658763041914075450553535,10233195628148582564706207948,10585805416627314625980007011,2297242088292780946550208379,10717002709500935467850178463,233195628148582564706207948,10467986557335693050414853847,1137019428686272867095259645⟩,
    ⟨1969347973996638781535737528,10240134127349781086294132003,10601667002015671509353846834,2531183448967081001655573010,10852410363842940873282660308,240134127349781086294132003,10467251291084883420407391886,1252708470886085043265600521⟩,
    ⟨2206498720119673518124835969,10247955089924458005635197796,10617531031154609891730272116,2809937108936913791673060049,11018411386400268978345397678,247955089924458005635197796,10466479721261986817218237124,1390761226722263027816410198⟩,
    ⟨2493412380004410006815372745,10256840639392022582197134156,10633407991565473998396057094,3146617225558799553118740429,11225794760370459022340162512,256840639392022582197134156,10465674422043195928508267577,1557619167637321634802522472⟩]

def fine (n : ℕ) := (n:ℝ)/10^28
theorem nnfine (n : ℕ) : 0 ≤ fine n := by unfold fine; positivity
theorem nnval (n : ℕ) : 0 ≤ val n := by unfold val; positivity

def Caps (b : Budget) (p : Parameters) : Prop :=
  let A := fine b.a + fine b.r
  let B := fine b.B
  let M := fine b.M
  let K := fine b.K
  B*K+2/5*B*A*K^2 ≤ val p.A ∧
  M*K^2*fine b.a ≤ val p.B ∧
  M*K^2*fine b.r+2/5*M*A^2*K^3 ≤ val p.C ∧
  B*K ≤ val p.D ∧ M*A*K^2 ≤ val p.E

set_option maxHeartbeats 2000000 in
theorem cap_check (j : Fin 5) : Caps (budget j) (params j) := by
  fin_cases j <;> norm_num [Caps,budget,params,fine,val]

theorem supports (j : Fin 5) :
    val (NoBLE.Finite.limits j).cap + fine (budget j).e ≤ fine (budget j).M ∧
    1 ≤ (fine (budget j).floor - fine (budget j).S)*fine (budget j).K := by
  fin_cases j <;> norm_num [budget,NoBLE.Finite.limits,fine,val]

end C710.Continuation.Derivative
