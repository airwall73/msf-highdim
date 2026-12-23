module

public import Insertion.SingleEnd

@[expose] public section


/-! S12/S14. Inputs for the single-end estimate on the ordinary
first order, lines 450–456, 477–486 and 491–501. -/
noncomputable section
namespace C710.HKS.Ends
open Blocks Diagrams Double Spread Criterion Bootstrap
open scoped ENNReal

def b := ENNReal.ofReal (2470/10^6)
def r := ENNReal.ofReal (4530/10^6)
def t := ENNReal.ofReal (5140/10^6)
def l := ENNReal.ofReal (2060/10^6)
def v (G : ℝ≥0∞) := ENNReal.ofReal (60374/10^6) * G
def V (G : ℝ≥0∞) := ENNReal.ofReal (96/1000) * G

variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G : ℝ≥0∞}
  {S : Set (Site d)} {p : unitInterval}

def U (X : PositiveKernel d) (a : Site d) := ∑' u, X u * X (a+u)
def M (X : PositiveKernel d) (k : Frequency d) (a : Site d) := ∑' u, X u * X (a+u) * w k u

structure Input (T X : PositiveKernel d) (k : Frequency d) (G : ℝ≥0∞) : Prop where
  origin : T 0 = 1
  even : ∀ i, X (-i) = X i
  first : ∀ i, i ≠ 0 → T i ≤ X i
  line : ∀ i, X i ≤ l
  bubble : U X 0 ≤ b
  pair : ∀ i, conv T X i ≤ r
  tri : (∑' a, T a * U X a) ≤ t
  swapped : ∀ s, (∑' a, X a * conv T X (s+a)) ≤ t
  loss : ∀ i, M X k i ≤ V G
  originLoss : M X k 0 ≤ v G

theorem U_eq (hx : ∀ i, X (-i) = X i) (a) : U X a = conv X X (-a) := by
  unfold U conv
  exact tsum_congr fun u => by rw [show -a-u = -(a+u) by abel,hx]

theorem M_eq (hx : ∀ i, X (-i) = X i) (k : Frequency d) (a) :
    M X k a = conv (lost k X) X (-a) := by
  unfold M conv lost w
  exact tsum_congr fun u => by rw [show -a-u = -(a+u) by abel,hx]; ac_rfl

theorem inputs (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hs : Summable (tau S p)) (hb : Tails.ConnectionBK S p) (hp : 1 ≤ z S p)
    (hi : z S p = 1 ∨ Inside S p) (hc : Common S)
    (k : Frequency d) (hk : k ∈ torusBox d) :
    Input (positiveTau S p) (smeared S p) k (ENNReal.ofReal (1-stepSymbol S k)) := by
  have hh := Ordinary.ready hd h hu hc hs hp hi
  have hx := (even_lines h p).2
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  refine ⟨?_,hx,?_,hh.line h,?_,?_,?_,?_,?_,?_⟩
  · have he : connection (0:Site d) 0 = Set.univ := by
      ext ω
      simp only [connection,Percolation.openConn,Set.mem_ofPred_eq,Set.mem_univ,iff_true]
      exact SimpleGraph.Reachable.refl _
    simp [positiveTau,tau,he]
  · intro i hi
    simpa [atom,hi] using Deletion.first_step h p i
  · rw [U_eq hx]
    exact hh.two _
  · rw [conv_comm]
    exact hh.cross h
  · have ha := hh.three 0
    rw [conv_comm,conv] at ha
    simp only [U_eq hx,zero_sub] at ha ⊢
    exact ha
  · intro s
    have ha := hh.three s
    rw [conv_assoc,conv_comm (smeared S p) (positiveTau S p),conv] at ha
    rw [← (Equiv.neg (Site d)).tsum_eq]
    simp only [Equiv.neg_apply,hx,← sub_eq_add_neg]
    exact ha
  · intro i
    rw [M_eq hx]
    exact shifted_bubble hd h hu hs hb hp hi hc k hk _
  · have hp' : CubeStep.neighbourCost S p ≤ ENNReal.ofReal (Cost.k^2*Cost.l*(1850/10^6)) := by
      rcases hi with hz|hi
      · exact (hc.start p hz).trans (ENNReal.ofReal_le_ofReal (by norm_num [Cost.k,Cost.l]))
      exact hc.next p hi.1 (hi.regular_step h hn hs)
    have hl : TwoStepLoss S p := hi.elim (fun hz => initial_loss hd h hu hz hc)
      (fun hi => inside_loss hd h hu hs hb hi hc)
    rw [M,ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    simp only [zero_add,← sq,w]
    apply (weighted h hn hp' hl k hk s).trans
    rw [ENNReal.ofReal_mul (by norm_num [Cost.v₀,Cost.k,Cost.l,Cost.g,Cost.e₃])]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (by norm_num [Cost.v₀,Cost.k,Cost.l,Cost.g,Cost.e₃])) _

end C710.HKS.Ends
