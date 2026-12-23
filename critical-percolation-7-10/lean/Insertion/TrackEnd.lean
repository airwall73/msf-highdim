module

public import Insertion.TrackPin
public import Insertion.TrackOff

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). The terminal moment for distinct entrance and attachment sites. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open ReturnCertificate.Sharp

def atFirst (p : unitInterval) (j : Fin 6) (x : Point) (i : Dir) :=
  pathPair p (x-edge i) * tD j + mD j*spanFee p j x i +
    3*(openF p (x-edge i) * (fullCap j+3/100) + fullCap j * closedPrice j)/2

theorem path_nn (p : unitInterval) (q : Point) : 0 ≤ pathPair p q := by
  unfold pathPair
  split
  · exact le_rfl
  exact add_nonneg (puncture_nn _ _) (reduced_nn _ _ _)

theorem atFirst_nn (h : Zone p j) (x : Point) (i : Dir) : 0 ≤ atFirst p j x i := by
  have ha : 0 ≤ closedPrice j := (reduced_nn _ _ _).trans (cube_origin h)
  have hb : 0 ≤ spanFee p j x i := add_nonneg (folded_nn _ _) (add_nonneg
    (div_nonneg (side_nn _ _) (by norm_num)) (mul_nonneg (mul_nonneg
      (by norm_num) (cap_nn _)) (path_nn _ _)))
  exact add_nonneg (add_nonneg (mul_nonneg (path_nn _ _) (tD_nn _)) (mul_nonneg (mD_nn _) hb))
    (div_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (F_nn _ _)
      (add_nonneg (full_nn _) (by norm_num))) (mul_nonneg (full_nn _) ha))) (by norm_num))

theorem bridge_apart (h : Zone p j) (D : Finset Point) {u z a : Point} (i : Dir)
    (hz : z ≠ u) (ha : a = u ∨ a = z) (hq : u-z-edge i ≠ 0) (hD : next i u ∉ D) :
    ∑ b ∈ D, bridgeFee p j a u z i b ≤
      pathPair p (u-z-edge i)*tD j + mD j*spanFee p j (u-z) i := by
  have he : next i u-z = u-z-edge i := by rw [next]; abel
  let f := fun b => restricted p (touch {next i u}) z b * restricted p (touch {u}) (next i u) b
  have hv (b : Point) : restricted p (touch {next i u}) z b ≤ T p (b-z) :=
    (res_tau _ _ _ _).trans_eq (Lace.translate nn p _ _)
  have hm : ∑ b ∈ D, f b ≤ pathPair p (u-z-edge i) := by
    have ht := fold_full h.sub 1 D z (next i u)
    rw [he,reduce_one] at ht
    rw [pathPair,ite_eq_right hq]
    apply le_trans _ ht
    refine sum_le_sum fun b hb => ?_
    have hh : b ≠ next i u := fun he => hD (he ▸ hb)
    apply mul_le_mul (hv b) _ (res_nn _ _ _ _) (T_nn _ _)
    rw [← neg_sub b (next i u),puncture_neg]
    exact restrict_open _ _ (Ne.symm hh)
  have hh : z-a = -(u-z) ∨ z-a = 0 := by
    rcases ha with h1|h1
    · exact .inl (by rw [h1,neg_sub])
    exact .inr (sub_eq_zero.mpr h1.symm)
  have ht := shifted_pair h (sub_ne_zero.mpr hz.symm) i (D.map (Equiv.subRight z).toEmbedding) hq hh
  rw [sum_map] at ht
  have hw : ∑ b ∈ D, f b * R (b-a) ≤ spanFee p j (u-z) i := by
    apply le_trans _ ht
    refine sum_le_sum fun b _ => ?_
    simp only [Equiv.coe_toEmbedding,Equiv.subRight_apply,joinedPair,
      show z-a+(b-z)=b-a by abel,show u-z-edge i-(b-z)= -(b-next i u) by rw [next]; abel,even_T]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hv b)
      ((res_tau _ _ _ _).trans_eq (Lace.translate nn p _ _)) (res_nn _ _ _ _) (T_nn _ _)) (R_nn _)
  change ∑ b ∈ D, f b * (tD j + mD j*R (b-a)) ≤ _
  simp only [mul_add,mul_left_comm (f _) (mD j),sum_add_distrib,← sum_mul,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right hm (tD_nn _))
    (mul_le_mul_of_nonneg_left hw (mD_nn _))

theorem end_apart (h : Zone p j) (A Y : Finset Point) (B : Config)
    {u z a : Point} (i : Dir) (hz : z ≠ u) (ha : a = u ∨ a = z) :
    arrive p A (weightedEnds p Y a) B u z i ≤ atFirst p j (u-z) i := by
  have he : next i u-z = u-z-edge i := by rw [next]; abel
  by_cases hq : u-z-edge i = 0
  · apply le_trans _ (atFirst_nn h _ _)
    apply sum_nonpos
    intro b _
    split
    · exact le_rfl
    rename_i hb
    rw [← sub_eq_zero.mp (he.trans hq),contact_zero _ _ (Ne.symm hb),zero_mul]
  apply (bridge_fee h A Y B a u z i).trans
  refine add_le_add (bridge_apart h _ i hz ha hq (notMem_erase _ _)) ?_
  have hx : a = z ∨ R ((incoming i u).origin-a) ≤ 1 := by
    rcases ha with he|he
    · right
      change R (next i u-a) ≤ 1
      rw [he,show next i u-u = -edge i by rw [next]; abel,R_neg]
      exact (show R (edge i) = 1 from Plaquette.unit_sq _).le
    exact .inl he
  rw [openF,ite_eq_right hq,← he]
  exact div_le_div_of_nonneg_right (fork_boundary h (incoming i u) z a hx _ Y) (by norm_num)

def offEnd (j : Fin 6) := zMax * (pAverage j * tD j +
  mD j * (avgCap j + (1/40 + 16*openCap j*pAverage j)) +
  3*(fAverage j * (fullCap j+3/100) + fullCap j * closedPrice j)/2)

theorem end_visit (h : Zone p j) (hv : avgBound p j) (A Y : Finset Point) (B : Config)
    {u z a : Point} (hz : z ≠ u) (ha : a = u ∨ a = z) :
    visit p A (weightedEnds p Y a) B u z ≤ offEnd j := by
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun i _ => end_apart h A Y B i hz ha)
    p.property.1).trans
  apply (mul_le_mul_of_nonneg_right h.rate (sum_nonneg fun i _ => atFirst_nn h _ i)).trans
  have hx := sub_ne_zero.mpr hz.symm
  have hp : adj (pathPair p) (u-z) ≤ 20*pAverage j := pair_average h hx
  have hm := mul_le_mul_of_nonneg_right hp (tD_nn j)
  have ho := mul_le_mul_of_nonneg_left (folded_avg h hv hx) (mD_nn j)
  have hh := mul_le_mul_of_nonneg_left hp
    (mul_nonneg (mD_nn j) (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (cap_nn j)))
  have hf := mul_le_mul_of_nonneg_right (openF_avg h hx)
    (add_nonneg (full_nn j) (by norm_num : (0:ℝ) ≤ 3/100))
  simp only [adj,offEnd,zMax,atFirst,spanFee,sum_add_distrib,← sum_mul,← mul_sum,← sum_div,
    project_sum hx,sum_const,nsmul_eq_mul,dir_count] at hm ho hh hf ⊢
  push_cast
  linarith only [hm,ho,hh,hf]


theorem terminal_visit (h : Zone p j) (hw : pinned p j) (hv : avgBound p j)
    (A S : Finset Point) : Travel p A S 0 (pinEnd j) (offEnd j) (max (pinEnd j) (offEnd j)) ∧
      atPivot p A S 0 (pinEnd j) := by
  have he (g : Point) : energy p A S 0 g = weightedEnds p S g := by
    funext i u b
    simp only [energy,Nat.cast_zero,zero_add,div_one]
    rfl
  have hd (B : Config) (u : Point) :
      visit p A (weightedEnds p S u) B u u ≤ pinEnd j := by
    rw [visit,mul_sum]
    have ht := sum_le_sum (s:=univ) fun i _ => end_same h hw A S B u i
    rw [sum_const,nsmul_eq_mul,dir_count] at ht
    exact ht.trans_eq (by ring)
  have hn := (visit_nn (weighted_nn p S 0) p A ∅ 0 0).trans (hd ∅ 0)
  have hh := (visit_nn (weighted_nn p S 0) p A ∅ 0 (edge firstDir)).trans
    (end_visit h hv A S ∅ (Plaquette.ne_zero _) (.inl rfl))
  have ha (B : Config) (u z g : Point) (hg : g = u ∨ g = z) :
      visit p A (energy p A S 0 g) B u z ≤ perVisit (pinEnd j) (offEnd j) u z := by
    rw [he,perVisit]
    split
    · subst z
      rw [hg.elim id id]
      exact hd B u
    exact end_visit h hv A S B (by assumption) hg
  refine ⟨⟨hn,hh,hn.trans (le_max_left _ _),ha,?_⟩,?_⟩
  · intro u z g hg
    apply ((previous_le (energy_nn h A S 0 g) p A u z).trans (ha ∅ u z g hg)).trans
    rw [perVisit]
    split
    · exact le_max_left _ _
    exact le_max_right _ _
  intro B u i
  rw [he]
  exact end_same h hw A S B u i

end C710.NoBLE.Directed.Spatial.Cut.Strip
