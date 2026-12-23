module

public import Insertion.TrackTip

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Translate both bridge bounds to arbitrary incoming directions and retain the deletion at the terminal visit. -/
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

theorem pin_weight (h : Zone p j) (hw : pinned p j) (i : Dir) (S : Finset Point) :
    (∑ b ∈ S, bridge p i b * R b) ≤ coreSquare j / 20 := by
  let D := S.map (align i).a.symm.toEquiv.toEmbedding
  let f := fun k x => bridge p k x * R x
  have hr (k : Dir) (x : Point) : f k ((align k).a x) = f firstDir x := by
    simp only [f,R,rotation_length,show bridge p k ((align k).a x) = bridge p firstDir x by
      simpa only [maps_first] using rotate p (align k) firstDir x]
  obtain ⟨t,ht⟩ := averaged D f (fun k x => mul_nonneg (bridge_nn _ _ _) (R_nn _)) hr
  have he : (∑ b ∈ S, bridge p i b * R b) = ∑ b ∈ D, f firstDir b := by
    unfold D
    rw [sum_map]
    refine sum_congr rfl fun b _ => ?_
    simpa [f] using hr i ((align i).a.symm b)
  simp only [f,← sum_mul] at ht
  rw [he,le_div_iff₀ (by norm_num : (0:ℝ)<20),mul_comm]
  exact ht.trans ((bridge_bound h.sub h.lo h.hi h.ir h.win h.detour hw t).2.trans (fit_square j))

theorem pinned_weight (h : Zone p j) (hw : pinned p j) (i : Dir) (u : Point) (A : Finset Point) :
    (p:ℝ)*∑ b ∈ A, restricted p (touch {next i u}) u b *
      restricted p (touch {u}) (next i u) b * R (b-u) ≤ coreSquare j/20 := by
  have ht := pin_weight h hw (rev i) (A.map (Equiv.subRight u).toEmbedding)
  rw [sum_map] at ht
  rw [mul_sum]
  apply le_trans _ ht
  refine sum_le_sum fun b _ => ?_
  rw [shift_removal p u (next i u) b u,shift_removal p (next i u) u b u,
    sub_self,show next i u-u = edge (rev i) by rw [next,opposite]; abel,
    mul_comm (restricted _ _ _ _),← mul_assoc,← mul_assoc]
  exact le_rfl

def bridgeFee (p : unitInterval) (j : Fin 6) (a u z : Point) (i : Dir) (b : Point) :=
  restricted p (touch {next i u}) z b * restricted p (touch {u}) (next i u) b *
    moveD j (b-a)

theorem bridge_fee (h : Zone p j) (A Y : Finset Point) (B : Config) (a u z : Point) (i : Dir) :
    arrive p A (weightedEnds p Y a) B u z i ≤
      (∑ b ∈ A.erase (next i u), bridgeFee p j a u z i b) +
      (∑ b ∈ A.erase (next i u), fanTerm p Y a z i u b)/2 := by
  rw [leg_unfold,Finset.sum_div,← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have hh : restricted p (B ∪ touch {next i u}) z b ≤ restricted p (touch {next i u}) z b :=
    measureReal_mono fun _ hg => extend (Set.sdiff_subset_sdiff Set.Subset.rfl Set.subset_union_right) hg
  have he := (res_tau p (B ∪ touch {next i u}) z b).trans_eq (Lace.translate nn p _ _)
  simp only [weightedEnds,lastCost,add_mul,div_mul_eq_mul_div,mul_assoc,sum_add_distrib,← mul_sum,
    ← sum_div,mul_add,← mul_div_assoc]
  rw [bridgeFee,mul_assoc]
  exact add_le_add (mul_le_mul hh (mul_le_mul_of_nonneg_left (shift_double h Y b a)
    (res_nn _ _ _ _)) (mul_nonneg (res_nn _ _ _ _) (sum_nonneg fun _ _ =>
    mul_nonneg measureReal_nonneg (R_nn _))) (res_nn _ _ _ _))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (sum_nonneg fun _ _ =>
      mul_nonneg (tsum_nonneg (fork_nn _ _ _ _)) (R_nn _))) (by norm_num))

def pinEnd (j : Fin 6) :=
  coreMass j*tD j + mD j*coreSquare j +
    zMax*(fSame j*(fullCap j+3/100/4) + fullCap j*closedPrice j)/2

theorem end_same (h : Zone p j) (hw : pinned p j) (A Y : Finset Point)
    (B : Config) (u : Point) (i : Dir) :
    (p:ℝ)*arrive p A (weightedEnds p Y u) B u u i ≤ pinEnd j/20 := by
  let D := A.erase (next i u)
  have hr := mul_le_mul_of_nonneg_right (pinned_pair h hw i u D) (tD_nn j)
  have hs := mul_le_mul_of_nonneg_left (pinned_weight h hw i u D) (mD_nn j)
  have hv : (p:ℝ)*(∑ b ∈ D, bridgeFee p j u u u i b) ≤
      (coreMass j*tD j + mD j*coreSquare j)/20 := by
    simp only [bridgeFee,moveD,mul_add,sum_add_distrib,
      mul_left_comm (_ * _) (mD j),← sum_mul,← mul_sum]
    linarith only [hr,hs]
  have hf : ∑ b ∈ D, fanTerm p Y u u i u b ≤ fanCost p j (u-u) (next i u-u) :=
    fork_trace h (incoming i u) u u D Y
  have he : next i u-u = 0-edge i := by rw [next]; abel
  have hn : 0-edge i ≠ 0 := by simp [Plaquette.ne_zero]
  have hh := (same_caps h i).2.2
  rw [openF,ite_eq_right hn] at hh
  rw [fanCost,he,sub_self,middle,zero_add,zero_add,zero_sub,R_neg,
    show R (edge i) = 1 from Plaquette.unit_sq _,← zero_sub] at hf
  have ha := mul_le_mul_of_nonneg_right hh (add_nonneg (full_nn j)
    (by norm_num : (0:ℝ) ≤ 3/100*(1/4)))
  have ht := mul_le_mul_of_nonneg_right h.rate
    (sum_nonneg (s:=D) fun b _ => fan_nn p Y u u i u b)
  apply (mul_le_mul_of_nonneg_left (bridge_fee h A Y B u u u i) p.property.1).trans
  change (p:ℝ) * ((∑ b ∈ D, bridgeFee p j u u u i b) + (∑ b ∈ D, fanTerm p Y u u i u b)/2) ≤ _
  unfold pinEnd zMax
  linarith only [hv,ht,hf,ha]

end C710.NoBLE.Directed.Spatial.Cut.Strip
