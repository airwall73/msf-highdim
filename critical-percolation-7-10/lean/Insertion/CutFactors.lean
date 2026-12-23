module

public import Insertion.CutCenter
public import Insertion.CutExact

@[expose] public section


/-! M21–M24 (1577–1592). Split off the point mass in the left
factor of the conversion product. All estimates here are spatial. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

open Plaquette
variable (t : FiveTests hp j) (z : Bounds p (actual hp) (3/500))

def rootAbs (t : FiveTests hp j) := positiveSum (rootF hp) t.root.sample.mass

theorem root_abs : Charge (rootAbs t) (figures j).X (figures j).X' :=
  ⟨pos_size t.root.sample.mass,t.square.sample.paid t.root.sample.mass⟩

theorem psi_abs (hm : 0 < mu p) (i : Dir) (x : Point) :
    |(psiP z i).fn x| + used hp i x ≤ (p:ℝ)*(rootAbs t).fn x := by
  have hu := psi_sides z t hm i x
  have he : (rootAbs t).fn x = ev hp x + odd hp x := (component_add t.root.sample.mass x).symm
  have hv : used hp i x ≤ (p:ℝ)*odd hp x := by
    have hl : |(rootF hp 1).fn x| ≤ odd hp x := by
      apply le_trans _ ((part_sum t.root.sample.mass x false).le_tsum 1
        (fun _ _ => (parity_nn (abs_nonneg _) _ _).1))
      simp [parity,rootF]
    apply le_trans _ (mul_le_mul_of_nonneg_left hl p.property.1)
    unfold used; split
    · exact mul_nonneg p.property.1 (abs_nonneg _)
    exact min_le_left _ _
  rw [he,mul_add,← le_sub_iff_add_le]
  exact abs_le.mpr ⟨by linarith only [hu.2,mul_nonneg p.property.1 (show 0 ≤ ev hp x from component_nn _ _ _)],by linarith only [hu.1,hv]⟩

include t in
theorem psi_tensor {v : Family} {m r : ℝ} (hm : 0 < mu p)
    (hv : ∀ i, Charge (v i) m r) (he : Symmetric (allDir v)) :
    Charge (tensor (psiP z) v) ((p:ℝ)*(figures j).X*(20*m))
      ((p:ℝ)*(figures j).X'*(20*m)+(p:ℝ)*(figures j).X*(20*r)) := by
  apply (((root_abs t).smul p.property.1).prod (all_size hv) he).mono
  have hh (i x) : |(psiP z i).fn x| ≤ (K.scale (p:ℝ) (rootAbs t)).fn x :=
    le_trans (le_add_of_nonneg_right (show 0 ≤ used hp i x by
      unfold used; split; exact le_rfl; exact offset_nn _ _ _)) (psi_abs t z hm i x)
  exact fun x => (major hh x).trans (le_abs_self _)

theorem lead_split (v : Family) (x : Point) :
    (tensor (lead p z.full) v).fn x = mu p*(∑ i, (v i).fn x) + (tensor (psiP z) v).fn x := by
  simp only [tensor,K.collect,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have ha (y) : (lead p z.full i).fn y * (v i).fn (x-y) =
      mu p * ((K.delta 1).fn y * (v i).fn (x-y)) + (psiP z i).fn y * (v i).fn (x-y) := by
    simp only [lead,psiP,K.scale,K.add]; ring
  change convolution (lead p z.full i).fn (v i).fn x = _
  rw [convolution,tsum_congr ha,((conv_sum (K.delta 1) (v i) x).mul_left (mu p)).tsum_add
      (conv_sum (psiP z i) (v i) x),tsum_mul_left]
  simp [K.delta,atom,ite_mul,K.prod,convolution]

include t in
theorem xi_charge (h : Window p) :
    Charge z.full.xi ((figures j).X-676/10^5) ((figures j).X'-676/10^5) := by
  have hc := shares hp h
  have hn := root_abs t
  have H (w : Point → ℝ) (hw : ∀ x, 0 ≤ w x) (m : ℝ)
      (hl : 338/10^5 ≤ ∑ x ∈ shell, share hp x * w x)
      (hh : ∀ s : Finset Point, ∑ x ∈ s, |(rootAbs t).fn x| * w x ≤ m)
      (s : Finset Point) : ∑ x ∈ s, |z.full.xi.fn x| * w x ≤ m-676/10^5 := by
    have ha := sum_le_sum_of_subset_of_nonneg (show s ⊆ s ∪ shell from subset_union_left)
      (fun x _ _ => mul_nonneg (abs_nonneg (z.full.xi.fn x)) (hw x))
    have hb := hl.trans (sum_le_sum_of_subset_of_nonneg (show shell ⊆ s ∪ shell from subset_union_right)
      (fun x _ _ => mul_nonneg (share_nn _ _) (hw x)))
    have hd := (sum_le_sum (s:=s ∪ shell) fun x _ => mul_le_mul_of_nonneg_right
      ((xi_cancel z t x).trans (le_abs_self _)) (hw x)).trans (hh _)
    simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum] at hd
    linarith only [ha,hb,hd]
  refine ⟨z.full.xi.sum.abs.tsum_le_of_sum_le ?_, H _ (fun x => sq_nonneg _) _ hc.2 hn.trace⟩
  intro s
  simpa only [mul_one] using H (fun _ => 1) (fun _ => zero_le_one) (figures j).X
    (by simpa using hc.1) (fun u => by simpa only [mul_one] using
      (((rootAbs t).sum.abs.sum_le_tsum u (fun _ _ => abs_nonneg _)).trans hn.size)) s

end C710.NoBLE.Directed.Spatial.Cut
