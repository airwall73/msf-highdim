module

public import Insertion.SpatialExpansion

@[expose] public section


/-! N29, lines 749 and 1577–1584. Absolute mass calculus for the spatial conversion series. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace K

def size (f : K) := ∑' x, |f.fn x|

theorem positive (f : K) : 0 ≤ f.size := tsum_nonneg fun _ => abs_nonneg _

theorem triangle (f g : K) : (f.add g).size ≤ f.size + g.size :=
  ((f.add g).sum.abs.tsum_le_tsum (fun _ => abs_add_le _ _)
    (f.sum.abs.add g.sum.abs)).trans_eq (f.sum.abs.tsum_add g.sum.abs)

theorem triangle_sub (f g : K) : (f.sub g).size ≤ f.size + g.size :=
  ((f.sub g).sum.abs.tsum_le_tsum (fun _ => abs_sub _ _)
    (f.sum.abs.add g.sum.abs)).trans_eq (f.sum.abs.tsum_add g.sum.abs)

theorem size_scale (c : ℝ) (f : K) : (scale c f).size = |c| * f.size := by
  simp only [size,scale,abs_mul,tsum_mul_left]

theorem size_push (i : Dir) (f : K) : (push i f).size = f.size :=
  (Equiv.subRight (edge i)).tsum_eq fun x => |f.fn x|

theorem size_delta (c : ℝ) : (delta c).size = |c| := by
  simp [size,delta,atom,apply_ite abs]

theorem size_prod (f g : K) : (f.prod g).size ≤ f.size * g.size := by
  let W := fun b : Point × Point => |f.fn b.1| * |g.fn b.2|
  have h : Summable W := by
    simpa only [W,Real.norm_eq_abs,abs_mul] using f.sum.norm.mul_norm g.sum.norm
  have hs := h.comp_injective (displacements 10).injective
  unfold size
  rw [f.sum.abs.tsum_mul_tsum g.sum.abs h,← (displacements 10).tsum_eq]
  change _ ≤ ∑' t, (W ∘ (displacements 10)) t
  rw [hs.tsum_prod]
  refine (f.prod g).sum.abs.tsum_le_tsum (fun x => ?_) hs.prod
  have hf := ((f.sum.norm.mul_norm g.sum.norm).of_norm.comp_injective
    (displacements 10).injective).prod_factor x
  change |∑' y, f.fn y * g.fn (x-y)| ≤ ∑' y, |f.fn y| * |g.fn (x-y)|
  simpa only [Function.comp_apply,displacements,Equiv.coe_fn_mk,Real.norm_eq_abs,abs_mul]
    using norm_tsum_le_tsum_norm hf.norm

theorem size_collect {α : Type} (s : Finset α) (f : α → K) :
    (collect s f).size ≤ ∑ i ∈ s, (f i).size := by
  have h := hasSum_sum (s:=s) fun i _ => (f i).sum.abs.hasSum
  exact ((collect s f).sum.abs.tsum_le_tsum
    (fun _ => abs_sum_le_sum_abs _ _) h.summable).trans_eq h.tsum_eq

theorem size_tensor {v w : Family} {a b : ℝ} (hv : ∀ i, (v i).size ≤ a)
    (hw : ∀ i, (w i).size ≤ b) : (tensor v w).size ≤ 20*a*b := by
  apply (size_collect univ _).trans
  have ha : 0 ≤ a := (positive _).trans (hv (true,0))
  apply (sum_le_sum (s:=univ) fun i _ =>
    ((v i).size_prod (w i)).trans (mul_le_mul (hv i) (hw i) (positive _) ha)).trans_eq
  rw [sum_const,card_univ,show Fintype.card Dir = 20 by decide,nsmul_eq_mul]
  push_cast
  ring

end K

theorem size_summed {f : ℕ → K} {a : ℝ} (h : Bound f a)
    (h' : Summable fun u : ℕ × Point => (f u.1).fn u.2) :
    (summed f h').size ≤ a := by
  obtain ⟨g,hg,hf⟩ := h
  have hh := h'.abs
  have he : (∑' x, ∑' n, |(f n).fn x|) = ∑' n, ∑' x, |(f n).fn x| :=
    Summable.tsum_comm (f:=fun n x => |(f n).fn x|) hh
  have ht (x) : |(summed f h').fn x| ≤ ∑' n, |(f n).fn x| := by
    simpa only [Real.norm_eq_abs] using! norm_tsum_le_tsum_norm (h'.prod_symm.prod_factor x).norm
  exact ((summed f h').sum.abs.tsum_le_tsum ht hh.prod_symm.prod).trans
    (he.trans_le ((hh.prod.tsum_le_tsum hf hg.allowance.sum).trans hg.allowance.bound))

end C710.NoBLE.Directed.Spatial
