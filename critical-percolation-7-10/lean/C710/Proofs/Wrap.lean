module

public import C710.Proofs.SmoothShell
public import Mathlib.Algebra.Order.ToIntervalMod

@[expose] public section


/-! Periodization of the cutoff. All translates have a collar on
which the cutoff is one, so their derivatives agree on overlaps. -/

noncomputable section
namespace C710.Deconvolution.Wrap

open Real Filter Topology

variable {d : ℕ} {k : Frequency d} {x : Site d} {L : ℝ}

def shift (x : Site d) : Frequency d := fun i => (x i : ℝ)*(2*π)

def offset (k : Frequency d) : Site d := fun i =>
  toIcoDiv (by positivity : 0 < 2*π) (-π) (k i)

theorem representative (k : Frequency d) : k - shift (offset k) ∈ torusBox d := by
  have h (i : Fin d) := sub_toIcoDiv_zsmul_mem_Ico (by positivity : 0 < 2*π) (-π) (k i)
  simp only [Set.mem_Ico,zsmul_eq_mul] at h
  exact ⟨fun i => (h i).1,fun i => (h i).2.le.trans (by linarith)⟩

theorem radius (hk : k ∈ torusBox d) : ‖k‖ ≤ π :=
  (pi_norm_le_iff_of_nonneg pi_pos.le).mpr
    fun i => by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hk.1 i,hk.2 i⟩

theorem separate {x y : Site d} (h : x ≠ y) : 2*π ≤ ‖shift x - shift y‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hh : (1:ℝ) ≤ |((x i:ℝ)-y i)| := by
    exact_mod_cast (show (1:ℤ) ≤ |x i - y i| by rw [le_abs]; omega)
  refine le_trans ?_ (norm_le_pi_norm (shift x - shift y) i)
  rw [Real.norm_eq_abs,Pi.sub_apply,shift,shift,← sub_mul,abs_mul,abs_of_pos
    (by positivity : 0 < 2*π)]
  exact le_mul_of_one_le_left (by positivity) hh

theorem far (hL : 1 ≤ L) (hk : 2 ≤ ‖k‖) : (smooth d).χ L k = 1 := by
  have hl : 2 ≤ L * frequencyNorm k := (hk.trans (Marked.norm_le k)).trans
    (le_mul_of_one_le_left (Real.sqrt_nonneg _) hL)
  apply smoothTransition.one_of_one_le
  unfold param
  nlinarith

def value (L : ℝ) (k : Frequency d) :=
  (smooth d).χ L (k - shift (offset k))

/-- D03, D06, lines 341–343 and 357–364. On the extended fundamental
box the periodic representative agrees with the Euclidean cutoff. -/
theorem collar (hL : 1 ≤ L) (hk : ‖k - shift x‖ < π+1) :
    value L k = (smooth d).χ L (k - shift x) := by
  unfold value
  by_cases hx : offset k = x
  · rw [hx]
  have h := separate hx
  have hh := norm_sub_le (k - shift x) (k - shift (offset k))
  rw [show (k - shift x) - (k - shift (offset k)) = shift (offset k) - shift x by abel] at hh
  rw [far hL (by linarith [pi_gt_three] : 2 ≤ ‖k - shift (offset k)‖),
    far hL (by linarith [pi_gt_three,radius (representative k)] : 2 ≤ ‖k - shift x‖)]

theorem local_value (hL : 1 ≤ L) (hk : k - shift x ∈ torusBox d) :
    value L =ᶠ[𝓝 k] fun u => (smooth d).χ L (u - shift x) := by
  have ho : ‖k - shift x‖ < π+1 := by linarith [radius hk]
  filter_upwards [(continuous_id.sub (continuous_const (y := shift x))).norm.continuousAt.eventually
    (gt_mem_nhds ho)] with u hu
  exact collar hL hu

theorem on_box (hL : 1 ≤ L) (hk : k ∈ torusBox d) :
    value L =ᶠ[𝓝 k] (smooth d).χ L := by
  have h : shift (0:Site d) = 0 := by ext; simp [shift]
  simpa [h] using local_value (x := 0) hL (k := k) (by simpa [h] using hk)

theorem periodic (hL : 1 ≤ L) (x : Site d) (k : Frequency d) :
    value L (k + shift x) = value L k := by
  have he : (k + shift x) - shift (offset k + x) = k - shift (offset k) := by
    ext i
    simp [shift,add_mul]
  rw [collar hL (x := offset k + x) (by rw [he]; linarith [radius (representative k)]),he]
  rfl

end C710.Deconvolution.Wrap
