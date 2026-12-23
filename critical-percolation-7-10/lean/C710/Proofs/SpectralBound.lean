module

public import C710.Proofs.SecondFourier
public import C710.Proofs.LowTerms
public import C710.Proofs.Gap

@[expose] public section


/-! Uniform quotient estimates. The product form avoids dividing at the origin. -/
noncomputable section
namespace C710.Spectral

open Filter Topology Finset Lace Criterion Deconvolution Deconvolution.Endpt

variable {d j : ℕ} {S : Set (Site d)} {f N F T : Site d → ℝ} {B c : ℝ}
  {k : Frequency d} {i : Fin d} {p : unitInterval}

/-- SF and NF, lines 511 and 812. Differentiate TF = N twice at every
frequency on the full periodic extension. -/
theorem identities (ht : Finite T) (hf : Finite F) (hn : Finite N)
    (he : ∀ k, fourier T k * fourier F k = fourier N k) (i : Fin d) (k : Frequency d) :
    raw T i k 0 * raw F i k 0 = raw N i k 0 ∧
    raw T i k 1 * raw F i k 0 + raw T i k 0 * raw F i k 1 = raw N i k 1 ∧
    (raw T i k 2 * raw F i k 0 + raw T i k 1 * raw F i k 1) +
    (raw T i k 1 * raw F i k 1 + raw T i k 0 * raw F i k 2) = raw N i k 2 := by
  have h0 (l : Frequency d) : raw T i l 0 * raw F i l 0 = raw N i l 0 := by
    simpa only [raw_zero] using he l
  have h1 (l : Frequency d) : raw T i l 1 * raw F i l 0 + raw T i l 0 * raw F i l 1 =
      raw N i l 1 := by
    have hh := (ht.derivative (by decide : 0+1 ≤ 2) i l 0).mul
      (hf.derivative (by decide : 0+1 ≤ 2) i l 0)
    have heq : (fun t : ℝ => raw T i (l+Pi.single i t) 0) *
        (fun t : ℝ => raw F i (l+Pi.single i t) 0) =
        fun t => raw N i (l+Pi.single i t) 0 := funext fun _ => h0 _
    rw [heq] at hh
    simpa using hh.unique (hn.derivative (by decide : 0+1 ≤ 2) i l 0)
  refine ⟨h0 k,h1 k,?_⟩
  have hh := ((ht.derivative (by decide : 1+1 ≤ 2) i k 0).mul
    (hf.derivative (by decide : 0+1 ≤ 2) i k 0)).add
    ((ht.derivative (by decide : 0+1 ≤ 2) i k 0).mul (hf.derivative (by decide : 1+1 ≤ 2) i k 0))
  simp only [Pi.mul_def,Pi.add_def,h1] at hh
  simpa using hh.unique (hn.derivative (by decide : 1+1 ≤ 2) i k 0)

def low (B c : ℝ) := B/c
def first (B c D R : ℝ) := (D*B*R^2 + low B c * D * B)/c
def high (B c D R : ℝ) := (B*R^2 + 2 * first B c D R * D * B + low B c * B)/c
def budget (B c D R : ℝ) := 1 + low B c + first B c D R + high B c D R

theorem budget_pos (hB : 0 < B) (hc : 0 < c) {D R : ℝ} (hD : 0 ≤ D) :
    0 < budget B c D R := by unfold budget high first low; positivity

/-- SF and NF, lines 511 and 812. The product identities give the three
scaled bounds with one constant, independent of the subcritical parameter. -/
theorem estimates {r D R : ℝ} (hr : 0 < r) (hR : r ≤ R) (hD : 0 ≤ D)
    (hB : 0 < B) (hc : 0 < c) {t u v a b e x y w : ℂ}
    (h0 : t*a = x) (h1 : u*a + t*b = y) (h2 : (v*a + u*b) + (u*b + t*e) = w)
    (ha : c*r^2 ≤ ‖a‖) (hb : ‖b‖ ≤ D*r*B) (he : ‖e‖ ≤ B)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ D*r*B) (hw : ‖w‖ ≤ B) :
    ‖t‖ ≤ budget B c D R / r^2 ∧ ‖u‖ ≤ budget B c D R / r^3 ∧
    ‖v‖ ≤ budget B c D R / r^4 := by
  have hrr := pow_le_pow_left₀ hr.le hR 2
  have ht : ‖t‖*r^2 ≤ low B c := by
    apply (le_div_iff₀ hc).mpr
    calc
      _ = ‖t‖*(c*r^2) := by ring
      _ ≤ ‖t‖*‖a‖ := by gcongr
      _ ≤ B := by rw [← norm_mul,h0]; exact hx
  have hu : ‖u‖*r^3 ≤ first B c D R := by
    apply (le_div_iff₀ hc).mpr
    have hy' : ‖u*a‖ ≤ D*r*B + ‖t‖*(D*r*B) := by
      rw [eq_sub_of_add_eq h1]
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      exact add_le_add hy (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    calc
      _ = ‖u‖*(c*r^2)*r := by ring
      _ ≤ ‖u‖*‖a‖*r := by gcongr
      _ ≤ (D*r*B + ‖t‖*(D*r*B))*r := by rw [← norm_mul]; gcongr
      _ = D*B*r^2 + ‖t‖*r^2*D*B := by ring
      _ ≤ _ := by gcongr
  have hv : ‖v‖*r^4 ≤ high B c D R := by
    apply (le_div_iff₀ hc).mpr
    have hw' : ‖v*a‖ ≤ B + (‖u‖*(D*r*B) + (‖u‖*(D*r*B) + ‖t‖*B)) := by
      rw [add_assoc] at h2
      rw [eq_sub_of_add_eq h2]
      apply (norm_sub_le _ _).trans
      refine add_le_add hw ((norm_add_le _ _).trans (add_le_add ?_
        ((norm_add_le _ _).trans (add_le_add ?_ ?_))))
      all_goals rw [norm_mul]; gcongr
    calc
      _ = ‖v‖*(c*r^2)*r^2 := by ring
      _ ≤ ‖v‖*‖a‖*r^2 := by gcongr
      _ ≤ (B + (‖u‖*(D*r*B) + (‖u‖*(D*r*B) + ‖t‖*B)))*r^2 := by rw [← norm_mul]; gcongr
      _ = B*r^2 + 2*(‖u‖*r^3)*D*B + ‖t‖*r^2*B := by ring
      _ ≤ _ := by gcongr
  have hl := (show 0 ≤ ‖t‖*r^2 by positivity).trans ht
  have hm := (show 0 ≤ ‖u‖*r^3 by positivity).trans hu
  have hh := (show 0 ≤ ‖v‖*r^4 by positivity).trans hv
  unfold budget
  refine ⟨(le_div_iff₀ (by positivity)).mpr ?_,(le_div_iff₀ (by positivity)).mpr ?_,
    (le_div_iff₀ (by positivity)).mpr ?_⟩ <;> linarith

/-- SF and NF, lines 506–511 and 812. Uniform spatial second moments,
symmetry and a lower gap give both pure derivatives in equation (2). -/
theorem fourier_bound (hd : 0 < d) (ht : Finite (tau S p))
    (hB : 0 < B) (hc : 0 < c) (hn : Controlled N B) (hf : Controlled F B)
    (he : ∀ k, fourier (tau S p) k * fourier F k = fourier N k)
    (hg : ∀ k ∈ torusBox d, k ≠ 0 → c*frequencyNorm k ^ 2 ≤ ‖fourier F k‖) :
    fourierBound S p (budget B c d (d * Real.pi)) := by
  intro k hk hk0 i
  obtain ⟨h0,h1,h2⟩ := identities ht hf.finite hn.finite he i k
  have hR := (frequency_le hd k).trans
    (mul_le_mul_of_nonneg_left (Wrap.radius hk) (Nat.cast_nonneg _))
  have ha : c*frequencyNorm k ^ 2 ≤ ‖raw F i k 0‖ := by
    rw [raw_zero]; exact hg k hk hk0
  obtain ⟨a,b,e⟩ := estimates (frequency_pos hk0) hR (Nat.cast_nonneg d) hB hc h0 h1 h2 ha
    (hf.first k i) (hf.bound (by decide) k i) (hn.bound (by decide) k i) (hn.first k i)
    (hn.bound (by decide) k i)
  obtain ⟨h,h',hh⟩ := ht.diff i k
  refine ⟨h,h',fun j hj => ?_⟩
  rw [hh j hj]
  interval_cases j
  · exact a
  · exact b
  · exact e

end C710.Spectral
