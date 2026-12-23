module

public import C710.Proofs.EndpointInput

@[expose] public section


/-! A common exceptional set for the endpoint jets. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}
variable {a b : ℝ} {L : ℕ → ℝ} {W : Frequency d → ℝ}

/-- D12, lines 397–401. One point outside the null set for the entire
sequence. The bound controls all high derivatives at every radius. -/
structure Point (N F : Site d → ℝ) (i : Fin d) (L : ℕ → ℝ)
    (k : Frequency d) (w : ℝ) (P V : Values) : Prop where
  box : k ∈ torusBox d
  pos : 0 < frequencyNorm k
  base_le : base k ≤ w
  nlow : ∀ j ≤ 2, P j = raw N i k j
  flow : ∀ j ≤ 2, V j = raw F i k j
  pn : ∀ j ≤ d-2, Tendsto (fun n => poly N i j (L n) k) atTop (𝓝 (P j))
  vf : ∀ j ≤ d-2, Tendsto (fun n => poly F i j (L n) k) atTop (𝓝 (V j))
  control : ∀ n, Charge d (order d) (L n) (frequencyNorm k) w (factors N F (L n) i k)

structure Sequence (N F : Site d → ℝ) (i : Fin d) (b : ℝ)
    (L : ℕ → ℝ) (W : Frequency d → ℝ) : Prop where
  positive : 0 < b
  gap : ∀ k ∈ torusBox d, (2*b) * frequencyNorm k ^ 2 ≤ (fourier F k).re
  growth : Tendsto L atTop atTop
  ge : ∀ n, 1 ≤ L n
  cut : ∀ n, Gap F (L n) b
  weight : Integrable W (torusMeasure d)
  points : ∀ᵐ k ∂torusMeasure d, ∃ P V, Point N F i L k (W k) P V

/-- D12, lines 399–401. Simultaneous strong approximation and a.e.
control on the actual truncation radii of the two multipliers. -/
theorem select (hd : 7 ≤ d) (h : Input N F a c) (i : Fin d) :
    ∃ b L W, Sequence N F i b L W := by
  obtain ⟨u,hu,hg⟩ := h.gap
  have hs : (⌈order d⌉₊:ℝ) = order d := by rw [ceiling]; rfl
  obtain ⟨p,hp⟩ := fast hs h.mn h.wn i
  obtain ⟨v,hv⟩ := fast hs h.mf h.wf i
  have he (n : ℕ) : ∃ R : ℝ, (n:ℝ) ≤ R ∧ 1 ≤ R ∧ Gap F R (u/2) ∧
      Fast (order d) N i p n R ∧ Fast (order d) F i v n R := by
    obtain ⟨R,hR,hR',hc,hn,hf⟩ := ((eventually_ge_atTop (n:ℝ)).and
      ((eventually_ge_atTop 1).and ((truncated_gap h.mf hu hg).and ((hp n).and (hv n))))).exists
    exact ⟨R,hR,hR',⟨half_pos hu,hc⟩,hn,hf⟩
  choose L hL hL' hgap hn hf using he
  obtain ⟨A,hA,hAi,ha⟩ := samples hs hn
  obtain ⟨B,hB,hBi,hb⟩ := samples hs hf
  let w := fun k => base k + A k + B k
  refine ⟨u/2,L,w,half_pos hu,by rw [show 2*(u/2) = u by ring]; exact hg,
    tendsto_atTop_mono hL tendsto_natCast_atTop_atTop,hL',hgap,
    ((base_integrable hd).add hAi).add hBi,?_⟩

  classical
  filter_upwards [ha,hb,Torus.almost_everywhere_box d (by omega)] with k hka hkb hk
  have ht : 0 ≤ base k := add_nonneg zero_le_one (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hwa : base k ≤ w k := by unfold w; linarith [hA k,hB k]
  refine ⟨entries N i p k,entries F i v k,hk.1,
    (norm_pos_iff.mpr hk.2).trans_le (Marked.norm_le k),hwa,
    fun j hj => by simp [entries,hj],fun j hj => by simp [entries,hj],?_,?_,?_⟩
  · intro j hj
    unfold entries
    split
    · exact (low_limit h.mn (by omega) i k).comp (tendsto_atTop_mono hL tendsto_natCast_atTop_atTop)
    · exact (hka j (mem_Icc.mpr ⟨by omega,by simpa using hj⟩)).1
  · intro j hj
    unfold entries
    split
    · exact (low_limit h.mf (by omega) i k).comp (tendsto_atTop_mono hL tendsto_natCast_atTop_atTop)
    · exact (hkb j (mem_Icc.mpr ⟨by omega,by simpa using hj⟩)).1
  · intro n
    obtain ⟨_,_,hc⟩ := joint hd (order_lower hd) h.mn h.mf h.wn h.wf
    obtain ⟨z,hz,_,_,hn',hf'⟩ := hc _ (hL' n) i
    let y := fun l => if l = k then w k else z l
    have hbase (l) : base l ≤ y l := by
      unfold y
      split
      · subst l; exact hwa
      · exact hz l
    have hnc : Covers (order d) N (L n) i y := by
      intro j hl hj l
      unfold y
      split
      · subst l
        exact ((hka j (mem_Icc.mpr ⟨hl,hj⟩)).2 n).trans (by unfold w; linarith [hB k])
      · exact hn' _ hl hj l
    have hfc : Covers (order d) F (L n) i y := by
      intro j hl hj l
      unfold y
      split
      · subst l
        exact ((hkb j (mem_Icc.mpr ⟨hl,hj⟩)).2 n).trans (by unfold w; linarith [hA k])
      · exact hf' _ hl hj l
    simpa only [y,↓reduceIte] using charge (order_lower hd) (hL' n) hbase hnc hfc k

end C710.Deconvolution.Endpt
