import MSF10.InputDefinitions
import MSF.Highdim.ProofForestLower

/-! Absolute convergence and remainder decay from positive NoBLE majorants. -/

noncomputable section

namespace MSF10.NoBLE

open Filter MeasureTheory
open WP2 (Site)
open scoped Topology

open private hasSummableMajorant directedConvolution step from MSF10.InputDefinitions
open private spreadLaw_probability from MSF.Highdim.ProofForestLower

attribute [local instance] spreadLaw_probability

private theorem summable_of_mass_majorant {f : ℕ → Site dd → ℝ}
    (h : hasSummableMajorant f (fun _ => 1)) (h₀ : ∀ n x, 0 ≤ f n x) :
    Summable (fun nx : ℕ × Site dd => f nx.1 nx.2) := by
  obtain ⟨β, hβ, hb⟩ := h
  refine (summable_prod_of_nonneg (fun nx : ℕ × Site dd => h₀ nx.1 nx.2)).mpr ⟨?_, ?_⟩
  · intro n
    simpa only [one_mul] using (hb n).2.1
  · exact hβ.of_nonneg_of_le (fun n => tsum_nonneg (h₀ n)) fun n => by
      simpa only [one_mul] using (hb n).2.2

/-- [PROVED] The positive mass majorants give absolute summability over order and
site for all four coefficient kernels. -/
theorem Coefficients.PositiveBounds.summable_mass {c : Coefficients} {p I : ℝ}
    (h : c.PositiveBounds p I) :
    Summable (fun nx : ℕ × Site dd => |c.xi nx.1 nx.2|) ∧
    ∀ ι, Summable (fun nx : ℕ × Site dd => |c.directedXi nx.1 ι nx.2|) ∧
      Summable (fun nx : ℕ × Site dd => |c.psi nx.1 ι nx.2|) ∧
      ∀ κ, Summable (fun nx : ℕ × Site dd => |c.pi nx.1 ι κ nx.2|) := by
  obtain ⟨_, _, _, _, _, hpoint, hxi, _, hdir⟩ := h
  have hxi₀ (n x) := (hpoint n x).1
  have hxiSum := summable_of_mass_majorant hxi hxi₀
  constructor
  · simpa only [abs_of_nonneg (hxi₀ _ _)] using hxiSum
  intro ι
  have hdir₀ (n x) := ((hpoint n x).2 ι).1
  have hdirSum := summable_of_mass_majorant (hdir ι).1 hdir₀
  refine ⟨?_, ?_, fun κ => ?_⟩
  · simpa only [abs_of_nonneg (hdir₀ _ _)] using hdirSum
  · refine (hxiSum.mul_left (p / mu p)).of_nonneg_of_le (fun _ => abs_nonneg _) fun nx => ?_
    obtain ⟨hψ₀, hψ, _⟩ := ((hpoint nx.1 nx.2).2 ι).2
    rwa [abs_of_nonneg hψ₀]
  · refine (hdirSum.mul_left p).of_nonneg_of_le (fun _ => abs_nonneg _) fun nx => ?_
    obtain ⟨hπ₀, hπ⟩ := ((hpoint nx.1 nx.2).2 ι).2.2.2 κ
    rwa [abs_of_nonneg hπ₀]

private theorem restrictedTau_summable {p : ℝ} (hτ : Summable (tau p)) (ι : Direction) :
    Summable (restrictedTau p ι) := by
  refine hτ.of_nonneg_of_le (fun _ => measureReal_nonneg) fun x => ?_
  unfold restrictedTau tau MSF.Highdim.spreadCluster
  exact measureReal_mono fun _ h => Relation.ReflTransGen.mono (fun _ _ h' => h'.1) 0 x h

private theorem directedConvolution_nonneg {p : ℝ} {f : Direction → Site dd → ℝ}
    (hf₀ : ∀ ι x, 0 ≤ f ι x) (x : Site dd) : 0 ≤ directedConvolution p f x :=
  Finset.sum_nonneg fun ι _ => tsum_nonneg fun y => mul_nonneg measureReal_nonneg (hf₀ ι y)

private theorem summable_directedConvolution {p : ℝ} (hτ : Summable (tau p))
    {f : ℕ → Direction → Site dd → ℝ} (hf₀ : ∀ n ι x, 0 ≤ f n ι x)
    (hf : ∀ ι, Summable (fun nx : ℕ × Site dd => f nx.1 ι nx.2)) :
    Summable (fun nx : ℕ × Site dd => directedConvolution p (f nx.1) nx.2) := by
  unfold directedConvolution
  refine summable_sum (s := Finset.univ) fun ι _ => ?_
  let e : (ℕ × Site dd) × Site dd ≃ (ℕ × Site dd) × Site dd :=
    { toFun := fun ((n, x), y) => ((n, y), x + step ι - y)
      invFun := fun ((n, y), z) => ((n, z + y - step ι), y)
      left_inv := fun ((n, x), y) => by simp
      right_inv := fun ((n, y), z) => by simp }
  let term (q : (ℕ × Site dd) × Site dd) : ℝ :=
    restrictedTau p ι (q.1.2 + step ι - q.2) * f q.1.1 ι q.2
  have hprod : Summable term := by
    have hs := e.summable_iff.mpr ((hf ι).mul_of_nonneg (restrictedTau_summable hτ ι)
      (fun nx => hf₀ nx.1 ι nx.2) (fun _ => measureReal_nonneg))
    exact hs.congr fun ⟨⟨_, _⟩, _⟩ => mul_comm _ _
  exact ((summable_prod_of_nonneg (f := term)
    (fun q => mul_nonneg measureReal_nonneg (hf₀ q.1.1 ι q.2))).mp hprod).2

private theorem remainder_decay_of_majorant {r g : ℕ → Site dd → ℝ}
    (hg : Summable (fun nx : ℕ × Site dd => g nx.1 nx.2)) (hg₀ : ∀ n x, 0 ≤ g n x)
    (hr : ∀ n ≥ 1, ∀ x, |r n x| ≤ g n x) :
    (∀ n ≥ 1, Summable (fun x => |r n x|)) ∧
      Tendsto (fun n => ∑' x, |r n x|) atTop (𝓝 0) := by
  obtain ⟨hrows, hmass⟩ := (summable_prod_of_nonneg (fun nx : ℕ × Site dd => hg₀ nx.1 nx.2)).mp hg
  have hsum n hn := (hrows n).of_nonneg_of_le (fun _ => abs_nonneg _) (hr n hn)
  refine ⟨hsum, squeeze_zero' (Eventually.of_forall fun _ => tsum_nonneg fun _ => abs_nonneg _)
    ?_ hmass.tendsto_atTop_zero⟩
  exact eventually_atTop.mpr ⟨1, fun n hn => (hsum n hn).tsum_le_tsum (hr n hn) (hrows n)⟩

/-- [PROVED] The absolute remainder majorants in Fitzner–van der Hofstad v2,
Proposition 2.1, (2.19)–(2.20), give summable remainders with masses tending to zero.
The restricted two-point function is dominated by the summable unrestricted one. -/
theorem Coefficients.FiniteExpansion.remainders_vanish {c : Coefficients} {p I : ℝ}
    (h : c.FiniteExpansion p) (hpos : c.PositiveBounds p I) (hτ : Summable (tau p)) :
    (∀ M ≥ 1, Summable (fun x => |c.remainder M x|) ∧
      ∀ ι, Summable (fun x => |c.directedRemainder M ι x|)) ∧
    Tendsto (fun M => ∑' x, |c.remainder M x|) atTop (𝓝 0) ∧
    ∀ ι, Tendsto (fun M => ∑' x, |c.directedRemainder M ι x|) atTop (𝓝 0) := by
  have hmass := Coefficients.PositiveBounds.summable_mass hpos
  obtain ⟨hmu, _, _, _, _, hpoint, _, _, _⟩ := hpos
  have hψ₀ (n : ℕ) (ι : Direction) (x : Site dd) : 0 ≤ c.psi n ι x := ((hpoint n x).2 ι).2.1
  have hπ₀ (n : ℕ) (ι κ : Direction) (x : Site dd) : 0 ≤ c.pi n ι κ x :=
    (((hpoint n x).2 ι).2.2.2 κ).1
  have hψ ι : Summable (fun nx : ℕ × Site dd => c.psi nx.1 ι nx.2) :=
    (hmass.2 ι).2.1.congr fun nx => abs_of_nonneg (hψ₀ nx.1 ι nx.2)
  have hπ ι κ : Summable (fun nx : ℕ × Site dd => c.pi nx.1 ι κ nx.2) :=
    ((hmass.2 ι).2.2 κ).congr fun nx => abs_of_nonneg (hπ₀ nx.1 ι κ nx.2)
  have hr := remainder_decay_of_majorant (r := c.remainder)
    (g := fun n x => mu p * directedConvolution p (c.psi n) x)
    ((summable_directedConvolution hτ (f := c.psi) hψ₀ hψ).mul_left (mu p))
    (fun n x => mul_nonneg hmu.le (directedConvolution_nonneg (p := p) (hψ₀ n) x))
    (fun n hn => (h n hn).2.2.1)
  have hdir (ι : Direction) := remainder_decay_of_majorant (r := fun n => c.directedRemainder n ι)
    (g := fun n x => directedConvolution p (c.pi n ι) x)
    (summable_directedConvolution hτ (f := fun n => c.pi n ι) (fun n => hπ₀ n ι) (hπ ι))
    (fun n x => directedConvolution_nonneg (p := p) (hπ₀ n ι) x)
    (fun n hn x => (h n hn).2.2.2 ι x)
  exact ⟨fun M hM => ⟨hr.1 M hM, fun ι => (hdir ι).1 M hM⟩, hr.2, fun ι => (hdir ι).2⟩

end MSF10.NoBLE
