module

public import Insertion.CutSides
public import Insertion.OverlapGain

@[expose] public section


/-! M23L, M24. Keep the alternating signs before applying the
majorants, and retain the common square contributions (1556–1592). -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

open Plaquette

theorem alt_bounds {f : ℕ → K} {a c d : ℝ} (h : Bound f a) (x : Point)
    {g : ℕ → ℝ} (hs : HasSum g d) (hg : ∀ n, |g n| ≤ c * |(f n).fn x|)
    (he : ∀ n, g n = (-1:ℝ)^n * |g n|) :
    d ≤ c*component true f x ∧ |g 0| - d ≤ c*component false f x := by
  have hv (n : ℕ) : (-1:ℝ)^n = if n%2 = 0 then 1 else -1 := by
    rw [← Nat.mod_add_div n 2,pow_add,pow_mul]
    split_ifs with e
    · rw [show n%2 = 0 by omega]; simp
    rw [show n%2 = 1 by omega]; norm_num
  constructor
  · refine hasSum_le ?_ hs ((part_sum h x true).hasSum.mul_left c)
    intro n
    rw [he n,hv,parity]
    split <;> simp [hg n]
  refine hasSum_le ?_ ((hasSum_ite_eq 0 |g 0|).sub hs) ((part_sum h x false).hasSum.mul_left c)
  intro n
  change (if n = 0 then |g 0| else 0) - g n ≤ _
  rw [he n,hv,parity]
  by_cases hz : n = 0
  · subst n; simp
  rw [ite_eq_right hz]
  split <;> simp [hg n]

variable (z : Bounds p (actual hp) (3/500))

theorem xi_cancel (t : FiveTests hp j) (x : Point) :
    |z.full.xi.fn x| + 2 * share hp x ≤ (positiveSum (rootF hp) t.root.sample.mass).fn x := by
  let f := rootF hp
  have H := t.root.sample.mass
  have hs : HasSum (fun n => (f n).fn x) (z.full.xi.fn x) :=
    (z.xi.choose_spec.joint.prod_symm.prod_factor x).hasSum
  have h0 : (f 0).fn x = |(f 0).fn x| := by simp [f,rootF,actual,K.scale,K.sub,Batch.stopped,abs_of_nonneg (x_pos hp 0 x)]
  have h1 : (f 1).fn x = -|(f 1).fn x| := by
    unfold f rootF
    rw [abs_xi]
    simp only [actual,K.scale,K.sub,Batch.stopped,pow_one,neg_one_mul]
  have ht : HasSum (fun n => |(f n).fn x|) ((positiveSum f H).fn x) :=
    (H.joint.abs.prod_symm.prod_factor x).hasSum
  have hle : 2*share hp x ≤ (positiveSum f H).fn x - z.full.xi.fn x := by
    apply le_trans _ ((ht.sub hs).summable.le_tsum 1
      (fun n _ => sub_nonneg.mpr (le_abs_self _)) |>.trans_eq (ht.sub hs).tsum_eq)
    change _ ≤ |(f 1).fn x| - (f 1).fn x
    linarith only [h1,show share hp x ≤ |(f 1).fn x| from min_le_right _ _]
  have hge : 2*share hp x ≤ (positiveSum f H).fn x + z.full.xi.fn x := by
    apply le_trans _ ((ht.add hs).summable.le_tsum 0
      (fun n _ => neg_le_iff_add_nonneg.mp (neg_le_abs _)) |>.trans_eq (ht.add hs).tsum_eq)
    change _ ≤ |(f 0).fn x| + (f 0).fn x
    linarith only [h0,show share hp x ≤ |(f 0).fn x| from min_le_left _ _]
  rw [← le_sub_iff_add_le]
  exact abs_le.mpr ⟨by linarith only [hge],by linarith only [hle]⟩

def psiP (z : Bounds p (actual hp) (3/500)) (i : Dir) := K.scale (mu p) (z.full.psi i)

def used (hp : p < pc nnSteps) (i : Dir) (x : Point) : ℝ :=
  if x = 0 then 0 else offsetShare hp i x

theorem psi_sides (t : FiveTests hp j) (hm : 0 < mu p) (i : Dir) (x : Point) :
    (psiP z i).fn x ≤ (p:ℝ)*ev hp x ∧
    used hp i x - (psiP z i).fn x ≤ (p:ℝ)*odd hp x := by
  let g := fun n => mu p * ((actual hp n).psi i).fn x
  have hs : HasSum g ((psiP z i).fn x) :=
    ((z.psi i).choose_spec.joint.prod_symm.prod_factor x).hasSum.mul_left _
  have hg (n) : |g n| ≤ (p:ℝ)*|(rootF hp n).fn x| := by
    unfold g
    rw [abs_mul,abs_of_pos hm]
    apply (mul_le_mul_of_nonneg_left (psi_le hp hm n i x) hm.le).trans_eq
    rw [← mul_assoc,mul_div_cancel₀ _ hm.ne']; rfl
  have he (n) : g n = (-1:ℝ)^n * |g n| := by
    unfold g
    rw [abs_mul,abs_of_pos hm,abs_psi hp hm]
    change mu p * ((-1:ℝ)^n / mu p * _) = _
    rw [← mul_assoc,mul_div_cancel₀ _ hm.ne']; rfl
  obtain ⟨hu,hl⟩ := alt_bounds t.root.sample.mass x hs hg he
  refine ⟨hu,?_⟩
  apply le_trans _ hl
  apply sub_le_sub _ le_rfl
  by_cases hx : x = 0
  · rw [used,ite_eq_left hx]; exact abs_nonneg _
  unfold g
  rw [abs_mul,abs_of_pos hm,abs_psi hp hm,used,ite_eq_right hx]
  rw [show (unitAt 0).fn x = 0 by simp [unitAt,K.delta,atom,hx],mul_zero,sub_zero]
  exact min_le_right _ _

theorem pi_sides (t : FiveTests hp j) (i k : Dir) (x : Point) :
    (z.full.pi i k).fn x ≤ (p:ℝ)*(dirPart t true i).fn x ∧
    -(z.full.pi i k).fn x ≤ (p:ℝ)*(dirPart t false i).fn x := by
  have hs : HasSum (fun n => ((actual hp n).pi i k).fn x) ((z.full.pi i k).fn x) :=
    ((z.pi i k).joint.prod_symm.prod_factor x).hasSum
  have he (n) : ((actual hp n).pi i k).fn x = (-1:ℝ)^n * |((actual hp n).pi i k).fn x| := by
    rw [abs_pi]; rfl
  obtain ⟨hu,hl⟩ := alt_bounds (t.axis.diagrams.branch i).mass x hs
    (fun n => pi_le hp n i k x) he
  refine ⟨hu,le_trans ?_ hl⟩
  linarith only [abs_nonneg (((actual hp 0).pi i k).fn x)]

end C710.NoBLE.Directed.Spatial.Cut
