module

public import Insertion.CostDecay
public import Insertion.CostRates

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Uniform exponential upper bounds for the second moments after normalizing by depth. -/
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

open Filter Topology
variable {A S : Finset Point} {n : ℕ} {s d c : ℝ}
open Factors

theorem Travel.enlarge (ht : Travel p A S n s d c)
    {s' d' c' : ℝ} (hs : s ≤ s') (hd : d ≤ d') (hc : c ≤ c') :
    Travel p A S n s' d' c' := by
  refine ⟨ht.sp.trans hs,ht.dp.trans hd,ht.cp.trans hc,?_,
    fun u z g hg => (ht.past u z g hg).trans hc⟩
  intro B u z g hg
  apply (ht.now B u z g hg).trans
  rw [perVisit,perVisit]
  split
  · exact hs
  exact hd

theorem large_first (h : Zone p j) (hw : pinned p j) (hr : Strong p j)
    (ha : avgBound p j) (A S : Finset Point) :
    Travel p A S 1 (sBound j) (dBound j) (cBound j) ∧ atPivot p A S 1 (sBound j) := by
  obtain ⟨hx,hd,hk,hl⟩ := row_begin j
  obtain ⟨ht,_,_,hs',hd',hc',_,_,_,hs,hy,hc,_⟩ := row_ranges j
  have hh := (terminal_visit h hw ha A S).1.enlarge (hx.trans hs') (hd.trans hd')
    ((max_le hx hd).trans hc')
  have he : chargeRate (closePrice j 0) (gapPrice j 0) ≤ 500 := by
    rw [closePrice,gapPrice,chargeRate,zMax,loose]
    linarith only [hk,hl]
  have hp := row_contract j
  dsimp only at hp
  obtain ⟨a,b,c⟩ := hp
  apply hh.push h hw hr (charges_depth h hw hr A S 0)
  · linarith only [a,he,hs,mul_le_mul_of_nonneg_right ht (le_trans (by norm_num) hs)]
  · linarith only [b,he,hy,mul_le_mul_of_nonneg_right ht (le_trans (by norm_num) hy)]
  linarith only [c,he,hc,mul_le_mul_of_nonneg_right ht (le_trans (by norm_num) hc)]

theorem price_depth (j : Fin 6) (n : ℕ) :
    closePrice j (n+1) ≤ decay j n * (2/1000) ∧
    gapPrice j (n+1) ≤ decay j n * (12/1000) := by
  refine ⟨mul_le_mul_of_nonneg_left (gap_price_one j).2 (decay_nn j n),?_⟩
  cases n with
  | zero => simpa [gapPrice,decay] using (gap_price_one j).1
  | succ n =>
    rw [gapPrice,decay,decay,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (gap_price_two j) (decay_nn j n)

theorem charge_depth (j : Fin 6) (n : ℕ) :
    chargeRate (closePrice j (n+1)) (gapPrice j (n+1)) ≤ decay j n * 3 := by
  unfold chargeRate loose zMax
  obtain ⟨a,b⟩ := price_depth j n
  linarith only [a,b,decay_nn j n]

theorem priced_scale (j : Fin 6) (t s d c : ℝ) :
    let v := fromPrices j s d c
    let w := fromPrices j (t*s) (t*d) (t*c)
    w.meet j = t*v.meet j ∧ w.apart j = t*v.apart j ∧ w.pastPrice j = t*v.pastPrice j := by
  simp only [fromPrices,meet,apart,pastPrice,commonBase,splitBase]
  exact ⟨by ring,by ring,by ring⟩

theorem large_depth (h : Zone p j) (hw : pinned p j) (hr : Strong p j)
    (ha : avgBound p j) (A S : Finset Point) (n : ℕ) :
    Travel p A S (n+1) (decay j n*sBound j) (decay j n*dBound j) (decay j n*cBound j) ∧
      atPivot p A S (n+1) (decay j n*sBound j) := by
  induction n with
  | zero => simpa [decay] using large_first h hw hr ha A S
  | succ n ih =>
    have he := priced_scale j (decay j n) (sBound j) (dBound j) (cBound j)
    have hh := row_contract j
    dsimp only at he hh
    have ht := charge_depth j n
    have hp : decay j (n+1) = decay j n * (rho j:ℝ) := pow_succ _ _
    apply ih.1.push h hw hr (charges_depth h hw hr A S (n+1))
    · rw [he.1,hp]
      linarith only [ht,mul_le_mul_of_nonneg_left hh.1 (decay_nn j n)]
    · rw [he.2.1,hp]
      linarith only [ht,mul_le_mul_of_nonneg_left hh.2.1 (decay_nn j n)]
    rw [he.2.2,hp]
    linarith only [ht,mul_le_mul_of_nonneg_left hh.2.2 (decay_nn j n)]

end C710.NoBLE.Directed.Spatial.Cut.Strip
