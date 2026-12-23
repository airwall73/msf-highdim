module

public import Insertion.ShellTables
public import Insertion.ShellExtra
public import Insertion.ShellColumns
public import Insertion.InitialTable

@[expose] public section


/-! Q07 (lines 1611–1638). One-sided bounds in trillionths for
I₁,…,I₄ on all shells through ten. The origin follows from the
resolvent. The other entries majorize the whole shell by balancing
before summing the positive series. -/
noncomputable section
namespace C710.Shell
open Orbit Triangle Finset Tables WalkBridge StartingPoint

def row : ℕ → List ℕ
  | 1 => [1059543747889,59543747889,7095435501,1339647875,353253920,120361491,50038459,24263535,13244826,7922741,5103511]
  | 2 => [1205607482251,146063734362,28336686793,7774207676,2789276774,1232252065,638112096,372400043,237678017,162253764,116587770]
  | 3 => [1508174430884,302566948633,87464120232,33688395654,16194630067,9180850306,5863745382,4078737177,3017241357,2335323825,1870744131]
  | 4 => [2202687707412,694513276528,302816272000,168448483909,110862289013,81468283865,64314982616,53243999329,45541539686,39871144062,35513744459]
  | _ => []

def bound (m k : ℕ) : ℕ := (row m)[k]?.getD 0

theorem single {d : Sheet} {x : Point} {N k b t : ℕ} (h : d.test N 0 k 0 b = true)
    (hx : l1 x = k) (hk : k ≤ 10) (hne : k ≠ 0) (hb : b ≤ k^2*t) :
    coeff 1 0 x ≤ (t:ℝ)/10^12 := by
  have he : ENNReal.ofReal ((k:ℝ)^2 * coeff 1 0 x) =
      series (fun n y => (k:ℝ)^2 * P n y) x := by
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    have hv : ENNReal.ofReal (coeff 1 0 x) = walkGreen x := by
      rw [← Spread.pow_one walkGreen,exact_power (by decide : 2*1 < 10)]
      rfl
    rw [hv,green,series,series,← ENNReal.tsum_mul_left]
    exact tsum_congr fun n => (ENNReal.ofReal_mul (sq_nonneg _)).symm
  have hw := Sheet.verify h hx hk (fun hz => (hne hz).elim) he
    (fun n => mul_nonneg (sq_nonneg _) (P_pos _ _)) (fun n => by
      simp [fee,charge,top,flat,Cubic.val,divisor,mul_assoc])
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)^2)
  have ht : (b:ℝ) ≤ (k:ℝ)^2*t := by exact_mod_cast hb
  exact hw.trans (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right ht (by norm_num))

set_option maxHeartbeats 1100000 in
theorem nonzero {m : ℕ} (hm : 1 ≤ m) (hu : m ≤ 4) (x : Point)
    (h₀ : 1 ≤ l1 x) (hx' : l1 x ≤ 10) : coeff m 0 x ≤ (bound m (l1 x):ℝ)/10^12 := by
  generalize hx : l1 x = k at h₀ hx' ⊢
  interval_cases m
  · interval_cases k
    · exact single r010_ok hx (by decide) (by decide) (by decide)
    · exact single r020_ok hx (by decide) (by decide) (by decide)
    · exact single r030_ok hx (by decide) (by decide) (by decide)
    · exact single r040_ok hx (by decide) (by decide) (by decide)
    · exact single r050_ok hx (by decide) (by decide) (by decide)
    · exact single r060_ok hx (by decide) (by decide) (by decide)
    · exact single r070_ok hx (by decide) (by decide) (by decide)
    · exact single r080_ok hx (by decide) (by decide) (by decide)
    · exact single r090_ok hx (by decide) (by decide) (by decide)
    · exact single r0100_ok hx (by decide) (by decide) (by decide)
  · interval_cases k
    · exact Sheet.power_bound r210_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r220_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r230_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r240_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r250_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r260_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r270_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r280_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r290_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r2100_ok hx (by decide) (by decide) (by decide) (by decide)
  · interval_cases k
    · exact Sheet.power_bound r310_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r320_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r330_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r340_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r350_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r360_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r370_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r380_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r390_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r3100_ok hx (by decide) (by decide) (by decide) (by decide)
  · interval_cases k
    · exact Sheet.power_bound r410_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r420_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r430_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r440_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r450_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r460_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r470_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r480_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r490_ok hx (by decide) (by decide) (by decide) (by decide)
    · exact Sheet.power_bound r4100_ok hx (by decide) (by decide) (by decide) (by decide)

attribute [local irreducible] sites

theorem origin_step (n : ℕ) (hn : n+1 ≤ 4) :
    coeff (n+1) 0 0 = coeff n 0 0 + coeff (n+1) 0 neighbour := by
  have hh (y : Point) (hy : y ∈ nn.finite.toFinset) :
      coeff (n+1) 0 (0-y) = coeff (n+1) 0 neighbour := by
    have hm : 0-y ∈ sites neighbour := by
      rw [sites_neighbour (show neighbour ∈ nnSteps from unit_mem 0),nn.finite.mem_toFinset,
        zero_sub]
      exact nn.symmetric _ (nn.finite.mem_toFinset.mp hy)
    obtain ⟨σ,ε,he⟩ := (mem_sites neighbour (0-y)).mp hm
    rw [← he]
    exact (order (by omega : 2*(n+1) < 10)).1.invariant σ ε _
  have hd := Symbol.card_pos nn.finite ⟨_,unit_mem 0⟩
  have ht := average_coeff (by omega : 2*(n+1) < 10) 0
  rw [show coeff (n+1) 1 0 = _ from recursion hn 0 0,Lace.average_sum nn.finite,sum_congr rfl hh,
    sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card _ nn.finite] at ht
  change (degree nnSteps:ℝ)⁻¹ * ((degree nnSteps:ℝ) * _) = _ at ht
  rw [inv_mul_cancel_left₀ hd.ne'] at ht
  linarith

theorem origin (m : ℕ) (hm : m ≤ 4) :
    coeff m 0 0 ≤ (if m = 0 then 10^12 else (bound m 0:ℝ))/10^12 := by
  induction m with
  | zero => norm_num [delta]
  | succ n ih =>
    have he : l1 neighbour = 1 := by simp [neighbour,l1,Pi.single_apply,apply_ite Int.natAbs]
    have hn := nonzero (by omega : 1 ≤ n+1) hm neighbour he.ge (by omega)
    rw [he] at hn
    rw [origin_step n hm]
    refine (add_le_add (ih (by omega)) hn).trans ?_
    have hb : n ≤ 3 := by omega
    interval_cases n <;> norm_num [bound,row]

theorem green_bounds {m : ℕ} (hm : 1 ≤ m) (hu : m ≤ 4) (x : Point) (hx : l1 x ≤ 10) :
    0 ≤ coeff m 0 x ∧ coeff m 0 x ≤ (bound m (l1 x):ℝ)/10^12 := by
  refine ⟨(order (by omega : 2*m < 10)).2 x,?_⟩
  by_cases he : l1 x = 0
  · rw [he,Numeric.l1_eq_zero.mp he]
    simpa [show m ≠ 0 by omega] using origin m hu
  exact nonzero hm hu x (by omega) hx

/-- N14, line 570. Unscaled three-step comparison. -/
theorem prefix_three (x : Point) (hx : x ≠ 0) (hu : l1 x ≤ 7) :
    walkPrefix 3 x < 15966/10^6 := by
  have hh : alpha^2 * walkPrefix 3 x ≤ 14328973/10^9 := by
    simpa [Continuation.initial] using Continuation.checked_table.smallOne (3 : Fin 4) x hx hu
  unfold alpha at hh
  linarith

end C710.Shell
