module

public import Insertion.GreenRows
public import C710.Proofs.UniformEndpoint

@[expose] public section


/-! N26–N28, lines 740–744. For a large orbit keep the y=x displacement
at distance at least four. On a long axis every nonzero displacement
already reaches shell four. -/
noncomputable section
namespace C710.Orbit
open Finset Numeric Triangle
open scoped ENNReal
attribute [local irreducible] sites

def shellCap (n r : ℕ) := (Shell.bound n r : ℝ)/10^12

def energyCap (n : ℕ) : ℝ :=
  ([0,53312778619,62930187048,94961013680,312304702292][n]?.getD 0 : ℕ) / (10^12:ℝ)

variable {n r : ℕ} {x : Point}

theorem shell_loss (hn : 1 ≤ n) (hu : n ≤ 4) (hr : r ≤ 10) (hx : r ≤ l1 x) :
    coeff n 0 x ≤ shellCap n r := by
  have ht : 2*n < 10 := by omega
  have hl : ∀ u, l1 u = r → coeff n 0 u ≤ shellCap n r := by
    intro u he
    rw [← he]
    exact (Shell.green_bounds hn hu u (he.trans_le hr)).2
  have h := WalkBridge.shell ht hl x hx
  rw [WalkBridge.exact_power ht] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by unfold shellCap; positivity : 0 ≤ shellCap n r)).mp h

theorem energy_arithmetic (hn : 1 ≤ n) (hu : n ≤ 4) :
    (shellCap n 0 + 19*shellCap n 4)/20 ≤ energyCap n ∧
    (shellCap n 0 + 178*shellCap n 2 + shellCap n 4)/180 ≤ energyCap n ∧
    shellCap n 2 ≤ energyCap n ∧ shellCap n 4 ≤ energyCap n := by
  interval_cases n <;> norm_num [shellCap,Shell.bound,Shell.row,energyCap]

theorem outside (hn : 1 ≤ n) (hu : n ≤ 4) (hx : 2 ≤ l1 x) (hs : 2 ≤ (support x).card) :
    mean (coeff n 0) x ≤ energyCap n := by
  have hc : (180:ℝ) ≤ (sites x).card := by exact_mod_cast at_least_180 x hs
  have h0 := shell_loss (x := 0) hn hu (by decide : 0 ≤ 10) (Nat.zero_le _)
  have hx4 : 4 ≤ l1 (x+x) := by
    have he : l1 (x+x) = 2*l1 x := by
      rw [l1,l1,mul_sum]
      exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; omega
    omega
  have h4 := shell_loss hn hu (by decide : 4 ≤ 10) hx4
  have hx' : x ≠ -x := by
    intro h
    have he : x = 0 := by
      ext i
      have hi := congrFun h i
      rw [Pi.neg_apply] at hi
      simp
      omega
    simp [he,l1] at hx
  have hm := (cancel_site x).1
  have hp : x ∈ (sites x).erase (-x) := by
    refine mem_erase.mpr ⟨hx',(mem_sites _ _).mpr ⟨Equiv.refl _,fun _ => false,?_⟩⟩
    ext i
    simp [signedPerm]
  have hb : ∑ y ∈ ((sites x).erase (-x)).erase x, coeff n 0 (x+y) ≤
      ((sites x).card - 2 : ℝ) * shellCap n 2 := by
    have he : ((((sites x).erase (-x)).erase x).card : ℝ) = (sites x).card - 2 := by
      rw [card_erase_of_mem hp, Nat.cast_sub (card_pos.mpr ⟨_, hp⟩),card_erase_of_mem hm,
        Nat.cast_sub (card_pos.mpr ⟨_, hm⟩), Nat.cast_one]
      ring
    rw [← he,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun y hy => ?_
    obtain ⟨h1,h2⟩ := mem_erase.mp (mem_erase.mp hy).2
    exact shell_loss hn hu (by decide : 2 ≤ 10) (other_lengths h2 h1).1
  rw [mean,← add_sum_erase _ _ hm,← add_sum_erase _ _ hp,add_neg_cancel]
  apply (div_le_iff₀ (show (0:ℝ) < (sites x).card by linarith)).mpr
  obtain ⟨_,h,h2,_⟩ := energy_arithmetic hn hu
  linarith only [hb,h4,h0,h,mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h2)]

theorem long_axis (hn : 1 ≤ n) (hu : n ≤ 4) {y : Point} (hy : y ∈ nnSteps) :
    mean (coeff n 0) (2 • y) ≤ energyCap n := by
  have hi : Function.Injective (fun x : Point => (2:ℕ) • x) := by
    intro a b h
    ext i
    have hh := congrFun h i
    simp only [Pi.smul_apply,nsmul_eq_mul] at hh
    omega
  have hc : (sites y).card = 20 := by
    rw [sites_neighbour hy,← Set.ncard_eq_toFinset_card _ nn.finite]
    change C710.degree (ballSteps 10 1) = 20
    rw [degree_eq_count,radius_one_count]
  have hm := (cancel_site y).1
  have hb : ∑ z ∈ (sites y).erase (-y), coeff n 0 (2 • (y+z)) ≤ 19 * shellCap n 4 := by
    have hs : (((sites y).erase (-y)).card:ℝ) = 19 := by rw [card_erase_of_mem hm,hc]; norm_num
    rw [← hs,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun z hz => ?_
    obtain ⟨hne,hm'⟩ := mem_erase.mp hz
    have ht := (other_lengths hm' hne).1
    apply shell_loss hn hu (by decide : 4 ≤ 10)
    rw [show (2:ℕ) • (y+z) = y+z+(y+z) from two_smul _ _]
    have h : l1 (y+z) + l1 (y+z) ≤ l1 (y+z+(y+z)) := by
      rw [l1,l1,← sum_add_distrib]
      exact sum_le_sum fun i _ => by simp only [Pi.add_apply]; omega
    omega
  rw [mean,dilation,card_image_of_injective _ hi,sum_image hi.injOn]
  simp only [← smul_add]
  rw [← add_sum_erase _ _ hm, add_neg_cancel,smul_zero,hc]
  push_cast
  exact (div_le_div_of_nonneg_right (add_le_add (shell_loss hn hu
    (by decide : 0 ≤ 10) (Nat.zero_le _)) hb) (by norm_num)).trans (energy_arithmetic hn hu).1

theorem energy_ceiling (hn : 1 ≤ n) (hu : n ≤ 4) (hx : x ≠ 0) (hx' : x ∉ nnSteps) :
    energy n x ≤ energyCap n := by
  have hl : 2 ≤ l1 x := by
    have hh := mt l1_eq_zero.mp hx
    by_contra ht
    exact hx' ⟨by omega,by omega⟩
  have ht : 2*n < 10 := by omega
  have hh := (order ht).1
  rw [energy_mean ht hh]
  rcases le_or_gt 2 (support x).card with hs|hs
  · exact outside hn hu hl hs
  obtain ⟨y,hy,m,hm,rfl⟩ := axis_class hx (by omega)
  have hm' : 2 ≤ m := by
    by_contra he
    rw [show m = 1 by omega,one_smul] at hx'
    contradiction
  exact (along_axis hh y m hm').trans (long_axis hn hu hy)

end C710.Orbit
