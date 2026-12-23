module

public import Insertion.OverlapOne

@[expose] public section


/-! M13–M16, M23L. Count the common contributions on the first two
shells. Each square corner is counted once. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

namespace Plaquette

def ordered := (univ : Finset (Dir × Dir)).filter fun r => r.1.2 < r.2.2

set_option maxHeartbeats 800000 in
theorem count : ordered.card = 180 := by decide +kernel

theorem orth {q : Dir × Dir} (hq : q ∈ ordered) : q.2 ∈ cross q.1 :=
  mem_filter.mpr ⟨mem_univ _,ne_of_lt (mem_filter.mp hq).2⟩

def shell := univ.image edge ∪ ordered.image (fun q => corner q.1 q.2)

theorem sum_shell {f : Point → ℝ} {u v : ℝ} (hu : ∀ a, u ≤ f (edge a))
    (hv : ∀ a b, b ∈ cross a → v ≤ f (corner a b)) :
    20*u + 180*v ≤ ∑ x ∈ shell, f x := by
  have hd : Disjoint (univ.image edge) (ordered.image (fun q => corner q.1 q.2)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,he⟩ := mem_image.mp hy
    exact corner_edge (orth hq) a he
  have hi : Set.InjOn (fun q : Dir × Dir => corner q.1 q.2) (ordered : Set (Dir × Dir)) := by
    rintro ⟨a,b⟩ h ⟨c,d⟩ k he
    rcases corner_eq (orth h) (orth k) he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact (lt_asymm (mem_filter.mp h).2 (mem_filter.mp k).2).elim
  rw [shell,sum_union hd,sum_image edge_inj.injOn,sum_image hi]
  apply add_le_add
  · apply le_trans _ (sum_le_sum (s:=univ) fun a _ => hu a)
    norm_num [Dir]
  apply le_trans _ (sum_le_sum (s:=ordered) fun q hq => hv _ _ (orth hq))
  norm_num [count]

theorem unit_sq (a : Dir) : euclidean (edge a)^2 = 1 := by
  simp [edge,euclidean,Pi.single_apply,ite_pow]

theorem corner_sq {a b : Dir} (h : b ∈ cross a) : euclidean (corner a b)^2 = 2 := by
  have hx (i : Fin 10) : ((corner a b i:ℝ))^2 = (edge a i:ℝ)^2+(edge b i:ℝ)^2 := by
    simp only [corner,Pi.add_apply,Int.cast_add]
    by_cases hi : i = a.2
    · rw [hi,away (axes h).symm]; simp
    have hz : edge a i = 0 := Pi.single_eq_of_ne hi _
    rw [hz]; simp
  have he : euclidean (corner a b)^2 = euclidean (edge a)^2 + euclidean (edge b)^2 := by
    simp only [euclidean,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),hx,sum_add_distrib]
    rw [Real.sq_sqrt (by positivity)]
  rw [he,unit_sq,unit_sq]; norm_num

theorem shift_sum (x : Point) : (∑ i, displaced i x) = 20 * (euclidean x^2 + 1) := by
  let r : Equiv.Perm Dir := ⟨rev,rev,twice,twice⟩
  have he (i : Dir) : displaced i x + displaced (r i) x = 2 * (euclidean x^2 + 1) := by
    change euclidean (x-edge i)^2 + euclidean (x-edge (rev i))^2 = _
    rw [opposite,sub_neg_eq_add,add_comm,add_comm x,sub_eq_add_neg,add_comm x,parallelogram,unit_sq]
    ring
  have ht := sum_congr (s₁:=univ) rfl fun i _ => he i
  rw [sum_add_distrib,Equiv.sum_comp r (fun i => displaced i x),sum_const,card_univ,
    show Fintype.card Dir = 20 by decide,nsmul_eq_mul] at ht
  push_cast at ht
  linarith

def share (hp : p < pc nnSteps) (x : Point) :=
  min |(actual hp 0).xi.fn x| |(actual hp 1).xi.fn x|

def offsetShare (hp : p < pc nnSteps) (i : Dir) (x : Point) :=
  min ((p:ℝ)*|(actual hp 1).xi.fn x|) ((tree hp none 0).exitAt i x)

def rebate (hp : p < pc nnSteps) (x : Point) :=
  ∑ i, offsetShare hp i x * displaced i x

theorem share_nn (hp : p < pc nnSteps) (x) : 0 ≤ share hp x := le_min (abs_nonneg _) (abs_nonneg _)

theorem offset_nn (hp : p < pc nnSteps) (i x) : 0 ≤ offsetShare hp i x :=
  le_min (mul_nonneg p.property.1 (abs_nonneg _)) (Batch.exit_nn _ _ _)

theorem rebate_nn (hp : p < pc nnSteps) (x) : 0 ≤ rebate hp x :=
  sum_nonneg fun _ _ => mul_nonneg (offset_nn _ _ _) (sq_nonneg _)

theorem shares (hp : p < pc nnSteps) (h : Window p) :
    338/10^5 ≤ ∑ x ∈ shell, share hp x ∧
    338/10^5 ≤ ∑ x ∈ shell, share hp x * euclidean x^2 := by
  have he := sum_shell (f:=share hp) (fun a => le_min (edge_zero hp h a) (edge_one hp h a))
    (fun a b k => le_min (corner_zero hp h k) (corner_one hp h k))
  have hl : 338/10^5 ≤ ∑ x ∈ shell, share hp x := le_trans (by norm_num) he
  refine ⟨hl,hl.trans (sum_le_sum fun x hx => le_mul_of_one_le_right (share_nn _ _) (sq_lower ?_))⟩
  rcases mem_union.mp hx with h'|h'
  · obtain ⟨a,_,rfl⟩ := mem_image.mp h'; exact ne_zero _
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h'; exact corner_ne (orth ha)

theorem rebate_le (hp : p < pc nnSteps) (h : Window p) :
    69/10^4 ≤ ∑ x ∈ shell, rebate hp x := by
  have he (a : Dir) : (5275/100000)*(93/10^6)*40 ≤ rebate hp (edge a) := by
    rw [show (40:ℝ) = ∑ i, displaced i (edge a) by rw [shift_sum,unit_sq]; norm_num,mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i = a
    · simp [hi,displaced,euclidean]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right h.lo (by norm_num : (0:ℝ) ≤ 93/10^6)).trans
      (le_min (mul_le_mul_of_nonneg_left (le_trans (by norm_num) (edge_one hp h a)) p.property.1)
        (edge_exit hp h hi))
  have hc (a b : Dir) (k : b ∈ cross a) :
      (5275/100000)*(55/10^7)*58 ≤ rebate hp (corner a b) := by
    let D := ((univ : Finset Dir).erase a).erase b
    have hn : b ≠ a := fun he => axes k (congrArg Prod.snd he.symm)
    have hd : (∑ i ∈ D, displaced i (corner a b)) = 58 := by
      have ht := shift_sum (corner a b)
      rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ (mem_erase.mpr ⟨hn,mem_univ b⟩),corner_sq k] at ht
      rw [show displaced a (corner a b) = 1 by simp [displaced,corner,unit_sq],
        show displaced b (corner a b) = 1 by simp [displaced,corner,unit_sq]] at ht
      unfold D; linarith
    rw [← hd,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ D)
      (fun i _ _ => mul_nonneg (offset_nn _ _ _) (sq_nonneg _)))
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    obtain ⟨hb,hh⟩ := mem_erase.mp hi
    exact (mul_le_mul_of_nonneg_right h.lo (by norm_num : (0:ℝ) ≤ 55/10^7)).trans
      (le_min (mul_le_mul_of_nonneg_left (le_trans (by norm_num) (corner_one hp h k)) p.property.1)
        (corner_exit hp h k (mem_erase.mp hh).1 hb))
  exact le_trans (by norm_num) (sum_shell he hc)

end Plaquette

end C710.NoBLE.Directed.Spatial.Cut
