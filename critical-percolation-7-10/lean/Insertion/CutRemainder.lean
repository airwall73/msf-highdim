module

public import Insertion.CutNearPrice

@[expose] public section


/-! M13–M17, lines 1159–1173 and 1556–1575. Sufficient finite
sums for completing the remaining event estimates. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}


namespace Witness

def shell := univ.image edge

theorem nearest (h : Near p j) (f : Point → ℝ) (hf : ∀ i, f (edge i) = 1)
    (s : Finset Point) :
    ∑ x ∈ s ∩ shell, (law p).real (doubleEvent x) * f x ≤ nearPrice j := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_right ?_)
  · rw [shell,sum_image edge_inj.injOn]
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 20)
    rw [mul_sum]
    refine (sum_le_sum (s:=univ) (fun i _ => show
        20*((law p).real (doubleEvent (edge i))*f (edge i)) ≤ nearPrice j by
          rw [hf,mul_one]; exact h i)).trans_eq ?_
    norm_num [Dir]
  intro x hx _
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  rw [hf,mul_one]
  exact measureReal_nonneg

/-- C18–C21 and M13, lines 1134–1173 and 1556. Only endpoints
outside the origin and the twenty adjacent sites are needed. -/
def Outside (p : unitInterval) (j : Fin 6) (f : Point → ℝ) (cap : ℝ) : Prop :=
  ∀ s : Finset Point, 0 ∉ s → Disjoint s shell →
    (∑ i, ∑ x ∈ s, (law p).real (ordered x i)*f x) ≤ 2*(cap-nearPrice j)

theorem restore (h : Near p j) {f : Point → ℝ} {cap : ℝ}
    (hf : ∀ i, f (edge i) = 1) (hn : ∀ x, 0 ≤ f x)
    (ho : Outside p j f cap) (s : Finset Point) (hs : 0 ∉ s) :
    ∑ x ∈ s, (law p).real (doubleEvent x)*f x ≤ cap := by
  have h₀ : 0 ∉ s \ shell := fun he => hs (sdiff_subset he)
  have hd : Disjoint (s \ shell) shell :=
    Finset.disjoint_left.mpr (fun _ he => (mem_sdiff.mp he).2)
  have hb := (weighted p h₀ f hn).trans (ho _ h₀ hd)
  rw [← sum_inter_add_sum_sdiff _ shell]
  linarith only [nearest h f hf s,hb]

theorem finish (h : Near p j) (mass : Outside p j (fun _ => 1) (Finite.lowZero j 0))
    (moment : Outside p j (fun x => euclidean x^2) (Finite.lowZero j 2)) :
    Flow.DoublePrices p j := by
  intro s hs
  exact ⟨by simpa using restore h (fun _ => rfl) (fun _ => zero_le_one) mass s hs,
    restore h Plaquette.unit_sq (fun _ => sq_nonneg _) moment s hs⟩

end Witness

namespace Last

/-- M14–M17 (1159–1533, 1558–1575). The two rows of estimates on
disjoint paths. Each history still uses its original deleted bonds. -/
structure PathBounds (hp : p < pc nnSteps) (j : Fin 6) (d : Option Dir)
    (i : Fin 5) (f : Point → ℝ) : Prop where
  one : ∀ s : Finset Point, ∑ x ∈ s, price (tree hp d 1) x*f x ≤ Finite.lowOne j i
  later : ∀ n, ∀ s : Finset Point, ∑ x ∈ s, price (tree hp d (n+2)) x*f x ≤
    (Finite.atOrder (Finite.inputs j) n i : ℝ)

theorem PathBounds.orders {d : Option Dir} {i : Fin 5} {f : Point → ℝ}
    (b : PathBounds hp j d i f) (hn : ∀ x, 0 ≤ f x) :
    PositiveOrders j i (fun n => d.elim (actual hp n).xi (actual hp n).directed) f := by
  have h (n : ℕ) (s : Finset Point) :
      ∑ x ∈ s, |(d.elim (actual hp (n+1)).xi (actual hp (n+1)).directed).fn x| * f x ≤
        ∑ x ∈ s, price (tree hp d (n+1)) x*f x := by
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (hn _)
    cases d with
    | none => exact (both hp n firstDir x).1
    | some a => exact (both hp n a x).2
  exact ⟨fun s => (h 0 s).trans (b.one s),fun n s => (h (n+1) s).trans (b.later n s)⟩

end Last

end C710.NoBLE.Directed.Spatial.Cut
