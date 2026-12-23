module

public import Insertion.GapCover

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Bound all visits by the same finite convolution estimate. -/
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
variable {H : Feed} {f : ℕ → Test} {v : Finset Point → ℕ → Test}

def shellAvg (p : unitInterval) (f : ℕ → Test) (x : Point) :=
  (p:ℝ)*∑ i, (f 0 (x-edge i)+f 1 (x-edge i))

theorem Layers.shell_nn (hf : Layers p f) (x : Point) : 0 ≤ shellAvg p f x :=
  mul_nonneg p.property.1 (sum_nonneg fun _ _ => add_nonneg (hf.nn _ _) (hf.nn _ _))

theorem Layers.closed (hf : Layers p f) (n : ℕ) (D : Finset Point) (x : Point) :
    ∑ a ∈ D, T p a * f n (x-a) ≤ f n x + f (n+1) x := by
  simp only [K_delta,add_mul,sum_add_distrib]
  refine add_le_add ?_ (hf.grow _ _ _)
  by_cases hz : 0 ∈ D
  · rw [sum_eq_single_of_mem 0 hz (fun a _ ha => by simp [atom,ha])]
    simp [atom]
  rw [sum_eq_zero fun a ha => by simp [atom,show a ≠ 0 from fun he => hz (he ▸ ha)]]
  exact hf.nn _ _

theorem Cover.price (hv : Cover A H v) (hl : ∀ D, Layers p (v D))
    (B : Config) (u z : Point) :
    Below (visit p A H B u z) (fun K _ => shellAvg p (v K) (u-z)) := by
  simp only [visit,leg_unfold,shellAvg]
  refine Below.mul (Below.sum fun i _ => ?_) p.property.1
  have ht := Below.sum (t:=A.erase (next i u)) fun b hb =>
    (hv i u b (mem_erase.mp hb).2 (mem_erase.mp hb).1).mul
      (res_nn p (B ∪ touch {next i u}) z b)
  apply ht.trans
  intro K Z
  have he := (hl K).closed 0 ((A.erase (next i u)).map (Equiv.subRight z).toEmbedding)
    (u-z-edge i)
  rw [sum_map] at he
  apply le_trans _ he
  refine sum_le_sum fun b _ => ?_
  simp only [Equiv.coe_toEmbedding,Equiv.subRight_apply,
    show u-z-edge i-(b-z) = next i u-b by rw [next]; abel]
  exact mul_le_mul_of_nonneg_right ((res_tau _ _ _ _).trans_eq (Lace.translate nn p _ _))
    ((hl K).nn 0 _)

theorem Layers.shell_shift (hf : Layers p f) (S : Finset Point) (x : Point) :
    ∑ y ∈ S, puncture p y * shellAvg p f (x-y) ≤
      (p:ℝ)*(adj (f 1) x + adj (f 2) x) := by
  simp only [shellAvg,mul_left_comm (puncture p _) (p:ℝ),← mul_sum,adj,← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ p.property.1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  simp only [mul_add,sum_add_distrib,show ∀ y, x-y-edge i = x-edge i-y from fun _ => by abel]
  exact add_le_add (hf.grow 0 S _) (hf.grow 1 S _)

end C710.NoBLE.Directed.Spatial.Cut.Strip
