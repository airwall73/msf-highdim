module

public import Insertion.ScalarOrders

@[expose] public section


/-! INIT and P04. Sufficient finite-order NoBLE estimates for starting
and continuing the bootstrap. Lines 576, 749–755, 784–795, 1571–1592. -/
noncomputable section
namespace C710.NoBLE
open Orbit Criterion Lace Spectral Continuation Finset

def OrderBound (f : Orders) (b : ℝ) : Prop :=
  ∃ g, Computed g b ∧ ∀ n (s : Finset Point), ∑ x ∈ s, f n x ≤ g n

/-- Open comparisons for the finite NoBLE expansion. The scalar order
prices are given by finite tables, matrix bounds (1571–1575) and the
conversion series (1577–1592). The remainder test is at 749–750.
The signed trace charges v + aJ since v represents 1−F. -/
structure OrderChecks (p : unitInterval) (u v : Orders) (B a S c e : ℝ) : Prop where
  phiIso : ∀ n, Isotropic (u n)
  denIso : ∀ n, Isotropic (v n)
  phi : OrderBound (fun n x => bracket x^2 * |u n x|) B
  den : OrderBound (fun n x => bracket x^2 * |v n x|) B
  numerator : OrderBound (fun n x => |center u c n x|) e
  trace : OrderBound (fun n x => correction v a n x * euclidean x^2) S
  remainder : ∃ f b, Computed f b ∧ Truncations p u v f

variable {p : unitInterval} {u v : Orders} {B a S c e : ℝ}

theorem OrderChecks.prices (h : OrderChecks p u v B a S c e) (room : e < c)
    (gap : 0 < a-S) : Prices p u v B a S c e := by
  obtain ⟨_,h₁,t₁⟩ := h.phi
  obtain ⟨_,h₂,t₂⟩ := h.den
  obtain ⟨_,h₃,t₃⟩ := h.numerator
  obtain ⟨_,h₄,t₄⟩ := h.trace
  obtain ⟨_,_,h₅,t₅⟩ := h.remainder
  have hu := absolute_of_orders h.phiIso h₁.allowance t₁
  have hv := absolute_of_orders h.denIso h₂.allowance t₂
  exact ⟨hu,hv,t₅.residual h₅.allowance.sum,room,radius_of_orders hu h₃.allowance t₃,
    gap,positive_trace hv h₄.allowance t₄⟩

/-- INIT (576, 784). The last check is the integer-scaled initial margin. -/
def StartChecks : Prop :=
  ∃ u v B a S c e, OrderChecks StartingPoint.start u v B a S c e ∧
    e < c ∧ 19*10^6*(c+e) < 18*1126388*(a-S)

/-- P04 and P11–P15 (749–755, 769–795). The uniform B bounds the
absolute moments on the five rows. -/
def RowChecks : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ j, Earlier j → ∀ p, OnRow j p → Segment j p →
    ∃ u v a S c e, OrderChecks p u v B a S c e ∧ 969/1000 < c-e ∧
    890/1000 ≤ a-S ∧ 19*(c+e) ≤ 18*inner j*(a-S)

theorem StartChecks.prices (h : StartChecks) : StartPrices := by
  obtain ⟨u,v,B,a,S,c,e,h,hr,ht⟩ := h
  have he : 0 ≤ e := by
    obtain ⟨f,hf,hp⟩ := h.numerator
    apply le_trans _ hf.allowance.bound
    exact tsum_nonneg fun n => by simpa using hp n ∅
  refine ⟨u,v,B,a,S,c,e,h.prices hr (by linarith),?_⟩
  unfold alpha
  linarith

theorem RowChecks.prices (h : RowChecks) : RowPrices := by
  obtain ⟨B,hB,rows⟩ := h
  refine ⟨B,hB,fun j hj p hp hs => ?_⟩
  obtain ⟨u,v,a,S,c,e,h,hn,hd,ht⟩ := rows j hj p hp hs
  have hc := h.prices (by linarith) (by linarith)
  refine ⟨u,v,a,S,c,e,hc,hn.trans_le hc.floor,hd,?_⟩
  unfold alpha
  linarith

end C710.NoBLE
