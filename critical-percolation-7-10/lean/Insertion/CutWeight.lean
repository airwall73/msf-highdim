module

public import Insertion.CutPartition

@[expose] public section


/-! N29, lines 749 and 1571–1577. Positive transition measures and their pointwise diagram comparison. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

variable {p : unitInterval} (B : Config) (A : Vert) (x u v : Point)

theorem weight_nonneg (p : unitInterval) (k : Index) :
    0 ≤ weight B A x p k := mul_nonneg p.property.1 measureReal_nonneg

theorem closed_disjoint :
    Pairwise fun C D => Disjoint (closed B A x u v C) (closed B A x u v D) := by
  intro C D h
  exact Set.disjoint_left.mpr fun _ a b => h
    (Finset.coe_injective (a.2.2.2.1.symm.trans b.2.2.2.1))

theorem mass_sum (p : unitInterval) (i : Dir) :
    HasSum (fun C => weight B A x p (i,u,C))
    ((p:ℝ) * (law p).real (⋃ C, closed B A x u (next i u) C)) :=
  (disjoint_sum p (closed_meas B A x u (next i u))
    (closed_disjoint B A x u (next i u))).mul_left _

theorem mass_le (p : unitInterval) (i : Dir) :
    (∑' C, weight B A x p (i,u,C)) ≤ (p:ℝ) * (law p).real (stop B A x u) := by
  rw [(mass_sum B A x u p i).tsum_eq]
  apply mul_le_mul_of_nonneg_left _ p.property.1
  refine measureReal_mono ?_
  rintro w hw
  obtain ⟨C,_,hu,hv,hc,he⟩ := Set.mem_iUnion.mp hw
  rw [← hc] at hu hv
  exact (early_drop hu hv).mp he

theorem stop_le (p : unitInterval) :
    (law p).real (stop B A x u) ≤ (law p).real (connection x u) :=
  measureReal_mono fun _ h => extend Set.sdiff_subset h.1.1

theorem weight_sum (hp : p < pc nnSteps) :
    Summable (weight B A x p) ∧
      (∑' k, weight B A x p k) ≤ 20 * ((p:ℝ) * chi p) := by
  let f := weight B A x p
  have hn := weight_nonneg B A x p
  have hd (i : Dir) : Summable (fun k : Point × Cluster => f (i,k)) ∧
      (∑' k : Point × Cluster, f (i,k)) ≤ (p:ℝ) * chi p := by
    have hs := ((tau_shift hp x).1.mul_left (p:ℝ))
    have he (j) : (∑' C, f (i,j,C)) ≤ (p:ℝ) * (law p).real (connection x j) :=
      (mass_le B A x j p i).trans
        (mul_le_mul_of_nonneg_left (stop_le B A x j p) p.property.1)
    have ha := hs.of_nonneg_of_le (fun j => tsum_nonneg fun C => hn (i,j,C)) he
    have hb := (summable_prod_of_nonneg (f:=fun k : Point × Cluster => f (i,k))
      (fun k => hn (i,k))).mpr ⟨fun j => (mass_sum B A x j p i).summable,ha⟩
    refine ⟨hb,?_⟩
    rw [hb.tsum_prod,← (tau_shift hp x).2,← tsum_mul_left]
    exact ha.tsum_le_tsum he hs
  have ht := (summable_prod_of_nonneg hn).mpr ⟨fun i => (hd i).1,(hasSum_fintype _).summable⟩
  refine ⟨ht,?_⟩
  rw [ht.tsum_prod,tsum_fintype]
  apply (sum_le_sum (s := univ) (fun i _ => (hd i).2)).trans
  norm_num [Dir]

end Cut

end C710.NoBLE.Directed.Spatial
