module

public import Insertion.CutSign

@[expose] public section


/-! M13, M20, M23L (1556, 1577–1584). Identify the atom removed
from the directed coefficient and control its residual mass. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

open Plaquette

def u0 (p : unitInterval) := (law p).real (noBond axis0 axis0)

theorem blocked (_hp : p < pc nnSteps) (i : Dir) :
    (law p).real (noBond (edge i) (edge i)) = u0 p := by
  let g := align i
  have he : edge i = g.a axis0 := by
    have hx := (align i).aligned firstDir
    rw [maps_first] at hx
    exact hx
  unfold u0
  rw [he]
  apply g.prob
  intro w
  have ht := ((g.rel w).erase 0 axis0).conn 0 axis0
  rw [map_zero] at ht
  exact ht

theorem branch_atom (hp : p < pc nnSteps) (i : Dir) :
    ((branchF hp i 0).fn (edge i)) = u0 p := by
  change (-1:ℝ)^0 * (Batch.singleton p (start i)).stopAt (edge i) = _
  rw [pow_zero,one_mul,Batch.single_stop,← blocked hp i]
  apply congrArg ((law p).real)
  ext w
  change Early (drop w 0 (edge i)) {edge i} 0 (edge i) ↔ Conn (drop w 0 (edge i)) 0 (edge i)
  refine ⟨fun g => g.1.1,fun g => ⟨⟨g,.inr (fun h => stays h (by simpa using (ne_zero i).symm)
    (Set.mem_singleton _))⟩,?_⟩⟩
  intro t v hb
  let A : Vert := {edge i}
  have hn : edge i ∉ side (drop w 0 (edge i)) 0 t v := hb.cuts
  apply hb.good.2.resolve_left (by simpa using (ne_zero i).symm)
  suffices hh : ∀ y, y ∈ side (drop w 0 (edge i)) 0 t v →
      Conn (off (drop w 0 (edge i)) A) 0 y from hh _ hb.left
  intro y hy
  exact (follow (P:=fun y => y ∈ side (drop w 0 (edge i)) 0 t v ∧
      Conn (off (drop w 0 (edge i)) A) 0 y) hy ⟨mem_openCluster_self _ _,.rfl⟩
    (by
      rintro x z ⟨hx,hx'⟩ e
      have hz : z ∈ side (drop w 0 (edge i)) 0 t v := Reachable.trans hx (link e)
      exact ⟨hz,hx'.trans (link ⟨e.1,fun ⟨a,ha,hb'⟩ => by
        rcases Sym2.mem_iff.mp hb' with rfl|rfl
        · exact hn ((Set.mem_singleton_iff.mp ha) ▸ hx)
        exact hn ((Set.mem_singleton_iff.mp ha) ▸ hz)⟩)⟩)).2

theorem mu_atom (hp : p < pc nnSteps) : mu p = (p:ℝ)*(1-u0 p) := by
  have ht := (zero_sum hp (rev firstDir)).unique (raw_mass hp (rev firstDir))
  rw [show next (rev firstDir) 0 = edge firstDir by simp [next],blocked hp] at ht
  exact ht

def reserved (p : unitInterval) := min (u0 p) (392/10^5)
def linear (p : unitInterval) := 20*mu p*(1-mu p^2)⁻¹
def central (p : unitInterval) := 1-linear p*reserved p

theorem Window.range (h : Window p) : Range p :=
  ⟨by linarith [h.lo],by linarith [h.hi]⟩

theorem Window.mu (h : Window p) (hp : p < pc nnSteps) : 0 < mu p ∧ mu p ≤ 5315/100000 :=
  ⟨mu_positive hp h.range.lo,by rw [mu_atom hp]; exact
    (mul_le_of_le_one_right p.property.1 (sub_le_self _ measureReal_nonneg)).trans h.hi⟩

theorem vpos (hp : p < pc nnSteps) : 0 < (1-mu p^2)⁻¹ := by
  obtain ⟨hl,hu⟩ := mu_range hp
  exact inv_pos.mpr (by nlinarith)

theorem zero_u (t : FiveTests hp j) : u0 p ≤ Finite.lowZero j 1 := by
  have ht := t.branch.zero {edge firstDir}
  rw [sum_singleton,mul_one] at ht
  change |(branchF hp firstDir 0).fn (edge firstDir)| ≤ _ at ht
  rw [branch_atom] at ht
  exact (le_abs_self _).trans ht

theorem reserve_size (t : FiveTests hp j) (z : Bounds p (actual hp) (3/500)) (i : Dir) :
    ((z.full.directed i).sub (K.push i (K.delta (reserved p)))).size ≤
      (figures j).I - 392/10^5 + Finite.lowZero j 3 := by
  let f := branchF hp i
  have m := (t.axis.diagrams.branch i).mass
  let F := positiveSum f m
  have le (x) : |(z.full.directed i).fn x| ≤ F.fn x :=
    by
      have he := bound_sum (v:=f) m (z.directed i).joint (c:=1) (fun _ _ => le_of_eq (one_mul _).symm) x
      rw [one_mul] at he
      exact he
  have ge : 0 ≤ reserved p := le_min measureReal_nonneg (by norm_num)
  let c := K.push i (K.delta (reserved p))
  have ht (x) : |(z.full.directed i).fn x - c.fn x| + |c.fn x| ≤ |F.fn x| := by
    rw [abs_of_nonneg (show 0 ≤ F.fn x from pos_sum m _)]
    by_cases hx : x = edge i
    · subst x
      rw [show c.fn (edge i) = reserved p by simp [c,K.push,K.delta,atom],abs_of_nonneg ge]
      have hs := (z.directed i).joint.prod_symm.prod_factor (edge i)
      have hu : HasSum (fun n => (f n).fn (edge i)) ((z.full.directed i).fn (edge i)) := hs.hasSum
      have hv : HasSum (fun n => |(f n).fn (edge i)|) (F.fn (edge i)) :=
        (m.joint.abs.prod_symm.prod_factor _).hasSum
      apply le_sub_iff_add_le.mp
      apply abs_le.mpr
      have he : 2 * reserved p ≤ F.fn (edge i) + (z.full.directed i).fn (edge i) := by
        apply le_trans _ ((hv.add hu).summable.le_tsum 0
          (fun _ _ => neg_le_iff_add_nonneg.mp (neg_le_abs _)) |>.trans_eq (hv.add hu).tsum_eq)
        change _ ≤ |(f 0).fn (edge i)| + (f 0).fn (edge i)
        rw [show (f 0).fn (edge i) = _ from branch_atom hp i]
        linarith [show reserved p ≤ u0 p from min_le_left _ _,le_abs_self (u0 p)]
      exact ⟨by linarith,sub_le_sub ((le_abs_self _).trans (le _)) le_rfl⟩
    simp [c,K.push,K.delta,atom,sub_eq_zero,hx,le]
  have hs := (((z.full.directed i).sub c).sum.abs.add c.sum.abs).tsum_le_tsum ht F.sum.abs
  change (∑' x, (|((z.full.directed i).sub c).fn x| + |c.fn x|)) ≤ _ at hs
  rw [(((z.full.directed i).sub c).sum.abs).tsum_add c.sum.abs] at hs
  have he : c.size = reserved p := by unfold c; rw [K.size_push,K.size_delta,abs_of_nonneg ge]
  change ((z.full.directed i).sub c).size + c.size ≤ F.size at hs
  rw [he] at hs
  have h0 := t.edgeSquare.zero
  have hm : F.size ≤ (figures j).I := pos_size m
  have ha : 0 ≤ Finite.lowZero j 3 := by simpa using h0 ∅
  by_cases hu : 392/10^5 ≤ u0 p
  · rw [reserved,min_eq_right hu] at hs
    change ((z.full.directed i).sub c).size ≤ _
    linarith only [hs,hm,ha]
  have hq : F.size ≤ (figures j).I - Finite.lowZero j 1 + (u0 p + Finite.lowZero j 3) := by
    have hw := t.edgeSquare.rotate i (v:=displaced i) (by
      intro x
      have he' := (align i).aligned firstDir
      rw [maps_first] at he'
      rw [displaced,displaced,he',← map_sub,rotation_length])
    have ha' := t.branch.rotate i (v:=fun _ => 1) fun _ => rfl
    have he' (s : Finset Point) : ∑ x ∈ s, |(f 0).fn x| * 1 ≤ u0 p + Finite.lowZero j 3 := by
      apply (sum_le_sum_of_subset_of_nonneg (subset_insert (edge i) s) (by intros; positivity)).trans
      rw [← add_sum_erase _ _ (mem_insert_self _ _),mul_one]
      apply add_le_add
      · rw [show (f 0).fn (edge i) = _ from branch_atom hp i,abs_of_nonneg (show 0 ≤ u0 p from measureReal_nonneg)]
      apply le_trans _ (hw.zero ((insert (edge i) s).erase (edge i)))
      exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (sq_lower (sub_ne_zero.mpr
        (mem_erase.mp hx).1)) (abs_nonneg _)
    have hs' : Sample j 1 f (fun _ => 1) ((figures j).I - Finite.lowZero j 1 + (u0 p + Finite.lowZero j 3)) :=
      ⟨⟨_,_,he',ha'.one,by simp only [figures,Finite.combined]; linarith⟩,ha'.later⟩
    exact pos_size hs'.mass
  have hd : 392/10^5 ≤ Finite.lowZero j 1 := by
    fin_cases j <;> norm_num [Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale]
  rw [reserved,min_eq_left (le_of_not_ge hu)] at hs
  change ((z.full.directed i).sub c).size ≤ _
  linarith only [hs,hq,hd]

end C710.NoBLE.Directed.Spatial.Cut
