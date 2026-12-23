module

public import Insertion.CutLocal

@[expose] public section


/-! N29, line 749. The two sides of a cutting bond are measurable. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

abbrev Event := Set Config
abbrev Cluster := Finset Point

def closed (B : Config) (A : Vert) (x u v : Point) (C : Cluster) : Event :=
  {w | s(u,v) ∉ B ∧ u ∈ (C : Vert) ∧ v ∉ (C : Vert) ∧ side (w \ B) x u v = C ∧
    Early (drop (w \ B) u v) A x u}

def far (B : Config) (C : Cluster) (v y : Point) : Event :=
  {w | Conn (off (w \ B) C) v y}

def piece (B : Config) (A : Vert) (x y u v : Point) (C : Cluster) : Event :=
  closed B A x u v C ∩ ({w | s(u,v) ∈ w} ∩ far B C v y)

variable (B : Config) (A : Vert) (x y u v : Point) (C : Cluster)

theorem mask_meas : Measurable (fun w : Config => w \ B) :=
  measurable_set_iff.mpr fun e => (measurable_set_mem e).and measurable_const

theorem conn_meas : Measurable (fun w : Config => Conn w x y) :=
  measurableSet_setOfPred.mp (measurableSet_connection x y)

theorem through_meas : Measurable (fun w => Through w A x y) :=
  (conn_meas x y).and (measurable_const.or ((conn_meas x y).comp (mask_meas (touch A))).not)

theorem hit_meas : Measurable (fun w => Hit w A x y u v) := by
  have he (w) : Hit w A x y u v ↔ s(u,v) ∈ w ∧ u ∈ side w x u v ∧
      v ∉ side w x u v ∧ y ∉ side w x u v ∧ Through w A x u :=
    ⟨fun h => ⟨h.occ,h.left,h.right,h.cuts,h.good⟩,fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩⟩
  simp_rw [he]
  have hm (j) : Measurable (fun w => j ∈ side w x u v) :=
    (conn_meas x j).comp (mask_meas {s(u,v)})
  exact (measurable_set_mem _).and ((hm u).and ((hm v).not.and
    ((hm y).not.and (through_meas A x u))))

theorem early_meas : Measurable (fun w => Early w A x y) :=
  (through_meas A x y).and (.forall fun t => .forall fun z => (hit_meas A x y t z).not)

theorem side_meas : Measurable (fun w => side (w \ B) x u v) :=
  measurable_set_iff.mpr fun j => (conn_meas x j).comp
    ((mask_meas {s(u,v)}).comp (mask_meas B))

theorem closed_meas : MeasurableSet (closed B A x u v C) :=
  (measurable_const.and (measurable_const.and (measurable_const.and
    (((side_meas B x u v).eq_const (C : Vert)).and
      ((early_meas A x u).comp ((mask_meas {s(u,v)}).comp (mask_meas B))))))).setOf

theorem far_meas : MeasurableSet (far B C v y) :=
  ((conn_meas v y).comp ((mask_meas (touch C)).comp (mask_meas B))).setOf

theorem piece_meas : MeasurableSet (piece B A x y u v C) :=
  (closed_meas B A x u v C).inter ((measurableSet_mem _).inter (far_meas B y v C))

end Cut

end C710.NoBLE.Directed.Spatial
