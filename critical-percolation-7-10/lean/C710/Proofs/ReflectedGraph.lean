module

public import C710.Proofs.GraphSplit

@[expose] public section


/-! Reflected sums, with the original orientation of the output test. -/

noncomputable section
namespace C710.Isolation.Deco

open Marks Packing Routes Blocks
open scoped ENNReal

variable {d : ℕ} {D : Deco d} {dual : Bool} {s : Finset (Site d)} {w : Site d → ℝ}

variable {n i : ℕ} (D : Deco d)

/-- L16, lines 193–195 and 215–218. Interchange both port pairs in
the reversed exterior, including the outer summation variable. -/
theorem reverse_sum (h : Admissible D.S) (hi : i < n) (v : Pair d) :
    (∑' y, (rev ((D.chain n).P (i+1)) ◇ rev ((D.chain n).Q i)) v y) =
      ∑' t, ∑' u, D.rail (2*(i+1)+1) true v.swap t * (D.chain n).Q i t u := by
  unfold join rev
  rw [ENNReal.tsum_comm]
  let E := Equiv.prodComm (Site d) (Site d)
  rw [← E.tsum_eq (fun t => ∑' u, (D.chain n).P (i+1) t v * (D.chain n).Q i u t)]
  apply tsum_congr
  intro t
  rw [← E.tsum_eq (fun u => (D.chain n).P (i+1) (E t) v * (D.chain n).Q i u (E t))]
  apply tsum_congr
  intro u
  rw [show E t = t.swap from rfl,show E u = u.swap from rfl,D.reverse_cross h hi]
  exact congrArg (· * (D.chain n).Q i t u) (D.reverse_rail h n (i+1) v.swap t)

/-- L16, lines 211–213. Reflection about the moving root sends the
opposite exposed pair to x-u. No reflection of the test line is needed. -/
theorem reflect (h : Admissible D.S) (n : ℕ) (u : Pair d) (x : Site d) :
    ((D.chain n).right ◇ rev ((D.chain n).P n)) x u =
      ∑' y, D.tri (2*n+2) 0 y * D.rail (2*n+1) false y (shift x (-u)) := by
  let E := Equiv.prodCongr (Equiv.subLeft x) (Equiv.subLeft x)
  unfold join rev
  rw [← E.tsum_eq (fun y => (D.chain n).right x y * (D.chain n).P n u y)]
  apply tsum_congr
  intro y
  rw [(D.triangles n x (E y)).2,straight]
  have hT : ∀ a, D.T (-a) = D.T a := (even_lines h D.p).1
  have he (a : Site d) : x-(x-a) = a-0 := by abel
  have hu (a b : Site d) : a-(x-b) = b-(x+ -a) := by abel
  simp only [tri,rail,show E y = (x-y.1,x-y.2) from rfl,shift_fst,shift_snd,
    Prod.fst_neg,Prod.snd_neg,he,hu u.1 y.1,hu u.2 y.2,show x-y.1-(x-y.2) = y.2-y.1 by abel,
    D.edge_flip h _ _ y.1 0,D.edge_flip h _ _ y.2 0,flip hT y.2 y.1]

end C710.Isolation.Deco
