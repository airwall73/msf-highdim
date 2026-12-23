module

public import Insertion.BoundRise

@[expose] public section


/-! M14–M19, lines 1558–1575. Two punctured lines, with a
sharper value one step from zero. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open ReturnCertificate.Sharp
attribute [local irreducible] sites

theorem edge_green {n : ℕ} (hn : n ≤ 4) (l : ℕ) {x : Point} (hx : x ∈ nnSteps) :
    coeff n l x = coeff n (l+1) 0 := by
  have hi (y : Point) (hy : y ∈ nn.finite.toFinset) : coeff n l (0-y) = coeff n l x := by
    have hm : 0-y ∈ sites x := by
      rw [sites_neighbour hx,nn.finite.mem_toFinset,zero_sub]
      exact nn.symmetric _ (nn.finite.mem_toFinset.mp hy)
    obtain ⟨σ,ε,he⟩ := (mem_sites _ _).mp hm
    have hg (z : Point) : convPow walkGreen n (Prefixes.move σ ε z) = convPow walkGreen n z := by
      rw [WalkBridge.exact_power (by omega : 2*n < 10)]
      change ENNReal.ofReal (coeff n 0 (signedPerm σ ε z)) = _
      rw [(Triangle.order (show 2*n < 10 by omega)).1.invariant σ ε z]
      rfl
    have hr := Rotations.conv_invariant _ (Prefixes.invariant_power _ (Prefixes.step_move σ ε) l) hg x
    change conv (convPow Triangle.J l) (convPow walkGreen n) (signedPerm σ ε x) =
      conv (convPow Triangle.J l) (convPow walkGreen n) x at hr
    rw [steps_green hn,he] at hr
    exact (ENNReal.ofReal_eq_ofReal_iff (ReturnCertificate.green_pos hn l _)
      (ReturnCertificate.green_pos hn l _)).mp hr
  have hd := Symbol.card_pos nn.finite ⟨_,hx⟩
  rw [ReturnCertificate.advance hn,Lace.average_sum nn.finite,sum_congr rfl hi,
    sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card _ nn.finite]
  exact (inv_mul_cancel_left₀ hd.ne' _).symm

def greenPair (x : Point) := alpha * coeff 1 1 x + alpha^2 * coeff 2 2 x
def gOpen (x : Point) := if x = 0 then 0 else greenPair x

theorem g_step {x : Point} (hx : x ∈ nnSteps) : greenPair x ≤ 807/10000 ∧
    coeff 2 2 x ≤ 26977/10^6 := by
  rw [greenPair,edge_green (by decide) 1 hx,edge_green (by decide) 2 hx]
  have ha := (interval 1 2 (by decide) (by decide)).2
  have hb := (interval 2 3 (by decide) (by decide)).2
  norm_num [high,alpha] at ha hb ⊢
  constructor <;> linarith

theorem g_far {x : Point} (r : ℕ) (hr : r ≤ 10) (hx : r ≤ l1 x) :
    greenPair x ≤ alpha * shellCap 1 r + alpha^2 * shellCap 2 r := by
  have he (n l : ℕ) (hn : n+1 ≤ 4) : coeff (n+1) (l+1) x ≤ coeff (n+1) l x := by
    rw [Orbit.recursion hn]
    exact sub_le_self _ (ReturnCertificate.green_pos (by omega) _ _)
  exact add_le_add (mul_le_mul_of_nonneg_left ((he 0 0 (by decide)).trans
    (shell_loss (by decide) (by decide) hr hx)) alpha_nn)
    (mul_le_mul_of_nonneg_left ((he 1 1 (by decide)).trans ((he 1 0 (by decide)).trans
      (shell_loss (by decide) (by decide) hr hx))) (sq_nonneg _))

theorem avg_near (i : Dir) : adj gOpen (edge i) ≤ 20*(181/10000) := by
  have he : gOpen = greenPair - (fun x => greenPair 0 * atom x) := by
    ext x
    by_cases hx : x = 0 <;> simp [gOpen,atom,hx]
  have ha : adj atom (edge i) = 1 := by
    rw [adj,sum_eq_single i]
    · simp [atom]
    · intro k _ hk
      simp [atom,sub_eq_zero,edge_inj.eq_iff,Ne.symm hk]
    simp
  have hg : greenPair = (fun x => alpha * coeff 1 1 x) + (fun x => alpha^2 * coeff 2 2 x) := rfl
  simp only [he,adj_sub,Pi.sub_apply,adj_mul,ha,hg,adj_add,Pi.add_apply]
  rw [adj_eq,adj_eq,← ReturnCertificate.advance (by decide : 1 ≤ 4),
    ← ReturnCertificate.advance (by decide : 2 ≤ 4),edge_green (by decide) _ (edge_mem i),
    edge_green (by decide) _ (edge_mem i)]
  have ht := (interval 1 3 (by decide) (by decide)).2
  have hu := (interval 2 4 (by decide) (by decide)).2
  have hv := (interval 1 1 (by decide) (by decide)).1
  have hw := (interval 2 2 (by decide) (by decide)).1
  norm_num [high,low,alpha] at ht hu hv hw ⊢
  linarith

end C710.NoBLE.Directed.Spatial.Cut.Strip
