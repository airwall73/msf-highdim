module

public import Insertion.SharpSound
public import Insertion.SharpData

@[expose] public section


/-! N25, lines 733–746. Exact two-sided rational origin intervals through power four. -/
noncomputable section
namespace C710.ReturnCertificate.Sharp
open Filter Topology Finset Orbit

def lo (m : ℕ) := (![0,105954374788826107131697,120560748224036892048212,150817443085253081810993,220268770701385625415450] ⟨m%5, Nat.mod_lt m (by decide)⟩ : ℝ)/10^23
def hi (m : ℕ) := (![0,105954374788826107131698,120560748224036892048215,150817443085253081811005,220268770701385625415484] ⟨m%5, Nat.mod_lt m (by decide)⟩ : ℝ)/10^23

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3400000 in
theorem enclosed (m : ℕ) (hm : 1 ≤ m) (hu : m ≤ 4) :
    lo m ≤ coeff m 0 0 ∧ coeff m 0 0 ≤ hi m := by
  interval_cases m
  · have hl := Grid.upper lower1_ok
    have hr := Grid.upper upper1_ok
    obtain ⟨h1,h2,h3,h4,h5⟩ := lower1_values
    obtain ⟨u1,u2,u3,u4,u5⟩ := upper1_values
    rw [h1,h2,h3,h4,h5] at hl
    rw [u1,u2,u3,u4,u5] at hr
    norm_num [lo,hi,reward,price] at hl hr ⊢
    constructor <;> linarith only [hl,hr]
  · have hl := Grid.upper lower2_ok
    have hr := Grid.upper upper2_ok
    obtain ⟨h1,h2,h3,h4,h5⟩ := lower2_values
    obtain ⟨u1,u2,u3,u4,u5⟩ := upper2_values
    rw [h1,h2,h3,h4,h5] at hl
    rw [u1,u2,u3,u4,u5] at hr
    norm_num [lo,hi,reward,price] at hl hr ⊢
    constructor <;> linarith only [hl,hr]
  · have hl := Grid.upper lower3_ok
    have hr := Grid.upper upper3_ok
    obtain ⟨h1,h2,h3,h4,h5⟩ := lower3_values
    obtain ⟨u1,u2,u3,u4,u5⟩ := upper3_values
    rw [h1,h2,h3,h4,h5] at hl
    rw [u1,u2,u3,u4,u5] at hr
    norm_num [lo,hi,reward,price] at hl hr ⊢
    constructor <;> linarith only [hl,hr]
  · have hl := Grid.upper lower4_ok
    have hr := Grid.upper upper4_ok
    obtain ⟨h1,h2,h3,h4,h5⟩ := lower4_values
    obtain ⟨u1,u2,u3,u4,u5⟩ := upper4_values
    rw [h1,h2,h3,h4,h5] at hl
    rw [u1,u2,u3,u4,u5] at hr
    norm_num [lo,hi,reward,price] at hl hr ⊢
    constructor <;> linarith only [hl,hr]

end C710.ReturnCertificate.Sharp
