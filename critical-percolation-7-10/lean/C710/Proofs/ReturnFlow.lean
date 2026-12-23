module

public import C710.Proofs.TriangleBounds
public import C710.Proofs.IntegralRecursion

@[expose] public section


/-! NB5. A recurrence on the eleven possible support sizes of a 0–1 point.
The marked-step identity eliminates the neighbouring points with an entry two. -/
noncomputable section
namespace C710.ReturnCertificate

open MeasureTheory Filter Topology Finset Triangle Orbit

abbrev Face := Finset Axis

variable {n k : ℕ} {s : Face} {x : Point}

def walks (n : ℕ) (x : Point) : ℝ := Returns.count 10 n x

theorem add_step (n : ℕ) (x : Point) :
    walks (n+1) x = ∑ i : Axis, (walks n (x-Pi.single i 1) + walks n (x+Pi.single i 1)) := by
  simp [walks,Returns.count]

/-- NB5, lines 842–844, using the B19 walk counts at lines 1019–1024.
Mark a step in direction i with its sign. Summing gives displacement. -/
theorem signed (n : ℕ) (i : Axis) (x : Point) :
    (x i:ℝ) * walks (n+1) x =
      (n+1:ℝ) * (walks n (x-Pi.single i 1) - walks n (x+Pi.single i 1)) := by
  suffices h : ∀ m, m ≤ n → ∀ x : Point, (x i:ℝ) * walks (m+1) x =
      (m+1:ℝ) * (walks m (x-Pi.single i 1) - walks m (x+Pi.single i 1)) from h n le_rfl x
  intro m
  induction m with
  | zero =>
    intro _ y
    have hz (z : Point) : (z i:ℝ) * walks 0 z = 0 := by
      by_cases h : z = 0 <;> simp [walks,Returns.count,h]
    rw [add_step,mul_sum]
    have he (j : Axis) : (y i:ℝ)*(walks 0 (y-Pi.single j 1) + walks 0 (y+Pi.single j 1)) =
        (if i = j then 1 else 0 : ℝ) * (walks 0 (y-Pi.single j 1) - walks 0 (y+Pi.single j 1)) := by
      have ha := hz (y-Pi.single j 1)
      have hb := hz (y+Pi.single j 1)
      simp only [Pi.sub_apply,Pi.add_apply,Pi.single_apply,Int.cast_add,Int.cast_sub,
        apply_ite Int.cast,Int.cast_zero,Int.cast_one] at ha hb
      linarith
    simp_rw [he]
    simp
  | succ m ih =>
    intro hm y
    have hr := ih (by omega)
    have he (j : Axis) :
        (y i:ℝ) * (walks (m+1) (y-Pi.single j 1) + walks (m+1) (y+Pi.single j 1)) =
        (if i = j then 1 else 0 : ℝ) *
          (walks (m+1) (y-Pi.single j 1) - walks (m+1) (y+Pi.single j 1)) +
        (m+1:ℝ) * ((walks m (y-Pi.single i 1-Pi.single j 1) + walks m (y-Pi.single i 1+Pi.single j 1)) -
          (walks m (y+Pi.single i 1-Pi.single j 1) + walks m (y+Pi.single i 1+Pi.single j 1))) := by
      have ha := hr (y-Pi.single j 1)
      have hb := hr (y+Pi.single j 1)
      simp only [Pi.sub_apply,Pi.add_apply,Pi.single_apply,Int.cast_add,Int.cast_sub,
        apply_ite Int.cast,Int.cast_zero,Int.cast_one] at ha hb
      rw [sub_right_comm y (Pi.single j 1),sub_add_eq_add_sub] at ha
      rw [add_sub_right_comm,add_right_comm y (Pi.single j 1)] at hb
      linarith
    rw [add_step,mul_sum]
    simp_rw [he]
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib,← add_step,← add_step]
    simp [ite_mul]
    ring

def vertex (s : Face) : Point := fun i => if i ∈ s then 1 else 0

def flip (s : Face) (i : Axis) : Face := if i ∈ s then s.erase i else insert i s

theorem flip_flip (s : Face) (i : Axis) : flip (flip s i) i = s := by
  by_cases h : i ∈ s <;> simp [flip,h]

def prob (n : ℕ) (s : Face) := coeff 0 n (vertex s)

theorem prob_pos (n : ℕ) (s : Face) : 0 ≤ prob n s := by
  rw [prob,coeff_count]; positivity

theorem pair_step (s : Face) (i : Axis) (n : ℕ) :
    ((n:ℝ)+1) * (walks n (vertex s-Pi.single i 1) + walks n (vertex s+Pi.single i 1)) +
      (if i ∈ s then walks (n+1) (vertex s) else 0) =
    2*((n:ℝ)+1) * walks n (vertex (flip s i)) := by
  have hi := signed n i (vertex s)
  by_cases h : i ∈ s
  · have he : vertex (flip s i) = vertex s-Pi.single i 1 := by
      funext j
      by_cases hj : j = i <;> simp [flip,h,hj,vertex]
    rw [he,ite_eq_left h]
    rw [show vertex s i = 1 by simp [vertex,h],Int.cast_one] at hi
    linarith
  have he : vertex (flip s i) = vertex s+Pi.single i 1 := by
    funext j
    by_cases hj : j = i <;> simp [flip,h,hj,vertex]
  rw [he,ite_eq_right h]
  rw [show vertex s i = 0 by simp [vertex,h],Int.cast_zero] at hi
  linarith

/-- NB5, lines 842–844. For a specified set of k positive unit
coordinates, (n+1+k)P(n+1) is (n+1) times the mean over single flips. -/
theorem flow (s : Face) (n : ℕ) :
    (n+1+(s.card:ℝ)) * prob (n+1) s =
      ((n:ℝ)+1)/10 * ∑ i : Axis, prob n (flip s i) := by
  have hi := sum_congr (s₁ := univ) rfl (fun i _ => pair_step s i n)
  rw [sum_add_distrib,← mul_sum,← add_step,← mul_sum,← sum_filter,
    show univ.filter (fun i => i ∈ s) = s by ext; simp,sum_const,nsmul_eq_mul] at hi
  simp only [prob,coeff_count,← sum_div,pow_succ]
  change ((n:ℝ)+1+s.card) * (walks (n+1) (vertex s) / (20^n*20)) =
    ((n:ℝ)+1)/10 * ((∑ i : Axis, walks n (vertex (flip s i))) / 20^n)
  field_simp
  linarith

end C710.ReturnCertificate
