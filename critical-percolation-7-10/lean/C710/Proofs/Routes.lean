module

public import C710.Proofs.Chains

@[expose] public section


/-! The two marked routes through the positive diagram in §2.2. -/

noncomputable section
namespace C710.Routes

open Blocks Finset

variable {d n : ℕ} {x : Site d}

/-- L08, lines 176–189 and 201–204. At order n+1, the 2n+2 intermediate
pairs are the rows 1 through 2n+2. The two outside rows duplicate the
roots. Only the 2n internal transitions between the first and last B₁
starts can contain a B₂. Every H summand enforces v = s. -/
structure Diagram (n : ℕ) (x : Site d) where
  row : ℕ → Pair d
  start : row 0 = (0,0)
  finish : row (2*n+3) = (x,x)
  identified : ℕ → Bool
  glue : ∀ i, 0 < i → i < 2*n+2 → i % 2 = 0 → identified i = true →
    (row i).2 = (row (i+1)).1

/-- L08, lines 187–189. A rail is straight at either triangle and at B₁.
At a B₂ it goes to the opposite port of the next row. -/
def crosses (n i : ℕ) : Prop := 0 < i ∧ i < 2*n+2 ∧ i % 2 = 0

instance (n i : ℕ) : Decidable (crosses n i) := by unfold crosses; infer_instance

/-- L08, lines 201–204. Port false denotes the first site in the pair. -/
def site (v : Pair d) (b : Bool) := if b then v.2 else v.1

def exitPort (n i : ℕ) (b : Bool) := if crosses n i then !b else b

/-- L08, lines 201–204. The index of the route's edge in layer i. -/
def port (n : ℕ) (b : Bool) : ℕ → Bool
  | 0 => b
  | i+1 => exitPort n i (port n b i)

/-- L08, lines 201–204. A tag records a diagram occurrence. Identical
lattice endpoints do not identify distinct factors of the product. -/
abbrev Tag := ℕ × Bool

/-- L08, lines 201–204. The path of edge occurrences for one of the initial ports. -/
def route (n : ℕ) (b : Bool) : Finset Tag :=
  (range (2*n+3)).image fun i => (i, port n b i)

/-- L08, lines 201–204. The two routes occupy distinct ports at every layer. -/
theorem distinct (n i : ℕ) : port n false i ≠ port n true i := by
  induction i with
  | zero => exact Bool.false_ne_true
  | succ i ih =>
    simp only [port, exitPort]
    split <;> simpa using ih

/-- L08, line 204. Each of the two routes has exactly 2(n+1)+1 occurrences. -/
theorem length (n : ℕ) (b : Bool) : (route n b).card = 2*n+3 := by
  rw [route, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_range]

/-- L08, line 204. A permutation of the rails at a B₂ preserves disjointness. -/
theorem disjoint (n : ℕ) : Disjoint (route n false) (route n true) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  obtain ⟨j,_,hh⟩ := mem_image.mp hf
  obtain ⟨rfl, hp⟩ := Prod.mk.inj hh
  exact distinct _ _ hp.symm

variable (D : Diagram n x)

/-- L08, lines 201–204. Oriented endpoints of an occurrence in a rail. -/
def edge (e : Tag) : Site d × Site d :=
  (site (D.row e.1) e.2, site (D.row (e.1+1)) (exitPort n e.1 e.2))

/-- L08, lines 187–189. At B₁ the second rail uses the smeared factor. -/
def isSmeared (e : Tag) : Prop := e.1 % 2 = 1 ∧ e.2 = true

/-- L08, lines 189 and 202–203. Only the second port of H is an identification. -/
def isGlue (e : Tag) : Prop := crosses n e.1 ∧ D.identified e.1 = true ∧ e.2 = true

/-- L08, lines 186 and 203. Both end triangles use the two incident edges. -/
theorem triangles (b : Bool) :
    edge D (0,b) = (0, site (D.row 1) b) ∧
    edge D (2*n+2,b) = (site (D.row (2*n+2)) b, x) := by
  cases b <;> simp [edge, exitPort, crosses, D.start, D.finish, site]

/-- L08, lines 187 and 201. The straight B₁ factors are su and tv. -/
theorem straight (i : ℕ) (hi : i % 2 = 1) :
    edge D (i,false) = ((D.row i).1, (D.row (i+1)).1) ∧
    edge D (i,true) = ((D.row i).2, (D.row (i+1)).2) ∧
    ¬isSmeared (i,false) ∧ isSmeared (i,true) := by
  simp [isSmeared, edge, exitPort, crosses, hi, site]

/-- L08, lines 188–189 and 201–203. Both Q and H use ut and vs.
In H the second pair is the identification enforced by the indicator. -/
theorem crossing (i : ℕ) (hi : crosses n i) :
    edge D (i,false) = ((D.row i).1, (D.row (i+1)).2) ∧
    edge D (i,true) = ((D.row i).2, (D.row (i+1)).1) ∧
    ¬isGlue D (i,false) ∧ (isGlue D (i,true) ↔ D.identified i = true) := by
  simp [edge, exitPort, hi, site, isGlue]

/-- L08, lines 201–204. The site displacement from left to right. -/
def step (e : Tag) : Site d := (edge D e).2 - (edge D e).1

/-- L08, line 203. The vs displacement in H vanishes for every allowed summand. -/
theorem glue_zero {e : Tag} (he : isGlue D e) : step D e = 0 := by
  rcases e with ⟨i,b⟩
  obtain ⟨hi,hh,hb⟩ := he
  change b = true at hb
  subst b
  rw [step, (crossing D i hi).2.1]
  exact sub_eq_zero.mpr (D.glue i hi.1 hi.2.1 hi.2.2 hh).symm

/-- L08, lines 201–204. Consecutive occurrences join at the same port.
Summing the actual displacements on either route gives the endpoint x. -/
theorem endpoint (b : Bool) : ∑ e ∈ route n b, step D e = x := by
  rw [route, sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
  let v := fun i => site (D.row i) (port n b i)
  change ∑ i ∈ range (2*n+3), (v (i+1) - v i) = x
  rw [sum_range_sub]
  simp [v, D.finish, D.start, site]

/-- L08, lines 201–204. Both routes have linear length, disjoint edge
occurrences and full endpoint displacement for every Q/H choice. -/
theorem two_routes :
    Disjoint (route n false) (route n true) ∧
    ∀ b, (route n b).card = 2*n+3 ∧ ∑ e ∈ route n b, step D e = x :=
  ⟨disjoint n, fun b => ⟨length n b, endpoint D b⟩⟩

/-- L09, lines 205–209. The two placement indices give at most
(2n+3)² choices, even before removing zero displacements. -/
theorem choices (n : ℕ) :
    ((route n false) ×ˢ (route n true)).card = (2*n+3)^2 := by
  rw [card_product, length, length, sq]

/-- L09, lines 205–209. A longest step carries at least the endpoint
length divided by the route length. Off the origin the step is genuine. -/
theorem longest (hx : x ≠ 0) (b : Bool) :
    ∃ e ∈ route n b, step D e ≠ 0 ∧ ¬isGlue D e ∧
      ‖x‖ ≤ ((2*n+3 : ℕ) : ℝ) * ‖step D e‖ := by
  have hn : (route n b).Nonempty := card_pos.mp (by rw [length]; omega)
  obtain ⟨e,he,hmax⟩ := exists_max_image (route n b) (fun e => ‖step D e‖) hn
  have hb : ‖x‖ ≤ ((2*n+3 : ℕ) : ℝ) * ‖step D e‖ := by
    have hh := (norm_sum_le (route n b) (step D)).trans (sum_le_card_nsmul _ _ _ hmax)
    rwa [endpoint, length, nsmul_eq_mul] at hh
  have hp : step D e ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero] at hb
    exact (norm_pos_iff.mpr hx).not_ge hb
  exact ⟨e, he, hp, fun h => hp (glue_zero D h), hb⟩

/-- L09, lines 205–209. An integer degree suffices for the loss even
for fractional powers. The origin needs only the unweighted estimate. -/
theorem place (hx : x ≠ 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ e ∈ route n false, ∃ f ∈ route n true, e ≠ f ∧
      (step D e ≠ 0 ∧ ¬isGlue D e) ∧ (step D f ≠ 0 ∧ ¬isGlue D f) ∧
      ‖x‖ ^ (a+b) ≤ ((2*n+3 : ℕ) : ℝ) ^ ⌈a+b⌉₊ *
        (‖step D e‖ ^ a * ‖step D f‖ ^ b) := by
  obtain ⟨e,he,he₀,he',le⟩ := longest D hx false
  obtain ⟨f,hf,hf₀,hf',lf⟩ := longest D hx true
  refine ⟨e, he, f, hf, fun h => Finset.disjoint_left.mp (disjoint n) he (h.symm ▸ hf),
    ⟨he₀,he'⟩, ⟨hf₀,hf'⟩, ?_⟩
  let L : ℝ := ((2*n+3 : ℕ) : ℝ)
  have hL : 1 ≤ L := by unfold L; exact_mod_cast (show 1 ≤ 2*n+3 by omega)
  have hL₀ : 0 < L := lt_of_lt_of_le zero_lt_one hL
  rw [Real.rpow_add (norm_pos_iff.mpr hx)]
  refine (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) le ha)
    (Real.rpow_le_rpow (norm_nonneg _) lf hb) (by positivity) (by positivity)).trans ?_
  rw [Real.mul_rpow hL₀.le (norm_nonneg _), Real.mul_rpow hL₀.le (norm_nonneg _),
    mul_mul_mul_comm, ← Real.rpow_add hL₀]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil _)

end C710.Routes
