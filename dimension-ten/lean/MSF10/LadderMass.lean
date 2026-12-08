import MSF10.Statements
import MSF10.Claim20Arithmetic

/-! The two intact-ladder mass bounds of `claim20` (`criticalLadderMass`), from the per-diagram-type
form of `BCHSSInput`.

A run of intact blocks is a fold of block masses over `LadderEndpoints`. A single forward or reverse
block of type `some t` costs `triangleProduct pc`, one of type `none` costs twice that, and the tail of
the fold is bounded uniformly in the outgoing endpoints, so the mass of a run of `n` fixed types is
`(T T')^n` and that of `n` summed types is `(2 T T')^n`. -/

noncomputable section

namespace MSF10

open WP2 (Site)
open scoped Classical ENNReal Topology

open private criticalLadderBlock criticalLadderMass LadderEndpoints from MSF10.Statements
open private source_pc_pos from MSF10.FiniteSource

set_option maxHeartbeats 400000

/-- [PROVED] The empty ladder mass is one. -/
theorem criticalLadderMass_nil (reverse : Bool) :
    criticalLadderMass reverse ([] : List (Option Bool)) = fun _ => 1 := rfl

/-- [PROVED] One step of the fold: prepending a block convolves the remaining mass against it. -/
theorem criticalLadderMass_cons (reverse : Bool) (k : Option Bool) (ks : List (Option Bool)) :
    criticalLadderMass reverse (k :: ks) = fun a : LadderEndpoints =>
      ∑' b : LadderEndpoints, criticalLadderBlock reverse k a b * criticalLadderMass reverse ks b :=
  rfl

/-- [PROVED] A forward block of one type, as a two-fold sum over sites. -/
theorem criticalLadderBlock_false_some (kind : Bool) (a b : LadderEndpoints) :
    criticalLadderBlock false (some kind) a b
      = ∑' u : Site dd, ∑' v : Site dd,
          BCHSS.B1 pc a.1 a.2 u v * BCHSS.B2Type pc kind u v b.1 b.2 := rfl

/-- [PROVED] A reverse block of one type, as a two-fold sum over sites. -/
theorem criticalLadderBlock_true_some (kind : Bool) (a b : LadderEndpoints) :
    criticalLadderBlock true (some kind) a b
      = ∑' s : Site dd, ∑' t : Site dd,
          BCHSS.B2Type pc kind b.1 b.2 s t * BCHSS.B1 pc s t a.1 a.2 := rfl

/-- [PROVED] A forward block with both types, as a two-fold sum over sites. -/
theorem criticalLadderBlock_false_none (a b : LadderEndpoints) :
    criticalLadderBlock false none a b
      = ∑' u : Site dd, ∑' v : Site dd,
          BCHSS.B1 pc a.1 a.2 u v * BCHSS.B2 pc u v b.1 b.2 := rfl

/-- [PROVED] A reverse block with both types, as a two-fold sum over sites. -/
theorem criticalLadderBlock_true_none (a b : LadderEndpoints) :
    criticalLadderBlock true none a b
      = ∑' s : Site dd, ∑' t : Site dd,
          BCHSS.B2 pc b.1 b.2 s t * BCHSS.B1 pc s t a.1 a.2 := rfl

/-- [PROVED] A forward block, as a sum over its two endpoint pairs. -/
theorem criticalLadderBlock_false_some_pair (kind : Bool) (a b : LadderEndpoints) :
    criticalLadderBlock false (some kind) a b
      = ∑' c : LadderEndpoints,
          BCHSS.B1 pc a.1 a.2 c.1 c.2 * BCHSS.B2Type pc kind c.1 c.2 b.1 b.2 := by
  rw [criticalLadderBlock_false_some kind a b]
  exact (ENNReal.tsum_prod (f := fun u v =>
    BCHSS.B1 pc a.1 a.2 u v * BCHSS.B2Type pc kind u v b.1 b.2)).symm

/-- [PROVED] A reverse block, as a sum over its two endpoint pairs. -/
theorem criticalLadderBlock_true_some_pair (kind : Bool) (a b : LadderEndpoints) :
    criticalLadderBlock true (some kind) a b
      = ∑' c : LadderEndpoints,
          BCHSS.B2Type pc kind b.1 b.2 c.1 c.2 * BCHSS.B1 pc c.1 c.2 a.1 a.2 := by
  rw [criticalLadderBlock_true_some kind a b]
  exact (ENNReal.tsum_prod (f := fun u v =>
    BCHSS.B2Type pc kind b.1 b.2 u v * BCHSS.B1 pc u v a.1 a.2)).symm

/-- [PROVED] A forward block with both types, as a sum over its two endpoint pairs. -/
theorem criticalLadderBlock_false_none_pair (a b : LadderEndpoints) :
    criticalLadderBlock false none a b
      = ∑' c : LadderEndpoints, BCHSS.B1 pc a.1 a.2 c.1 c.2 * BCHSS.B2 pc c.1 c.2 b.1 b.2 := by
  rw [criticalLadderBlock_false_none a b]
  exact (ENNReal.tsum_prod (f := fun u v =>
    BCHSS.B1 pc a.1 a.2 u v * BCHSS.B2 pc u v b.1 b.2)).symm

/-- [PROVED] A reverse block with both types, as a sum over its two endpoint pairs. -/
theorem criticalLadderBlock_true_none_pair (a b : LadderEndpoints) :
    criticalLadderBlock true none a b
      = ∑' c : LadderEndpoints, BCHSS.B2 pc b.1 b.2 c.1 c.2 * BCHSS.B1 pc c.1 c.2 a.1 a.2 := by
  rw [criticalLadderBlock_true_none a b]
  exact (ENNReal.tsum_prod (f := fun u v =>
    BCHSS.B2 pc b.1 b.2 u v * BCHSS.B1 pc u v a.1 a.2)).symm

/-- [PROVED] A forward block with both diagram types is the sum of the two type blocks. -/
theorem criticalLadderBlock_false_none_add (a b : LadderEndpoints) :
    criticalLadderBlock false none a b
      = criticalLadderBlock false (some false) a b
        + criticalLadderBlock false (some true) a b := by
  rw [criticalLadderBlock_false_none a b, criticalLadderBlock_false_some false a b,
    criticalLadderBlock_false_some true a b]
  simp only [BCHSS.B2, mul_add, ENNReal.tsum_add]

/-- [PROVED] A reverse block with both diagram types is the sum of the two type blocks. -/
theorem criticalLadderBlock_true_none_add (a b : LadderEndpoints) :
    criticalLadderBlock true none a b
      = criticalLadderBlock true (some false) a b
        + criticalLadderBlock true (some true) a b := by
  rw [criticalLadderBlock_true_none a b, criticalLadderBlock_true_some false a b,
    criticalLadderBlock_true_some true a b]
  simp only [BCHSS.B2, add_mul, ENNReal.tsum_add]

/-- [PROVED] Writing a four-fold sum over sites as a double sum over endpoint pairs. -/
theorem tsum_ladder_four (F : Site dd → Site dd → Site dd → Site dd → ℝ≥0∞) :
    (∑' u : Site dd, ∑' v : Site dd, ∑' x : Site dd, ∑' y : Site dd, F u v x y)
      = ∑' c : LadderEndpoints, ∑' b : LadderEndpoints, F c.1 c.2 b.1 b.2 := by
  refine Eq.trans ?_ (tsum_congr fun c =>
    (ENNReal.tsum_prod (f := fun x y => F c.1 c.2 x y)).symm)
  exact (ENNReal.tsum_prod (f := fun u v =>
    ∑' x : Site dd, ∑' y : Site dd, F u v x y)).symm

/-- [PROVED] Interchanging the two endpoint-pair sums, with the arguments of the summand swapped in
the same step. -/
theorem tsum_swap_ladder (Φ : LadderEndpoints → LadderEndpoints → ℝ≥0∞) :
    (∑' b : LadderEndpoints, ∑' c : LadderEndpoints, Φ c b)
      = ∑' c : LadderEndpoints, ∑' b : LadderEndpoints, Φ c b :=
  (ENNReal.tsum_comm (f := Φ)).symm

/-- [PROVED] The mass of one forward block of a single diagram type. -/
theorem criticalLadderBlock_forward_le (hb : BCHSSInput) (kind : Bool) (a : LadderEndpoints) :
    (∑' b : LadderEndpoints, criticalLadderBlock false (some kind) a b)
      ≤ BCHSS.triangleProduct pc := by
  have hkey : (∑' b : LadderEndpoints, criticalLadderBlock false (some kind) a b)
      = ∑' c : LadderEndpoints, ∑' e : LadderEndpoints,
          BCHSS.B1 pc a.1 a.2 c.1 c.2 * BCHSS.B2Type pc kind c.1 c.2 e.1 e.2 := by
    rw [tsum_congr fun b => criticalLadderBlock_false_some_pair kind a b]
    exact tsum_swap_ladder (fun c e =>
      BCHSS.B1 pc a.1 a.2 c.1 c.2 * BCHSS.B2Type pc kind c.1 c.2 e.1 e.2)
  rw [hkey, ← tsum_ladder_four (F := fun u v x y =>
    BCHSS.B1 pc a.1 a.2 u v * BCHSS.B2Type pc kind u v x y)]
  exact hb.forward pc ⟨source_pc_pos.le, le_rfl⟩ kind a.1 a.2

/-- [PROVED] The mass of one reverse block of a single diagram type. -/
theorem criticalLadderBlock_reverse_le (hb : BCHSSInput) (kind : Bool) (a : LadderEndpoints) :
    (∑' b : LadderEndpoints, criticalLadderBlock true (some kind) a b)
      ≤ BCHSS.triangleProduct pc := by
  have hkey : (∑' b : LadderEndpoints, criticalLadderBlock true (some kind) a b)
      = ∑' c : LadderEndpoints, ∑' e : LadderEndpoints,
          BCHSS.B2Type pc kind c.1 c.2 e.1 e.2 * BCHSS.B1 pc e.1 e.2 a.1 a.2 := by
    rw [tsum_congr fun b => criticalLadderBlock_true_some_pair kind a b]
  rw [hkey, ← tsum_ladder_four (F := fun u v x y =>
    BCHSS.B2Type pc kind u v x y * BCHSS.B1 pc x y a.1 a.2)]
  exact hb.reverse pc ⟨source_pc_pos.le, le_rfl⟩ kind a.1 a.2

/-- [PROVED] The mass of one forward block with both diagram types summed. -/
theorem criticalLadderBlock_forward_none_le (hb : BCHSSInput) (a : LadderEndpoints) :
    (∑' b : LadderEndpoints, criticalLadderBlock false none a b)
      ≤ 2 * BCHSS.triangleProduct pc := by
  have hsplit : criticalLadderBlock false none a = fun b : LadderEndpoints =>
      criticalLadderBlock false (some false) a b + criticalLadderBlock false (some true) a b :=
    funext fun b => criticalLadderBlock_false_none_add a b
  rw [hsplit, ENNReal.tsum_add, two_mul]
  exact add_le_add (criticalLadderBlock_forward_le hb false a)
    (criticalLadderBlock_forward_le hb true a)

/-- [PROVED] The mass of one reverse block with both diagram types summed. -/
theorem criticalLadderBlock_reverse_none_le (hb : BCHSSInput) (a : LadderEndpoints) :
    (∑' b : LadderEndpoints, criticalLadderBlock true none a b)
      ≤ 2 * BCHSS.triangleProduct pc := by
  have hsplit : criticalLadderBlock true none a = fun b : LadderEndpoints =>
      criticalLadderBlock true (some false) a b + criticalLadderBlock true (some true) a b :=
    funext fun b => criticalLadderBlock_true_none_add a b
  rw [hsplit, ENNReal.tsum_add, two_mul]
  exact add_le_add (criticalLadderBlock_reverse_le hb false a)
    (criticalLadderBlock_reverse_le hb true a)

/-- [PROVED] A uniform block bound for the types appearing in a list gives the exponential bound on
the mass of the whole run. -/
theorem criticalLadderMass_le_of_block_bound (reverse : Bool) (M : ℝ≥0∞) :
    ∀ (kinds : List (Option Bool)),
      (∀ kind ∈ kinds, ∀ a : LadderEndpoints,
        (∑' b : LadderEndpoints, criticalLadderBlock reverse kind a b) ≤ M) →
      ∀ a : LadderEndpoints, criticalLadderMass reverse kinds a ≤ M ^ kinds.length := by
  intro kinds
  induction kinds with
  | nil =>
      intro hM a
      rw [criticalLadderMass_nil]
      simp
  | cons k ks ih =>
      intro hM a
      have hstep : criticalLadderMass reverse (k :: ks) a
          = ∑' b : LadderEndpoints,
              criticalLadderBlock reverse k a b * criticalLadderMass reverse ks b :=
        congrFun (criticalLadderMass_cons reverse k ks) a
      rw [hstep, List.length_cons, pow_succ']
      have htail : ∀ b : LadderEndpoints, criticalLadderMass reverse ks b ≤ M ^ ks.length :=
        ih (fun kind hk => hM kind (List.mem_cons_of_mem k hk))
      calc (∑' b : LadderEndpoints, criticalLadderBlock reverse k a b
            * criticalLadderMass reverse ks b)
          ≤ ∑' b : LadderEndpoints, criticalLadderBlock reverse k a b * M ^ ks.length :=
            ENNReal.tsum_le_tsum fun b => mul_le_mul_right (htail b) _
        _ = (∑' b : LadderEndpoints, criticalLadderBlock reverse k a b) * M ^ ks.length :=
            ENNReal.tsum_mul_right
        _ ≤ M * M ^ ks.length :=
            mul_le_mul_left (hM k List.mem_cons_self a) _

/-- [PROVED] The first ladder bound of `claim20`: a run of blocks of fixed types costs `c` per block,
where `c = T T'` is the closed form of `triangleProduct pc`. -/
theorem criticalLadderMass_some_le (hb : BCHSSInput) {c : ℝ}
    (hc : BCHSS.triangleProduct pc = ENNReal.ofReal c) (hc0 : 0 ≤ c)
    (types : List Bool) (reverse : Bool) (a : LadderEndpoints) :
    criticalLadderMass reverse (types.map some) a ≤ ENNReal.ofReal (c ^ types.length) := by
  have hM : ∀ kind ∈ types.map some, ∀ a : LadderEndpoints,
      (∑' b : LadderEndpoints, criticalLadderBlock reverse kind a b) ≤ BCHSS.triangleProduct pc := by
    intro kind hk a
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hk
    cases reverse with
    | false => exact criticalLadderBlock_forward_le hb t a
    | true => exact criticalLadderBlock_reverse_le hb t a
  have hmain := criticalLadderMass_le_of_block_bound reverse (BCHSS.triangleProduct pc)
    (types.map some) hM a
  rw [hc, List.length_map] at hmain
  exact hmain.trans (le_of_eq (ENNReal.ofReal_pow hc0 types.length).symm)

/-- [PROVED] The second ladder bound of `claim20`: a run of blocks with both diagram types summed
costs `2 c` per block. -/
theorem criticalLadderMass_none_le (hb : BCHSSInput) {c : ℝ}
    (hc : BCHSS.triangleProduct pc = ENNReal.ofReal c) (hc0 : 0 ≤ c)
    (r : ℕ) (reverse : Bool) (a : LadderEndpoints) :
    criticalLadderMass reverse (List.replicate r none) a ≤ ENNReal.ofReal ((2 * c) ^ r) := by
  have hM : ∀ kind ∈ List.replicate r none, ∀ a : LadderEndpoints,
      (∑' b : LadderEndpoints, criticalLadderBlock reverse kind a b)
        ≤ 2 * BCHSS.triangleProduct pc := by
    intro kind hk a
    obtain ⟨-, hk1⟩ := List.mem_replicate.mp hk
    rw [hk1]
    cases reverse with
    | false => exact criticalLadderBlock_forward_none_le hb a
    | true => exact criticalLadderBlock_reverse_none_le hb a
  have hmain := criticalLadderMass_le_of_block_bound reverse (2 * BCHSS.triangleProduct pc)
    (List.replicate r none) hM a
  rw [hc, List.length_replicate] at hmain
  refine hmain.trans (le_of_eq ?_)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from (ENNReal.ofReal_natCast 2).symm,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_pow (by linarith : (0 : ℝ) ≤ 2 * c) r]

end MSF10
