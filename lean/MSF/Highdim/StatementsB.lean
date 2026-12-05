import MSF.Highdim.StatementsA
import MSF.ModelChecks

/-! Statements of numbered results seventeen through thirty-four of the manuscript.
Line numbers refer to paper/main.tex. -/

noncomputable section

namespace MSF.Highdim

open MeasureTheory Set
open WP2 (Site box rad)
open scoped BigOperators Classical

variable {d R : ℕ} {D : Finset (Site d)}

/-! Lines 540–541 fix the range and assume (MF) in dimension greater than six
throughout the proof. The level cutoffs are fixed at lines 729–738. -/

private def pathInSet (A : Set (Site d)) (edge : Site d → Site d → Prop)
    (x y : Site d) : Prop :=
  x ∈ A ∧ y ∈ A ∧ Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ edge u v) x y

private def cubeRim (R : ℕ) (B : Set (Site d)) : Set (Site d) :=
  {u ∈ B | ∃ v ∉ B, spreadAdj R u v}

private def localTargetTest (ω : WeakExitWgt R D) (h : ℝ) (x : Site d) (L : ℕ)
    (z : Site d) : Prop :=
  let B := box x L
  let T := (D : Set (Site d)) ∩ B
  let openEdge := spreadOpened (weakExitExtend ω) ((spreadPc d R : ℝ) + h)
  ∃ y, pathInSet T openEdge z y ∧ (y ∈ cubeRim R B ∨ ∃ w ∉ D, openEdge y w)

private def explorationCutoffBounds (d R : ℕ) (b_max : ℝ) : Prop :=
  0 < b_max ∧ 3 * b_max / 2 < (spreadPc d R : ℝ) ∧ (spreadPc d R : ℝ) + 2 * b_max < 1

private def localTestRadius (c_arm h : ℝ) : ℕ := ⌊c_arm / Real.sqrt h⌋₊

private def localTestBounds (d R : ℕ) (h₀ c_arm : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
    (∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ c_arm / Real.sqrt h →
      (spreadLaw d R).real {ω | ∃ y ∈ spreadCluster ω ((spreadPc d R : ℝ) + h) 0,
        m ≤ rad y} ≤ C * (m : ℝ) ^ (-2 : ℤ)) ∧
    (∀ D : Finset (Site d), ∀ x : Site d, ∀ r : ℕ, 1 ≤ r →
      4 * r ≤ localTestRadius c_arm h → ∀ z ∈ box x r, z ∈ D →
        (weakExitLaw R D).real {ω | localTargetTest ω h x (localTestRadius c_arm h) z} ≤ C * h)

/-- `lem:local-tests` (paper lines 1279–1287).

```latex
There exist $0<h_0\le b_{\max}$ and $c_{\rm arm},C>0$ such that the
following holds for $0<h\le h_0$. First,
\begin{equation}\label{eq:near-arm}
 \pi_{p_c+h}(m)\le C m^{-2}\qquad (1\le m\le c_{\rm arm}h^{-1/2}).
\end{equation}
Second, put $L_h=\lfloor c_{\rm arm}h^{-1/2}\rfloor$. If $1\le r\le L_h/4$, then
$\PP(A_z(h,L_h))\le Ch$ uniformly in $D,x$ and $z\in B(x,r)\cap D$.
```

Inferred radius convention. Lines 1303–1305 take the maximum over integer
arm radii. Lines 1271–1277 give the local test under the weak-exit law.
-/
def paperLemLocalTests : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∀ b_max : ℝ, explorationCutoffBounds d R b_max →
      ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ b_max ∧
        ∃ c_arm : ℝ, 0 < c_arm ∧ localTestBounds d R h₀ c_arm

private def localTargetTestCount (ω : WeakExitWgt R D) (h : ℝ) (x : Site d) (r L : ℕ) : ℕ :=
  {z ∈ box x r | z ∈ D ∧ localTargetTest ω h x L z}.ncard

private def targetDensityBounds (d R : ℕ) (h₀ c_arm : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (h s : ℝ), 0 < h → h ≤ h₀ → 1 ≤ s → ∀ r : ℕ, 1 ≤ r →
      let L := localTestRadius c_arm h
      4 * r ≤ L → ∀ D : Finset (Site d), ∀ x : Site d,
        let threshold := C * (s ^ (2 : ℕ) * (r : ℝ) ^ (4 : ℕ) + h * (r : ℝ) ^ d)
        let tail := C * (r : ℝ) ^ d * Real.exp (-s)
        (weakExitLaw R D).real {ω | threshold < (localTargetTestCount ω h x r L : ℝ)} ≤ tail ∧
        (weakExitLaw R D).real {ω | threshold < ((C_b ω h ∩ box x r).ncard : ℝ)} ≤ tail

/-- `lem:target-density` (paper lines 1326–1337).

```latex
Use $h,L_h,r$ as in Lemma~\ref{lem:local-tests} and set
$N_B=\sum_{z\in B\cap D}\one_{A_z}$. For every $s\ge1$,
\begin{equation}\label{eq:test-count}
 \PP\big(N_B>C(s^2r^4+h r^d)\big)\le C r^d e^{-s}.
\end{equation}
In particular,
\begin{equation}\label{eq:basin-local}
 \PP\big(|C_h(D)\cap B(x,r)|>C(s^2r^4+h r^d)\big)\le C r^d e^{-s}.
\end{equation}
The constant is uniform in $D$ and $x$.
```

Inferred choice of cutoffs. The bounds use the same witnesses as lem:local-tests.
Lines 1292–1293 choose them for lem:local, whose two-point bound is used at
lines 1341–1343.
-/
def paperLemTargetDensity : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∀ b_max : ℝ, explorationCutoffBounds d R b_max →
      ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ b_max ∧ ∃ c_arm : ℝ, 0 < c_arm ∧
        localTestBounds d R h₀ c_arm ∧ targetDensityBounds d R h₀ c_arm

private def weakPrefixRetained (ω : WeakExitWgt R D) (o : D) (n : ℕ) : Prop :=
  ∀ j < n, ∃ z ∈ D, weakPrimAt ω o j = some z

/-- The first visit is the seed, so a retained n-vertex prefix ends at step n - 1. -/
private def weakPrefixSites (ω : WeakExitWgt R D) (o : D) (n : ℕ) : Finset (Site d) :=
  weakPrimVisited ω o (n - 1)

private def preContactMoment (R : ℕ) (o : D) (b : ℝ) (j : ℕ) : ℝ :=
  ∫ ω, (X_b ω o b : ℝ) ^ j ∂weakExitLaw R D

private theorem weakExitLaw_isProbabilityMeasure (D : Finset (Site d)) :
    IsProbabilityMeasure (weakExitLaw R D) := by
  classical
  unfold weakExitLaw
  refine @Measure.instIsProbabilityMeasureForallInfinitePi _ _ _ _ ?_
  intro e
  split <;> infer_instance

private theorem V_b_subset_domain (ω : WeakExitWgt R D) (o : D) (b : ℝ) :
    V_b ω o b ⊆ (D : Set (Site d)) := by
  rintro z ⟨n, hz, hBefore⟩
  by_contra hOutside
  exact hBefore n le_rfl z hz (Or.inl hOutside)

/-- Lines 648–655 define the target by paths with “all labels at most $p_c+b$”
and count sites “visited strictly before the invasion first meets $S_b(D)$”.
Increasing the level enlarges the target and shortens this prefix. -/
theorem X_b_antitone (ω : WeakExitWgt R D) (o : D) : Antitone (X_b ω o) := by
  intro a b hab
  have hTargets : S_b ω a ⊆ S_b ω b := by
    rintro z (hz | ⟨hz, y, hy, hPath⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨hz, y, hy, Relation.ReflTransGen.mono (fun _ _ h =>
        ⟨h.1, h.2.1, h.2.2.trans (add_le_add le_rfl hab)⟩) z y hPath⟩
  refine Set.ncard_le_ncard ?_ (D.finite_toSet.subset (V_b_subset_domain ω o a))
  rintro z ⟨n, hz, hBefore⟩
  exact ⟨n, hz, fun i hi x hx hTarget => hBefore i hi x hx (hTargets hTarget)⟩

private theorem measurable_weakWeight (u v : Site d) :
    Measurable (fun ω : WeakExitWgt R D => spreadWeight (weakExitExtend ω) u v) := by
  unfold spreadWeight
  split
  · unfold weakExitExtend
    split
    · exact continuous_subtype_val.measurable.comp (measurable_pi_apply _)
    · exact measurable_const
  · exact measurable_const

section

local instance {α : Type*} : MeasurableSpace (Option α) := ⊤

open private chooseEdge measurable_chooseEdge from MSF.ModelChecks in
private theorem measurable_weakPrimNext {seen : WeakExitWgt R D → Finset (Site d)}
    (hSeen : Measurable seen) : Measurable (fun ω => weakPrimNext ω (seen ω)) := by
  let eligible (ω) (e : Site d × Site d) :=
    seen ω ⊆ D ∧ e.1 ∈ seen ω ∧ e.2 ∉ seen ω ∧ spreadAdj R e.1 e.2
  let label (ω : WeakExitWgt R D) (e : Site d × Site d) :=
    spreadWeight (weakExitExtend ω) e.1 e.2
  let minimizers (ω) : Set (Site d × Site d) :=
    {e | eligible ω e ∧ ∀ e', eligible ω e' → label ω e ≤ label ω e'}
  have hEligible (e) : Measurable (fun ω => eligible ω e) :=
    ((measurable_of_countable (fun s : Finset (Site d) => s ⊆ D)).comp hSeen).and
      ((measurable_finset_iff.mp hSeen e.1).and
        ((measurable_finset_iff.mp hSeen e.2).not.and measurable_const))
  have hMin : Measurable minimizers :=
    measurable_set_iff.mpr fun e => (hEligible e).and (.forall fun e' =>
      (hEligible e').imp ((measurable_weakWeight e.1 e.2).le' (measurable_weakWeight e'.1 e'.2)))
  have hFinite (ω) : (minimizers ω).Finite := by
    refine ((seen ω).finite_toSet.biUnion (fun u _ => (Set.finite_singleton u).prod
      (isCompact_closedBall u (R : ℝ)).finite_of_discrete)).subset ?_
    rintro ⟨u, v⟩ he
    refine Set.mem_iUnion₂.mpr ⟨u, he.1.2.1, rfl, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← WP2.ModelChecks.mem_box_iff]
    refine (WP2.ModelChecks.rad_le_iff _ _).mpr fun i => ?_
    change (v i - u i).natAbs ≤ R
    rw [← neg_sub, Int.natAbs_neg]
    exact (Finset.single_le_sum (f := fun j => (u j - v j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans he.1.2.2.2.2
  have hHas := (Measurable.exists fun e => measurable_set_iff.mp hMin e).setOf
  have hChoice := (measurable_of_countable some).comp (measurable_chooseEdge (0, 0) hMin hFinite)
  convert hChoice.ite hHas measurable_const using 1
  funext ω
  change (if h : ∃ e, e ∈ minimizers ω then some h.choose else none) =
    if ∃ e, e ∈ minimizers ω then some (chooseEdge (0, 0) (minimizers ω)) else none
  by_cases h : ∃ e, e ∈ minimizers ω <;> simp [chooseEdge, h]

private theorem measurable_weakPrimAt {R : ℕ} (o : D) (n : ℕ) :
    Measurable (fun ω : WeakExitWgt R D => weakPrimAt ω o n) := by
  have hVisited (j : ℕ) : Measurable (fun ω : WeakExitWgt R D => weakPrimVisited ω o j) := by
    induction j with
    | zero => exact measurable_const
    | succ j ih =>
      exact (measurable_of_countable (fun a : Finset (Site d) × Option (Site d × Site d) =>
        match a.2 with | some e => insert e.2 a.1 | none => a.1)).comp
          (ih.prodMk (measurable_weakPrimNext ih))
  cases n with
  | zero => exact measurable_const
  | succ j =>
    exact (measurable_of_countable (Option.map Prod.snd)).comp (measurable_weakPrimNext (hVisited j))

private theorem measurable_reflTransGen {Ω A : Type*} [MeasurableSpace Ω] [Countable A]
    {edge : Ω → A → A → Prop} (hEdge : ∀ u v, Measurable (fun ω => edge ω u v)) (x y : A) :
    Measurable (fun ω => Relation.ReflTransGen (edge ω) x y) := by
  have hChain (u : A) (l : List A) : Measurable (fun ω => List.IsChain (edge ω) (u :: l)) := by
    induction l generalizing u with
    | nil => simp
    | cons v l ih => simpa only [List.isChain_cons_cons] using (hEdge u v).and (ih v)
  have hPath (ω : Ω) : Relation.ReflTransGen (edge ω) x y ↔
      ∃ l : List A, List.IsChain (edge ω) (x :: l) ∧ (x :: l).getLast (by simp) = y :=
    ⟨List.exists_isChain_cons_of_relationReflTransGen,
      fun ⟨l, hChain, hLast⟩ => List.relationReflTransGen_of_exists_isChain_cons l hChain hLast⟩
  simp_rw [hPath]
  exact .exists fun l => (hChain x l).and measurable_const

private theorem measurable_X_b (o : D) (b : ℝ) :
    Measurable (fun ω : WeakExitWgt R D => X_b ω o b) := by
  have hTarget (x : Site d) : Measurable (fun ω : WeakExitWgt R D => x ∈ S_b ω b) :=
    measurable_const.or (measurable_const.and (.exists fun y => measurable_const.and
      (measurable_reflTransGen (fun u v => measurable_const.and (measurable_const.and
        ((measurable_weakWeight u v).le' measurable_const))) x y)))
  refine measurable_ncard.comp (measurable_set_iff.mpr fun z => ?_)
  exact .exists fun n => ((measurable_weakPrimAt o n).eq_const (some z)).and
    (.forall fun i => measurable_const.imp (.forall fun x =>
      ((measurable_weakPrimAt o i).eq_const (some x)).imp (hTarget x).not))

end

private theorem preContactMoment_antitone (o : D) (j : ℕ) :
    Antitone (fun b => preContactMoment R o b j) := by
  intro a b hab
  let : IsProbabilityMeasure (weakExitLaw R D) := weakExitLaw_isProbabilityMeasure D
  have hIntegrable : Integrable (fun ω => (X_b ω o a : ℝ) ^ j) (weakExitLaw R D) := by
    refine (integrable_const ((D.card : ℝ) ^ j)).mono_nonneg
      (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
        (measurable_X_b o a)).pow_const j).aestronglyMeasurable
      (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun ω => ?_)
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ?_) j
    simpa only [X_b, Set.ncard_coe_finset] using
      Set.ncard_le_ncard (V_b_subset_domain ω o a) D.finite_toSet
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) hIntegrable
    (ae_of_all _ fun ω => pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (X_b_antitone ω o hab)) j)

/-- Extend the moment bound of lines 1568–1574 from $0<b\le\bar h$ to
$0<b\le h_0$. For $b>\bar h$ use the moment at $\bar h$ and rescale $b^{-2j}$. -/
theorem preContactMoment_extend_cutoff (o : D) (j : ℕ) {hBar h₀ C b : ℝ}
    (hBarPos : 0 < hBar) (hC : 0 ≤ C)
    (hMoment : ∀ a : ℝ, 0 < a → a ≤ hBar → preContactMoment R o a j ≤ C * a ^ (-(j : ℝ) * 2))
    (hb : 0 < b) (hb₀ : b ≤ h₀) :
    preContactMoment R o b j ≤ C * max 1 ((h₀ / hBar) ^ (2 * j)) * b ^ (-(j : ℝ) * 2) := by
  by_cases hSmall : b ≤ hBar
  · exact (hMoment b hb hSmall).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hC (le_max_left _ _)) (by positivity))
  · have hExponent : -(j : ℝ) * 2 = -((2 * j : ℕ) : ℝ) := by push_cast; ring
    have hScale : hBar ^ (-(j : ℝ) * 2) = (b / hBar) ^ (2 * j) * b ^ (-(j : ℝ) * 2) := by
      rw [hExponent, Real.rpow_neg hBarPos.le, Real.rpow_neg hb.le, Real.rpow_natCast,
        Real.rpow_natCast, div_pow, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (by positivity), one_mul]
    have hRatio := pow_le_pow_left₀ (div_nonneg hb.le hBarPos.le)
      (div_le_div_of_nonneg_right hb₀ hBarPos.le) (2 * j)
    calc
      _ ≤ preContactMoment R o hBar j := preContactMoment_antitone o j (le_of_not_ge hSmall)
      _ ≤ C * hBar ^ (-(j : ℝ) * 2) := hMoment hBar hBarPos le_rfl
      _ = C * (b / hBar) ^ (2 * j) * b ^ (-(j : ℝ) * 2) := by rw [hScale, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hRatio.trans (le_max_right _ _)) hC) (by positivity)

private def isVolumeExponent (d R : ℕ) (h₀ t : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, 0 < C ∧
    ∀ D : Finset (Site d), ∀ (o : D), ∀ b : ℝ, 0 < b → b ≤ h₀ →
      preContactMoment R o b j ≤ C * b ^ (-(j : ℝ) * t)

/-- Apply `preContactMoment_extend_cutoff` with the same factor for every domain and seed. -/
theorem isVolumeExponent_two_extend_cutoff {hBar h₀ : ℝ} (hBarPos : 0 < hBar)
    (hMoment : isVolumeExponent d R hBar 2) : isVolumeExponent d R h₀ 2 := by
  intro j hj
  obtain ⟨C, hC, hBound⟩ := hMoment j hj
  exact ⟨C * max 1 ((h₀ / hBar) ^ (2 * j)),
    mul_pos hC (zero_lt_one.trans_le (le_max_left _ _)),
    fun D o b hb hb₀ => preContactMoment_extend_cutoff o j hBarPos hC.le (hBound D o) hb hb₀⟩

private def capacityVolumeBounds (d R : ℕ) (h₀ : ℝ) : Prop :=
  (∀ A : ℝ, 0 < A →
    (∀ H : ℝ, 0 < H → ∃ c_H : ℝ, 0 < c_H ∧ ∃ C_H : ℝ, 0 < C_H ∧
      ∀ D : Finset (Site d), ∀ (o : D), ∀ n : ℕ, 1 ≤ n →
        (weakExitLaw R D).real {ω | weakPrefixRetained ω o n ∧
          Cap (weakPrefixSites ω o n) < c_H * (n : ℝ) ^ A} ≤ C_H * (n : ℝ) ^ (-H)) →
    isVolumeExponent d R h₀ (2 / A)) ∧
  isVolumeExponent d R h₀ (2 / (((d : ℝ) - 2) / (d : ℝ)))

/-- `lem:capacity-volume` (paper lines 1398–1406).

```latex
Let $A>0$. Suppose that for each $H>0$ there are $c_H,C_H>0$ such that
the prefix of Section~\ref{sec:transfer} satisfies
\[
 \PP\big(\mathcal R_n,\ \capacity(U_n)<c_H n^A\big)\le C_H n^{-H}
\]
uniformly in $n,D$ and $o$. Then $2/A$ is a volume exponent.
In particular $t_0=2/\beta$ is a volume exponent.
```

Lines 1392–1396 define the moment bounds at the cutoff of lem:local-tests
and specify beta. The cutoff certificate can be assembled from the positive
arm constant and the local tests in scope. Lines 1418–1420 give the initial
exponent from the deterministic capacity bound.
-/
def paperLemCapacityVolume : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∀ (armMax c_cube absorbCoeff : ℝ) (cut : Cutoffs d R armMax c_cube absorbCoeff),
      (localTests : ∃ c_arm : ℝ, 0 < c_arm ∧ localTestBounds d R cut.h_0 c_arm) →
      capacityVolumeBounds d R cut.h_0

/-- The capacity-to-volume bounds throughout any admissible transfer window. -/
def capacityVolumeAtCutoffs : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∀ (armMax c_cube absorbCoeff : ℝ) (cut : Cutoffs d R armMax c_cube absorbCoeff),
      capacityVolumeBounds d R cut.h_0

private def gridOrigin (r : ℕ) (i : Site d) : Site d := fun j => (r : ℤ) * i j

private def gridCube (r : ℕ) (i : Site d) : Set (Site d) :=
  {z | ∀ j, gridOrigin r i j ≤ z j ∧ z j < gridOrigin r i j + (r : ℤ)}

private abbrev labelsInBox (R : ℕ) (B : Set (Site d)) : MeasurableSpace (SpreadWgt d R) :=
  MeasurableSpace.comap
    (fun (ω : SpreadWgt d R) (e : {e : SpreadBond d R // ∀ z ∈ e.val, z ∈ B}) => ω e.val)
    inferInstance

/-- `lem:flagged-cubes` (paper lines 1429–1445).

```latex
For an integer $r\ge1$ partition $\mathbb Z^d$ into the cubes
$Q_i=ri+\{0,\ldots,r-1\}^d$, $i\in\mathbb Z^d$. Suppose that each cube
$Q_i$ carries an event, its \emph{flag}, such that
\begin{enumerate}
\item the flag of $Q_i$ is determined by the labels of the edges with
      both endpoints in $B(ri,C_*r^d)$, and
\item $\PP(Q_i\text{ is flagged})\le C_*r^d\exp(-c_*r^{1/4})$.
\end{enumerate}
Fix $\nu>d+3$ and $\xi>\nu+d(d-1)+3$. There exist $r_0,c'>0$,
depending only on $C_*,c_*,\nu,\xi$, $d$ and $R$, such that for
$r\ge r_0$, $r^\xi\le\sqrt n$ and every site $o$,
\[
 \PP\big(\text{some connected $n$-vertex set containing $o$ meets more
 than $nr^{-\nu}$ flagged cubes}\big)\le\exp(-c'\sqrt n).
\]
```

Inferred flag law. Lines 1448–1451 use independence of the labels in
disjoint boxes, and lines 1535–1546 apply the estimate to weak-exit labels.
Local dependence is measurability in the indicated bond coordinates.
-/
def paperLemFlaggedCubes : Prop :=
  ∀ d R : ℕ, MeanField d R → ∀ C_star c_star : ℝ, 0 < C_star → 0 < c_star →
    ∀ ν ξ : ℝ, (d : ℝ) + 3 < ν → ν + (d : ℝ) * ((d : ℝ) - 1) + 3 < ξ →
      ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∃ c : ℝ, 0 < c ∧
        ∀ r n : ℕ, r₀ ≤ r → (r : ℝ) ^ ξ ≤ Real.sqrt n → ∀ o : Site d,
          ∀ (marginal : SpreadBond d R → ProbabilityMeasure unitInterval)
            (flag : Site d → Set (SpreadWgt d R)),
            let law := Measure.infinitePi (fun e => (marginal e : Measure unitInterval))
            (∀ i, MeasurableSet[labelsInBox R (box (gridOrigin r i) ⌊C_star * (r : ℝ) ^ d⌋₊)]
              (flag i)) →
            (∀ i, law.real (flag i) ≤
              C_star * (r : ℝ) ^ d * Real.exp (-c_star * (r : ℝ) ^ (1 / 4 : ℝ))) →
            law.real {ω | ∃ U : Finset (Site d), U.card = n ∧ o ∈ U ∧
              (∀ z ∈ U, pathInSet (U : Set (Site d)) (spreadAdj R) o z) ∧
              (n : ℝ) * (r : ℝ) ^ (-ν) <
                ({i | ω ∈ flag i ∧ ∃ z ∈ U, z ∈ gridCube r i}.ncard : ℝ)}
              ≤ Real.exp (-c * Real.sqrt n)

private def postContactSites (ω : WeakExitWgt R D) (o : D) (n : ℕ) (h : ℝ) :
    Finset (Site d) :=
  (weakPrefixSites ω o n).filter (fun z => z ∈ C_b ω h)

/-- `lem:prefix-energy` (paper lines 1484–1494).

```latex
Let $t>0$ be a volume exponent and take $0<a<1/t$. Set
$h=h_0n^{-a}$ and $\chi(a)=[2-(d-2)a]/d$. On $\mathcal R_n$, put
$U_n'=U_n\cap C_h(D)$. For each $H>0$, the probability that
$\mathcal R_n$ occurs and one of the estimates
\begin{equation}\label{eq:improve-energy}
 |U_n'|\ge n/2,\qquad
 \mathcal E_2(U_n')\le Cn\{1+C_H(\log(2n))^2 n^{\chi(a)}\}
\end{equation}
fails is at most $C_Hn^{-H}$. The constant $C$ is independent of $H$.
```

Lines 731–733 fix the window. “The near-critical arm estimate of
Lemma~\ref{lem:local-tests} fixes a possibly smaller $h_0\le b_{\max}$.”
Lines 1508–1509 use the corresponding radius and density estimate.
“For $r\le L_h/4$, use \eqref{eq:basin-local} at $s=C'_H\log(2n)$,
where $L_h=\lfloor c_{\rm arm} h^{-1/2}\rfloor$.” Lines 1509–1515 use that
estimate in the covering argument. Lines 1531–1546 use the same $c_{\rm arm}$
for the flags. “Apply \eqref{eq:test-count} with $L_{h_r}=\ell_r$, inner
radius $2r$ and $s=r^{1/4}$”.
-/
def paperLemPrefixEnergy : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∀ (armMax c_cube absorbCoeff : ℝ) (cut : Cutoffs d R armMax c_cube absorbCoeff),
      ∀ c_arm : ℝ, 0 < c_arm →
      localTestBounds d R cut.h_0 c_arm → targetDensityBounds d R cut.h_0 c_arm →
      ∀ t : ℝ, 0 < t → isVolumeExponent d R cut.h_0 t → ∀ a : ℝ, 0 < a → a < 1 / t →
        ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 0 < H → ∃ C_H : ℝ, 0 < C_H ∧
          ∀ D : Finset (Site d), ∀ (o : D), ∀ n : ℕ, 1 ≤ n →
            let h := cut.h_0 * (n : ℝ) ^ (-a)
            let χ := (2 - ((d : ℝ) - 2) * a) / (d : ℝ)
            (weakExitLaw R D).real {ω | weakPrefixRetained ω o n ∧
              let U' := postContactSites ω o n h
              ((U'.card : ℝ) < (n : ℝ) / 2 ∨
                C * (n : ℝ) * (1 + C_H * Real.log (2 * (n : ℝ)) ^ (2 : ℕ) * (n : ℝ) ^ χ)
                  < energy 2 U')}
              ≤ C_H * (n : ℝ) ^ (-H)

/-- `prop:exact-moment` (paper lines 1568–1575).

```latex
The number $2$ is a volume exponent. More precisely,
\begin{equation}\label{eq:mom}
 \sup_{\substack{D\subset\Z^d\text{ finite}\\o\in D}}
      \E[X_b(D)^j]\le C_j b^{-2j}
 \qquad(0<b\le h_0,\ j\ge1).
\end{equation}
```

Lines 1392–1396 define the exponent on that window. “The choice $h_0\le b_{\max}$ in
Lemma~\ref{lem:local-tests} ensures that \eqref{eq:transfer} holds throughout this interval.”
“Fix a volume exponent $t$ and $0<a<1/t$. On $\mathcal R_n$, let
$U_n'=U_n\cap C_h(D)$ as in Lemma~\ref{lem:prefix-energy}.” (Lines 1577–1579.)
Lines 1586–1592 return to the same window. “Lemma~\ref{lem:capacity-volume}
with $A=1$ gives the volume exponent $2$.”

`preContactMoment_extend_cutoff` gives the rescaled bound at a larger cutoff.
-/
def paperPropExactMoment : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∀ b_max : ℝ, explorationCutoffBounds d R b_max →
      ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ b_max ∧ ∃ c_arm : ℝ, 0 < c_arm ∧
        localTestBounds d R h₀ c_arm ∧ targetDensityBounds d R h₀ c_arm ∧
        isVolumeExponent d R h₀ 2

private def linearPrefixEnergyBounds (d R : ℕ) (h₀ : ℝ) : Prop :=
  ∀ a : ℝ, 2 / ((d : ℝ) - 2) < a → a < 1 / 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 0 < H → ∃ C_H : ℝ, 0 < C_H ∧
      ∀ D : Finset (Site d), ∀ (o : D), ∀ n : ℕ, 1 ≤ n →
        let h := h₀ * (n : ℝ) ^ (-a)
        (weakExitLaw R D).real {ω | weakPrefixRetained ω o n ∧
          let U' := postContactSites ω o n h
          ((U'.card : ℝ) < (n : ℝ) / 2 ∨ C * (n : ℝ) < energy 2 U')}
          ≤ C_H * (n : ℝ) ^ (-H)

/-- `cor:prefix-energy` (paper lines 1612–1621).

```latex
For $2/(d-2)<a<1/2$, put $h=h_0n^{-a}$ and form $C_h(D)$ using the
same labels as the invasion. On $\mathcal R_n$, let
$U_n'=U_n\cap C_h(D)$. For each $H>0$, the probability that
$\mathcal R_n$ occurs and one of the estimates
\begin{equation}\label{eq:weak-linear-energy}
 |U_n'|\ge n/2,\qquad \mathcal E_2(U_n')\le Cn
\end{equation}
fails is at most $C_Hn^{-H}$. The constant $C$ is independent of $H$.
```

Lines 1624–1625 apply prop:exact-moment and lem:prefix-energy at the
cutoff shared by lem:local-tests and lem:target-density.
-/
def paperCorPrefixEnergy : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∀ (armMax c_cube absorbCoeff : ℝ) (cut : Cutoffs d R armMax c_cube absorbCoeff),
      ∀ c_arm : ℝ, 0 < c_arm →
        localTestBounds d R cut.h_0 c_arm → targetDensityBounds d R cut.h_0 c_arm →
          linearPrefixEnergyBounds d R cut.h_0

/-- The linear prefix-energy bound at any admissible cutoff record. -/
def corPrefixEnergyAtCutoffs : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∀ (armMax c_cube absorbCoeff : ℝ) (cut : Cutoffs d R armMax c_cube absorbCoeff),
      linearPrefixEnergyBounds d R cut.h_0

private def interiorWinningEdges (ω : WeakExitWgt R D) (o : D) (m : ℕ) :
    Set (Site d × Site d) :=
  {e | e.1 ∈ D ∧ e.2 ∈ D ∧ ∃ j : ℕ, j + 1 < m ∧ weakPrimEdge ω o j = some e}

private def heavyInteriorCount (ω : WeakExitWgt R D) (o : D) (m : ℕ) (q : ℝ) : ℕ :=
  {e ∈ interiorWinningEdges ω o m | q < spreadWeight (weakExitExtend ω) e.1 e.2}.ncard

private def testedClusterDiameter (ω : WeakExitWgt R D) (o : D) (m : ℕ) (q s : ℝ) : Prop :=
  let E := interiorWinningEdges ω o m
  let step := fun u v => ((u, v) ∈ E ∨ (v, u) ∈ E) ∧ spreadOpened (weakExitExtend ω) q u v
  ∃ x y, s ≤ (rad (x - y) : ℝ) ∧ Relation.ReflTransGen step x y

/-- `lem:cluster-tests` (paper lines 1643–1653).

```latex
For $m\ge1$, $0\le v\le p_c/2$ and $s\ge2$,
\begin{align}
 \E[1+N_m(p_c-v)]&\le C(\sqrt m+vm),\label{eq:count-heavy}\\
 \PP(\mathcal D_m(p_c-v,s))&\le C(\sqrt m+vm)s^{-2}e^{-c s\sqrt v}. \label{eq:sharp-tests}
\end{align}
For $q<p$ in a fixed compact subinterval of $(0,1)$,
\begin{equation}\label{eq:sharp-tilt}
 \PP(\mathcal D_m(p,s))\le e^{Cm(p-q)^2}\PP(\mathcal D_m(q,s))^{1/2}.
\end{equation}
```

Inferred interval quantifiers. The tilt constant is uniform on the fixed
compact interval by the denominator in lines 1701–1710. Lines 1637–1641
count the seed and use the available interior prefix.
-/
def paperLemClusterTests : Prop :=
  ∀ d R : ℕ, MeanField d R →
    (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ D : Finset (Site d), ∀ (o : D), ∀ m : ℕ, 1 ≤ m →
        ∀ v : ℝ, 0 ≤ v → v ≤ (spreadPc d R : ℝ) / 2 →
          let q := (spreadPc d R : ℝ) - v
          let scale := Real.sqrt m + v * (m : ℝ)
          (∫ ω, (1 + (heavyInteriorCount ω o m q : ℝ)) ∂weakExitLaw R D) ≤ C * scale ∧
          (∀ s : ℝ, 2 ≤ s → (weakExitLaw R D).real {ω | testedClusterDiameter ω o m q s}
            ≤ C * scale * s ^ (-2 : ℤ) * Real.exp (-c * s * Real.sqrt v))) ∧
    (∀ lo hi : ℝ, 0 < lo → lo ≤ hi → hi < 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ D : Finset (Site d), ∀ (o : D), ∀ m : ℕ, 1 ≤ m →
        ∀ q p s : ℝ, lo ≤ q → q < p → p ≤ hi → 2 ≤ s →
          (weakExitLaw R D).real {ω | testedClusterDiameter ω o m p s} ≤
            Real.exp (C * (m : ℝ) * (p - q) ^ (2 : ℕ)) *
              Real.sqrt ((weakExitLaw R D).real {ω | testedClusterDiameter ω o m q s}))

private def preContactRadius (ω : WeakExitWgt R D) (o : D) (b : ℝ) : ℕ :=
  (D.filter fun z => z ∈ V_b ω o b).sup (fun z => rad (z - o.val))

/-- `prop:prefix-radius` (paper lines 1713–1720).

```latex
Let $\rho_b(D)=\max_{z\in V_b(D)}|z-o|$, with value zero for an empty
prefix. For every $H>0$, $0<b\le b_*$ and $r\ge0$,
\begin{align}
 \PP(\rho_b(D)\ge r)&\le C_H(1+r\sqrt b)^{-H},\label{eq:prefix-radius}\\
 \sum_{|z-o|\ge r} f_b^D(z)&\le C_H b^{-2}(1+r\sqrt b)^{-H}. \label{eq:sharp-weight}
\end{align}
```

The proof in the manuscript invokes Proposition 22 (prop:exact-moment) three times:
lines 1758-1759 and 1768-1769 for the radius, and lines 1779-1780 for the distant
mass. The statement therefore takes result 22 as an explicit hypothesis.
-/
def paperPropPrefixRadius : Prop :=
  paperPropExactMoment →
  ∀ d R : ℕ, MeanField d R →
    ∀ (armMax c_cube absorbCoeff : ℝ) (cut : Cutoffs d R armMax c_cube absorbCoeff),
      ∀ H : ℝ, 0 < H → ∃ C_H : ℝ, 0 < C_H ∧
        ∀ D : Finset (Site d), ∀ (o : D), ∀ b r : ℝ, 0 < b → b ≤ cut.b_star → 0 ≤ r →
          let tail := C_H * (1 + r * Real.sqrt b) ^ (-H)
          (weakExitLaw R D).real {ω | r ≤ (preContactRadius ω o b : ℝ)} ≤ tail ∧
          (∑' z : {z : Site d // r ≤ (rad (z - o.val) : ℝ)}, f_b R o b z.val) ≤
            b ^ (-2 : ℤ) * tail

open private cubeTwoPointBounds rootMass from MSF.Highdim.StatementsA

private def dyadicExplorationBounds (d R : ℕ) (c_cube C : ℝ) : Prop :=
  ∀ (armMax absorbCoeff : ℝ) (cut : Cutoffs d R armMax c_cube absorbCoeff),
    ∀ D : Finset (Site d), ∀ (o : D), ∀ b : ℝ, 0 < b → b ≤ cut.b_max →
      (∀ y : Site d, a_b R o b y - a_b R o (2 * b) y ≤ C * b * conv (oneR R) (f_b R o b) y) ∧
      (∀ ℓ : ℕ, 2 * R + 2 ≤ ℓ → (ℓ : ℝ) ≤ Real.sqrt (c_cube / b) / 2 →
        ∀ y : Site d, f_b R o b y ≤
          C * conv (K_ℓ ℓ) (rootMass o.val + a_b R o b) y + C * conv (φ_ℓ ℓ) (f_b R o b) y)

/-- `lem:dyadic-density` (paper lines 1801–1806).

```latex
Uniformly over finite $D$, seeds $o\in D$ and sites $x$,
\begin{equation}\label{eq:sharp-density}
 F_D(x)\le Ck_2(x-o).
\end{equation}
```

Lines 733–737 fix the dyadic cutoff. “For the dyadic sum choose $0<b_*\le h_0$
sufficiently small that the cube radii in Section~\ref{sec:sharp-exit}
are admissible and the convolution term there can be absorbed.”
Lines 1839–1841 use the cube bound of Lemma~\ref{lem:local} through
\eqref{eq:face}. “The constant lower cutoff $2R+2$ also satisfies this restriction”.

The coefficient in `Cutoffs.absorption_small` uses the two exploration bounds
from Lemma~\ref{lem:exploration} and the truncated convolution estimate at
lines 1842–1849. In lines 1857–1868, “The constants in the coefficient of
$A_D k_2(x-o)$ come only from \eqref{eq:bins-final}, \eqref{eq:face} and
\eqref{eq:truncated-kernel}.” The squared radius in the coefficient comes from
bounding $\ell_j^2$ by $(2R+2)^2+\alpha^2 b_j^{-1}(1+|j-j_0|)^{-2}$ and
using $\sum_j b_j=b_*$. The strict smallness leaves room for the $\alpha^2$ term.

The proof in the manuscript also invokes Proposition~\ref{prop:prefix-radius}
result 25: the face sum needs the uniform bound of line 1718, and the fixed-level
source needs `(k_2 * a_b)(x) <= C k_2(x-o)` from lines 1824-1829, both of which are
consequences of that proposition. The statement therefore takes result 25 as an
explicit hypothesis.
-/
def paperLemDyadicDensity : Prop :=
  paperPropPrefixRadius →
  ∀ d R : ℕ, MeanField d R →
    ∀ c_cube : ℝ, 0 < c_cube → cubeTwoPointBounds d R c_cube →
    ∀ C_expl : ℝ, 0 < C_expl → dyadicExplorationBounds d R c_cube C_expl →
    ∀ C_trunc : ℝ, 0 < C_trunc →
    (∀ ℓ : ℕ, 2 * R + 2 ≤ ℓ → ∀ x : Site d,
      conv (K_ℓ ℓ) (conv (oneR R) (k 2)) x ≤ C_trunc * (ℓ : ℝ) ^ (2 : ℕ) * k 2 x) →
    ∀ (armMax : ℝ) (cut : Cutoffs d R armMax c_cube
        (C_expl ^ (2 : ℕ) * C_trunc * (2 * (R : ℝ) + 2) ^ (2 : ℕ))),
      ∃ C : ℝ, 0 < C ∧ ∀ D : Finset (Site d), ∀ (o : D), ∀ x : Site d,
        F_D R o cut.b_star x ≤ C * k 2 (x - o.val)

private def ordinaryPrimNext (ω : SpreadWgt d R) (seen : Finset (Site d)) :
    Option (Site d × Site d) :=
  let eligible (e : Site d × Site d) :=
    e.1 ∈ seen ∧ e.2 ∉ seen ∧ spreadAdj R e.1 e.2
  let label (e : Site d × Site d) := spreadWeight ω e.1 e.2
  if h : ∃ e, eligible e ∧ ∀ e', eligible e' → label e ≤ label e' then some h.choose else none

private def ordinaryPrimSites (ω : SpreadWgt d R) (initial : Finset (Site d)) :
    ℕ → Finset (Site d)
  | 0 => initial
  | n + 1 =>
    let seen := ordinaryPrimSites ω initial n
    match ordinaryPrimNext ω seen with
    | some e => insert e.2 seen
    | none => seen

private def bondAcross (e : SpreadBond d R) (A B : Set (Site d)) : Prop :=
  (∃ x ∈ e.val, x ∈ A) ∧ (∃ y ∈ e.val, y ∈ B)

private def prefixFrontier (e : SpreadBond d R) (P : Finset (Site d)) : Prop :=
  bondAcross e (P : Set (Site d)) (P : Set (Site d))ᶜ

/-- The completion step counts winning edges, so step n is visit n + 1.
Before the rim, the full-lattice and cube invasions use the same frontier. -/
private def completionStep (ω : SpreadWgt d R) (o : Site d) (ℓ : ℝ) (m lambda_P : ℕ) : Option ℕ :=
  let B := box o ⌊ℓ⌋₊
  if h : ∃ n : ℕ, m ≤ n + 1 ∧ n + 1 ≤ lambda_P * m ∧
      let P := ordinaryPrimSites ω {o} n
      (P : Set (Site d)) ⊆ B \ cubeRim R B ∧
      ∀ e : SpreadBond d R, prefixFrontier e P → spreadPc d R < ω e
  then some (Nat.find h) else none

private def ordinaryWinner (ω : SpreadWgt d R) (o : Site d) (j : ℕ) :
    (Site d × Site d) × ℝ :=
  let e := (ordinaryPrimNext ω (ordinaryPrimSites ω {o} j)).getD (o, o)
  (e, spreadWeight ω e.1 e.2)

/-- A successful record gives the visit count and the ordered winners and labels.
Visit count zero represents failure. Entries past the recorded winners are fixed. -/
private def completionRecord (ω : SpreadWgt d R) (o : Site d) (ℓ : ℝ) (m lambda_P : ℕ) :
    ℕ × (ℕ → (Site d × Site d) × ℝ) :=
  match completionStep ω o ℓ m lambda_P with
  | none => (0, fun _ => ((o, o), 0))
  | some n => (n + 1, fun j => if j < n then ordinaryWinner ω o j else ((o, o), 0))

private abbrev completionRecordInfo (R : ℕ) (o : Site d) (ℓ : ℝ) (m lambda_P : ℕ) :
    MeasurableSpace (SpreadWgt d R) :=
  MeasurableSpace.comap (fun ω : SpreadWgt d R => completionRecord ω o ℓ m lambda_P) inferInstance

/-- The maximum over the compared winning labels and p_c on the final frontier.
An entirely exterior edge uses the ordinary uniform law with lower endpoint zero. -/
private def completionThreshold (ω : SpreadWgt d R) (o : Site d) (n : ℕ)
    (e : SpreadBond d R) : unitInterval :=
  if prefixFrontier e (ordinaryPrimSites ω {o} n) then
    sSup {l : unitInterval | l = spreadPc d R ∨ ∃ j < n,
      prefixFrontier e (ordinaryPrimSites ω {o} j) ∧ (l : ℝ) = (ordinaryWinner ω o j).2}
  else 0

/-- `lem:completed-law` (paper lines 1963–1969).

```latex
Given a successful record, the labels on edges $e$ from $P$ to $P^c$
are independent uniforms on $(s_e,1)$. Here $s_e$ is the maximum of
$p_c$ and all winning labels selected while $e$ was on the frontier.
Edges with both endpoints in $P^c$ have independent ordinary uniform
labels, independently of the labels on the frontier.
```

Inferred conditional-law formulation. Lines 1971–1978 make the restrictions
factor over bonds given the successful record. The product is tested on
finite rectangles and integrated over events measurable in that record.

The completion radius `ℓ` in `main.tex:1949` is read as a nonnegative real.
By the lattice cube definition at line 541, the stopping rule uses `⌊ℓ⌋₊`.
-/
def paperLemCompletedLaw : Prop :=
  ∀ d R : ℕ, MeanField d R → ∀ (o : Site d) (ℓ : ℝ), 0 ≤ ℓ →
    ∀ m lambda_P : ℕ, 1 ≤ m → 1 ≤ lambda_P →
    ∀ (es : Finset (SpreadBond d R)) (B : SpreadBond d R → Set unitInterval),
      (∀ e ∈ es, MeasurableSet (B e)) → ∀ H : Set (SpreadWgt d R),
      MeasurableSet[completionRecordInfo R o ℓ m lambda_P] H →
      (∀ ω ∈ H, ∃ n, completionStep ω o ℓ m lambda_P = some n ∧
        ∀ e ∈ es, ∃ x ∈ e.val, x ∉ ordinaryPrimSites ω {o} n) →
      let threshold := fun ω e => completionThreshold ω o ((completionStep ω o ℓ m lambda_P).getD 0) e
      (spreadLaw d R).real (H ∩ {ω | ∀ e ∈ es, ω e ∈ B e}) =
        (∫ ω in H, ∏ e ∈ es, ((volume : Measure unitInterval).map
          (Icc.convexComb (threshold ω e) 1)).real (B e) ∂spreadLaw d R)

private def completionSize (ε ℓ : ℝ) : ℕ := ⌊ε * ℓ ^ (4 : ℕ)⌋₊

private def completedInHalfCube (ω : SpreadWgt d R) (o : Site d) (ℓ : ℝ)
    (m lambda_P n : ℕ) : Prop :=
  let P := ordinaryPrimSites ω {o} n
  completionStep ω o ℓ m lambda_P = some n ∧
    (P : Set (Site d)) ⊆ box o ⌊ℓ / 2⌋₊ ∧ m ≤ P.card ∧ P.card ≤ lambda_P * m

private def completionLocationBounds (d R lambda_P : ℕ) (ε : ℝ) : Prop :=
  ∃ ℓ₀ : ℝ, 0 ≤ ℓ₀ ∧ ∀ ℓ : ℝ, ℓ₀ ≤ ℓ → ∀ o : Site d,
    let m := completionSize ε ℓ
    (3 / 4 : ℝ) ≤ (spreadLaw d R).real {ω | ∃ n, completedInHalfCube ω o ℓ m lambda_P n}

/-- `lem:completed-location` (paper lines 1982–1987).

```latex
There are an integer $\lambda_P$ and a constant $\varepsilon>0$ such that, for
$m=\lfloor\varepsilon \ell^4\rfloor$ and all sufficiently large $\ell$,
the procedure succeeds with $P\subseteq B(o,\ell/2)$ with probability
at least $3/4$. On this event $m\le |P|\le \lambda_P m$.
```

Inferred uniform radius threshold. Lines 2021–2026 fix the constants
before taking the radius large. Lines 1949–1954 specify the stopping rule
and counting of the seed.

The radius `ℓ` in `main.tex:1949` and line 1984 is read as real. The cubes
use `⌊ℓ⌋₊` and `⌊ℓ / 2⌋₊` by line 541. The size `m = ⌊εℓ⁴⌋` uses the
real radius before flooring.
-/
def paperLemCompletedLocation : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∃ lambda_P : ℕ, 1 ≤ lambda_P ∧ ∃ ε : ℝ, 0 < ε ∧ completionLocationBounds d R lambda_P ε

private def firstOrdinarySites (ω : SpreadWgt d R) (o : Site d) (count : ℕ) : Finset (Site d) :=
  if count = 0 then ∅ else ordinaryPrimSites ω {o} (count - 1)

/-- `lem:completed-prefix` (paper lines 2029–2044).

```latex
Use $\lambda_P,\varepsilon$ and $m$ from Lemma~\ref{lem:completed-location}.
For $0<\eta<1/4$, the \emph{late part} $G$ of $P$ is the set obtained by
deleting the first $\lfloor\eta m\rfloor$ visited vertices from $P$.
There are constants $C_E<\infty$ and $c_{\rm hist}>0$ such that for every
$0<\eta<1/4$ one can choose $\beta_\eta<\infty$ as follows. For all
sufficiently large $\ell$, with probability at least $c_{\rm hist}$ the
procedure succeeds with $P\subseteq B(o,\ell/2)$ and
$m\le |P|\le \lambda_P m$, and the late part satisfies both of the
following estimates.
\begin{enumerate}
\item Its energy satisfies $\displaystyle\mathcal E_2(G)\le C_E m$.
\item For every edge $e$ from $G$ to $P^c$, the threshold in
Lemma~\ref{lem:completed-law} satisfies $s_e\le p_c+\beta_\eta/\sqrt m$.
\end{enumerate}
```

Inferred constant scope. Line 2059 fixes the energy constant independently
of eta, and lines 2064–2074 choose beta_eta and then take the radius large.

The radius `ℓ` from `main.tex:1949` is real, as in lem:completed-location.
The cube radii are floored, and the deletion count `⌊η m⌋` uses
`m = ⌊εℓ⁴⌋` computed at the real radius.
-/
def paperLemCompletedPrefix : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∀ (lambda_P : ℕ) (ε : ℝ), 1 ≤ lambda_P → 0 < ε → completionLocationBounds d R lambda_P ε →
      ∃ C_E : ℝ, 0 < C_E ∧ ∃ c_hist : ℝ, 0 < c_hist ∧
        ∀ η : ℝ, 0 < η → η < 1 / 4 →
          ∃ β_η : ℝ, 0 < β_η ∧ ∃ ℓ₀ : ℝ, 0 ≤ ℓ₀ ∧ ∀ ℓ : ℝ, ℓ₀ ≤ ℓ → ∀ o : Site d,
            let m := completionSize ε ℓ
            c_hist ≤ (spreadLaw d R).real {ω | ∃ n, completedInHalfCube ω o ℓ m lambda_P n ∧
              let P := ordinaryPrimSites ω {o} n
              let G := P \ firstOrdinarySites ω o ⌊η * (m : ℝ)⌋₊
              energy 2 G ≤ C_E * (m : ℝ) ∧
              ∀ e : SpreadBond d R, bondAcross e (G : Set (Site d)) (P : Set (Site d))ᶜ →
                (completionThreshold ω o n e : ℝ) ≤ (spreadPc d R : ℝ) + β_η / Real.sqrt m}

private def exteriorCriticalCluster (ω : SpreadWgt d R) (W : Set (Site d)) (x : Site d) :
    Set (Site d) :=
  {y | pathInSet W (spreadOpened ω (spreadPc d R : ℝ)) x y}

private def softSetBounds (G U : Finset (Site d)) (lambda_star η m : ℝ) : Prop :=
  G ⊆ U ∧ m ≤ (U.card : ℝ) ∧ (U.card : ℝ) ≤ lambda_star * m ∧
    ((U \ G).card : ℝ) ≤ η * m ∧ energy 2 G ≤ lambda_star * m

private def markedContactWeight (R : ℕ) (G : Finset (Site d)) (K : Set (Site d)) (b : ℝ) : ℝ :=
  let N := {e : Site d × Site d | e.1 ∈ G ∧ e.2 ∈ K ∧ spreadAdj R e.1 e.2}.ncard
  1 - (1 - b) ^ N

/-- The range of the exterior cluster map indexes each distinct cluster once. -/
private def sharedMarkedContactWeight (ω : SpreadWgt d R) (W : Set (Site d))
    (G₁ G₂ : Finset (Site d)) (b : ℝ) : ℝ :=
  let clusters := Set.range (fun x : W => exteriorCriticalCluster ω W x.val)
  ∑' K : clusters, markedContactWeight R G₁ K.val b * markedContactWeight R G₂ K.val b

/-- `lem:two-soft-sets` (paper lines 2079–2098).

```latex
Assume \eqref{eq:MF} in $d>6$.
Fix $\lambda_*\ge1$ and $0<c_m\le C_m<\infty$. There is $\eta_0>0$,
depending on $\lambda_*$ and the comparison constants in \eqref{eq:MF},
such that the following holds for $0<\eta\le\eta_0$.
Let $|o_1-o_2|=r$, let $U_i\subset B(o_i,r/10)$, and suppose
$c_m r^4\le m\le C_m r^4$. For $i=1,2$, let $G_i\subset U_i$ satisfy
\[
  m\le |U_i|\le \lambda_* m,\qquad |U_i\setminus G_i|\le\eta m,
  \qquad \mathcal E_2(G_i)\le \lambda_* m .
\]
Consider ordinary critical percolation on $W=(U_1\cup U_2)^c$.
For each of its clusters $\mathcal K$, let $N_i(\mathcal K)$ be the number of edges from $G_i$ into $\mathcal K$.
If $b=r^{-2}$, then for all sufficiently large $r$,
\begin{equation}\label{eq:two-soft-sets}
 \mathbb E\sum_{\mathcal K} [1-(1-b)^{N_1(\mathcal K)}][1-(1-b)^{N_2(\mathcal K)}]
      \ge c b^2m^2 r^{2-d}.
\end{equation}
One may replace $b$ in the square brackets by any fixed positive constant times $b$, with a change of $c$.
```

The lower bound at line 2138 is uniform in the size comparisons and in
`η ≤ η₀`. Lines 2167–2183 use the size comparisons to choose the radius
threshold and allow the lower-bound constant to depend on the marking
multiplier, which is one in eq:two-soft-sets.
-/
def paperLemTwoSoftSets : Prop :=
  ∀ d R : ℕ, MeanField d R → ∀ lambda_star : ℝ, 1 ≤ lambda_star →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ multiplier : ℝ, 0 < multiplier →
      ∃ c : ℝ, 0 < c ∧ ∀ c_m C_m : ℝ, 0 < c_m → c_m ≤ C_m →
        ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ r₀ : ℕ, 1 ≤ r₀ ∧
          ∀ o₁ o₂ : Site d, r₀ ≤ rad (o₁ - o₂) →
            let r := (rad (o₁ - o₂) : ℝ)
            ∀ m : ℝ, c_m * r ^ (4 : ℕ) ≤ m → m ≤ C_m * r ^ (4 : ℕ) →
              ∀ U₁ U₂ G₁ G₂ : Finset (Site d),
                (U₁ : Set (Site d)) ⊆ box o₁ ⌊r / 10⌋₊ →
                (U₂ : Set (Site d)) ⊆ box o₂ ⌊r / 10⌋₊ →
                softSetBounds G₁ U₁ lambda_star η m → softSetBounds G₂ U₂ lambda_star η m →
                let W := ((U₁ ∪ U₂ : Finset (Site d)) : Set (Site d))ᶜ
                let b := r ^ (-2 : ℤ)
                c * b ^ (2 : ℕ) * m ^ (2 : ℕ) * r ^ (2 - (d : ℝ)) ≤
                  ∫ ω, sharedMarkedContactWeight ω W G₁ G₂ (multiplier * b) ∂spreadLaw d R

/-- `lem:one-soft-set` (paper lines 2186–2203).

```latex
Assume \eqref{eq:MF} in $d>6$ and fix $\lambda_*\ge1$ and $0<c_m\le C_m<\infty$.
There is $\eta_0>0$, depending on $\lambda_*$ and the comparison
constants in \eqref{eq:MF}, such that the following holds for
$0<\eta\le\eta_0$. Let $|x|=r$, $U\subseteq B(0,r/10)$, $G\subseteq U$ and
$c_m r^4\le m\le C_m r^4$, and suppose that
\[
 m\le |U|\le \lambda_* m,\qquad |U\setminus G|\le\eta m,\qquad
 \mathcal E_2(G)\le \lambda_* m.
\]
In critical percolation on $W=U^c$, let $\mathcal K$ be the cluster of $x$ and let
$N$ count the edges from $G$ to $\mathcal K$. For all
sufficiently large $r$, the choice $b=r^{-2}$ gives
\begin{equation}\label{eq:one-soft-port}
       \mathbb E[1-(1-b)^N]\ge c b m r^{2-d}.
\end{equation}
```

The lower bound at line 2219 is uniform in the size comparisons and in
`η ≤ η₀`. Lines 2225–2230 use the size comparisons to choose a radius
threshold that controls clusters with more than `r²` incident bonds.
-/
def paperLemOneSoftSet : Prop :=
  ∀ d R : ℕ, MeanField d R → ∀ lambda_star : ℝ, 1 ≤ lambda_star →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ c_m C_m : ℝ, 0 < c_m → c_m ≤ C_m →
        ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ r₀ : ℕ, 1 ≤ r₀ ∧
          ∀ x : Site d, r₀ ≤ rad x →
            let r := (rad x : ℝ)
            ∀ m : ℝ, c_m * r ^ (4 : ℕ) ≤ m → m ≤ C_m * r ^ (4 : ℕ) →
              ∀ U G : Finset (Site d), (U : Set (Site d)) ⊆ box 0 ⌊r / 10⌋₊ →
                softSetBounds G U lambda_star η m →
                let b := r ^ (-2 : ℤ)
                c * b * m * r ^ (2 - (d : ℝ)) ≤
                  ∫ ω, markedContactWeight R G
                    (exteriorCriticalCluster ω (U : Set (Site d))ᶜ x) b ∂spreadLaw d R

private def capturePrefix (R : ℕ) (P : Finset (Site d)) (Q : Set (Site d)) (buffer : ℝ) : Prop :=
  (P : Set (Site d)) ⊆ Q ∧
    (∃ (past : SpreadWgt d R) (seed : Site d) (n : ℕ), ordinaryPrimSites past {seed} n = P) ∧
    ∀ u ∈ P, ∀ v ∉ Q, buffer ≤ (rad (u - v) : ℝ)

/-- After fixing the histories, bonds internal to their union carry fixed labels.
The frontier and exterior marginals are the independent laws from (S2). -/
private def captureContinuationLaw (R : ℕ) (P : Finset (Site d))
    (inside threshold : SpreadWgt d R) : Measure (SpreadWgt d R) := by
  let marginal (e : SpreadBond d R) : Measure unitInterval :=
    if ∀ x ∈ e.val, x ∈ P then Measure.dirac (inside e)
    else if prefixFrontier e P then
      (volume : Measure unitInterval).map (Icc.convexComb (threshold e) 1)
    else volume
  letI (e : SpreadBond d R) : IsProbabilityMeasure (marginal e) := by
    dsimp [marginal]
    split
    · infer_instance
    · split <;> infer_instance
  exact Measure.infinitePi marginal

private def capturedByRim (ω : SpreadWgt d R) (P K : Finset (Site d)) (rim : Set (Site d)) : Prop :=
  ∃ n, (ordinaryPrimSites ω P n ∩ K).Nonempty ∧
    ∀ j < n, Disjoint (ordinaryPrimSites ω P j : Set (Site d)) rim

/-- `lem:competing` (paper lines 2263–2276).

```latex
In the capture setting there are $\ell_0$ and $C$, depending only on
$A_q$, $\delta_{\rm bd}$, $d$ and $R$, such that the following holds for
$\ell\ge\ell_0$. Condition further on a designated $q$-open frontier
edge from each $P_i$ into $\mathcal K$. Then
\begin{equation}\label{eq:capture}
 \PP\big(\text{both invasions capture }\mathcal K\big)
 \ge\exp\big[-C\ell^{-4}(|P_1|+|P_2|)\big].
\end{equation}
The same bound holds with one cube and one prefix, and it also holds
if, instead of designating the edges, one conditions only on the
existence of a $q$-open frontier edge from each prefix into $\mathcal K$.
```

Inferred conditional-law formulation. Lines 2243–2257 specify the prefixes,
remaining label law, cluster event and level. The inequality multiplies
the bound by the probability of the conditioning event. Lines 2258–2261
allow capture at the first rim visit, and lines 2330–2335 give the variants.
-/
def paperLemCompeting : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∀ δ_bd A_q : ℝ, 0 < δ_bd → 0 < A_q →
      ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧ ∃ C : ℝ, 0 < C ∧
        ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∀ count : ℕ, 1 ≤ count → count ≤ 2 →
          ∀ (o : Fin count → Site d) (P : Fin count → Finset (Site d)),
            let Q := fun i => box (o i) ℓ
            (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) →
            (∀ i, capturePrefix R (P i) (Q i) (δ_bd * (ℓ : ℝ))) →
            let U := Finset.univ.biUnion P
            let W := (U : Set (Site d))ᶜ
            ∀ inside threshold : SpreadWgt d R,
              (∀ e : SpreadBond d R, prefixFrontier e U →
                spreadPc d R ≤ threshold e ∧ threshold e < 1) →
              ∀ K : Finset (Site d), (K : Set (Site d)) ⊆ W → ∀ x : K,
                ∀ q : ℝ, (spreadPc d R : ℝ) < q → q ≤ (spreadPc d R : ℝ) + A_q / (ℓ : ℝ) ^ (2 : ℕ) →
                  let law := captureContinuationLaw R U inside threshold
                  let cluster := {ω : SpreadWgt d R | exteriorCriticalCluster ω W x.val = K}
                  let capture := {ω : SpreadWgt d R | ∀ i, capturedByRim ω (P i) K (cubeRim R (Q i))}
                  let bound := Real.exp (-C * (ℓ : ℝ) ^ (-4 : ℤ) * ∑ i, ((P i).card : ℝ))
                  let lower := fun H : Set (SpreadWgt d R) =>
                    bound * law.real (cluster ∩ H) ≤ law.real (cluster ∩ H ∩ capture)
                  (∀ e : Fin count → SpreadBond d R,
                    (∀ i, bondAcross (e i) (P i : Set (Site d)) K) →
                    lower {ω | ∀ i, (ω (e i) : ℝ) ≤ q}) ∧
                  lower {ω | ∀ i, ∃ e : SpreadBond d R,
                    bondAcross e (P i : Set (Site d)) K ∧ (ω e : ℝ) ≤ q}

private def freeForestEdge (ω : SpreadWgt d R) (x y : Site d) : Prop :=
  spreadAdj R x y ∧ ¬ Relation.ReflTransGen
    (fun u v => spreadOpened ω (spreadWeight ω x y) u v ∧ ¬ WP2.sameBond x y u v) x y

/-- `prop:forest-lower` (paper lines 2405–2409).

```latex
Assume \eqref{eq:MF} in $d>6$. Then there is $c>0$ such that
$\tau_F(x)\ge c(1+|x|)^{6-d}$ for every $x\in\mathbb Z^d$.
```
-/
def paperPropForestLower : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∃ c : ℝ, 0 < c ∧ ∀ x : Site d,
      c * k 6 x ≤ (spreadLaw d R).real {ω | Relation.ReflTransGen (freeForestEdge ω) 0 x}

/-- `prop:invasion-lower` (paper lines 2474–2478).

```latex
Assume \eqref{eq:MF} in $d>6$. Then there is $c>0$ such that
$g(x)\ge c(1+|x|)^{4-d}$ for every $x\in\mathbb Z^d$.
```
-/
def paperPropInvasionLower : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∃ c : ℝ, 0 < c ∧ ∀ x : Site d,
      c * k 4 x ≤ (spreadLaw d R).real {ω | ∃ n, x ∈ ordinaryPrimSites ω {0} n}

end MSF.Highdim

end
