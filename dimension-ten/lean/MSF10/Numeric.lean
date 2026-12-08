import MSF10.InputDefinitions
import MSF10.NoBLETables
import MSF10.QuotientEnclosure

/-! Numerical enclosures for the analytic objects in the Dec6 manuscript. -/

noncomputable section

namespace MSF10

open Set
open MSF.Highdim (spreadAdj)
open WP2 (Site)
open scoped Classical

/-- The auxiliary parameter of the subcritical susceptibility calculation. -/
def pStar : ℝ := 130269 / 2469601

/-- The dimension-ten polygon budget at `pStar` in the companion note [8],
`eq:series`, lines 208–255. This is the expanded definition of
`Subcritical.polygonBudget dd pStar`, available before the statement layer. -/
def pStarPolygonBudget : ℝ :=
  ∑' n : ℕ,
    (((n : ℝ) + 1) / 2 - pStar * ((n : ℝ) / 2 - 1)) *
      ({w : List (Site dd) | w.length = n ∧
        4 ≤ w.length ∧ (∀ a ∈ w, spreadAdj 1 0 a) ∧
        w.sum = 0 ∧ (w.dropLast.scanl (· + ·) 0).Nodup}.ncard : ℝ) * pStar ^ n

/-- A real kernel with both indices in the lattice. -/
abbrev LatticeMatrix := Site dd → Site dd → ℝ

/-- Matrix multiplication of lattice kernels, summing over the intermediate site. -/
def matrixMul (A B : LatticeMatrix) : LatticeMatrix :=
  fun x y => ∑' z : Site dd, A x z * B z y

/-- The identity lattice kernel. -/
def matrixId : LatticeMatrix := fun x y => if x = y then 1 else 0

/-- Matrix powers of a lattice kernel. -/
def matrixPow (A : LatticeMatrix) : ℕ → LatticeMatrix
  | 0 => matrixId
  | n + 1 => matrixMul (matrixPow A n) A

/-- The `(u,v)` entry of the cube of the percolation matrix with `{u,v}` removed. -/
def deletedTriangle (u v : Site dd) (p : ℝ) : ℝ := matrixPow (deletedTau p u v) 3 u v

/-- The normalized Fourier integral of `Jhat² Ghat⁴` in lines 129–130. -/
def returnIntegral : ℝ := torusIntegral (fun k => stepSymbol k ^ 2 * greenSymbol k ^ 4)

private def puncturedWalks (u v a b : Site dd) (n : ℕ) : Set (Fin (n + 1) → Site dd) :=
  {w | w 0 = a ∧ w (Fin.last n) = b ∧
    (∀ i : Fin n, spreadAdj 1 (w i.castSucc) (w i.succ) ∧ s(w i.castSucc, w i.succ) ≠ s(u, v)) ∧
    ∀ i j k : Fin (n + 1), i.val + 1 = j.val → j.val + 1 = k.val → w i ≠ w k}

/-- The nonbacktracking walk generating kernel `B_e` of lines 146–147, with `e = {u,v}` removed. -/
def puncturedWalkKernel (u v : Site dd) (q : ℝ) : LatticeMatrix :=
  fun a b => ∑' n : ℕ, (puncturedWalks u v a b n).ncard * q ^ n

private def decorationFactor (K s : ℝ) : ℝ := 1 + (K - s) / (19 ^ 4 - 342 + s)

/-- The square-decoration loss `A` in lines 143–144. -/
def decorationLoss : ℝ :=
  let ratio := fun K s => decorationFactor K 0 / decorationFactor K s
  max (ratio 290 36) (ratio 306 36) ^ 2 * max (ratio 290 2) (ratio 306 2) ^ 36

/-- [PROVED] The exact rational decoration-loss comparison of `support/deleted_time_cert.py`
and manuscript line 150. -/
theorem decorationLoss_lt_proved : decorationLoss < 100111 / 100000 := by
  norm_num [decorationLoss, decorationFactor, max_def]

/-- The right endpoint `p_j^star` in lines 294–295, with `j = 0` giving `pTwo`. -/
def binEndpoint (j : ℕ) : ℝ := pTwo + j * (787 / 100000) / (5 * 20)

/-- The first continuation bin's six starting caps from `support/verify_five_bins.py`. -/
def initialWeightCaps (i : Fin 6) : ℝ :=
  (![6898, 56411, 90520, 37079, 24968, 14330] : Fin 6 → ℝ) i / 10^6

/-- The outward-rounded initial weighted ceilings printed in manuscript line 96, in box order. -/
def tightInitialWeightCaps (i : Fin 6) : ℝ :=
  (![6897477, 56409867, 90518644, 37077718, 24966347, 14328973] : Fin 6 → ℝ) i / 10^9

/-- The integer lattice ℓ¹ distance from the origin. -/
def latticeL1 (x : Site dd) : ℕ := ∑ i, (x i).natAbs

/-- The supremum of a lattice function on a single ℓ¹ shell. -/
def latticeShellSup (f : Site dd → ℝ) (r : ℕ) : ℝ := sSup (f '' {x | latticeL1 x = r})

/-- The eight assumed ceilings, in the order of the first table in §5. -/
def binAssumed (row : Fin 5) : Fin 8 → ℝ :=
  let rows : Fin 5 → Fin 8 → ℝ := ![
    ![1003789, 1148340, 8290, 58751, 97015, 41010, 27810, 16699],
    ![1005285, 1161513, 9769, 61232, 104010, 45235, 30853, 19230],
    ![1006780, 1176780, 11354, 63881, 111614, 49820, 34141, 21960],
    ![1008275, 1196551, 13106, 66777, 120173, 54968, 37813, 25001],
    ![1009771, 1220102, 15054, 69968, 129853, 60779, 41936, 28407]]
  fun i => rows row i / 10^6

/-- The eight outward upper bounds in the second table in §5. -/
abbrev binImprovedTable (row : Fin 5) : Fin 8 → ℚ :=
  let rows : Fin 5 → Fin 8 → ℚ := ![
    ![10037880, 11444476, 80184, 584776, 967921, 407620, 275524, 164365],
    ![10052833, 11576192, 94996, 609597, 1037996, 449949, 306003, 189722],
    ![10067786, 11730404, 110893, 636142, 1114294, 495943, 338983, 217098],
    ![10082739, 11918931, 128220, 664884, 1198796, 546788, 375265, 247155],
    ![10097692, 12153793, 147719, 696806, 1295713, 604964, 416540, 281255]]
  fun i => rows row i / 10^7

/-- The real endpoints of the improvement table in the bootstrap. -/
def binImproved (row : Fin 5) (i : Fin 8) : ℝ := (binImprovedTable row i : ℝ)

/-- The bootstrap functionals in §5 table order, with the six `box` entries after `F1` and `F2`. -/
def binValues (p : ℝ) : Fin 8 → ℝ := Fin.cases (F1 p) (Fin.cases (F2 p) (box p))

private def binStartCaps : Fin 5 → Fin 6 → ℝ :=
  Fin.cases initialWeightCaps (fun prev i => binAssumed prev.castSucc i.succ.succ)

/-- [PROPOSITION] Conditions for the weighted improvement on a subcritical prefix ending at `p`
of the zero-indexed bin `row`. The start caps come from the preceding prescribed row, or from
the initialization for row zero. Lines 320–325 use the current Fourier ceiling back to `pTwo`. -/
def BinBootstrap (row : Fin 5) (p : ℝ) : Prop :=
  let a := binEndpoint row.val
  let b := binEndpoint (row.val + 1)
  p ∈ Icc a b ∩ Ico pTwo pc ∧
  (∀ i, box a i ≤ binStartCaps row i) ∧
  (∀ s ∈ Icc a p, ∀ i, binValues s i ≤ binAssumed row i) ∧
  (∀ s ∈ Icc pTwo p, F2 s ≤ binAssumed row 1)

/-- [NUMERICAL] Real-valued enclosures supported by the computations in `support/`
and the manuscript's comparisons with their numerical majorants. -/
structure NumericCertificate : Prop where
  /-- [NUMERICAL] `support/verify_msf_subcritical.py`, `certify`, sums the cyclic-walk
  majorant with exact short-polygon corrections and a return-tail bound. Companion note [8],
  `eq:series` and lines 248–255, supplies the comparison used in manuscript line 80. -/
  Bpoly : pStarPolygonBudget < 10087186 / 10^9
  /-- [NUMERICAL] `support/verify_initial_weights.py` checks the scaled Green diagrams
  on the relevant orbits and the exterior estimate of lines 86–102 against the starting
  caps used by `support/verify_five_bins.py` in line 320. -/
  initial_caps : ∀ i, box pTwo i < initialWeightCaps i
  /-- [NUMERICAL] The scaled `greenWeighted` enclosures printed by
  `support/verify_initial_weights.py`, line 33, in the slot order of line 21.
  Lines 25–31 choose the origin value or the maximum over the nonzero orbits,
  including the exterior comparison. The displayed Arb balls lie below the
  tight ceilings in manuscript line 96. -/
  initial_tight_caps :
    alpha ^ 2 * greenWeighted 1 6 0 < tightInitialWeightCaps 0 ∧
      ∀ x : Site dd, x ≠ 0 →
        alpha * greenWeighted 0 0 x < tightInitialWeightCaps 1 ∧
        alpha ^ 2 * greenWeighted 1 0 x < tightInitialWeightCaps 2 ∧
        alpha ^ 2 * greenWeighted 1 1 x < tightInitialWeightCaps 3 ∧
        alpha ^ 2 * greenWeighted 1 2 x < tightInitialWeightCaps 4 ∧
        alpha ^ 2 * greenWeighted 1 3 x < tightInitialWeightCaps 5
  /-- [NUMERICAL] The two `far` bounds of `support/verify_initial_weights.py`, line 27,
  with the rational ceilings in manuscript line 94. Each shell maximum is computed
  from the signed-coordinate orbits of the unshifted Green integrals. -/
  initial_exterior :
    latticeShellSup (greenIntegral 2 0) 8 + latticeShellSup (greenIntegral 3 0) 6 / 10 < 825 / 10^6 ∧
    latticeShellSup (greenIntegral 3 0) 8 + latticeShellSup (greenIntegral 4 0) 6 / 10 < 9449 / 10^6
  /-- [NUMERICAL] `support/deleted_time_cert.py` bounds the parity-sector cube entries
  using the first 160 even walk returns and the tail bound. Lines 148–153 and 172–194
  give the punctured resolvent comparison for adjacent endpoints. -/
  edge_B : ∀ u v : Site dd, spreadAdj 1 u v →
    matrixPow (puncturedWalkKernel u v (1 / 19)) 3 u v < 62166 / 10^6
  /-- [NUMERICAL] `support/deleted_time_cert.py` checks `init = A^3 * punctured` below
  the ceiling in line 151, using the deleted-edge comparison in lines 146–147. -/
  edge_T : ∀ u v : Site dd, spreadAdj 1 u v → deletedTriangle u v pTwo < 63 / 1000
  /-- [NUMERICAL] `support/deleted_time_cert.py` computes `I42` from the exact even
  returns and the tail `8 / (3 * 160)` of lines 151–153. -/
  edge_int : returnIntegral < 405 / 1000
  /-- [NUMERICAL] `support/verify_five_bins.py`, bin 1, checks the six integrated
  weighted majorants using `binEndpoint 1`, with input line 306 and output line 314. -/
  bin_1 : ∀ p, BinBootstrap 0 p → ∀ i : Fin 6, box p i < binImproved 0 i.succ.succ
  /-- [NUMERICAL] `support/verify_five_bins.py`, bin 2, checks the six integrated
  weighted majorants using `binEndpoint 2`, with input line 307 and output line 315. -/
  bin_2 : ∀ p, BinBootstrap 1 p → ∀ i : Fin 6, box p i < binImproved 1 i.succ.succ
  /-- [NUMERICAL] `support/verify_five_bins.py`, bin 3, checks the six integrated
  weighted majorants using `binEndpoint 3`, with input line 308 and output line 316. -/
  bin_3 : ∀ p, BinBootstrap 2 p → ∀ i : Fin 6, box p i < binImproved 2 i.succ.succ
  /-- [NUMERICAL] `support/verify_five_bins.py`, bin 4, checks the six integrated
  weighted majorants using `binEndpoint 4`, with input line 309 and output line 317. -/
  bin_4 : ∀ p, BinBootstrap 3 p → ∀ i : Fin 6, box p i < binImproved 3 i.succ.succ
  /-- [NUMERICAL] `support/verify_five_bins.py`, bin 5, checks the six integrated
  weighted majorants using `binEndpoint 5`, with input line 310 and output line 318. -/
  bin_5 : ∀ p, BinBootstrap 4 p → ∀ i : Fin 6, box p i < binImproved 4 i.succ.succ
  /-- [NUMERICAL] `support/critical_triangle_10.py` evaluates the barred triangle
  majorant in lines 484–486 with the outward endpoints in `support/srw10_cert.json`. -/
  classical_B : classicalBarTriangle (tau pc) < 384629 / 10^6
  /-- [NUMERICAL] `support/critical_triangle_10.py` evaluates the open triangle
  majorant in lines 487–488, retaining both step factors in the increment. -/
  classical_T : classicalOpenTriangle pc (tau pc) < 292793 / 10^6
  /-- [NUMERICAL] `support/critical_triangle_10.py` multiplies the outward triangle
  majorants for the Hara comparison of lines 501–505. -/
  hara_two : 2 * classicalOpenTriangle pc (tau pc) * (1 + classicalBarTriangle (tau pc)) <
    810819 / 10^6
  /-- [NUMERICAL] `support/critical_triangle_10.py` multiplies the outward triangle
  majorants for the Fitzner–van der Hofstad comparison of lines 498–500. -/
  fitzner : classicalOpenTriangle pc (tau pc) * (1 + 2 * classicalBarTriangle (tau pc)) <
    518026 / 10^6
  /-- [NUMERICAL] `support/srw_arb_cert.py` encloses `I_2(0)` by Bessel quadrature
  with the error bound in lines 1173–1212. The ceiling is printed in line 497. -/
  green_I2_zero : greenIntegral 2 0 0 < 120561 / 10^5
  /-- [NUMERICAL] `support/srw_arb_cert.py` encloses `I_3(0)` by Bessel quadrature
  with the error bound in lines 1173–1212. The two endpoints are printed in line 496. -/
  green_I3_zero : 150817 / 10^5 < greenIntegral 3 0 0 ∧ greenIntegral 3 0 0 < 150818 / 10^5
  /-- [NUMERICAL] `support/srw_arb_cert.py` encloses `I_3(e_1)` on the unit-vector
  orbit. See the Bessel quadrature in lines 1173–1212 and the ceiling in line 496. -/
  green_I3_eOne : greenIntegral 3 0 eOne < 30257 / 10^5
  /-- [NUMERICAL] `support/srw_arb_cert.py` encloses `I_4(0)` by Bessel quadrature
  with the error bound in lines 1173–1212. The ceiling is printed in line 497. -/
  green_I4_zero : greenIntegral 4 0 0 < 220269 / 10^5
  /-- [NUMERICAL] The rational inverse and Fourier comparisons for the pivot
  endpoints from `support/noble_arb_run.py` and `support/verify_five_bins.py`. -/
  noble_initial :
    let e := initialQuotientTable
    let diagrams := NoBLE.initialDiagramEnclosure
    0 ≤ diagrams.directedMass ∧ diagrams.inverseRatio < 1 ∧
    0 < e.gap ∧ 0 < e.numeratorLower ∧ e.fourierCap < 1126388 / 10^6
  /-- [NUMERICAL] The rational inverse, Fourier and moment comparisons for the
  five rows evaluated in `support/verify_five_bins.py`. -/
  noble_bins : ∀ row : Fin 5,
    let e := binQuotientTable row
    let diagrams := NoBLE.binDiagramEnclosure row
    0 ≤ diagrams.directedMass ∧ diagrams.inverseRatio < 1 ∧
    0 < e.aMinus ∧ 89 / 100 ≤ e.gap ∧ 969 / 1000 ≤ e.numeratorLower ∧
    e.fourierCap < binImprovedTable row 1 ∧ e.numeratorUpper ≤ 103 / 100 ∧
    e.a ≤ 107 / 100 ∧ e.b ≤ 1 / 500 ∧ e.rF ≤ 8 / 25 ∧ e.rΦ ≤ 1 / 4

/-- [PROVED] The three test points in lines 161–168 are below `0.054` and give a negative
upper bound in the reciprocal-susceptibility estimate, using the certified return-integral
ceiling. This is the arithmetic tested by `support/deleted_time_cert.py`. -/
theorem exitLengthTests_proved (hreturn : returnIntegral < 405 / 1000) {Γ₂ δ : ℝ}
    (htest : (Γ₂, δ) ∈ ({(5 / 4, 787 / 100000), (13 / 10, 79 / 10000),
      (7 / 5, 793 / 100000)} : Set (ℝ × ℝ))) :
    pTwo + δ / 20 < 54 / 1000 ∧
    100 / 15359 < ((1054 / 1000)⁻¹ ^ 2 - 63 / 1000) * δ -
      (3 / 2) * (alpha * Γ₂) ^ 4 * returnIntegral * δ ^ 2 := by
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at htest
  rcases htest with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    constructor
    · norm_num [pTwo]
    · norm_num [alpha]
      linarith only [hreturn]

end MSF10
