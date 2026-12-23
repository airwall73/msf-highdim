module

public import MSF.Highdim.Defs

@[expose] public section


/-! Statements of the first sixteen numbered results of the manuscript.
Line numbers refer to paper/main.tex. -/

noncomputable section

namespace MSF.Highdim

open MeasureTheory Set
open WP2 (Site box rad)
open scoped BigOperators Classical

variable {d R : ℕ} {D : Finset (Site d)}

/-- The real number two with an explicit numeral instance, so statement-level
definitions do not acquire declaration-local auxiliary proof constants. -/
abbrev palomarTwoR : ℝ :=
  @Nat.cast ℝ Real.instNatCast (@OfNat.ofNat ℕ 2 (instOfNatNat 2))

/-- Full-lattice Prim step, using a minimum eligible label as in lines 93–108.
On exhaustion the edge is set to the seed paired with itself. -/
def fullPrimNext (ω : SpreadWgt d R) (seen : Finset (Site d)) (o : Site d) :
    Site d × Site d :=
  let eligible (e : Site d × Site d) :=
    e.1 ∈ seen ∧ e.2 ∉ seen ∧ spreadAdj R e.1 e.2
  let label (e : Site d × Site d) := spreadWeight ω e.1 e.2
  if h : ∃ e, eligible e ∧ ∀ e', eligible e' → label e ≤ label e'
    then h.choose else (o, o)

def fullPrimVisited (ω : SpreadWgt d R) (o : Site d) (n : ℕ) : Finset (Site d) :=
  Nat.rec {o} (fun (k : ℕ) (seen : Finset (Site d)) => insert (fullPrimNext ω seen o).2 seen) n

def invasionSites (ω : SpreadWgt d R) (o : Site d) : Set (Site d) :=
  {x | ∃ n, x ∈ fullPrimVisited ω o n}

/-- The path around a finite cycle is compared with the tested bond's label
after that bond is removed, as in the free forest at lines 97–100. -/
def forestAdj (ω : SpreadWgt d R) (x y : Site d) : Prop :=
  spreadAdj R x y ∧ ¬ Relation.ReflTransGen
    (fun u v => spreadOpened ω (spreadWeight ω x y) u v ∧ ¬ WP2.sameBond x y u v) x y

def invasionProb (d R : ℕ) (x : Site d) : ℝ :=
  (spreadLaw d R).real {ω | x ∈ invasionSites ω 0}

def forestProb (d R : ℕ) (x : Site d) : ℝ :=
  (spreadLaw d R).real {ω | Relation.ReflTransGen (forestAdj ω) 0 x}

def infinitelyManyTrees (d R : ℕ) : Prop :=
  ∀ᵐ ω ∂spreadLaw d R, ∀ m : ℕ, ∃ seeds : Fin m → Site d,
    ∀ i j, i ≠ j → ¬ Relation.ReflTransGen (forestAdj ω) (seeds i) (seeds j)

def mainConclusion (d R : ℕ) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : Site d,
    (c * k 4 x ≤ invasionProb d R x ∧ invasionProb d R x ≤ C * k 4 x) ∧
    (c * k 6 x ≤ forestProb d R x ∧ forestProb d R x ≤ C * k 6 x)) ∧
  infinitelyManyTrees d R

/-- `thm:main` (paper lines 122–135).

```latex
\begin{enumerate}
\item For every $d\ge 11$, the minimal spanning forest on the
      nearest-neighbour lattice $\mathbb Z^d$ has infinitely many
      components almost surely.
\item For every $d\ge 7$, there is $R_0(d)<\infty$ such that, for every
      integer $R\ge R_0(d)$, the minimal spanning forest on $G_d(R)$
      has infinitely many components almost surely.
\end{enumerate}
In both cases, uniformly in $x\in\mathbb Z^d$,
\begin{equation}\label{eq:main}
  g(x)\asymp (1+|x|)^{4-d},\qquad
  \tau_F(x)\asymp (1+|x|)^{6-d}.
\end{equation}
The comparison constants may depend on $d$ and $R$.
```

Inferred quantitative form. Line 3049 invokes both two-sided estimates of
eq:main, with constants uniform in the site. Lines 671–675 use witnesses
in arbitrarily many distinct components on a single event of probability one.
-/
def paperThmMain : Prop :=
  (∀ d : ℕ, 11 ≤ d → mainConclusion d 1) ∧
  (∀ d : ℕ, 7 ≤ d → ∃ R₀ : ℕ, ∀ R : ℕ, 1 ≤ R → R₀ ≤ R → mainConclusion d R)

/-- `thm:criterion` (paper lines 145–149).

```latex
Fix $d>6$ and any finite integer interaction range $R\ge1$. Suppose that, for
constants $0<c\le C<\infty$ and all $x\in\mathbb Z^d$,
\begin{equation}\tag{MF}\label{eq:MF}
 c(1+|x|)^{2-d}\le \tau_{p_c}(x)\le C(1+|x|)^{2-d}.
\end{equation}
Then \eqref{eq:main} holds on $G_d(R)$ and its minimal spanning forest
has infinitely many components almost surely.
```

Inferred quantitative form. Lines 3034–3038 combine the upper and matching
lower bounds. The upper-bound proof at lines 671–675 gives the probability-one
event with arbitrarily many distinct components.
-/
def paperThmCriterion : Prop :=
  ∀ d R : ℕ, MeanField d R → mainConclusion d R

/-- `cor:volume` (paper lines 152–158).

```latex
Under the hypotheses of Theorem~\ref{thm:criterion}, let $T(0)$ be the
forest tree containing the origin. For $r\ge1$,
\[
 \E\big|I(0)\cap[-r,r]^d\big|\asymp r^4,\qquad
 \E\big|T(0)\cap[-r,r]^d\big|\asymp r^6.
\]
```

Inferred quantitative form. Lines 160–163 sum the two-point bounds through
the shell at the floor of the real radius. The volume comparisons use two
positive constants uniform in that radius.
-/
def paperCorVolume : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      let B := box (0 : Site d) ⌊r⌋₊
      let invasionVol := ∫ ω, ((invasionSites ω 0 ∩ B).ncard : ℝ) ∂spreadLaw d R
      let forestVol := ∫ ω, (({x | Relation.ReflTransGen (forestAdj ω) 0 x} ∩ B).ncard : ℝ)
        ∂spreadLaw d R
      (c * r ^ (4 : ℕ) ≤ invasionVol ∧ invasionVol ≤ C * r ^ (4 : ℕ)) ∧
      (c * r ^ (6 : ℕ) ≤ forestVol ∧ forestVol ≤ C * r ^ (6 : ℕ))

def weakVisitProb (R : ℕ) (o : D) (z : Site d) : ℝ :=
  (weakExitLaw R D).real {ω | z ∈ D ∧ ∃ n, weakPrimAt ω o n = some z}

/-- `prop:point` (paper lines 569–576).

```latex
Assume \eqref{eq:MF} in $d>6$.
Uniformly over finite sets $D$ and seeds $o\in D$,
\begin{align}
 g_D^o(y)&\le C k_4(y-o) &&(y\in D),\label{eq:occ}\\
 \PP_o^D(\text{first exit from }D\text{ is at }w)&\le C k_2(w-o) &&(w\notin D).\label{eq:exit}
\end{align}
```
-/
def paperPropPoint : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∃ C : ℝ, 0 < C ∧ ∀ D : Finset (Site d), ∀ (o : D),
      (∀ y ∈ D, weakVisitProb R o y ≤ C * k 4 (y - o.val)) ∧
      (∀ w ∉ D, (weakExitLaw R D).real {ω | ∃ n, weakPrimAt ω o n = some w}
        ≤ C * k 2 (w - o.val))

def winningHistory (ω : SpreadWgt d R) (n : ℕ) : (Site d × Site d) × ℝ :=
  let e := fullPrimNext ω (fullPrimVisited ω 0 n) 0
  (e, spreadWeight ω e.1 e.2)

abbrev winningHistoryInfo (d R : ℕ) : MeasurableSpace (SpreadWgt d R) :=
  MeasurableSpace.comap (winningHistory (d := d) (R := R)) inferInstance

/-- An unordered bond with one endpoint on each of two disjoint sets. -/
def bondBetween (e : SpreadBond d R) (A B : Set (Site d)) : Prop :=
  (∃ x ∈ e.val, x ∈ A) ∧ (∃ y ∈ e.val, y ∈ B)

def unusedThreshold (ω : SpreadWgt d R) (e : SpreadBond d R) : unitInterval :=
  sSup {l : unitInterval | l = 0 ∨ ∃ n : ℕ,
    let seen : Set (Site d) := (fullPrimVisited ω 0 n : Set (Site d))
    bondBetween e seen seenᶜ ∧ (l : ℝ) = (winningHistory ω n).2}

/-- `lem:unused-labels` (paper lines 579–585).

```latex
Suppose that every critical cluster is almost surely finite. Let $T=I(0)$ and condition on the
ordered winning edges and their labels. Edges with both endpoints
outside $T$ have independent uniform labels on $(0,1)$. Independently
of these, the edges $e$ from $T$ to $T^c$ have independent labels
uniform on $[s_e,1]$, where $s_e$ is the supremum of the winning
labels selected while $e$ was eligible. Almost surely $s_e\ge p_c$
for every such edge.
```

Inferred conditional-law formulation. Lines 593–598 identify the joint law
for every finite family of unused edges. Here it is tested on rectangles
and integrated over events measurable in the winning history. The affine
uniform law gives the point mass at one described at line 596. Lines
598–603 give the lower threshold bound simultaneously on all boundary bonds.
-/
def paperLemUnusedLabels : Prop :=
  ∀ d R : ℕ, 1 ≤ d → 1 ≤ R →
    (∀ᵐ ω ∂spreadLaw d R, ∀ x : Site d, (spreadCluster ω (spreadPc d R : ℝ) x).Finite) →
    (∀ᵐ ω ∂spreadLaw d R, ∀ e : SpreadBond d R,
      let T := invasionSites ω 0
      bondBetween e T Tᶜ → spreadPc d R ≤ unusedThreshold ω e) ∧
    (∀ (es : Finset (SpreadBond d R)) (B : SpreadBond d R → Set unitInterval),
      (∀ e ∈ es, MeasurableSet (B e)) → ∀ H : Set (SpreadWgt d R),
      MeasurableSet[winningHistoryInfo d R] H →
      (∀ ω ∈ H, ∀ e ∈ es, ∃ x ∈ e.val, x ∉ invasionSites ω 0) →
      (spreadLaw d R).real (H ∩ {ω | ∀ e ∈ es, ω e ∈ B e}) =
        (∫ ω in H, ∏ e ∈ es, ((volume : Measure unitInterval).map
          (Icc.convexComb (unusedThreshold ω e) 1)).real (B e) ∂spreadLaw d R))

/-- `prop:upper` (paper lines 607–613).

```latex
Assume \eqref{eq:MF} in $d>6$. Then, uniformly in $x\in\mathbb Z^d$,
\[
  g(x)\le Ck_4(x),\qquad \tau_F(x)\le Ck_6(x).
\]
The minimal spanning forest has infinitely many components almost surely.
```

Inferred quantitative form. Lines 671–675 prove that for each natural
number m there are m pairwise disconnected sites almost surely, then
intersect those events over m.
-/
def paperPropUpper : Prop :=
  ∀ d R : ℕ, MeanField d R →
    (∃ C : ℝ, 0 < C ∧ ∀ x : Site d,
      invasionProb d R x ≤ C * k 4 x ∧ forestProb d R x ≤ C * k 6 x) ∧
    infinitelyManyTrees d R

/-! Line 446 fixes the range and assumes (MF) in dimension greater than six
throughout the proof. The later level bounds use the cutoff from lines 1247–1249. -/

def connectedIn (A : Set (Site d)) (openEdge : Site d → Site d → Prop)
    (z y : Site d) : Prop :=
  z ∈ A ∧ y ∈ A ∧ Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ openEdge u v) z y

def twoPointIn (R : ℕ) (A : Set (Site d)) (p : ℝ) (z y : Site d) : ℝ :=
  (spreadLaw d R).real {ω | connectedIn A (spreadOpened ω p) z y}

def innerBoundary (R : ℕ) (B : Set (Site d)) : Set (Site d) :=
  {u ∈ B | ∃ v ∉ B, spreadAdj R u v}

/-- Each edge between disjoint sets is oriented from the first set to the second.
The edge set is finite whenever the first set is finite. -/
def edgesBetween (R : ℕ) (A B : Set (Site d)) : Set (Site d × Site d) :=
  {e | e.1 ∈ A ∧ e.2 ∈ B ∧ spreadAdj R e.1 e.2}

/-- `lem:percolation-inputs` (paper lines 450–468).

```latex
Assume \eqref{eq:MF} in $d>6$. The following three estimates hold.
\begin{enumerate}
\item For $0\le \delta \le p_c/2$ and $r\ge 2R+2$,
\begin{equation}\label{eq:arm}
 \PP_{p_c-\delta}(z\leftrightarrow\partial_R B(z,r))
 \le C r^{-2}\exp(-c r\sqrt \delta).
\end{equation}
\item Let $\mathbb H$ be a coordinate half-space. If $z,y\in\mathbb H$
and $z$ is within $R$ of its face, then
$\tau_{p_c}^{\mathbb H}(z,y)\le C_R k_1(y-z)$.
\item For every finite $A$ and $z\in A$, the expected number of open exit edges
from $A$ whose inner endpoint is connected to $z$ in $A$ is
bounded uniformly in $A,z$. More precisely,
\begin{equation}\label{eq:pioneer}
 p_c\sum_{\substack{v\in A,\ w\notin A\\v\sim w}}\tau_{p_c}^A(z,v)\le C.
\end{equation}
\end{enumerate}
```

Inferred radius convention. The cube at a real radius uses its lattice
points through the floor of the radius, as in the shell sum at line 163.
The one-arm proof at lines 474–476 uses the inner layers of this cube.
-/
def paperLemPercolationInputs : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      (∀ (δ r : ℝ) (z : Site d), 0 ≤ δ → δ ≤ (spreadPc d R : ℝ) / palomarTwoR →
        palomarTwoR * (R : ℝ) + palomarTwoR ≤ r →
        (spreadLaw d R).real {ω | ∃ y ∈ innerBoundary R (box z ⌊r⌋₊),
          y ∈ spreadCluster ω ((spreadPc d R : ℝ) - δ) z}
        ≤ C * r ^ (-2 : ℤ) * Real.exp (-c * r * Real.sqrt δ)) ∧
      (∀ (i : Fin d) (a : ℤ) (above : Bool),
        let H : Set (Site d) := {x | if above then a ≤ x i else x i ≤ a}
        ∀ z ∈ H, ∀ y ∈ H, (z i - a).natAbs ≤ R →
          twoPointIn R H (spreadPc d R : ℝ) z y ≤ C * k 1 (y - z)) ∧
      (∀ A : Finset (Site d), ∀ (z : A),
        (spreadPc d R : ℝ) *
          (∑' e : edgesBetween R (A : Set (Site d)) (A : Set (Site d))ᶜ,
            twoPointIn R (A : Set (Site d)) (spreadPc d R : ℝ) z.val e.val.1) ≤ C)

def cubeTwoPointBounds (d R : ℕ) (c_cube : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (x : Site d) (ℓ h : ℝ), 1 ≤ ℓ →
    0 ≤ h * ℓ ^ (2 : ℕ) → h * ℓ ^ (2 : ℕ) ≤ c_cube →
    ∀ A : Set (Site d), A ⊆ box x ⌊ℓ⌋₊ →
      ∀ z ∈ A, ∀ y ∈ A,
        let t := twoPointIn R A ((spreadPc d R : ℝ) + h) z y
        t ≤ C * k 2 (y - z) ∧ (⌊ℓ⌋₊ < rad (z - x) + R → t ≤ C * k 1 (y - z))

/-- `lem:local` (paper lines 511–517).

```latex
There is a constant $c_{\rm cube}>0$ with the following property.
Let $B$ be a cube of radius $\ell\ge1$ and $p=p_c+h$, where $0\le h\ell^2\le c_{\rm cube}$.
The two-point function restricted to $B$ is at most $C k_2(y-z)$.
If $z$ belongs to the inner $R$ layers of a face, it is at most
$C_R k_1(y-z)$. These upper bounds also hold in every subset of $B$.
```

Inferred radius convention. A real radius gives the lattice cube at its
floor, as in line 163. Lines 540–543 use the containing half-space at
a face and restrict the same bounds to subsets of the cube.
-/
def paperLemLocal : Prop :=
  ∀ d R : ℕ, MeanField d R → ∃ c_cube : ℝ, 0 < c_cube ∧ cubeTwoPointBounds d R c_cube

def rootMass (o : Site d) (z : Site d) : ℝ := if z = o then 1 else 0

/-- `lem:exploration` (paper lines 1266–1275).

```latex
For $0<b\le b_{\max}$ we have the following pointwise bounds,
where the third holds for every integer $2R+2\le\ell\le \tfrac12(c_{\rm cube}/b)^{1/2}$.
\begin{align}
 g_D^o&\le Ck_2*(\delta_o+a_0^D), \label{eq:g}\\
 a_b^D-a_{2b}^D&\le Cb \one_R*f_b^D, \label{eq:bins-final}\\
 f_b^D&\le C K_\ell*(\delta_o+a_b^D)+C\varphi_\ell*f_b^D. \label{eq:face}
\end{align}
The constants are uniform in $D$ and $o$.
```

Inferred parameter scope. The cube constant satisfies lem:local, used at
lines 1323–1325, and b_max is the cutoff fixed at lines 1247–1249. The
interior-visit function is extended by zero using its domain at line 566.
-/
def paperLemExploration : Prop :=
  ∀ d R : ℕ, MeanField d R → ∀ c_cube : ℝ, 0 < c_cube → cubeTwoPointBounds d R c_cube →
    ∃ C : ℝ, 0 < C ∧ ∀ (armMax absorbCoeff : ℝ)
      (cut : Cutoffs d R armMax c_cube absorbCoeff),
      ∀ D : Finset (Site d), ∀ (o : D), ∀ b : ℝ, 0 < b → b ≤ cut.b_max →
        (∀ y : Site d,
          weakVisitProb R o y ≤ C * conv (k 2) (rootMass o.val + a_b R o 0) y) ∧
        (∀ y : Site d, a_b R o b y - a_b R o (2 * b) y
          ≤ C * b * conv (oneR R) (f_b R o b) y) ∧
        (∀ ℓ : ℕ, 2 * R + 2 ≤ ℓ → (ℓ : ℝ) ≤ Real.sqrt (c_cube / b) / 2 →
          ∀ y : Site d, f_b R o b y ≤
            C * conv (K_ℓ ℓ) (rootMass o.val + a_b R o b) y +
            C * conv (φ_ℓ ℓ) (f_b R o b) y)

/-- `lem:count-cap` (paper lines 1373–1378).

```latex
Every nonempty finite set $U$ satisfies
\begin{equation}\label{eq:count-cap}
 \capacity(U)\ge \frac{2^{2-d}|U|}{\displaystyle\max_{y\in U}\sum_{z\in U} k_2(y-z)} .
\end{equation}
```

Inferred scope. The ambient (MF) setting is inherited from line 446.
-/
def paperLemCountCap : Prop :=
  ∀ d R : ℕ, MeanField d R → ∀ U : Finset (Site d), ∀ hU : U.Nonempty,
    (2 : ℝ) ^ (2 - (d : ℝ)) * (U.card : ℝ) /
      U.sup' hU (fun y => ∑ z ∈ U, k 2 (y - z)) ≤ Cap U

def capExponent (d : ℕ) : ℝ := 2 / ((d : ℝ) - 2)

/-- The interior open bonds and the marked boundary bonds use disjoint coordinates
of the independent uniform labels. -/
def markedHitProb (R : ℕ) (U : Finset (Site d)) (δ : ℝ) (z : Site d) : ℝ :=
  (spreadLaw d R).real {ω | ∃ u ∉ U, ∃ v ∈ U,
    spreadAdj R u v ∧ spreadWeight ω u v ≤ δ ∧
    connectedIn (U : Set (Site d))ᶜ (spreadOpened ω (spreadPc d R : ℝ)) z u}

/-- `lem:soft-far-hit` (paper lines 1388–1400).

```latex
Let $U$ be a finite nonempty set. Sample independent critical bond
percolation on the induced graph on $U^c$. Independently mark every edge from $U^c$ to $U$ with
probability $\delta$, where $0<\delta\le 1$. For $z\in U^c$ let $\mathcal H(z)$ denote the event that its cluster in
$U^c$ is incident to a marked edge.
Then
\[
 \liminf_{|z|\to\infty}
  \frac{\mathbb P(\mathcal H(z))}{k_2(z)}
 \ge c\frac{\delta\capacity(U)}{1+\delta\capacity(U)^{2/(d-2)}} .
\]
The constant depends only on the dimension and the fixed interaction range.
```
-/
def paperLemSoftFarHit : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∃ c : ℝ, 0 < c ∧ ∀ U : Finset (Site d), U.Nonempty → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      c * (δ * Cap U / (1 + δ * Cap U ^ capExponent d)) ≤
        Filter.liminf
          (fun z : {z : Site d // z ∉ U} => markedHitProb R U δ z.val / k 2 z.val)
          (Filter.comap (fun z : {z : Site d // z ∉ U} => rad z.val) Filter.atTop)

def referenceBondParam (R : ℕ) (U : Finset (Site d)) (b : ℝ) (u v : Site d) : ℝ :=
  if u ∈ U ∧ v ∈ U then 0 else if u ∈ U ∨ v ∈ U then b else (spreadPc d R : ℝ)

def referenceConnection (R : ℕ) (U : Finset (Site d)) (b : ℝ)
    (W : Set (Site d)) (z : Site d) : ℝ :=
  (spreadLaw d R).real {ω | ∃ u ∈ U,
    connectedIn W (fun x y => spreadOpened ω (referenceBondParam R U b x y) x y) u z}

/-- `lem:reference-exits` (paper lines 1534–1554).

```latex
Let $U\subseteq W$ be nonempty finite sets. On the whole lattice use
independent bonds of parameter $\varpi_e=b$ on edges leaving $U$,
$\varpi_e=p_c$ on edges with both endpoints outside $U$, and $\varpi_e=0$
on edges internal to $U$. Write
\[
 \Phi(U,W)=
 \sum_{\substack{u\in W,\,v\notin W\\u\sim v}}
 \varpi_{uv}\,\PP_\varpi(U\leftrightarrow u\text{ in }W).
\]
For $z\notin W$,
\[
 \PP_\varpi(U\leftrightarrow z)\le
 \sum_{\substack{u\in W,\,v\notin W\\u\sim v}}
 \PP_\varpi(U\leftrightarrow u\text{ in }W)\,\varpi_{uv}\,\tau_{p_c}(z-v).
\]
In particular,
\[
 \Phi(U,W)\ge c\,\frac{b\capacity(U)}{1+b\capacity(U)^\gamma}.
\]
```
-/
def paperLemReferenceExits : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∃ c : ℝ, 0 < c ∧ ∀ (armMax c_cube absorbCoeff : ℝ)
      (cut : Cutoffs d R armMax c_cube absorbCoeff),
      ∀ b : ℝ, 0 < b → b ≤ cut.b_max →
        ∀ U W : Finset (Site d), U.Nonempty → U ⊆ W →
          let exits := edgesBetween R (W : Set (Site d)) (W : Set (Site d))ᶜ
          let weight := fun e : exits =>
            referenceConnection R U b W e.val.1 * referenceBondParam R U b e.val.1 e.val.2
          let Φ := ∑' e : exits, weight e
          (∀ z ∉ W, referenceConnection R U b univ z ≤
            ∑' e : exits, weight e * t_c R (z - e.val.2)) ∧
          c * (b * Cap U / (1 + b * Cap U ^ capExponent d)) ≤ Φ

/-- The target at p_c + h after deleting U, including the original exterior Dᶜ. -/
def deletedTarget (ω : WeakExitWgt R D) (U : Finset (Site d)) (h : ℝ) :
    Set (Site d) :=
  (D : Set (Site d))ᶜ ∪ {z | z ∈ D ∧ z ∉ U ∧ ∃ y ∉ D,
    Relation.ReflTransGen (fun u v => u ∈ D ∧ u ∉ U ∧ v ∉ U ∧
      spreadOpened (weakExitExtend ω) ((spreadPc d R : ℝ) + h) u v) z y}

def deletedTargetEdgeCount (ω : WeakExitWgt R D) (U : Finset (Site d)) (b : ℝ) : ℕ :=
  (edgesBetween R (U : Set (Site d)) (deletedTarget ω U (b / 2))).ncard

def fewDeletedEdgesProb (R : ℕ) (D U : Finset (Site d)) (b : ℝ) (m : ℕ) : ℝ :=
  (weakExitLaw R D).real {ω | deletedTargetEdgeCount ω U b < m}

/-- The independent interpolating law of lines 1585–1597 is realized by thresholding
the ordinary uniform coordinates. The path stops at its first visit to Dᶜ. -/
def weakEscapeFailure (R : ℕ) (D U : Finset (Site d)) (b s : ℝ) : ℝ :=
  let p (u v : Site d) :=
    if u ∈ U ∧ v ∈ U then 0
    else if u ∈ U ∨ v ∈ U then b + s
    else if u ∈ D ∧ v ∈ D then (spreadPc d R : ℝ) + s
    else s / (1 - (spreadPc d R : ℝ))
  (spreadLaw d R).real {ω | ¬ ∃ u ∈ U, ∃ v ∉ D,
    Relation.ReflTransGen (fun x y => x ∈ D ∧ spreadOpened ω (p x y) x y) u v}

/-- `lem:weak-escape` (paper lines 1599–1614).

```latex
For every nonempty $U\subseteq D$ and $0<s<b/2$,
\[
 -\Psi_U'(s)\ge c\,\frac{b\capacity(U)}{1+b\capacity(U)^\gamma}\,\Psi_U(s).
\]
Consequently,
\begin{equation}\label{eq:weak-escape}
 \E(1-3b/2)^{K_U}=\Psi_U(b/2)\le
 \exp\!\left[-c\,\frac{b^2\capacity(U)}{1+b\capacity(U)^\gamma}\right].
\end{equation}
For each integer $k\ge1$,
\[
 \PP(K_U<k)\le
 \exp\!\left[Cbk-c\,\frac{b^2\capacity(U)}{1+b\capacity(U)^\gamma}\right].
\]
```
-/
def paperLemWeakEscape : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ (armMax c_cube absorbCoeff : ℝ)
      (cut : Cutoffs d R armMax c_cube absorbCoeff),
      ∀ D : Finset (Site d), ∀ b : ℝ, 0 < b → b ≤ cut.b_max →
        ∀ U : Finset (Site d), U.Nonempty → U ⊆ D →
          let Ψ := weakEscapeFailure R D U b
          let denom := 1 + b * Cap U ^ capExponent d
          let rate := b ^ (2 : ℕ) * Cap U / denom
          (∀ s : ℝ, 0 < s → s < b / 2 → ∃ slope : ℝ, HasDerivAt Ψ slope s ∧
            c * (b * Cap U / denom) * Ψ s ≤ -slope) ∧
          ((∫ ω, (1 - 3 * b / 2) ^ deletedTargetEdgeCount ω U b ∂weakExitLaw R D) =
            Ψ (b / 2)) ∧
          Ψ (b / 2) ≤ Real.exp (-c * rate) ∧
          (∀ m : ℕ, 1 ≤ m → fewDeletedEdgesProb R D U b m
            ≤ Real.exp (C * b * (m : ℝ) - c * rate))

def retainedPrefix (ω : WeakExitWgt R D) (o : D) (n : ℕ) : Prop :=
  ∀ j < n, ∃ z ∈ D, weakPrimAt ω o j = some z

/-- The seed is counted as the first vertex. Used on retained prefixes. -/
def prefixSites (ω : WeakExitWgt R D) (o : D) (n : ℕ) : Finset (Site d) :=
  weakPrimVisited ω o (n - 1)

def prefixTargetEdgeCount (ω : WeakExitWgt R D) (o : D) (b : ℝ) (n : ℕ) : ℕ :=
  (edgesBetween R (prefixSites ω o n : Set (Site d)) (S_b ω (b / 2))).ncard

/-- `lem:target-many-edges` (paper lines 1673–1679).

```latex
For each integer $k\ge1$,
\[
 \PP\big(X_b(D)\ge n,\ J_n\ge k\big)\le
               \left(\frac{1-\bar p}{1-q}\right)^k.
\]
```
-/
def paperLemTargetManyEdges : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∀ (armMax c_cube absorbCoeff : ℝ) (cut : Cutoffs d R armMax c_cube absorbCoeff),
      ∀ D : Finset (Site d), ∀ (o : D), ∀ b : ℝ, 0 < b → b ≤ cut.b_max →
        ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
          let q := (spreadPc d R : ℝ) + b / 2
          let pBar := (spreadPc d R : ℝ) + b
          (weakExitLaw R D).real {ω | n ≤ X_b ω o b ∧ m ≤ prefixTargetEdgeCount ω o b n}
            ≤ ((1 - pBar) / (1 - q)) ^ m

/-- `lem:target-few-edges` (paper lines 1703–1710).

```latex
For a deterministic nonempty $U\subseteq D$ write $\psi_k(U)=\PP(K_U<k)$.
For each integer $k\ge1$,
\[
 \PP\big(X_b(D)\ge n,\ J_n<k\big)
 \le \E\big[\one_{\mathcal R_n}\psi_k(U_n)\big].
\]
```
-/
def paperLemTargetFewEdges : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∀ (armMax c_cube absorbCoeff : ℝ) (cut : Cutoffs d R armMax c_cube absorbCoeff),
      ∀ D : Finset (Site d), ∀ (o : D), ∀ b : ℝ, 0 < b → b ≤ cut.b_max →
        ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
          (weakExitLaw R D).real {ω | n ≤ X_b ω o b ∧ prefixTargetEdgeCount ω o b n < m}
            ≤ ∫ ω, (if retainedPrefix ω o n then
                fewDeletedEdgesProb R D (prefixSites ω o n) b m else 0) ∂weakExitLaw R D

/-- `prop:prefix-transfer` (paper lines 1736–1743).

```latex
For every integer $n\ge1$, $M>0$ and $0<b\le b_{\max}$,
\begin{equation}\label{eq:transfer}
 \PP(X_b(D)\ge n)\le
 C\exp\!\left[-c\min\{b^2M,bM^\kappa\}\right]
 +\PP(\mathcal R_n,\ \capacity(U_n)<M).
\end{equation}
```
-/
def paperPropPrefixTransfer : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ (armMax c_cube absorbCoeff : ℝ)
      (cut : Cutoffs d R armMax c_cube absorbCoeff),
      ∀ D : Finset (Site d), ∀ (o : D), ∀ b : ℝ, 0 < b → b ≤ cut.b_max →
        ∀ (n : ℕ) (M : ℝ), 1 ≤ n → 0 < M →
          let κ := 1 - capExponent d
          (weakExitLaw R D).real {ω | n ≤ X_b ω o b} ≤
            C * Real.exp (-c * min (b ^ (2 : ℕ) * M) (b * M ^ κ)) +
            (weakExitLaw R D).real {ω | retainedPrefix ω o n ∧ Cap (prefixSites ω o n) < M}

end MSF.Highdim

end
