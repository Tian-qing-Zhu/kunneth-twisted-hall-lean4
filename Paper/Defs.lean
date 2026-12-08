import Mathlib

/-!
# Foundational Definitions: Preprojective Stacks, Graded Windows, Jordan Strata & Twisted Hall Algebra

FROZEN FILE (locked at Gate 3 Sign-Off).
Formalizes all 6 numbered `Definition` environments (`2.1`, `2.2`, `2.3`, `3.1`, `3.5`, `4.1`),
supporting quiver/weight/partition/bicharacter combinatorics, and the ambient stack & connective
`K`-theory interface `TwistedPreprojectivePackage` for:

> **Yehao Zhou and Tianqing Zhu**, *"The Künneth formula for preprojective stacks and
> integral slope factorization for the twisted Hall product"* (November 23, 2026).
-/

open scoped BigOperators

namespace Paper.Defs

/-! ## 1. Finite Multi-Quivers, Dimension Vectors, Forms & Orientation Shift (§1, §4.1–4.2) -/

/-- Finite quiver `Q = (I, E)` permitting self-loops (`src e = tgt e`) and multiple parallel arrows (§1, L121). -/
structure FiniteMultiQuiver where
  V : Type
  E : Type
  src : E → V
  tgt : E → V
  instFintypeV : Fintype V
  instDecidableEqV : DecidableEq V
  instFintypeE : Fintype E
  instDecidableEqE : DecidableEq E

attribute [instance] FiniteMultiQuiver.instFintypeV
attribute [instance] FiniteMultiQuiver.instDecidableEqV
attribute [instance] FiniteMultiQuiver.instFintypeE
attribute [instance] FiniteMultiQuiver.instDecidableEqE

/-- Dimension vector `v ∈ ℕ^I` (§1, L122). -/
abbrev DimVec (Q : FiniteMultiQuiver) : Type := Q.V → ℕ

/-- Total dimension `|v| = ∑_{i ∈ I} v_i`. -/
def DimVec.totalDim {Q : FiniteMultiQuiver} (v : DimVec Q) : ℕ :=
  ∑ i : Q.V, v i

/-- Coercion of `v : Q.V → ℕ` to `Q.V → ℝ`. -/
def DimVec.toReal {Q : FiniteMultiQuiver} (v : DimVec Q) : Q.V → ℝ :=
  fun i => (v i : ℝ)

/-- Coordinatewise partial order `0 ≤ k ≤ v` on `ℕ^I` (§4.1, L1598). -/
def dimLe {Q : FiniteMultiQuiver} (k v : DimVec Q) : Prop :=
  ∀ i : Q.V, k i ≤ v i

/-- Explicit `ℝ`-difference `v - k : I → ℝ`, avoiding `ℕ` saturating-subtraction truncation. -/
def dimSub {Q : FiniteMultiQuiver} (v k : DimVec Q) : Q.V → ℝ :=
  fun i => (v i : ℝ) - (k i : ℝ)

/-- Adjacency matrix entry `A_{ij} = #{e ∈ E : i → j}` (§4.1, L1581). -/
def FiniteMultiQuiver.adjCount (Q : FiniteMultiQuiver) (i j : Q.V) : ℕ :=
  (Finset.univ.filter fun e : Q.E => Q.src e = i ∧ Q.tgt e = j).card

/-- Standard dot product `a · b = ∑_{i ∈ I} a_i b_i` on `ℝ^I` (§4.1, L1583). -/
def dotI {Q : FiniteMultiQuiver} (a b : Q.V → ℝ) : ℝ :=
  ∑ i : Q.V, a i * b i

/-- Arrow bilinear form `(a, b)_Q = ∑_{i, j ∈ I} A_{ij} a_i b_j` on `ℝ^I` (§4.1, L1585). -/
def arrowForm {Q : FiniteMultiQuiver} (a b : Q.V → ℝ) : ℝ :=
  ∑ i : Q.V, ∑ j : Q.V, (Q.adjCount i j : ℝ) * a i * b j

/-- Orientation shift `δ(v)_i = (1/2) ∑_{j ∈ I} (A_{ij} - A_{ji}) v_j` in `ℝ^I` (§1.2 & §4.2, eq. 26). -/
noncomputable def orientationShift (Q : FiniteMultiQuiver) (v : DimVec Q) : Q.V → ℝ :=
  fun i => (1 / (2 : ℝ)) * ∑ j : Q.V, ((Q.adjCount i j : ℝ) - (Q.adjCount j i : ℝ)) * (v j : ℝ)

/-! ## 2. Preprojective Moment Map, Twisted Determinant Line & Canonical Cubic Potential (§2.1–2.2) -/

/-- Vertex-block rank `r(v_1, v_2) = rk U = ∑_{i ∈ I} v_{2, i} v_{1, i}` in `L_{v_1, v_2}^{int}` (eq. 4, L402–407). -/
def twistedVertexHomRank {Q : FiniteMultiQuiver} (v1 v2 : DimVec Q) : ℕ :=
  ∑ i : Q.V, v2 i * v1 i

/-- Arrow-block rank `s(v_1, v_2) = rk B = ∑_{e: i → j} v_{2, i} v_{1, j}` in `L_{v_1, v_2}^{int}` (eq. 4, L404–407). -/
def twistedArrowHomRank {Q : FiniteMultiQuiver} (v1 v2 : DimVec Q) : ℕ :=
  ∑ e : Q.E, v2 (Q.src e) * v1 (Q.tgt e)

/-- Cohomological shift `r - s ∈ ℤ` of the twisted determinant line `L_{v_1, v_2}^{int} = det(U) ⊗ det(B)⁻¹[r - s]` (eq. 4). -/
def twistedDetShift {Q : FiniteMultiQuiver} (v1 v2 : DimVec Q) : ℤ :=
  (twistedVertexHomRank v1 v2 : ℤ) - (twistedArrowHomRank v1 v2 : ℤ)

/-- [Paper Definition 2.1 (`def:preproj`, L365–L372, eqs. 2–4)]
    Doubled quiver representation data `(X_e, Y_{e*})_{e ∈ E}` over a commutative ring `R`,
    equipped with the preprojective moment map `μ_v(X, Y)_i = ∑_{t(e)=i} X_e Y_{e*} - ∑_{s(e)=i} Y_{e*} X_e`,
    coefficient torus scaling `(q, (t_e)) · (X_e, Y_{e*}) = (t_e⁻¹ X_e, t_e q⁻¹ Y_{e*})`,
    and the derived moment-fibre locus `μ_v = 0` defining `Y_v^{Q̄} = [(Rep_{Q̄}(v) ×^R_{g_v^*} {0})/G_v]`. -/
structure Defn21DerivedPreprojectiveStack (Q : FiniteMultiQuiver) (v : DimVec Q) (R : Type) [CommRing R] where
  X : (e : Q.E) → Matrix (Fin (v (Q.tgt e))) (Fin (v (Q.src e))) R
  Y : (e : Q.E) → Matrix (Fin (v (Q.src e))) (Fin (v (Q.tgt e))) R

/-- Moment map component `μ_v(X, Y)_i ∈ gl(v_i, R)` (L360–L362). -/
def Defn21DerivedPreprojectiveStack.momentAt {Q : FiniteMultiQuiver} {v : DimVec Q} {R : Type} [CommRing R]
    (rep : Defn21DerivedPreprojectiveStack Q v R) (i : Q.V) : Matrix (Fin (v i)) (Fin (v i)) R :=
  (∑ e : {e : Q.E // Q.tgt e = i},
    Eq.rec (motive := fun w _ => Matrix (Fin (v w)) (Fin (v w)) R) (rep.X e.1 * rep.Y e.1) e.2) -
  (∑ e : {e : Q.E // Q.src e = i},
    Eq.rec (motive := fun w _ => Matrix (Fin (v w)) (Fin (v w)) R) (rep.Y e.1 * rep.X e.1) e.2)

/-- [Paper Definition 2.2 (`def:potential`, L446–L454)]
    Tripled quiver representation `(X_e, Y_{e*}, ω_i)` adjoining endomorphism loops `ω_i ∈ gl(v_i, R)`
    to `Defn21DerivedPreprojectiveStack`, with canonical cubic potential trace
    `f_W = Tr W = ∑_{e ∈ E} (Tr(ω_{t(e)} X_e Y_{e*}) - Tr(ω_{s(e)} Y_{e*} X_e))`. -/
structure Defn22CanonicalCubicPotential (Q : FiniteMultiQuiver) (v : DimVec Q) (R : Type) [CommRing R]
    extends Defn21DerivedPreprojectiveStack Q v R where
  omega : (i : Q.V) → Matrix (Fin (v i)) (Fin (v i)) R

/-- Canonical cubic potential trace `f_W = Tr W` (Definition 2.2, L452 & §3.3, L877–L878). -/
def Defn22CanonicalCubicPotential.traceW {Q : FiniteMultiQuiver} {v : DimVec Q} {R : Type} [CommRing R]
    (rep : Defn22CanonicalCubicPotential Q v R) : R :=
  ∑ e : Q.E,
    (Matrix.trace (rep.omega (Q.tgt e) * rep.X e * rep.Y e) -
     Matrix.trace (rep.omega (Q.src e) * rep.Y e * rep.X e))

/-! ## 3. Gauge Weights, Cocharacters & Quasi-BPS Windows (§2.3 & §4.1–4.3) -/

/-- Gauge weight / cocharacter index set `Ω(v) = Σ_{i : Q.V} Fin (v i)` (§2.3, L533 & §4.2, L1699). -/
abbrev GaugeIndex (Q : FiniteMultiQuiver) (v : DimVec Q) : Type :=
  Σ i : Q.V, Fin (v i)

/-- Integral weight lattice `M(v) ≃ ℤ^{Ω(v)}` (§2.3, L534). -/
abbrev WeightLattice (Q : FiniteMultiQuiver) (v : DimVec Q) : Type :=
  GaugeIndex Q v → ℤ

/-- Real weight space `M(v)_ℝ ≃ ℝ^{Ω(v)}` (§2.3 & §4.3). -/
abbrev RealWeight (Q : FiniteMultiQuiver) (v : DimVec Q) : Type :=
  GaugeIndex Q v → ℝ

/-- Real cocharacter space `N(v)_ℝ ≃ ℝ^{Ω(v)}` (§2.3 & §4.3). -/
abbrev RealCochar (Q : FiniteMultiQuiver) (v : DimVec Q) : Type :=
  GaugeIndex Q v → ℝ

/-- Canonical pairing `⟨λ, χ⟩ = ∑_{(i, a) ∈ Ω(v)} λ_{ia} χ_{ia}` (§2.3, L534). -/
def weightPairing {Q : FiniteMultiQuiver} {v : DimVec Q}
    (lam : RealCochar Q v) (chi : RealWeight Q v) : ℝ :=
  ∑ idx : GaugeIndex Q v, lam idx * chi idx

/-- Dominant weight: nondecreasing coordinates at every vertex `i ∈ I` (§2.3, L535). -/
def IsDominantWeight {Q : FiniteMultiQuiver} {v : DimVec Q} (w : RealWeight Q v) : Prop :=
  ∀ (i : Q.V) (a b : Fin (v i)), a ≤ b → w ⟨i, a⟩ ≤ w ⟨i, b⟩

/-- Antidominant cocharacter: nonincreasing coordinates at every vertex `i ∈ I` (§2.3, L536). -/
def IsAntidominant {Q : FiniteMultiQuiver} {v : DimVec Q} (lam : RealCochar Q v) : Prop :=
  ∀ (i : Q.V) (a b : Fin (v i)), a ≤ b → lam ⟨i, b⟩ ≤ lam ⟨i, a⟩

/-- Levi-dominant weight with respect to `G_v^λ`: nondecreasing on equal-`λ` blocks (§4.3, L1945). -/
def IsLeviDominant {Q : FiniteMultiQuiver} {v : DimVec Q}
    (lam : RealCochar Q v) (w : RealWeight Q v) : Prop :=
  ∀ (i : Q.V) (a b : Fin (v i)), a ≤ b → lam ⟨i, a⟩ = lam ⟨i, b⟩ → w ⟨i, a⟩ ≤ w ⟨i, b⟩

/-- Tripled-quiver window width `n_λ = ∑_{e: i → j} ∑_{a=1}^{v_i} ∑_{b=1}^{v_j} |λ_{ia} - λ_{jb}|`
    after loop-adjoint cancellation (eq. 9 & L1704). -/
def tripledWindowWidth (Q : FiniteMultiQuiver) (v : DimVec Q) (lam : RealCochar Q v) : ℝ :=
  ∑ e : Q.E, ∑ a : Fin (v (Q.src e)), ∑ b : Fin (v (Q.tgt e)),
    |lam ⟨Q.src e, a⟩ - lam ⟨Q.tgt e, b⟩|

/-- Weyl-invariant repetition `m_v ∈ M(v)_ℝ^{W_v}` of a vertex vector `m ∈ ℝ^I` (§4.2, L1680–L1682). -/
def vertexToRealWeight {Q : FiniteMultiQuiver} {v : DimVec Q} (m : Q.V → ℝ) : RealWeight Q v :=
  fun idx => m idx.1

/-- Indicator cocharacter `λ_S` equal to `1` on `S ⊆ Ω(v)` and `0` outside `S` (§4.2, L1700). -/
def indicatorCochar {Q : FiniteMultiQuiver} {v : DimVec Q}
    (S : Finset (GaugeIndex Q v)) : RealCochar Q v :=
  fun idx => if idx ∈ S then 1 else 0

/-- Vertex cardinality vector `k_i = #{a : (i, a) ∈ S}` of a subset `S ⊆ Ω(v)` (§4.2, L1706). -/
def subsetDimVec {Q : FiniteMultiQuiver} {v : DimVec Q}
    (S : Finset (GaugeIndex Q v)) : DimVec Q :=
  fun i => (Finset.univ.filter fun a : Fin (v i) => (⟨i, a⟩ : GaugeIndex Q v) ∈ S).card

/-- Leading prefix cocharacter `λ_k` with entries `(1^{k_i}, 0^{v_i - k_i})` at vertex `i` (§4.1, L1598). -/
def prefixCochar {Q : FiniteMultiQuiver} {v : DimVec Q} (k : DimVec Q) : RealCochar Q v :=
  fun idx => if idx.2.val < k idx.1 then 1 else 0

/-- [Paper Definition 2.3 (`def:quasi-bps`, L563–L584, eq. 10)]
    Smooth window `M(v; δ)` and quasi-BPS category `S(v; δ) = MF_T^{gr}(M(v; δ), f_W)` centred at
    `δ ∈ M(v)_ℝ^{W_v}`, characterized by the all-weight condition `-(1/2) n_λ ≤ ⟨λ, γ - δ⟩ ≤ (1/2) n_λ`
    for every real/integral cocharacter `λ` (`[PT25, Lemma 2.10]`, eq. 10). -/
def Defn23QuasiBPSWindow (Q : FiniteMultiQuiver) (v : DimVec Q)
    (delta : RealWeight Q v) (gamma : RealWeight Q v) : Prop :=
  ∀ lam : RealCochar Q v,
    -(1 / (2 : ℝ)) * tripledWindowWidth Q v lam ≤ weightPairing lam (fun idx => gamma idx - delta idx) ∧
    weightPairing lam (fun idx => gamma idx - delta idx) ≤ (1 / (2 : ℝ)) * tripledWindowWidth Q v lam

/-! ## 4. Universal Spectrum Künneth Property & Refined Jordan Data (§3.1, §3.4–3.6) -/

/-- [Paper Definition 3.1 (`def:test-stack`, L776–L805, eq. 12)]
    Universal spectrum Künneth interface over `BT`: given `BT`-stacks, test quotient stacks `W = [W/G']`,
    and an external-product equivalence predicate `kappaEquiv M W` representing invertibility of
    `κ_{M, W} : K(M) ⊗^L_{A_T} K_T(W) → K(M ×_{BT} [W/T])`, `M` satisfies the universal spectrum Künneth
    property iff `kappaEquiv M W` holds for every test stack `W`. -/
def Defn31UniversalSpectrumKunneth {BTStack TestStack : Type}
    (kappaEquiv : BTStack → TestStack → Prop) (M : BTStack) : Prop :=
  ∀ W : TestStack, kappaEquiv M W

/-- Partition encoded as a list of positive block sizes (empty list `[]` represents the empty partition of `0`). -/
structure YoungPartition where
  parts : List ℕ
  pos_parts : ∀ p ∈ parts, 0 < p

/-- Total size `|λ| = ∑_{p ∈ λ} p` of a partition. -/
def YoungPartition.size (lam : YoungPartition) : ℕ :=
  lam.parts.sum

/-- Pairwise minimum sum `∑_{a, b ≥ 1} min(λ_a, ν_b)` for two partitions (`Lemma 3.8`, L1138). -/
def jordanPairMinSum (lam nu : YoungPartition) : ℕ :=
  ∑ p ∈ Finset.range lam.parts.length,
    ∑ q ∈ Finset.range nu.parts.length,
      min (lam.parts.getD p 0) (nu.parts.getD q 0)

/-- [Paper Definition 3.5 (`def:refined-jordan`, L962–L978, eq. 16)]
    Refined Jordan datum `τ = (λ^{(i, r)})_{i ∈ I, r ∈ Fin K}` for `v ∈ ℕ^I`:
    individual partitions `λ^{(i, r)}` may be empty, `∑_{r=1}^K |λ^{(i, r)}| = v_i` for every `i ∈ I`,
    and every column `r` has at least one nonempty partition (`K = 0` uniquely when `v = 0`). -/
structure Defn35RefinedJordanDatum (Q : FiniteMultiQuiver) (v : DimVec Q) where
  K : ℕ
  blocks : Q.V → Fin K → YoungPartition
  row_sum : ∀ i : Q.V, (∑ r : Fin K, (blocks i r).size) = v i
  col_nonempty : ∀ r : Fin K, ∃ i : Q.V, 0 < (blocks i r).size

/-- Total column multiplicity `M_r = ∑_{i ∈ I} |λ^{(i, r)}| ≥ 1` (`Proposition 3.11`, L1282). -/
def Defn35RefinedJordanDatum.colSize {Q : FiniteMultiQuiver} {v : DimVec Q}
    (tau : Defn35RefinedJordanDatum Q v) (r : Fin tau.K) : ℕ :=
  ∑ i : Q.V, (tau.blocks i r).size

/-- Incidence vector-bundle fibre rank `∑_{e ∈ E} ∑_{r=1}^K ∑_{a, b ≥ 1} min(λ_a^{(s(e), r)}, λ_b^{(t(e), r)})` (`Lemma 3.9`). -/
def incidenceFibreRank {Q : FiniteMultiQuiver} {v : DimVec Q}
    (tau : Defn35RefinedJordanDatum Q v) : ℕ :=
  ∑ e : Q.E, ∑ r : Fin tau.K,
    jordanPairMinSum (tau.blocks (Q.src e) r) (tau.blocks (Q.tgt e) r)

/-! ## 5. Slope Windows, Catty-Corner Curves, Energy & Twisted Shuffle Bicharacter (§4) -/

/-- [Paper Definition 4.1 (`def:slope-window`, L1601–L1625, eq. 22)]
    Slope window weight condition `W(v; m)` for `m ∈ ℝ^I`:
    for every subset indicator cocharacter `λ_S` with vertex cardinalities `k_i = #{a : (i, a) ∈ S}` (`0 ≤ k ≤ v`),
    `m · k - (v - k, k)_Q ≤ ⟨λ_S, χ⟩ ≤ m · k + (k, v - k)_Q` (Weyl-symmetric form of eq. 22, cf. L1713–L1719). -/
def Defn41SlopeWindow (Q : FiniteMultiQuiver) (v : DimVec Q) (m : Q.V → ℝ)
    (chi : RealWeight Q v) : Prop :=
  ∀ S : Finset (GaugeIndex Q v),
    dotI m (subsetDimVec S).toReal - arrowForm (dimSub v (subsetDimVec S)) (subsetDimVec S).toReal ≤
      weightPairing (indicatorCochar S) chi ∧
    weightPairing (indicatorCochar S) chi ≤
      dotI m (subsetDimVec S).toReal + arrowForm (subsetDimVec S).toReal (dimSub v (subsetDimVec S))

/-- Shuffle polynomial slope bound `P_{m, v}` (`§4.1`, eq. 25, L1648–L1654):
    total degree `d = m · v ∈ ℤ` and `deg_k F ≤ m · k + (k, v - k)_Q` for all `0 ≤ k ≤ v`. -/
def ObeysShuffleSlopeBound (Q : FiniteMultiQuiver) (m : Q.V → ℝ) (v : DimVec Q)
    (totalDeg : ℤ) (degFn : DimVec Q → ℝ) : Prop :=
  dotI m v.toReal = (totalDeg : ℝ) ∧
  ∀ k : DimVec Q, dimLe k v →
    degFn k ≤ dotI m k.toReal + arrowForm k.toReal (dimSub v k)

/-- Continuous catty-corner curve `μ : ℝ → ℝ^I`: coordinatewise continuous, strictly increasing,
    and coercive `lim_{t → ±∞} μ_i(t) = ±∞` (§1.2 & §4.3, eq. 31). -/
structure IsCattyCornerCurve (Q : FiniteMultiQuiver) (mu : ℝ → Q.V → ℝ) : Prop where
  continuous_coord : ∀ i : Q.V, Continuous (fun t => mu t i)
  strictMono_coord : ∀ i : Q.V, StrictMono (fun t => mu t i)
  tendsto_atTop : ∀ i : Q.V, Filter.Tendsto (fun t => mu t i) Filter.atTop Filter.atTop
  tendsto_atBot : ∀ i : Q.V, Filter.Tendsto (fun t => mu t i) Filter.atBot Filter.atBot

/-- Single-block catty-corner energy `∑_{i ∈ I} v_i (t μ_i(t) - ∫_0^t μ_i(s) ds)` using signed `intervalIntegral` (eq. 38). -/
noncomputable def cattyCornerBlockEnergy (Q : FiniteMultiQuiver) (mu : ℝ → Q.V → ℝ)
    (v : DimVec Q) (t : ℝ) : ℝ :=
  ∑ i : Q.V, (v i : ℝ) * (t * mu t i - ∫ s in (0 : ℝ)..t, mu s i)

/-- Multi-block catty-corner filtration energy `E(v_•, t_•) = ∑_j ∑_i v_{j, i} (t_j μ_i(t_j) - ∫_0^{t_j} μ_i(s) ds)`
    (`Theorem 1.4` & `Theorem 4.12`, L285–L286, L2143–L2144). -/
noncomputable def cattyCornerEnergy (Q : FiniteMultiQuiver) (mu : ℝ → Q.V → ℝ)
    {k : ℕ} (vs : Fin k → DimVec Q) (ts : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, cattyCornerBlockEnergy Q mu (vs j) (ts j)

/-- Explicit unit bicharacter `C(u, v) = q^{u · v} ∏_{e: i → j} (t_e^{u_i v_j} q^{u_j v_i}) ∈ Rˣ`
    comparing twisted Hall multiplication `*_{int}` with Neguț's shuffle product `⋆` (`Lemma 4.15`, eq. 45). -/
def bicharacterUnit {Q : FiniteMultiQuiver} {R : Type} [CommRing R]
    (q : Rˣ) (t : Q.E → Rˣ) (u v : DimVec Q) : Rˣ :=
  q ^ (∑ i : Q.V, (u i : ℤ) * (v i : ℤ)) *
    ∏ e : Q.E,
      ((t e) ^ ((u (Q.src e) : ℤ) * (v (Q.tgt e) : ℤ)) *
       q ^ ((u (Q.tgt e) : ℤ) * (v (Q.src e) : ℤ)))

/-! ## 6. Ambient Stack, Connective `K`-Theory & Twisted Hall Algebra Interface -/

/-- Ambient strongly-typed geometric & `K`-theoretic interface over a finite multi-quiver `Q = (I, E)`,
    packaging `BT`-stacks, connective `A_T`-module spectra, `R(T)`-linear Grothendieck groups,
    derived preprojective stacks `Y_v`, classical incidence stacks `Z_v^{Q^l}`, quasi-BPS / slope windows,
    and the twisted preprojective `K`-theoretic Hall algebra `A_Q^{+,twist}` (with zero bare axioms). -/
structure TwistedPreprojectivePackage (Q : FiniteMultiQuiver) where
  /-- Representation ring `R(T) = ℤ[q^{±1}, t_e^{±1} | e ∈ E]`. -/
  RT : Type
  instCommRingRT : CommRing RT
  qUnit : @Units RT instCommRingRT.toCommSemiring.toCommMonoid.toMonoid
  tUnit : Q.E → @Units RT instCommRingRT.toCommSemiring.toCommMonoid.toMonoid
  /-- Fraction field `𝔽 = Frac R(T)` (§4.5.1, L2381). -/
  FracRT : Type
  instFieldFracRT : Field FracRT
  instAlgebraRTFrac : @Algebra RT FracRT instCommRingRT.toCommSemiring instFieldFracRT.toCommRing.toSemiring
  /-- Quotient stacks over `BT` and test stacks `W = [W/G']` (§3.1). -/
  BTStack : Type
  TestStack : Type
  testToBT : TestStack → BTStack
  prodTest : TestStack → TestStack → TestStack
  unitTest : TestStack
  /-- Universal spectrum Künneth equivalence predicate `κ_{M, W}` (§3.1, eq. 12). -/
  kappaEquiv : BTStack → TestStack → Prop
  /-- Derived preprojective stack `Y_v^{Q̄}` and classical incidence stack `Z_v^{Q^l}` (§2.1, §3.3). -/
  preprojStack : DimVec Q → BTStack
  incidenceStack : DimVec Q → BTStack
  incidenceAsTest : DimVec Q → TestStack
  incidenceStratum : ∀ (v : DimVec Q), Defn35RefinedJordanDatum Q v → BTStack
  confQuotStack : ∀ (v : DimVec Q), Defn35RefinedJordanDatum Q v → BTStack
  /-- Grothendieck group `K_T(Y_v^{Q̄})` and `K_0`-level external Künneth isomorphism predicate. -/
  k0PreprojIso : ∀ {k : ℕ}, (Fin k → DimVec Q) → Prop
  k0IncidenceIso : ∀ {k : ℕ}, (Fin k → DimVec Q) → Prop
  /-- Twisted preprojective Hall algebra `A_Q^{+,twist}` and window submodules `B_m^{win}` (§2.1, §4.1). -/
  TwistedHallAlg : Type
  instRingTwistedHall : Ring TwistedHallAlg
  instAlgebraTwistedHall : @Algebra RT TwistedHallAlg instCommRingRT.toCommSemiring instRingTwistedHall.toSemiring
  windowSubmodule : (Q.V → ℝ) →
    @Submodule RT TwistedHallAlg _ _
      (@Algebra.toModule RT TwistedHallAlg
        instCommRingRT.toCommSemiring instRingTwistedHall.toSemiring instAlgebraTwistedHall)

attribute [instance] TwistedPreprojectivePackage.instCommRingRT
attribute [instance] TwistedPreprojectivePackage.instFieldFracRT
attribute [instance] TwistedPreprojectivePackage.instAlgebraRTFrac
attribute [instance] TwistedPreprojectivePackage.instRingTwistedHall
attribute [instance] TwistedPreprojectivePackage.instAlgebraTwistedHall

end Paper.Defs
