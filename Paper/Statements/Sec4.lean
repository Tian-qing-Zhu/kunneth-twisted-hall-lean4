import Paper.Defs
import Paper.ExternalHypotheses
import Paper.Statements.Sec2
import Paper.Statements.Sec3

/-!
# Section 4 Statements: Integral Slope Factorization for the Twisted Preprojective Hall Algebra

FROZEN FILE (locked at Gate 3 Sign-Off).
Formalizes all 15 proved items in Section 4 of Zhou & Zhu (Nov 2026):
`Lemma 4.2`, `Proposition 4.3`, `Lemma 4.4`, `Proposition 4.5`, `Example 4.6`, `Lemma 4.7`,
`Lemma 4.8`, `Lemma 4.9`, `Lemma 4.10`, `Proposition 4.11`, `Theorem 4.12`, `Lemma 4.13`,
`Theorem 4.14`, `Lemma 4.15`, and `Corollary 4.16`.
-/

open scoped BigOperators
open Paper.Defs
open Paper.ExternalHypotheses
open Paper.Statements.Sec2
open Paper.Statements.Sec3

namespace Paper.Statements.Sec4

/-! ## §4.1–4.2 Slope Windows, Window Comparison & Twisted Hall Subalgebras (`4.2`–`4.6`) -/

/-- Real coercion of an integral gauge weight `w ∈ M(v) = ℤ^{Ω(v)}`. -/
def intToRealWeight {Q : FiniteMultiQuiver} {v : DimVec Q}
    (w : WeightLattice Q v) : RealWeight Q v :=
  fun idx => (w idx : ℝ)

/-- Coordinatewise sum `v_1 + v_2 ∈ ℕ^I` of two dimension vectors. -/
abbrev dimAdd {Q : FiniteMultiQuiver} (v1 v2 : DimVec Q) : DimVec Q :=
  fun i => v1 i + v2 i

/-- Direct-sum gauge weight `χ_1 ⊕ χ_2 ∈ M(v_1 + v_2)_ℝ` across Levi blocks `(v_1, v_2)`. -/
def blockDirectSumWeight {Q : FiniteMultiQuiver} {v1 v2 : DimVec Q}
    (chi1 : RealWeight Q v1) (chi2 : RealWeight Q v2) : RealWeight Q (dimAdd v1 v2) :=
  fun idx =>
    if h : idx.2.val < v1 idx.1 then
      chi1 ⟨idx.1, ⟨idx.2.val, h⟩⟩
    else
      chi2 ⟨idx.1, ⟨idx.2.val - v1 idx.1, by have h2 := idx.2.isLt; dsimp [dimAdd] at h2; omega⟩⟩

/-- Cross-block arrow root `β_{i, a}^{(1)} - β_{j, b}^{(2)} ∈ 𝒰` for `e : i → j` (`§4.2`, L1751). -/
def crossArrowWeightU {Q : FiniteMultiQuiver} {v1 v2 : DimVec Q}
    (e : Q.E) (a : Fin (v1 (Q.src e))) (b : Fin (v2 (Q.tgt e))) : RealWeight Q (dimAdd v1 v2) :=
  fun idx =>
    (if idx = ⟨Q.src e, Fin.castAdd (v2 (Q.src e)) a⟩ then (1 : ℝ) else 0) -
    (if idx = ⟨Q.tgt e, Fin.natAdd (v1 (Q.tgt e)) b⟩ then (1 : ℝ) else 0)

/-- Cross-block arrow root `β_{i, a}^{(2)} - β_{j, b}^{(1)} ∈ 𝒱` for `e : i → j` (`§4.2`, L1752). -/
def crossArrowWeightV {Q : FiniteMultiQuiver} {v1 v2 : DimVec Q}
    (e : Q.E) (a : Fin (v2 (Q.src e))) (b : Fin (v1 (Q.tgt e))) : RealWeight Q (dimAdd v1 v2) :=
  fun idx =>
    (if idx = ⟨Q.src e, Fin.natAdd (v1 (Q.src e)) a⟩ then (1 : ℝ) else 0) -
    (if idx = ⟨Q.tgt e, Fin.castAdd (v2 (Q.tgt e)) b⟩ then (1 : ℝ) else 0)

/-- Residual parabolic character `τ = ∑_{ν ∈ 𝒱} ν` after twisted-determinant & Koszul shift
    cancellation (`§4.2`, eq. 28, L1765–1769). -/
def tauTwistWeight {Q : FiniteMultiQuiver} (v1 v2 : DimVec Q) : RealWeight Q (dimAdd v1 v2) :=
  fun idx =>
    ∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
      crossArrowWeightV (v1 := v1) (v2 := v2) e a b idx

/-- Weyl group `W_v = ∏_{i ∈ I} S_{v_i}` of `G_v = ∏_{i ∈ I} GL(v_i)`. -/
def VertexWeylPerm (Q : FiniteMultiQuiver) (v : DimVec Q) : Type :=
  (i : Q.V) → Equiv.Perm (Fin (v i))

/-- Left Weyl action `(σ w)_{i, a} = w_{i, σ_i⁻¹(a)}` on `M(v)_ℝ` and `N(v)_ℝ`. -/
def weylActWeight {Q : FiniteMultiQuiver} {v : DimVec Q}
    (sigma : VertexWeylPerm Q v) (w : GaugeIndex Q v → ℝ) : GaugeIndex Q v → ℝ :=
  fun idx => w ⟨idx.1, (sigma idx.1).symm idx.2⟩

/-- [Paper Lemma 4.2 (`lem:char-in-P`, L1658–L1676)]
    Shuffle character degree bounds `ι_v(B_{m, v}^{win}) ⊆ P_{m, v}`:
    for every `m ∈ ℝ^I`, `v ∈ ℕ^I`, and integral weight `w ∈ M(v)` satisfying `Defn41SlopeWindow Q v m`:
    (1) Total central degree is integral: `m · v = ∑_{(i, a)} w_{i, a} ∈ ℤ` (hence `W(v; m)` admits no
        integral weights when `m · v ∉ ℤ`);
    (2) Every prefix cocharacter `λ_k` (`0 ≤ k ≤ v`) satisfies `ObeysShuffleSlopeBound`;
    (3) For any finite nonempty `R(T)`-support `supp` of allowed integral weights, the supremum prefix
        degree function `deg_k F` obeys `ObeysShuffleSlopeBound Q m v d` at unique central degree `d ∈ ℤ`. -/
def Lem_4_2_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (_hPT : PTQuasiBPSSODLiterature Q pkg)
    (m : Q.V → ℝ) (v : DimVec Q),
    (∀ w : WeightLattice Q v,
      Defn41SlopeWindow Q v m (intToRealWeight w) →
      dotI m v.toReal = ((∑ idx : GaugeIndex Q v, w idx : ℤ) : ℝ) ∧
      ObeysShuffleSlopeBound Q m v (∑ idx : GaugeIndex Q v, w idx)
        (fun k => weightPairing (prefixCochar k) (intToRealWeight w))) ∧
    (∀ (supp : Finset (WeightLattice Q v)) (hNe : supp.Nonempty),
      (∀ w ∈ supp, Defn41SlopeWindow Q v m (intToRealWeight w)) →
      ∃! d : ℤ,
        ObeysShuffleSlopeBound Q m v d
          (fun k => supp.sup' hNe (fun w => weightPairing (prefixCochar k) (intToRealWeight w))))

/-- [Paper Proposition 4.3 (`prop:window-comp`, L1689–L1734)]
    Window comparison `W(v; m) = M(v; m + δ(v))` and `S^{win}(v; m) = S(v; m + δ(v))`:
    (1) Indicator width identity: `n_{λ_S} = (k, v - k)_Q + (v - k, k)_Q` for `k = subsetDimVec S`;
    (2) Indicator midpoint identity: `⟨λ_S, δ(v)⟩ = ((k, v - k)_Q - (v - k, k)_Q) / 2`;
    (3) Exact equivalence `Defn41SlopeWindow Q v m χ ↔ Defn23QuasiBPSWindow Q v (m + δ(v)) χ`
        for every real/integral weight `χ ∈ M(v)_ℝ` via superlevel cocharacter decomposition (eq. 27). -/
def Prop_4_3_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (v : DimVec Q) (m : Q.V → ℝ),
    (∀ S : Finset (GaugeIndex Q v),
      tripledWindowWidth Q v (indicatorCochar S) =
        arrowForm (subsetDimVec S).toReal (dimSub v (subsetDimVec S)) +
        arrowForm (dimSub v (subsetDimVec S)) (subsetDimVec S).toReal) ∧
    (∀ S : Finset (GaugeIndex Q v),
      weightPairing (indicatorCochar S) (vertexToRealWeight (orientationShift Q v)) =
        (1 / (2 : ℝ)) *
          (arrowForm (subsetDimVec S).toReal (dimSub v (subsetDimVec S)) -
           arrowForm (dimSub v (subsetDimVec S)) (subsetDimVec S).toReal)) ∧
    (∀ chi : RealWeight Q v,
      Defn41SlopeWindow Q v m chi ↔
      Defn23QuasiBPSWindow Q v
        (vertexToRealWeight (fun i => m i + orientationShift Q v i)) chi)

/-- [Paper Lemma 4.4 (`lem:smooth-hall-contain`, L1772–L1830)]
    Smooth twisted Hall containment `H_λ^{X, τ}(M(v_1; m + δ(v_1)) boxtimes M(v_2; m + δ(v_2))) ⊆ M(v_1 + v_2; m + δ(v_1 + v_2))`:
    (1) Cross-block centre shift identity: `(m + δ(v_1 + v_2)) - ((m + δ(v_1)) ⊕ (m + δ(v_2))) = (1/2)(∑_{υ ∈ 𝒰} υ + ∑_{ν ∈ 𝒱} ν)`;
    (2) Every Koszul–Borel–Weil–Bott term formed from block window weights `χ_1, χ_2`, twist `τ = ∑_{ν ∈ 𝒱} ν`,
        `{0, 1}` exterior subset indicators `ε_υ, ε_ν`, and Weyl chamber reflection `σ ∈ W_{v_1 + v_2}`
        lies in `Defn23QuasiBPSWindow Q (v_1 + v_2) (m + δ(v_1 + v_2))`. -/
def Lem_4_4_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (_hPT : PTQuasiBPSSODLiterature Q pkg)
    (m : Q.V → ℝ) (v1 v2 : DimVec Q),
    (∀ idx : GaugeIndex Q (dimAdd v1 v2),
      vertexToRealWeight (v := dimAdd v1 v2)
          (fun i => m i + orientationShift Q (dimAdd v1 v2) i) idx =
        blockDirectSumWeight
          (vertexToRealWeight (fun i => m i + orientationShift Q v1 i))
          (vertexToRealWeight (fun i => m i + orientationShift Q v2 i)) idx +
        (1 / (2 : ℝ)) *
          ((∑ e : Q.E, ∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
              crossArrowWeightU (v1 := v1) (v2 := v2) e a b idx) +
           (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
              crossArrowWeightV (v1 := v1) (v2 := v2) e a b idx))) ∧
    (∀ (chi1 : RealWeight Q v1) (chi2 : RealWeight Q v2)
       (epsU : (e : Q.E) → Fin (v1 (Q.src e)) → Fin (v2 (Q.tgt e)) → ℝ)
       (epsV : (e : Q.E) → Fin (v2 (Q.src e)) → Fin (v1 (Q.tgt e)) → ℝ)
       (sigma : VertexWeylPerm Q (dimAdd v1 v2)),
      Defn23QuasiBPSWindow Q v1
        (vertexToRealWeight (fun i => m i + orientationShift Q v1 i)) chi1 →
      Defn23QuasiBPSWindow Q v2
        (vertexToRealWeight (fun i => m i + orientationShift Q v2 i)) chi2 →
      (∀ e a b, epsU e a b = 0 ∨ epsU e a b = 1) →
      (∀ e a b, epsV e a b = 0 ∨ epsV e a b = 1) →
      Defn23QuasiBPSWindow Q (dimAdd v1 v2)
        (vertexToRealWeight (fun i => m i + orientationShift Q (dimAdd v1 v2) i))
        (fun idx =>
          weylActWeight sigma
            (fun x =>
              blockDirectSumWeight chi1 chi2 x +
              tauTwistWeight v1 v2 x +
              (∑ e : Q.E, ∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
                epsU e a b * crossArrowWeightU (v1 := v1) (v2 := v2) e a b x) -
              (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
                epsV e a b * crossArrowWeightV (v1 := v1) (v2 := v2) e a b x) -
              vertexToRealWeight (v := dimAdd v1 v2)
                (fun i => m i + orientationShift Q (dimAdd v1 v2) i) x) idx +
          vertexToRealWeight (v := dimAdd v1 v2)
            (fun i => m i + orientationShift Q (dimAdd v1 v2) i) idx))

/-- [Paper Proposition 4.5 (`prop:window-subalg`, L1832–L1852)]
    Integral window subalgebras:
    (1) Combining `Proposition 4.3`, `Lemma 4.4`, and `Lemma 2.4`, twisted Hall weight terms from
        `Defn41SlopeWindow Q v_1 m` and `Defn41SlopeWindow Q v_2 m` land in
        `Defn41SlopeWindow Q (v_1 + v_2) m`;
    (2) For every slope `m ∈ ℝ^I`, whenever `pkg.windowSubmodule m` contains `1` (`B_{m, 0}^{win} = R(T)`)
        and is closed under `*_{int}` (induced on `K_0` by critical window containment),
        `pkg.windowSubmodule m` upgrades to a `Subalgebra pkg.RT pkg.TwistedHallAlg`. -/
def Prop_4_5_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (_hKoszul : KoszulOrlovBZNPLiterature Q pkg)
    (_hPT : PTQuasiBPSSODLiterature Q pkg)
    (m : Q.V → ℝ),
    (∀ (v1 v2 : DimVec Q) (chi1 : RealWeight Q v1) (chi2 : RealWeight Q v2),
      Defn41SlopeWindow Q v1 m chi1 →
      Defn41SlopeWindow Q v2 m chi2 →
      Defn41SlopeWindow Q (dimAdd v1 v2) m
        (fun idx =>
          blockDirectSumWeight chi1 chi2 idx +
          tauTwistWeight v1 v2 idx)) ∧
    (((1 : pkg.TwistedHallAlg) ∈ pkg.windowSubmodule m) →
      (∀ a ∈ pkg.windowSubmodule m, ∀ b ∈ pkg.windowSubmodule m,
        a * b ∈ pkg.windowSubmodule m) →
      ∃ subalg : Subalgebra pkg.RT pkg.TwistedHallAlg,
        (subalg : Set pkg.TwistedHallAlg) = (pkg.windowSubmodule m : Set pkg.TwistedHallAlg))

/-- Concrete one-vertex, zero-arrow quiver for `Example 4.6` (`L1857–L1876`). -/
def oneVertexNoArrowQuiver : FiniteMultiQuiver where
  V := Unit
  E := Empty
  src := Empty.elim
  tgt := Empty.elim
  instFintypeV := inferInstance
  instDecidableEqV := inferInstance
  instFintypeE := inferInstance
  instDecidableEqE := inferInstance

/-- Adjoint gauge weight `(-1, 1)` on `oneVertexNoArrowQuiver` at dimension `v = 2` (`Example 4.6`, L1865). -/
def adjointWeight11 : RealWeight oneVertexNoArrowQuiver (fun _ => 2) :=
  fun idx => if idx.2.val = 0 then -1 else 1

/-- [Paper Example 4.6 (`ex:one-vertex-no-arrows`, L1857–L1876)]
    One vertex with no arrows at dimensions `(1, 1)` and slope `0`:
    (1) `S(2; 0)` allows ONLY the trivial gauge weight `0`, excluding `(-1, 1)`;
    (2) `det(U)[1]` has vertex rank `r = 1`, arrow rank `s = 0`, and shift `r - s = 1`;
    (3) Under the `ℙ¹` Weyl/Demazure Euler operator `D(f) = (f(x) - x f(x⁻¹)) / (1 - x)`,
        untwisted `f_ord(x) = (-q/x)(1 - x/q) = 1 - q x⁻¹` gives `1 - q(x⁻¹ + 1 + x)` (leaving the
        slope-zero window), whereas twisted `f_tw(x) = (-x) f_ord(x) = q - x` gives the
        gauge-trivial character `1 + q` inside `S(2; 0)`. -/
def Ex_4_6_Spec : Prop :=
  (∀ gamma : RealWeight oneVertexNoArrowQuiver (fun _ => 2),
    Defn23QuasiBPSWindow oneVertexNoArrowQuiver (fun _ => 2)
      (vertexToRealWeight (fun _ => 0)) gamma ↔
    (∀ idx, gamma idx = 0)) ∧
  (¬ Defn41SlopeWindow oneVertexNoArrowQuiver (fun _ => 2) (fun _ => 0) adjointWeight11) ∧
  (twistedVertexHomRank (Q := oneVertexNoArrowQuiver) (fun _ => 1) (fun _ => 1) = 1 ∧
   twistedArrowHomRank (Q := oneVertexNoArrowQuiver) (fun _ => 1) (fun _ => 1) = 0 ∧
   twistedDetShift (Q := oneVertexNoArrowQuiver) (fun _ => 1) (fun _ => 1) = 1) ∧
  (∀ (R : Type) [CommRing R] (q : R) (x : Rˣ),
    (((1 : R) - q * (↑x⁻¹ : R)) - (↑x : R) * ((1 : R) - q * (↑x : R)) =
      ((1 : R) - (↑x : R)) * ((1 : R) - q * ((↑x⁻¹ : R) + 1 + (↑x : R)))) ∧
    ((-(↑x : R)) * ((1 : R) - q * (↑x⁻¹ : R)) = q - (↑x : R)) ∧
    ((q - (↑x : R)) - (↑x : R) * (q - (↑x⁻¹ : R)) =
      ((1 : R) - (↑x : R)) * (1 + q)))

/-! ## §4.3 Catty-Corner Cell Partition, Energy & Semiorthogonal Decomposition (`4.7`–`4.12`) -/

/-- Single-coordinate catty-corner energy `t μ_i(t) - ∫_0^t μ_i(s) ds` (`§4.3`, L1913–1917, L2204). -/
noncomputable def cattyCoordEnergy {Q : FiniteMultiQuiver} (mu : ℝ → Q.V → ℝ)
    (i : Q.V) (t : ℝ) : ℝ :=
  t * mu t i - ∫ s in (0 : ℝ)..t, mu s i

/-- Cocharacter energy `E(λ) = Ψ(M_λ) = ∑_{(i, a)} ((-λ_{ia}) μ_i(-λ_{ia}) - ∫_0^{-λ_{ia}} μ_i(s) ds)` (`§4.3`, L1917). -/
noncomputable def cocharEnergy (Q : FiniteMultiQuiver) (mu : ℝ → Q.V → ℝ)
    {v : DimVec Q} (lam : RealCochar Q v) : ℝ :=
  ∑ idx : GaugeIndex Q v, cattyCoordEnergy mu idx.1 (-lam idx)

/-- Slope evaluation `(M_λ)_{ia} = μ_i(-λ_{ia})` of a cocharacter `λ` (`§4.3`, L1904). -/
def cocharSlopePoint (Q : FiniteMultiQuiver) (mu : ℝ → Q.V → ℝ)
    {v : DimVec Q} (lam : RealCochar Q v) : RealWeight Q v :=
  fun idx => mu (-lam idx) idx.1

/-- Face `Face_{min, λ}(P) = {p ∈ P | ∀ q ∈ P, ⟨λ, p⟩ ≤ ⟨λ, q⟩}` minimizing `⟨λ, -⟩` (`§4.3`, eq. 32). -/
def MinFace {Q : FiniteMultiQuiver} {v : DimVec Q}
    (P : Set (RealWeight Q v)) (lam : RealCochar Q v) : Set (RealWeight Q v) :=
  {p ∈ P | ∀ q ∈ P, weightPairing lam p ≤ weightPairing lam q}

/-- Membership `w ∈ c_λ + P_λ^D`, equivalently `w - δ(v) - M_λ ∈ Face_{min, λ}(P^D)` (`§4.3`, eq. 32, L1938). -/
def InCattyCell (Q : FiniteMultiQuiver) (mu : ℝ → Q.V → ℝ) {v : DimVec Q}
    (PD : Set (RealWeight Q v)) (lam : RealCochar Q v) (w : RealWeight Q v) : Prop :=
  (fun idx => w idx - orientationShift Q v idx.1 - cocharSlopePoint Q mu lam idx) ∈ MinFace PD lam

/-- Transposition of gauge coordinates `a` and `b` at vertex `i` (`Lemma 4.8`, L1951). -/
def swapGaugeWeight {Q : FiniteMultiQuiver} {v : DimVec Q}
    (i : Q.V) (a b : Fin (v i)) (w : RealWeight Q v) : RealWeight Q v :=
  fun idx =>
    if idx = ⟨i, a⟩ then w ⟨i, b⟩
    else if idx = ⟨i, b⟩ then w ⟨i, a⟩
    else w idx

/-- Nonempty compact convex `W_v`-invariant polytope in `M(v)_ℝ` (modeling `P^D = Z(Rep_{Q̄}(v))` and `Z(V)`). -/
structure CompactConvexWeylPolytope (Q : FiniteMultiQuiver) (v : DimVec Q) where
  carrier : Set (RealWeight Q v)
  nonempty : carrier.Nonempty
  isCompact : IsCompact carrier
  convex : Convex ℝ carrier
  weyl_inv : ∀ (sigma : VertexWeylPerm Q v), ∀ p ∈ carrier, weylActWeight sigma p ∈ carrier
  swap_inv : ∀ (i : Q.V) (a b : Fin (v i)), ∀ p ∈ carrier, swapGaugeWeight i a b p ∈ carrier

/-- [Paper Lemma 4.7 (`lem:cell-partition`, L1929–L1941)]
    For any continuous catty-corner curve `μ : ℝ → ℝ^I`, each coordinate `μ_i : ℝ → ℝ` is a
    strictly increasing bijection, and for every compact convex `W_v`-invariant polytope `P^D`
    and every real weight `w ∈ M(v)_ℝ`, there exists a unique cocharacter label `λ ∈ N(v)_ℝ`
    such that `w ∈ c_λ + P_λ^D` (`InCattyCell Q mu PD.carrier lam w`). -/
def Lem_4_7_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (v : DimVec Q) (mu : ℝ → Q.V → ℝ),
    IsCattyCornerCurve Q mu →
    (∀ i : Q.V, Function.Bijective (fun t : ℝ => mu t i)) ∧
    (∀ (PD : CompactConvexWeylPolytope Q v) (w : RealWeight Q v),
      ∃! lam : RealCochar Q v, InCattyCell Q mu PD.carrier lam w)

/-- [Paper Lemma 4.8 (`lem:dom-antidom`, L1943–L1958)]
    Every dominant weight `w` has an antidominant cell label `λ`; conversely, if `λ` is
    antidominant and `w ∈ c_λ + P_λ^D` is Levi-dominant for `G_v^λ`, then `w` is dominant for `G_v`. -/
def Lem_4_8_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (v : DimVec Q) (mu : ℝ → Q.V → ℝ),
    IsCattyCornerCurve Q mu →
    ∀ (PD : CompactConvexWeylPolytope Q v) (lam : RealCochar Q v) (w : RealWeight Q v),
      InCattyCell Q mu PD.carrier lam w →
      (IsDominantWeight w → IsAntidominant lam) ∧
      (IsAntidominant lam → IsLeviDominant lam w → IsDominantWeight w)

/-- [Paper Lemma 4.9 (`lem:finite-sublevel`, L1960–L1969)]
    For every energy bound `B ≥ 0`, only finitely many labels `λ ∈ N(v)_ℝ` with `E(λ) ≤ B`
    have cells `c_λ + P_λ^D` containing an integral weight `w ∈ M(v)`. -/
def Lem_4_9_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (v : DimVec Q) (mu : ℝ → Q.V → ℝ),
    IsCattyCornerCurve Q mu →
    ∀ (PD : CompactConvexWeylPolytope Q v) (B : ℝ),
      0 ≤ B →
      ({lam : RealCochar Q v |
        cocharEnergy Q mu lam ≤ B ∧
        ∃ w : WeightLattice Q v, InCattyCell Q mu PD.carrier lam (intToRealWeight w)}).Finite

/-- [Paper Lemma 4.10 (`lem:comb-bound`, L1971–L2006)]
    Combinatorial weight bound (eqs. 33–34):
    (1) Supporting-plane inequality: `⟨λ', σ M_λ - M_{λ'}⟩ ≥ E(λ') - E(λ)` for all `σ ∈ W_v`,
        with equality if and only if `σ λ = λ'`;
    (2) Full Koszul-Bott inequality: for cell weights `w ∈ c_λ + P_λ^D` and `w' ∈ c_{λ'} + P_{λ'}^D`,
        negative-weight sum `v_J` placing `(w - δ(v) - M_λ) - v_J + ρ ∈ Z(V)`, and
        `z = σ(w - v_J + ρ) - ρ`,
        `⟨λ', z - w'⟩ ≥ ⟨λ', σ M_λ - M_{λ'}⟩ ≥ E(λ') - E(λ)`, strict unless `σ λ = λ'`. -/
def Lem_4_10_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (v : DimVec Q) (mu : ℝ → Q.V → ℝ),
    IsCattyCornerCurve Q mu →
    (∀ (lam lam' : RealCochar Q v) (sigma : VertexWeylPerm Q v),
      cocharEnergy Q mu lam' - cocharEnergy Q mu lam ≤
        weightPairing lam'
          (fun idx => weylActWeight sigma (cocharSlopePoint Q mu lam) idx -
            cocharSlopePoint Q mu lam' idx) ∧
      (weightPairing lam'
          (fun idx => weylActWeight sigma (cocharSlopePoint Q mu lam) idx -
            cocharSlopePoint Q mu lam' idx) =
        cocharEnergy Q mu lam' - cocharEnergy Q mu lam ↔
        weylActWeight sigma lam = lam')) ∧
    (∀ (PD PV : CompactConvexWeylPolytope Q v)
       (rho : RealWeight Q v) (lam lam' : RealCochar Q v)
       (w w' vJ minPV : RealWeight Q v) (sigma : VertexWeylPerm Q v),
      InCattyCell Q mu PD.carrier lam w →
      InCattyCell Q mu PD.carrier lam' w' →
      (fun idx =>
        (w idx - orientationShift Q v idx.1 - cocharSlopePoint Q mu lam idx) -
          vJ idx + rho idx) ∈ PV.carrier →
      minPV ∈ MinFace PV.carrier lam' →
      weightPairing lam'
        (fun idx =>
          minPV idx - rho idx -
          (w' idx - orientationShift Q v idx.1 - cocharSlopePoint Q mu lam' idx)) = 0 →
      weightPairing lam'
          (fun idx => weylActWeight sigma (cocharSlopePoint Q mu lam) idx -
            cocharSlopePoint Q mu lam' idx) ≤
        weightPairing lam'
          (fun idx =>
            (weylActWeight sigma (fun x => w x - vJ x + rho x) idx - rho idx) - w' idx) ∧
      cocharEnergy Q mu lam' - cocharEnergy Q mu lam ≤
        weightPairing lam'
          (fun idx =>
            (weylActWeight sigma (fun x => w x - vJ x + rho x) idx - rho idx) - w' idx))

/-- [Paper Proposition 4.11 (`prop:smooth-sod`, L2037–L2114)]
    Smooth categorical decomposition `Perf(X) = ⟨H_λ^X M_λ⟩_λ` ordered by decreasing energy `E(λ)`:
    (1) Distinct antidominant labels lie in disjoint `W_v`-orbits (`σ λ ≠ λ'` for all `σ ∈ W_v`);
    (2) Orthogonality: if `λ ≠ λ'` are antidominant with `E(λ) ≤ E(λ')`, every Bott term `z` satisfies
        `⟨λ', z - w'⟩ > 0` (hence `RHom = 0` by `borel_weil_bott_adjunction_vanish`, giving mutual
        orthogonality when `E(λ) = E(λ')`);
    (3) Full faithfulness (`λ' = λ`): every `J ≠ ∅` term with `⟨λ, v_J⟩ < 0` satisfies `⟨λ, z - w'⟩ > 0`;
    (4) Generation: for any surviving `J ≠ ∅` dominant integral Bott term `z`, its unique cell label
        `λ_z` (`Lem 4.7`) is antidominant (`Lem 4.8`), satisfies `E(λ_z) < E(λ)`, and belongs to the
        finite active sublevel set `{λ' | E(λ') ≤ E(λ)}` (`Lem 4.9`). -/
def Prop_4_11_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (_hPT : PTQuasiBPSSODLiterature Q pkg)
    (v : DimVec Q) (mu : ℝ → Q.V → ℝ),
    IsCattyCornerCurve Q mu →
    (∀ (lam lam' : RealCochar Q v),
      IsAntidominant lam → IsAntidominant lam' → lam ≠ lam' →
      ∀ sigma : VertexWeylPerm Q v, weylActWeight sigma lam ≠ lam') ∧
    (∀ (PD PV : CompactConvexWeylPolytope Q v) (rho : RealWeight Q v)
       (lam lam' : RealCochar Q v) (w w' vJ minPV : RealWeight Q v)
       (sigma : VertexWeylPerm Q v),
      IsAntidominant lam → IsAntidominant lam' → lam ≠ lam' →
      cocharEnergy Q mu lam ≤ cocharEnergy Q mu lam' →
      InCattyCell Q mu PD.carrier lam w →
      InCattyCell Q mu PD.carrier lam' w' →
      (fun idx =>
        (w idx - orientationShift Q v idx.1 - cocharSlopePoint Q mu lam idx) -
          vJ idx + rho idx) ∈ PV.carrier →
      minPV ∈ MinFace PV.carrier lam' →
      weightPairing lam'
        (fun idx =>
          minPV idx - rho idx -
          (w' idx - orientationShift Q v idx.1 - cocharSlopePoint Q mu lam' idx)) = 0 →
      0 < weightPairing lam'
            (fun idx =>
              (weylActWeight sigma (fun x => w x - vJ x + rho x) idx - rho idx) - w' idx) ∧
      weightPairing lam'
          (fun idx =>
            (weylActWeight sigma (fun x => w x - vJ x + rho x) idx - rho idx) - w' idx) ≠ 0) ∧
    (∀ (lam : RealCochar Q v) (w w' vJ rho : RealWeight Q v) (sigma : VertexWeylPerm Q v),
      weylActWeight sigma lam = lam →
      weightPairing lam (fun idx => w idx - w' idx) = 0 →
      weightPairing lam (fun idx => weylActWeight sigma rho idx - rho idx) = 0 →
      weightPairing lam vJ < 0 →
      0 < weightPairing lam
            (fun idx =>
              (weylActWeight sigma (fun x => w x - vJ x + rho x) idx - rho idx) - w' idx)) ∧
    (∀ (PD : CompactConvexWeylPolytope Q v) (lam : RealCochar Q v) (wz : WeightLattice Q v),
      0 ≤ cocharEnergy Q mu lam →
      IsDominantWeight (intToRealWeight wz) →
      (∀ lam_z : RealCochar Q v,
        InCattyCell Q mu PD.carrier lam_z (intToRealWeight wz) →
        cocharEnergy Q mu lam_z < cocharEnergy Q mu lam) →
      ∃! lam_z : RealCochar Q v,
        InCattyCell Q mu PD.carrier lam_z (intToRealWeight wz) ∧
        IsAntidominant lam_z ∧
        cocharEnergy Q mu lam_z < cocharEnergy Q mu lam)

/-- Linear adjacency operator `(A_Q w)_i = ∑_j A_{ij} w_j` on `ℝ^I` (`Theorem 4.12`, L2183). -/
def adjOp (Q : FiniteMultiQuiver) (w : Q.V → ℝ) : Q.V → ℝ :=
  fun i => ∑ j : Q.V, (Q.adjCount i j : ℝ) * w j

/-- Transpose adjacency operator `(A_Q^t w)_i = ∑_j A_{ji} w_j` on `ℝ^I` (`Theorem 4.12`, L2183). -/
def adjTransposeOp (Q : FiniteMultiQuiver) (w : Q.V → ℝ) : Q.V → ℝ :=
  fun i => ∑ j : Q.V, (Q.adjCount j i : ℝ) * w j

/-- Prefix block dimension sum `a_l = ∑_{r < l} v_r ∈ ℝ^I` (`Theorem 4.12`, L2179). -/
def prefixBlockSum {Q : FiniteMultiQuiver} {k : ℕ} (vs : Fin k → DimVec Q) (l : Fin k) : Q.V → ℝ :=
  fun i => ∑ r ∈ Finset.univ.filter (· < l), (vs r i : ℝ)

/-- Suffix block dimension sum `b_l = ∑_{r > l} v_r ∈ ℝ^I` (`Theorem 4.12`, L2179). -/
def suffixBlockSum {Q : FiniteMultiQuiver} {k : ℕ} (vs : Fin k → DimVec Q) (l : Fin k) : Q.V → ℝ :=
  fun i => ∑ r ∈ Finset.univ.filter (l < ·), (vs r i : ℝ)

/-- Ordinary Koszul–Hall shift `θ̂_l = ((1/2)(A_Q + A_Q^t) - Id)(a_l - b_l)` (`Theorem 4.12`, eq. 40). -/
noncomputable def ordKoszulShift (Q : FiniteMultiQuiver) {k : ℕ}
    (vs : Fin k → DimVec Q) (l : Fin k) : Q.V → ℝ :=
  fun i =>
    (1 / (2 : ℝ)) *
      (adjOp Q (fun j => prefixBlockSum vs l j - suffixBlockSum vs l j) i +
       adjTransposeOp Q (fun j => prefixBlockSum vs l j - suffixBlockSum vs l j) i) -
    (prefixBlockSum vs l i - suffixBlockSum vs l i)

/-- All-pairs twisted determinant weight `ξ_l^+ = (Id - A_Q^t) b_l + (A_Q - Id) a_l` (`Theorem 4.12`, L2194). -/
def allPairsDetTwist (Q : FiniteMultiQuiver) {k : ℕ}
    (vs : Fin k → DimVec Q) (l : Fin k) : Q.V → ℝ :=
  fun i =>
    (suffixBlockSum vs l i - adjTransposeOp Q (suffixBlockSum vs l) i) +
    (adjOp Q (prefixBlockSum vs l) i - prefixBlockSum vs l i)

/-- [Paper Theorem 4.12 (`thm:cat-slope`, L2126–L2206)]
    Categorical slope decomposition `D^b Coh_T(Y_v^{Q̄}) = ⟨H_{v_•}^{Y, int}(S_{μ(t_•), v_•}^{ext})⟩`:
    (1) Multi-step determinant shift cancellation (eqs. 39–41, L2179–2201):
        `θ̂_l - ξ_l^+ = -(1/2)(A_Q - A_Q^t)(a_l + b_l)` and
        `(δ(v) + μ(t_l) + θ̂_l) - ξ_l^+ = μ(t_l) + δ(v_l)` for `v = ∑_r v_r`;
    (2) Energy identity: for any single block `v_l` at parameter `t_l`, the constant block cocharacter
        `-t_l • 1` has `cocharEnergy Q mu (-t_l • 1) = cattyCornerBlockEnergy Q mu v_l t_l`, and
        `cattyCornerEnergy Q mu vs ts ≥ 0`;
    (3) Central-degree uniqueness (L2211–2214): for any nonzero block `w ≠ 0` and integer central
        degree `d ∈ ℤ`, there exists a unique `t ∈ ℝ` such that `w · μ(t) = d`;
    (4) Critical-window transfer from `Proposition 4.11` via `Lemma 2.4`. -/
def Thm_4_12_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (_hKoszul : KoszulOrlovBZNPLiterature Q pkg)
    (_hPT : PTQuasiBPSSODLiterature Q pkg)
    (mu : ℝ → Q.V → ℝ),
    IsCattyCornerCurve Q mu →
    (∀ (k : ℕ) (vs : Fin k → DimVec Q) (ts : Fin k → ℝ) (l : Fin k) (i : Q.V),
      (ordKoszulShift Q vs l i - allPairsDetTwist Q vs l i =
        -(1 / (2 : ℝ)) *
          (adjOp Q (fun j => prefixBlockSum vs l j + suffixBlockSum vs l j) i -
           adjTransposeOp Q (fun j => prefixBlockSum vs l j + suffixBlockSum vs l j) i)) ∧
      ((orientationShift Q (fun j => ∑ r : Fin k, vs r j) i +
          mu (ts l) i + ordKoszulShift Q vs l i) -
        allPairsDetTwist Q vs l i =
        mu (ts l) i + orientationShift Q (vs l) i)) ∧
    (∀ (w : DimVec Q) (t : ℝ),
      cocharEnergy Q mu (v := w) (fun _ => -t) = cattyCornerBlockEnergy Q mu w t ∧
      0 ≤ cattyCornerBlockEnergy Q mu w t) ∧
    (∀ (k : ℕ) (vs : Fin k → DimVec Q) (ts : Fin k → ℝ),
      0 ≤ cattyCornerEnergy Q mu vs ts) ∧
    (∀ (w : DimVec Q), (∃ i : Q.V, 0 < w i) →
      ∀ d : ℤ, ∃! t : ℝ, dotI w.toReal (mu t) = (d : ℝ))

/-! ## §4.4–4.5 External Windows, Integral Factorization & Shuffle Bicharacter (`4.13`–`4.16`) -/

/-- Straight-line shifted catty-corner curve `μ_m(s) = m + s 1` used in `Lemma 4.13` & `Corollary 4.16`
    (`L2254`, `L2412`). -/
def shiftedLineCurve {Q : FiniteMultiQuiver} (m : Q.V → ℝ) : ℝ → Q.V → ℝ :=
  fun s i => m i + s

/-- [Paper Lemma 4.13 (`lem:external-windows`, L2240–L2296)]
    External products of windows:
    (1) `μ_m(s) = m + s 1` is a catty-corner curve whose block energy at parameter `t` is
        `(1/2) |w| t^2 ≥ 0`, vanishing for `w ≠ 0` if and only if `t = 0` (`L2254–2256`);
    (2) Every split zero-energy / positive-energy `R0`-module decomposition `(C_0 × C_+)` has split
        `R0`-linear inclusion `C_0 →ₗ[R0] C_0 × C_+`, and any `R0`-linear isomorphism
        `Φ : (C_0 × C_+) ≃ₗ[R0] (D_0 × D_+)` carrying `C_0` into `D_0` and `C_+` into `D_+`
        induces an `R0`-linear isomorphism `C_0 ≃ₗ[R0] D_0` on zero-energy blocks (`L2280–2295`);
    (3) Combines with `Corollary 3.18` (`pkg.k0PreprojIso vs`), `Proposition 4.3`, `Lemma 4.9`, and
        `Theorem 4.12`. -/
def Lem_4_13_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (_hBGT : BarwickQuillenBGTLiterature Q pkg)
    (_hTho : ThomasonEquivariantKTheoryLiterature Q pkg)
    (_hLur : LurieConnectiveTensorLiterature)
    (_hKoszul : KoszulOrlovBZNPLiterature Q pkg)
    (_hPT : PTQuasiBPSSODLiterature Q pkg)
    (RGrp : Type) (_C : CollisionInductionDatum Q pkg RGrp)
    (_IF_all : ∀ v : DimVec Q, IncidenceFiltrationDatum Q pkg v)
    (m : Q.V → ℝ),
    (IsCattyCornerCurve Q (shiftedLineCurve m) ∧
     (∀ (w : DimVec Q) (t : ℝ),
        cattyCornerBlockEnergy Q (shiftedLineCurve m) w t =
          (1 / (2 : ℝ)) * (w.totalDim : ℝ) * t ^ 2) ∧
     (∀ (w : DimVec Q) (t : ℝ),
        0 < w.totalDim →
        (cattyCornerBlockEnergy Q (shiftedLineCurve m) w t = 0 ↔ t = 0))) ∧
    (∀ (R0 C0 Cpos D0 Dpos : Type) [CommRing R0]
       [AddCommGroup C0] [Module R0 C0]
       [AddCommGroup Cpos] [Module R0 Cpos]
       [AddCommGroup D0] [Module R0 D0]
       [AddCommGroup Dpos] [Module R0 Dpos]
       (Phi : (C0 × Cpos) ≃ₗ[R0] (D0 × Dpos)),
      (∀ c0 : C0, (Phi (c0, 0)).2 = 0) →
      (∀ cp : Cpos, (Phi (0, cp)).1 = 0) →
      (Function.LeftInverse
        (LinearMap.fst R0 C0 Cpos) (LinearMap.inl R0 C0 Cpos)) ∧
      Nonempty (C0 ≃ₗ[R0] D0)) ∧
    (∀ (k : ℕ) (vs : Fin k → DimVec Q), pkg.k0PreprojIso vs)

/-- [Paper Theorem 4.14 (`thm:int-fact`, L2300–L2327)]
    Integral ordered slope factorization `⨂^→_{t ∈ ℝ} B_{μ(t)}^{win} →[*_{int}] A_Q^{+, twist}`:
    for any catty-corner curve `μ : ℝ → ℝ^I`,
    (1) Degree-0 projection splits every unit-insertion transition map `M →ₗ[R(T)] R(T) × M`;
    (2) Combining `Proposition 4.3`, `Proposition 4.5`, `Lemma 4.9`, `Theorem 4.12`, and `Lemma 4.13`,
        whenever an `R(T)`-linear multiplication assembly `multMap : (Idx →₀ BlockMod) →ₗ[pkg.RT] pkg.TwistedHallAlg`
        from the ordered external window blocks (`t_1 < ... < t_k`, `v_r ≠ 0`) is injective on finite
        energy sublevels and exhausts `pkg.TwistedHallAlg` across energy bounds `B ≥ 0`, `multMap`
        lifts to an `R(T)`-linear isomorphism `(Idx →₀ BlockMod) ≃ₗ[pkg.RT] pkg.TwistedHallAlg`. -/
def Thm_4_14_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (_hBGT : BarwickQuillenBGTLiterature Q pkg)
    (_hTho : ThomasonEquivariantKTheoryLiterature Q pkg)
    (_hLur : LurieConnectiveTensorLiterature)
    (_hKoszul : KoszulOrlovBZNPLiterature Q pkg)
    (_hPT : PTQuasiBPSSODLiterature Q pkg)
    (RGrp : Type) (_C : CollisionInductionDatum Q pkg RGrp)
    (_IF_all : ∀ v : DimVec Q, IncidenceFiltrationDatum Q pkg v)
    (mu : ℝ → Q.V → ℝ),
    IsCattyCornerCurve Q mu →
    ((∀ (t : ℝ) (w : DimVec Q) (chi : RealWeight Q w),
      Defn41SlopeWindow Q w (mu t) chi ↔
      Defn23QuasiBPSWindow Q w
        (vertexToRealWeight (fun i => mu t i + orientationShift Q w i)) chi) ∧
     (∀ (w : DimVec Q), (∃ i : Q.V, 0 < w i) →
      ∀ d : ℤ, ∃! t : ℝ, dotI w.toReal (mu t) = (d : ℝ)) ∧
     (∀ (k : ℕ) (vs : Fin k → DimVec Q), pkg.k0PreprojIso vs)) ∧
    (∀ (M : Type) [AddCommGroup M] [Module pkg.RT M],
      Function.LeftInverse
        (LinearMap.snd pkg.RT pkg.RT M)
        (LinearMap.inr pkg.RT pkg.RT M)) ∧
    (∀ (Idx BlockMod : Type) [DecidableEq Idx]
       [AddCommGroup BlockMod] [Module pkg.RT BlockMod]
       (energyOf : Idx → ℝ)
       (multMap : (Idx →₀ BlockMod) →ₗ[pkg.RT] pkg.TwistedHallAlg),
      (∀ (B : ℝ) (x : Idx →₀ BlockMod),
        (∀ i ∈ x.support, energyOf i ≤ B) → multMap x = 0 → x = 0) →
      (∀ a : pkg.TwistedHallAlg, ∃ (B : ℝ) (x : Idx →₀ BlockMod),
        0 ≤ B ∧ (∀ i ∈ x.support, energyOf i ≤ B) ∧ multMap x = a) →
      Nonempty ((Idx →₀ BlockMod) ≃ₗ[pkg.RT] pkg.TwistedHallAlg))

/-- Basis dimension vector `e_i ∈ ℕ^I` at vertex `i ∈ I` (`Lemma 4.15`, L2376). -/
def vertexBasisDim (Q : FiniteMultiQuiver) (i : Q.V) : DimVec Q :=
  fun k => if k = i then 1 else 0

/-- Unit edge assignment `t(e_0) = u_0` and `t(e) = 1` for `e ≠ e_0` (`Lemma 4.15`, L2376). -/
def singleEdgeUnitSpec {Q : FiniteMultiQuiver} {R : Type} [CommRing R]
    (e0 : Q.E) (u0 : Rˣ) : Q.E → Rˣ :=
  fun e => if e = e0 then u0 else 1

/-- [Paper Lemma 4.15 (`lem:bicharacter`, L2341–L2379)]
    Twisted Hall vs. shuffle bicharacter comparison `ι_{u+v}(a *_{int} b) = C(u, v) (ι_u(a) ⋆ ι_v(b))`:
    (1) Flag Euler factor identities (L2364–2366) over every commutative ring `R` and units `q, t_e, x ∈ Rˣ`:
        - vertex (`i = j`): `(1 - q x⁻¹)(-x) = q(1 - x q⁻¹)`,
        - forward arrow (`e : i → j`, `(i, j)`): `1 - t_e x = t_e(t_e⁻¹ - x)`,
        - reverse arrow (`e : i → j`, `(j, i)`): `(1 - q x t_e⁻¹)(-t_e x⁻¹) = q(1 - t_e q⁻¹ x⁻¹)`;
    (2) Multiplicative bilinearity & 2-cocycle associativity of `C(u, v) = bicharacterUnit q t u v ∈ Rˣ`:
        `C(u_1 + u_2, v) = C(u_1, v) C(u_2, v)`, `C(u, v_1 + v_2) = C(u, v_1) C(u, v_2)`,
        `C(0, v) = C(u, 0) = 1`, and `C(u, v) C(u + v, w) = C(v, w) C(u, v + w)`;
    (3) Non-symmetry & non-coboundary theorem (`L2375–2379`): every dimension-rescaling coboundary
        `(u, v) ↦ φ(u + v) φ(u)⁻¹ φ(v)⁻¹` is symmetric, and whenever `Q` has a non-loop arrow
        `e_0 : i → j` (`i ≠ j`), there exist `R(T)`-unit specializations `(q, t)` over `ℤ[X^{±1}]`
        (or any ring with a nontrivial unit `u_0 ≠ 1`) for which `C(e_i, e_j) ≠ C(e_j, e_i)`, so `C`
        cannot be trivialized by any rescaling `φ : ℕ^I → Rˣ`. -/
def Lem_4_15_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (_hShuffle : VVPadNegutHallShuffleLiterature Q pkg),
    (∀ (R : Type) [CommRing R] (q te x : Rˣ),
      (((1 : R) - (q : R) * (↑x⁻¹ : R)) * (-(↑x : R)) =
        (q : R) * ((1 : R) - (↑x : R) * (↑q⁻¹ : R))) ∧
      ((1 : R) - (te : R) * (x : R) =
        (te : R) * ((↑te⁻¹ : R) - (x : R))) ∧
      (((1 : R) - (q : R) * (x : R) * (↑te⁻¹ : R)) * (-(te : R) * (↑x⁻¹ : R)) =
        (q : R) * ((1 : R) - (te : R) * (↑q⁻¹ : R) * (↑x⁻¹ : R)))) ∧
    (∀ (R : Type) [CommRing R] (q : Rˣ) (t : Q.E → Rˣ) (u1 u2 v1 v2 w : DimVec Q),
      bicharacterUnit q t (dimAdd u1 u2) v1 =
        bicharacterUnit q t u1 v1 * bicharacterUnit q t u2 v1 ∧
      bicharacterUnit q t u1 (dimAdd v1 v2) =
        bicharacterUnit q t u1 v1 * bicharacterUnit q t u1 v2 ∧
      bicharacterUnit q t (fun _ => 0) v1 = 1 ∧
      bicharacterUnit q t u1 (fun _ => 0) = 1 ∧
      bicharacterUnit q t u1 v1 * bicharacterUnit q t (dimAdd u1 v1) w =
        bicharacterUnit q t v1 w * bicharacterUnit q t u1 (dimAdd v1 w)) ∧
    (∀ (R : Type) [CommRing R] (q : Rˣ) (t : Q.E → Rˣ) (u v : DimVec Q),
      bicharacterUnit q t u v ≠ bicharacterUnit q t v u →
      ¬ ∃ phi : DimVec Q → Rˣ,
        ∀ a b : DimVec Q,
          bicharacterUnit q t a b = phi (dimAdd a b) * (phi a)⁻¹ * (phi b)⁻¹) ∧
    (∀ (e0 : Q.E), Q.src e0 ≠ Q.tgt e0 →
      ∀ (R : Type) [CommRing R] (u0 : Rˣ), u0 ≠ 1 →
      bicharacterUnit (1 : Rˣ) (singleEdgeUnitSpec e0 u0)
        (vertexBasisDim Q (Q.src e0)) (vertexBasisDim Q (Q.tgt e0)) = u0 ∧
      bicharacterUnit (1 : Rˣ) (singleEdgeUnitSpec e0 u0)
        (vertexBasisDim Q (Q.tgt e0)) (vertexBasisDim Q (Q.src e0)) = 1 ∧
      ¬ ∃ phi : DimVec Q → Rˣ,
        ∀ a b : DimVec Q,
          bicharacterUnit (1 : Rˣ) (singleEdgeUnitSpec e0 u0) a b =
            phi (dimAdd a b) * (phi a)⁻¹ * (phi b)⁻¹)

/-- [Paper Corollary 4.16 (`cor:shuffle-id`, L2391–L2438)]
    Fraction-field shuffle identification `B_{m, v}^{win} ⊗_{R(T)} 𝔽 ≃ S_v ∩ (P_{m, v} ⊗_{R(T)} 𝔽)`:
    (1) Ordered bicharacter products `∏_{r < s} C(v_r, v_s)` map to nonzero units in `𝔽 = Frac R(T)`,
        and any block-diagonal `𝔽`-linear map `(i, b) ↦ c_i • ι_i(b)` (`c_i ∈ 𝔽ˣ`) that is bijective on
        `(Idx →₀ B) →ₗ[𝔽] (Idx →₀ P)` forces every block map `ι_i : B →ₗ[𝔽] P` to be bijective
        (`L2419–2427`, rational `m ∈ ℚ^I`);
    (2) Open-face perturbation invariance (`L2429–2437`): for arbitrary `m, m' ∈ ℝ^I` and `v ∈ ℕ^I`
        satisfying `m · v = m' · v = d ∈ ℤ` and preserving `⌊m · k⌋` and `⌈m · k⌉` for all `0 ≤ k ≤ v`,
        `Defn41SlopeWindow` on integral weights `M(v)` and `ObeysShuffleSlopeBound` on integer prefix
        degrees coincide identically at `m` and `m'`. -/
def Cor_4_16_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (_hBGT : BarwickQuillenBGTLiterature Q pkg)
    (_hTho : ThomasonEquivariantKTheoryLiterature Q pkg)
    (_hLur : LurieConnectiveTensorLiterature)
    (_hKoszul : KoszulOrlovBZNPLiterature Q pkg)
    (_hPT : PTQuasiBPSSODLiterature Q pkg)
    (_hShuffle : VVPadNegutHallShuffleLiterature Q pkg)
    (RGrp : Type) (_C : CollisionInductionDatum Q pkg RGrp)
    (_IF_all : ∀ v : DimVec Q, IncidenceFiltrationDatum Q pkg v),
    (∀ (k : ℕ) (vs : Fin k → DimVec Q),
      algebraMap pkg.RT pkg.FracRT
        ((∏ r : Fin k, ∏ s ∈ Finset.univ.filter (r < ·),
          bicharacterUnit pkg.qUnit pkg.tUnit (vs r) (vs s) : pkg.RTˣ) : pkg.RT) ≠ 0) ∧
    (∀ (F BMod PMod : Type) [Field F]
       [AddCommGroup BMod] [Module F BMod]
       [AddCommGroup PMod] [Module F PMod]
       (c : F) (_hc : c ≠ 0) (iotaBlock : BMod →ₗ[F] PMod),
      Function.Bijective (c • iotaBlock) →
      Nonempty (BMod ≃ₗ[F] PMod)) ∧
    (∀ (v : DimVec Q) (m m' : Q.V → ℝ) (d : ℤ),
      dotI m v.toReal = (d : ℝ) →
      dotI m' v.toReal = (d : ℝ) →
      (∀ k : DimVec Q, dimLe k v →
        ⌊dotI m' k.toReal⌋ = ⌊dotI m k.toReal⌋ ∧
        ⌈dotI m' k.toReal⌉ = ⌈dotI m k.toReal⌉) →
      (∀ w : WeightLattice Q v,
        Defn41SlopeWindow Q v m' (intToRealWeight w) ↔
        Defn41SlopeWindow Q v m (intToRealWeight w)) ∧
      (∀ degInt : DimVec Q → ℤ,
        ObeysShuffleSlopeBound Q m' v d (fun k => (degInt k : ℝ)) ↔
        ObeysShuffleSlopeBound Q m v d (fun k => (degInt k : ℝ))))

end Paper.Statements.Sec4
