import Paper.Defs
import Paper.ExternalHypotheses
import Paper.Statements.Sec3
import Paper.Statements.Sec4

/-!
# Section 1 Statements: Main Results & Single-Cut Counterexample

FROZEN FILE (locked at Gate 3 Sign-Off).
Formalizes all 5 numbered items in Section 1 (Introduction) of Zhou & Zhu (Nov 2026):
`Theorem 1.1` (`thm:intro-preproj-kunneth`), `Theorem 1.2` (`thm:intro-incidence-kunneth`),
`Example 1.3` (`ex:counterexample`), `Theorem 1.4` (`thm:intro-cat-slope`), and
`Theorem 1.5` (`thm:intro-int-fact`).
-/

open scoped BigOperators
open Paper.Defs
open Paper.ExternalHypotheses
open Paper.Statements.Sec3
open Paper.Statements.Sec4

namespace Paper.Statements.Sec1

/-- [Paper Theorem 1.1 (`thm:intro-preproj-kunneth`, L151–L161)]
    For any `v_1, v_2 ∈ ℕ^I`, external product induces an `R(T)`-module isomorphism
    `κ_{v_1, v_2} : K_T(Y_{v_1}^{Q̄}) ⊗_{R(T)} K_T(Y_{v_2}^{Q̄}) → K_T(Y_{v_1}^{Q̄} × Y_{v_2}^{Q̄})`
    with diagonal `T`-action on the target (`Theorem 3.17`). -/
def Thm_1_1_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (_hBGT : BarwickQuillenBGTLiterature Q pkg)
    (_hTho : ThomasonEquivariantKTheoryLiterature Q pkg)
    (_hLur : LurieConnectiveTensorLiterature)
    (_hKoszul : KoszulOrlovBZNPLiterature Q pkg)
    (RGrp : Type) (_C : CollisionInductionDatum Q pkg RGrp)
    (_IF_all : ∀ v : DimVec Q, IncidenceFiltrationDatum Q pkg v)
    (v1 v2 : DimVec Q),
    pkg.k0PreprojIso (![v1, v2])

/-- [Paper Theorem 1.2 (`thm:intro-incidence-kunneth`, L180–L190)]
    For every finite-type test quotient stack `W = [W/G']`, external product induces an
    `A_T`-module equivalence `K_T(Z_v^{Q^l}) ⊗^L_{A_T} K_T(W) → K_T(Z_v^{Q^l} × W)` with diagonal
    `T`-action (`Theorem 3.16`). -/
def Thm_1_2_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (_hBGT : BarwickQuillenBGTLiterature Q pkg)
    (_hTho : ThomasonEquivariantKTheoryLiterature Q pkg)
    (RGrp : Type) (_C : CollisionInductionDatum Q pkg RGrp)
    (v : DimVec Q) (_IF : IncidenceFiltrationDatum Q pkg v)
    (W : pkg.TestStack),
    pkg.kappaEquiv (pkg.incidenceStack v) W

/-- Single-cut 3-loop potential `W'(x, y, p) = p (y^2 - x^3 + x)` (`Example 1.3`, L213–215). -/
def threeLoopPotential {R : Type} [CommRing R] (x y p : R) : R :=
  p * (y ^ 2 - x ^ 3 + x)

/-- [Paper Example 1.3 (`ex:counterexample`, L212–L249)]
    Single-cut symmetric quiver with potential counterexample (`W' = p(y^2 - x^3 + x)`, `U = E \ {O}`):
    (1) `p`-cut critical equation: `W'(x, y, p) = 0` for all `p` iff `y^2 = x^3 - x` (over reduced/domain `R`);
    (2) Picard-determinant obstruction (`L231–248`): for any smooth curve `U` with Picard group `PicU`,
        rank homomorphism `rk : K0U →+ ℤ`, determinant `detU : K0U →+ PicU`, external product
        `extProd : K0U →+ K0U →+ K0UU`, and fibre determinant `fibreDet : U → (K0UU →+ PicU)` satisfying
        `det((α boxtimes β)|_{{a} × U}) = (rk α) • det(β)` (independent of `a ∈ U`) and
        `det(𝒪(Δ_U)|_{{a} × U}) = [𝒪_U(a)]`,
        - every class `γ` in the external-product subgroup `AddSubgroup.closure {extProd α β}` has
          fibre-constant determinant `fibreDet a γ = fibreDet b γ` for all `a, b ∈ U`, and
        - whenever `a, b ∈ U` satisfy that `[𝒪_U(a)] - [𝒪_U(b)]` has infinite order in `PicU`
          (`∀ m : ℕ, 0 < m → (m : ℤ) • (ptClass a - ptClass b) ≠ 0`), NO positive multiple
          `m • [𝒪(Δ_U)]` (`m ≥ 1`)—nor any nonzero integer multiple `n • [𝒪(Δ_U)]` (`n ≠ 0`,
          persisting after tensoring with `ℚ`)—lies in the image subgroup of `K_0(U) ⊗_ℤ K_0(U) → K_0(U × U)`. -/
def Ex_1_3_Spec : Prop :=
  (∀ (R : Type) [CommRing R] [NoZeroDivisors R] (x y : R),
    (∀ p : R, threeLoopPotential x y p = 0) ↔ y ^ 2 = x ^ 3 - x) ∧
  (∀ (U PicU K0U K0UU : Type)
     [AddCommGroup PicU] [AddCommGroup K0U] [AddCommGroup K0UU]
     (rk : K0U →+ ℤ) (detU : K0U →+ PicU)
     (extProd : K0U →+ K0U →+ K0UU)
     (fibreDet : U → (K0UU →+ PicU))
     (diagClass : K0UU) (ptClass : U → PicU),
    (∀ (a : U) (alpha beta : K0U), fibreDet a (extProd alpha beta) = rk alpha • detU beta) →
    (∀ a : U, fibreDet a diagClass = ptClass a) →
    (∀ (a b : U) (gamma : K0UU),
      gamma ∈ AddSubgroup.closure {c : K0UU | ∃ alpha beta : K0U, extProd alpha beta = c} →
      fibreDet a gamma = fibreDet b gamma) ∧
    (∀ (a b : U),
      (∀ m : ℕ, 0 < m → (m : ℤ) • (ptClass a - ptClass b) ≠ 0) →
      (∀ m : ℕ, 0 < m →
        (m : ℤ) • diagClass ∉
          AddSubgroup.closure {c : K0UU | ∃ alpha beta : K0U, extProd alpha beta = c}) ∧
      (∀ n : ℤ, n ≠ 0 →
        n • diagClass ∉
          AddSubgroup.closure {c : K0UU | ∃ alpha beta : K0U, extProd alpha beta = c})))

/-- [Paper Theorem 1.4 (`thm:intro-cat-slope`, L272–L290)]
    For any continuous catty-corner curve `μ : ℝ → ℝ^I`, `D^b Coh_T(Y_v^{Q̄})` admits the
    energy-ordered twisted Hall semiorthogonal decomposition of `Theorem 4.12` with non-negative
    energy `E(v_•, t_•) = ∑_{j, i} v_{j, i} (t_j μ_i(t_j) - ∫_0^{t_j} μ_i(s) ds)`, exact block-centre
    shift `(δ(v) + μ(t_l) + θ̂_l) - ξ_l^+ = μ(t_l) + δ(v_l)`, and unique parameter `t_l` per
    central degree on nonzero blocks. -/
def Thm_1_4_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (_hKoszul : KoszulOrlovBZNPLiterature Q pkg)
    (_hPT : PTQuasiBPSSODLiterature Q pkg)
    (mu : ℝ → Q.V → ℝ),
    IsCattyCornerCurve Q mu →
    (∀ (k : ℕ) (vs : Fin k → DimVec Q) (ts : Fin k → ℝ) (l : Fin k) (i : Q.V),
      ((orientationShift Q (fun j => ∑ r : Fin k, vs r j) i +
          mu (ts l) i + ordKoszulShift Q vs l i) -
        allPairsDetTwist Q vs l i =
        mu (ts l) i + orientationShift Q (vs l) i)) ∧
    (∀ (k : ℕ) (vs : Fin k → DimVec Q) (ts : Fin k → ℝ),
      0 ≤ cattyCornerEnergy Q mu vs ts) ∧
    (∀ (w : DimVec Q), (∃ i : Q.V, 0 < w i) →
      ∀ d : ℤ, ∃! t : ℝ, dotI w.toReal (mu t) = (d : ℝ))

/-- [Paper Theorem 1.5 (`thm:intro-int-fact`, L302–L310)]
    For any continuous catty-corner curve `μ : ℝ → ℝ^I`, iterated twisted Hall multiplication
    `*_{int}` induces an `R(T)`-module isomorphism `⨂^→_{t ∈ ℝ} B_{μ(t)}^{win} → A_Q^{+, twist}`
    ordered by increasing `t` with split unit insertions (`Theorem 4.14`). -/
def Thm_1_5_Spec : Prop :=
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

end Paper.Statements.Sec1
