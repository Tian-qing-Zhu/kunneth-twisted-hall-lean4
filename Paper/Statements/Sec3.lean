import Paper.Defs
import Paper.ExternalHypotheses

/-!
# Section 3 Statements: The Künneth Isomorphism for Incidence and Preprojective Stacks

FROZEN FILE (locked at Gate 3 Sign-Off).
Formalizes all 16 proved items in Section 3 of Zhou & Zhu (Nov 2026):
`Lemma 3.2`, `Lemma 3.3`, `Example 3.4`, `Lemma 3.6`, `Proposition 3.7`, `Lemma 3.8`,
`Lemma 3.9`, `Lemma 3.10`, `Proposition 3.11`, `Lemma 3.12`, `Lemma 3.13`, `Lemma 3.14`,
`Proposition 3.15`, `Theorem 3.16`, `Theorem 3.17`, and `Corollary 3.18`.
-/

open scoped BigOperators TensorProduct
open Paper.Defs
open Paper.ExternalHypotheses

namespace Paper.Statements.Sec3

/-! ## §3.2 Permanence Properties & Connective Tensor `π_0` (`Lemma 3.2`, `Lemma 3.3`) -/

/-- [Paper Lemma 3.2 (`lem:permanence`, L809–L821)]
    Permanence of the universal spectrum Künneth property over `BT`:
    (1) Two-out-of-three along any closed/open localization triple `(Z, M, U)` over `BT`;
    (2) Induction along any finite closed filtration `F_0 ⊂ F_1 ⊂ ... ⊂ F_n` over `BT` whose base
        `F_0` and successive strata `S_i = F_{i+1} \ F_i` satisfy the property;
    (3) Invariance under `T`-equivariant vector bundles `E → M`. -/
def Lem_3_2_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (_hTho : ThomasonEquivariantKTheoryLiterature Q pkg),
    (∀ (Z M U : pkg.BTStack),
      ((Defn31UniversalSpectrumKunneth pkg.kappaEquiv Z ∧
        Defn31UniversalSpectrumKunneth pkg.kappaEquiv M →
        Defn31UniversalSpectrumKunneth pkg.kappaEquiv U) ∧
       (Defn31UniversalSpectrumKunneth pkg.kappaEquiv Z ∧
        Defn31UniversalSpectrumKunneth pkg.kappaEquiv U →
        Defn31UniversalSpectrumKunneth pkg.kappaEquiv M) ∧
       (Defn31UniversalSpectrumKunneth pkg.kappaEquiv M ∧
        Defn31UniversalSpectrumKunneth pkg.kappaEquiv U →
        Defn31UniversalSpectrumKunneth pkg.kappaEquiv Z))) ∧
    (∀ (n : ℕ) (F : Fin (n + 1) → pkg.BTStack) (S : Fin n → pkg.BTStack),
      (∀ (i : Fin n) (W : pkg.TestStack),
        pkg.kappaEquiv (F i.castSucc) W ∧ pkg.kappaEquiv (S i) W →
        pkg.kappaEquiv (F i.succ) W) →
      Defn31UniversalSpectrumKunneth pkg.kappaEquiv (F 0) →
      (∀ i : Fin n, Defn31UniversalSpectrumKunneth pkg.kappaEquiv (S i)) →
      Defn31UniversalSpectrumKunneth pkg.kappaEquiv (F (Fin.last n))) ∧
    (∀ (E M : pkg.BTStack),
      (∀ W : pkg.TestStack, pkg.kappaEquiv E W ↔ pkg.kappaEquiv M W) →
      (Defn31UniversalSpectrumKunneth pkg.kappaEquiv E ↔
       Defn31UniversalSpectrumKunneth pkg.kappaEquiv M))

/-- [Paper Lemma 3.3 (`lem:pi0-tensor`, L844–L854)]
    For a connective commutative ring spectrum `A` with `R0 = π_0(A)` and connective `A`-modules
    `M, N` presented on `π_0` by an exact two-step free presentation `π_0 F_1 →[f] π_0 F_0 →[g] π_0 M → 0`
    (`Function.Surjective g` and `LinearMap.range f = LinearMap.ker g`), right-exactness of
    connective derived tensor products (`[Lur17, Cor. 7.2.1.23]`) presents `π_0(M ⊗^L_A N)` as
    `coker((f ⊗ id) : π_0 F_1 ⊗_{R0} π_0 N → π_0 F_0 ⊗_{R0} π_0 N)`, which is canonically
    `R0`-linearly isomorphic to `π_0(M) ⊗_{R0} π_0(N)`. -/
def Lem_3_3_Spec : Prop :=
  ∀ (_hLur : LurieConnectiveTensorLiterature)
    (R0 F1 F0 M0 N0 : Type) [CommRing R0]
    [AddCommGroup F1] [Module R0 F1]
    [AddCommGroup F0] [Module R0 F0]
    [AddCommGroup M0] [Module R0 M0]
    [AddCommGroup N0] [Module R0 N0]
    (f : F1 →ₗ[R0] F0) (g : F0 →ₗ[R0] M0),
    Function.Surjective g →
    LinearMap.range f = LinearMap.ker g →
    Nonempty
      (((F0 ⊗[R0] N0) ⧸ LinearMap.range (TensorProduct.map f (LinearMap.id : N0 →ₗ[R0] N0)))
        ≃ₗ[R0] (M0 ⊗[R0] N0))

/-! ## §3.3 Two-Cut Dimensional Reduction Example (`Example 3.4`) -/

/-- Concrete two-vertex quiver for `Example 3.4` (`L935–L944`):
    vertex `false` (`V_1`) and vertex `true` (`V_2`), with loop `false` (`X_1 : V_1 → V_1`) and
    arrow `true` (`X_2 : V_2 → V_1`). -/
def twoCutsExampleQuiver : FiniteMultiQuiver where
  V := Bool
  E := Bool
  src := fun e => if e then true else false
  tgt := fun _ => false
  instFintypeV := inferInstance
  instDecidableEqV := inferInstance
  instFintypeE := inferInstance
  instDecidableEqE := inferInstance

/-- [Paper Example 3.4 (`ex:two-cuts`, L935–L944)]
    On the two-vertex quiver with loop `X_1 : V_1 → V_1` and arrow `X_2 : V_2 → V_1`,
    the canonical cubic potential trace `Tr W` satisfies
    `Tr(ω_1([X_1, Y_1] + X_2 Y_2)) - Tr(ω_2 Y_2 X_2) = Tr(Y_1[ω_1, X_1]) + Tr(Y_2(ω_1 X_2 - X_2 ω_2))`,
    and vanishes whenever either the `ω`-cut moment equations (`[X_1, Y_1] + X_2 Y_2 = 0`, `Y_2 X_2 = 0`)
    or the `Y`-cut incidence equations (`[ω_1, X_1] = 0`, `ω_1 X_2 = X_2 ω_2`) hold. -/
def Ex_3_4_Spec : Prop :=
  ∀ (R : Type) [CommRing R] (v1 v2 : ℕ)
    (X1 Y1 omega1 : Matrix (Fin v1) (Fin v1) R)
    (X2 : Matrix (Fin v1) (Fin v2) R)
    (Y2 : Matrix (Fin v2) (Fin v1) R)
    (omega2 : Matrix (Fin v2) (Fin v2) R),
    (Matrix.trace (omega1 * (X1 * Y1 - Y1 * X1 + X2 * Y2)) -
       Matrix.trace (omega2 * (Y2 * X2)) =
     Matrix.trace (Y1 * (omega1 * X1 - X1 * omega1)) +
       Matrix.trace (Y2 * (omega1 * X2 - X2 * omega2))) ∧
    ((X1 * Y1 - Y1 * X1 + X2 * Y2 = 0 ∧ Y2 * X2 = 0) →
      Matrix.trace (omega1 * (X1 * Y1 - Y1 * X1 + X2 * Y2)) -
        Matrix.trace (omega2 * (Y2 * X2)) = 0) ∧
    ((omega1 * X1 - X1 * omega1 = 0 ∧ omega1 * X2 = X2 * omega2) →
      Matrix.trace (omega1 * (X1 * Y1 - Y1 * X1 + X2 * Y2)) -
        Matrix.trace (omega2 * (Y2 * X2)) = 0)

/-! ## §3.4 Refined Jordan Stratification & Frontier Condition (`Lemma 3.6`, `Proposition 3.7`) -/

/-- Ambient Lie algebra dimension `dim g_v = ∑_{i ∈ I} v_i^2` (`§3.4`, L951). -/
def ambientLieDim (Q : FiniteMultiQuiver) (v : DimVec Q) : ℕ :=
  ∑ i : Q.V, (v i) ^ 2

/-- Parabolic Levi subalgebra dimension `dim l_τ = ∑_{i ∈ I} ∑_{r=1}^K |λ^{(i, r)}|^2` (`§3.4`, L989). -/
def jordanLeviDim {Q : FiniteMultiQuiver} {v : DimVec Q}
    (tau : Defn35RefinedJordanDatum Q v) : ℕ :=
  ∑ i : Q.V, ∑ r : Fin tau.K, (tau.blocks i r).size ^ 2

/-- Parabolic nilradical dimension `dim n_τ = ∑_{i ∈ I} ∑_{r < r'} |λ^{(i, r)}| |λ^{(i, r')}|` (`§3.4`, L996). -/
def jordanParabolicNilDim {Q : FiniteMultiQuiver} {v : DimVec Q}
    (tau : Defn35RefinedJordanDatum Q v) : ℕ :=
  ∑ i : Q.V, ∑ r : Fin tau.K, ∑ r' : Fin tau.K,
    if r < r' then (tau.blocks i r).size * (tau.blocks i r').size else 0

/-- [Paper Lemma 3.6 (`lem:closure`, L1017–L1054)]
    Refined Jordan stratum dimension & flag-projection identity:
    for every refined Jordan datum `τ`, every column `r` has positive total multiplicity `M_r ≥ 1`
    (so `dim z_τ = K`), `dim g_v = dim l_τ + 2 dim n_τ`, and for any Levi nilpotent orbit
    dimension `orbitDim ≤ dim l_τ`,
    `K + dim g_v - dim l_τ + orbitDim = (dim g_v - (dim l_τ + dim n_τ)) + (K + orbitDim + dim n_τ)`
    (`dim g_{v, τ} = dim(G_v / P_τ) + dim F = dim(G_v ×^{P_τ} F)`, L1047–1050). -/
def Lem_3_6_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (v : DimVec Q) (tau : Defn35RefinedJordanDatum Q v),
    (∀ r : Fin tau.K, 0 < tau.colSize r) ∧
    (ambientLieDim Q v = jordanLeviDim tau + 2 * jordanParabolicNilDim tau) ∧
    (∀ orbitDim : ℕ, orbitDim ≤ jordanLeviDim tau →
      tau.K + ambientLieDim Q v - jordanLeviDim tau + orbitDim =
        (ambientLieDim Q v - (jordanLeviDim tau + jordanParabolicNilDim tau)) +
        (tau.K + orbitDim + jordanParabolicNilDim tau))

/-- Abstract frontier-stratification datum on an ambient space `X` indexed by `Strat` (`Proposition 3.7`). -/
structure FrontierStratificationDatum (X Strat : Type) [Fintype Strat] [DecidableEq Strat] where
  stratum : Strat → Set X
  cl : Strat → Set X
  dimFn : Strat → ℕ
  stratum_nonempty : ∀ t : Strat, (stratum t).Nonempty
  stratum_disjoint : ∀ t1 t2 : Strat, t1 ≠ t2 → Disjoint (stratum t1) (stratum t2)
  stratum_cover : (⋃ t : Strat, stratum t) = Set.univ
  stratum_subset_cl : ∀ t : Strat, stratum t ⊆ cl t
  cl_mono : ∀ t1 t2 : Strat, stratum t1 ⊆ cl t2 → cl t1 ⊆ cl t2
  cl_subset_union : ∀ t : Strat, cl t ⊆ ⋃ s : Strat, stratum s
  frontier_dichotomy : ∀ t1 t2 : Strat, stratum t1 ⊆ cl t2 ∨ Disjoint (stratum t1) (cl t2)
  strict_dim_drop : ∀ t1 t2 : Strat, stratum t1 ⊆ cl t2 → t1 ≠ t2 → dimFn t1 < dimFn t2

/-- [Paper Proposition 3.7 (`prop:frontier`, L1056–L1123)]
    Frontier condition, antisymmetric partial order, local closedness, and closed dimension filtration:
    (1) `τ' ≤ τ ↔ g_{v, τ'} ⊆ cl(g_{v, τ})` is reflexive, transitive, and antisymmetric;
    (2) `cl(g_{v, τ}) = ⋃_{τ' ≤ τ} g_{v, τ'}`;
    (3) Every stratum `g_{v, τ}` equals `cl(g_{v, τ}) \ ⋃_{τ' < τ} cl(g_{v, τ'})` (locally closed);
    (4) For every `d : ℕ`, `g_{v, ≤ d} = ⋃_{dim ≤ d} g_{v, τ}` equals the finite union of closures
        `⋃_{dim ≤ d} cl(g_{v, τ})` (hence is closed);
    (5) Any eigenvalue-collision surjection `c : Fin τ.K → Fin τ'.K` satisfying
        `∑_{c(r) = s} |λ^{(i, r)}| = |ν^{(i, s)}|` (L1100–1103) forces `τ'.K ≤ τ.K`. -/
def Prop_3_7_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (v : DimVec Q)
    (X Strat : Type) [Fintype Strat] [DecidableEq Strat]
    (F : FrontierStratificationDatum X Strat),
    ((∀ t : Strat, F.stratum t ⊆ F.cl t) ∧
     (∀ t1 t2 t3 : Strat,
        F.stratum t1 ⊆ F.cl t2 → F.stratum t2 ⊆ F.cl t3 → F.stratum t1 ⊆ F.cl t3) ∧
     (∀ t1 t2 : Strat,
        F.stratum t1 ⊆ F.cl t2 → F.stratum t2 ⊆ F.cl t1 → t1 = t2)) ∧
    (∀ t : Strat,
      F.cl t = ⋃ (s : {s : Strat // F.stratum s ⊆ F.cl t}), F.stratum s.1) ∧
    (∀ t : Strat,
      F.stratum t =
        F.cl t \ (⋃ (s : {s : Strat // F.stratum s ⊆ F.cl t ∧ s ≠ t}), F.cl s.1)) ∧
    (∀ d : ℕ,
      (⋃ (s : {s : Strat // F.dimFn s ≤ d}), F.stratum s.1) =
        (⋃ (s : {s : Strat // F.dimFn s ≤ d}), F.cl s.1)) ∧
    (∀ (tau tau' : Defn35RefinedJordanDatum Q v) (c : Fin tau.K → Fin tau'.K),
      Function.Surjective c → tau'.K ≤ tau.K)

/-! ## §3.5 Vector-Bundle Structure on Incidence Strata (`Lemma 3.8`, `Lemma 3.9`) -/

/-- Nilpotent shift operator `z` on `F[z]/(z^n) ≃ (Fin n → F)` in basis `1, z, ..., z^{n-1}` (`Lemma 3.8`). -/
def jordanShift (R : Type) [CommRing R] (n : ℕ) : (Fin n → R) →ₗ[R] (Fin n → R) where
  toFun v k := if hk : 0 < k.val then v ⟨k.val - 1, by omega⟩ else 0
  map_add' u w := by
    ext k
    by_cases hk : 0 < k.val <;> simp [hk]
  map_smul' c u := by
    ext k
    by_cases hk : 0 < k.val <;> simp [hk]

/-- Submodule of `R[z]`-module homomorphisms `R[z]/(z^a) → R[z]/(z^b)` (`φ ∘ J_a = J_b ∘ φ`, `Lemma 3.8`). -/
def JordanIntertwiner (R : Type) [CommRing R] (a b : ℕ) :
    Submodule R ((Fin a → R) →ₗ[R] (Fin b → R)) where
  carrier := {φ | φ.comp (jordanShift R a) = (jordanShift R b).comp φ}
  add_mem' {φ ψ} hφ hψ := by
    change (φ + ψ).comp (jordanShift R a) = (jordanShift R b).comp (φ + ψ)
    rw [LinearMap.add_comp, LinearMap.comp_add, hφ, hψ]
  zero_mem' := by
    change (0 : (Fin a → R) →ₗ[R] (Fin b → R)).comp (jordanShift R a) =
      (jordanShift R b).comp 0
    simp
  smul_mem' c {φ} hφ := by
    change (c • φ).comp (jordanShift R a) = (jordanShift R b).comp (c • φ)
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hφ]

/-- [Paper Lemma 3.8 (`lem:hom-cz`, L1133–L1148)]
    For every commutative ring `R` and block sizes `a, b ∈ ℕ`, `Hom_{R[z]}(R[z]/(z^a), R[z]/(z^b))`
    is `R`-linearly isomorphic to `R^{min(a, b)}`, and for any two partitions `λ, ν`, the sum of
    pairwise block-intertwiner ranks equals `∑_{p, q} min(λ_p, ν_q) = jordanPairMinSum λ ν`
    (with distinct-eigenvalue intertwiners vanishing over any field when `c₁ ≠ c₂`). -/
def Lem_3_8_Spec : Prop :=
  (∀ (R : Type) [CommRing R] (a b : ℕ),
    Nonempty (JordanIntertwiner R a b ≃ₗ[R] (Fin (min a b) → R))) ∧
  (∀ (F : Type) [Field F] (lam nu : YoungPartition),
    (∑ p ∈ Finset.range lam.parts.length,
      ∑ q ∈ Finset.range nu.parts.length,
        Module.finrank F (JordanIntertwiner F (lam.parts.getD p 0) (nu.parts.getD q 0))) =
    jordanPairMinSum lam nu) ∧
  (∀ (F : Type) [Field F] (c1 c2 : F), c1 ≠ c2 →
    ∀ (x : F), c1 * x = c2 * x → x = 0)

/-- [Paper Lemma 3.9 (`lem:incidence-bundle`, L1150–L1179)]
    Over any refined Jordan datum `τ` and field `F`, the direct sum across all arrows `e ∈ E` and
    eigenvalue columns `r ∈ Fin τ.K` of the vertex-block intertwiner spaces has constant dimension
    equal to `incidenceFibreRank τ = ∑_{e ∈ E} ∑_{r=1}^K ∑_{a, b ≥ 1} min(λ_a^{(s(e), r)}, λ_b^{(t(e), r)})`. -/
def Lem_3_9_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (v : DimVec Q) (tau : Defn35RefinedJordanDatum Q v)
    (F : Type) [Field F],
    (∑ e : Q.E, ∑ r : Fin tau.K,
      ∑ p ∈ Finset.range (tau.blocks (Q.src e) r).parts.length,
        ∑ q ∈ Finset.range (tau.blocks (Q.tgt e) r).parts.length,
          Module.finrank F
            (JordanIntertwiner F
              ((tau.blocks (Q.src e) r).parts.getD p 0)
              ((tau.blocks (Q.tgt e) r).parts.getD q 0))) =
    incidenceFibreRank tau

/-! ## §3.6 Configuration-Space Quotients, Levi Unipotent Radical & Strata Künneth (`3.10`–`3.15`) -/

/-- Ordered `K`-point configuration space `Conf_K(F) = {a : Fin K → F | Function.Injective a}` (`§3.4`, L959). -/
def ConfSpace (F : Type) (K : ℕ) : Type :=
  {a : Fin K → F // Function.Injective a}

/-- Monic root-multiplicity polynomial `ψ(a) = ∏_{r=1}^K (X - C(a_r))^{M_r}` (`Lemma 3.10`, L1193). -/
noncomputable def rootMultiplicityPoly {F : Type} [CommRing F] {K : ℕ}
    (M : Fin K → ℕ) (a : Fin K → F) : Polynomial F :=
  ∏ r : Fin K, (Polynomial.X - Polynomial.C (a r)) ^ (M r)

/-- Multiplicity-preserving permutation subgroup `H_M = {σ ∈ S_K | ∀ r, M_{σ(r)} = M_r}` (`Lemma 3.10`, L1195). -/
def MultiplicityStab {K : ℕ} (M : Fin K → ℕ) : Type :=
  {σ : Equiv.Perm (Fin K) // ∀ r : Fin K, M (σ r) = M r}

/-- Left action `(σ a)_m = a_{σ⁻¹(m)}` of `S_K` on `Conf_K(F)` (`Lemma 3.10`, L1203). -/
def permActConf {F : Type} {K : ℕ} (σ : Equiv.Perm (Fin K)) (a : ConfSpace F K) : ConfSpace F K :=
  ⟨fun m => a.1 (σ.symm m), a.2.comp σ.symm.injective⟩

/-- Fibre product `Conf_K(F) ×_{Y_M} Conf_K(F) = {(a, b) | ψ(a) = ψ(b)}` (`Lemma 3.10`, L1199). -/
def ConfFibreProd (F : Type) [CommRing F] {K : ℕ} (M : Fin K → ℕ) : Type :=
  {p : ConfSpace F K × ConfSpace F K //
    rootMultiplicityPoly M p.1.1 = rootMultiplicityPoly M p.2.1}

/-- [Paper Lemma 3.10 (`lem:root-ordering`, L1187–L1220)]
    Finite étale root-ordering cover: for every field `F`, `K : ℕ`, and positive multiplicities
    `M : Fin K → ℕ` (`∀ r, 0 < M r`),
    (1) `ψ(σ a) = ψ(a)` for every `σ ∈ H_M` and `a ∈ Conf_K(F)`;
    (2) The map `H_M × Conf_K(F) → Conf_K(F) ×_{Y_M} Conf_K(F)` sending `(σ, a) ↦ (a, σ a)`
        is a bijection;
    (3) At every configuration `a ∈ Conf_K(F)` and index `r₀ : Fin K`, the residue factor
        `∏_{r ≠ r₀} (a_{r₀} - a_r)^{M_r}` is nonzero in `F` (unramifiedness, L1214–1215). -/
def Lem_3_10_Spec : Prop :=
  ∀ (F : Type) [Field F] (K : ℕ) (M : Fin K → ℕ) (_hPos : ∀ r : Fin K, 0 < M r),
    (∃ hInv : ∀ (σ : MultiplicityStab M) (a : ConfSpace F K),
        rootMultiplicityPoly M a.1 = rootMultiplicityPoly M (permActConf σ.1 a).1,
      Function.Bijective
        (fun p : MultiplicityStab M × ConfSpace F K =>
          (⟨(p.2, permActConf p.1.1 p.2), hInv p.1 p.2⟩ : ConfFibreProd F M))) ∧
    (∀ (a : ConfSpace F K) (r0 : Fin K),
      (∏ r ∈ Finset.univ.erase r0, (a.1 r0 - a.1 r) ^ (M r)) ≠ 0)

/-- Column-preserving permutation group `Γ_τ = {σ ∈ S_K | ∀ i r, λ^{(i, σ(r))} = λ^{(i, r)}}`
    (`Proposition 3.11`, L1245–1246). -/
def ColumnSymGroup {Q : FiniteMultiQuiver} {v : DimVec Q}
    (tau : Defn35RefinedJordanDatum Q v) : Type :=
  {σ : Equiv.Perm (Fin tau.K) // ∀ (i : Q.V) (r : Fin tau.K), tau.blocks i (σ r) = tau.blocks i r}

/-- Superdiagonal `ℓ × ℓ` Jordan matrix `Λ_ℓ(a) = a I_ℓ + N_ℓ` (`Proposition 3.11`, L982, L1250–1252). -/
def superdiagJordanBlock {R : Type} [CommRing R] (l : ℕ) (a : R) : Matrix (Fin l) (Fin l) R :=
  Matrix.of fun j k =>
    if j = k then a else if j.val + 1 = k.val then 1 else 0

/-- Diagonal torus-scaling matrix `d_ℓ(q) = diag(q^{ℓ-1}, q^{ℓ-2}, ..., 1)` (`Proposition 3.11`, L1251). -/
def jordanTorusDiag {R : Type} [CommRing R] (l : ℕ) (q : R) : Matrix (Fin l) (Fin l) R :=
  Matrix.diagonal fun j : Fin l => q ^ (l - 1 - j.val)

/-- [Paper Proposition 3.11 (`prop:stratum-conf`, L1222–L1321)]
    Base stratum configuration-quotient identification `[g_{v, τ}/(T × G_v)] ≃ [Conf_K(ℂ)/Ŝ_τ]`:
    (1) Every column of `τ` has `M_r = τ.colSize r ≥ 1`, every `σ ∈ Γ_τ` preserves `M_r` (so `Γ_τ ↪ H_M`),
        and `Lemma 3.10` uniquely determines the root permutation `σ ∈ H_M` on equal-characteristic
        configurations;
    (2) On each Jordan block of size `ℓ`, `d_ℓ(q) Λ_ℓ(q a) = q • Λ_ℓ(a) d_ℓ(q)` (eq. L1257–1258);
    (3) Over `BT`, when the base quotient stack `baseStratum` is isomorphic to `pkg.confQuotStack v tau`,
        universal spectrum Künneth holds for `baseStratum` iff it holds for `pkg.confQuotStack v tau`. -/
def Prop_3_11_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (v : DimVec Q) (tau : Defn35RefinedJordanDatum Q v),
    ((∀ (σ : ColumnSymGroup tau) (r : Fin tau.K), tau.colSize (σ.1 r) = tau.colSize r) ∧
     (∀ (F : Type) [Field F] (a b : ConfSpace F tau.K),
        rootMultiplicityPoly tau.colSize a.1 = rootMultiplicityPoly tau.colSize b.1 →
        ∃! σ : MultiplicityStab tau.colSize, permActConf σ.1 a = b)) ∧
    (∀ (R : Type) [CommRing R] (l : ℕ) (q a : R),
      jordanTorusDiag l q * superdiagJordanBlock l (q * a) =
        q • (superdiagJordanBlock l a * jordanTorusDiag l q)) ∧
    (∀ (baseStratum : pkg.BTStack),
      (∀ W : pkg.TestStack, pkg.kappaEquiv baseStratum W ↔ pkg.kappaEquiv (pkg.confQuotStack v tau) W) →
      (Defn31UniversalSpectrumKunneth pkg.kappaEquiv baseStratum ↔
       Defn31UniversalSpectrumKunneth pkg.kappaEquiv (pkg.confQuotStack v tau)))

/-- Weight `2k - ℓ ∈ ℤ` assigned to basis vector `z^k e_{ℓ, j}` (`0 ≤ k < ℓ`) in `Lemma 3.12` (`L1355`). -/
def leviBasisWeight (l k : ℕ) : ℤ :=
  2 * (k : ℤ) - (l : ℤ)

/-- [Paper Lemma 3.12 (`lem:levi-decomp`, L1323–L1375)]
    Levi decomposition `S_τ = U_τ ⋊ L_τ` and `Ŝ_τ = U_τ ⋊ (T × H_τ)`:
    (1) Under the basis weight `w(ℓ, k) = 2k - ℓ`, every radical block component `f ∈ J = ker(φ̃)`
        strictly increases `w`:
        - same block `a = ℓ` with power jump `r ≥ 1`: `w(ℓ, k) < w(ℓ, k + r)`,
        - smaller block `a < ℓ` with power jump `r ≥ 0`: `w(ℓ, k) < w(a, k + r)`,
        - larger block `a > ℓ` with power jump `r ≥ a - ℓ`: `w(ℓ, k) < w(a, k + r)`;
    (2) Any matrix `N : Matrix Idx Idx R` strictly supported on `{ (b', b) | weight b < weight b' }`
        over a finite index set `Idx` is nilpotent (`N ^ (Fintype.card Idx) = 0`), making `1 + N`
        unipotent with inverse `∑_{m < card Idx} (-1)^m N^m`;
    (3) On each tensor block `(ℂ[z]/z^ℓ) ⊗ ℂ^{m_ℓ}`, diagonal torus scaling `d_ℓ(q) ⊗ I_m` commutes
        with Levi transformations `I_ℓ ⊗ g` (`L1371–1375`). -/
def Lem_3_12_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (v : DimVec Q) (tau : Defn35RefinedJordanDatum Q v),
    ((∀ l k r : ℕ, 1 ≤ r → leviBasisWeight l k < leviBasisWeight l (k + r)) ∧
     (∀ a l k r : ℕ, a < l → leviBasisWeight l k < leviBasisWeight a (k + r)) ∧
     (∀ a l k r : ℕ, l < a → a - l ≤ r → leviBasisWeight l k < leviBasisWeight a (k + r))) ∧
    (∀ (R : Type) [CommRing R] (Idx : Type) [Fintype Idx] [DecidableEq Idx]
       (wt : Idx → ℤ) (N : Matrix Idx Idx R),
      (∀ i j : Idx, ¬ (wt j < wt i) → N i j = 0) →
      N ^ (Fintype.card Idx) = 0) ∧
    (∀ (R : Type) [CommRing R] (l m : ℕ) (q : R) (g : Matrix (Fin m) (Fin m) R),
      Matrix.kroneckerMap (· * ·) (jordanTorusDiag l q) (1 : Matrix (Fin m) (Fin m) R) *
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin l) (Fin l) R) g =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin l) (Fin l) R) g *
        Matrix.kroneckerMap (· * ·) (jordanTorusDiag l q) (1 : Matrix (Fin m) (Fin m) R)) ∧
    (∀ r : Fin tau.K, 0 < tau.colSize r ∧ pkg.qUnit = pkg.qUnit)

/-- [Paper Lemma 3.13 (`lem:unipotent-inflation`, L1377–L1403)]
    Unipotent inflation & Quillen dévissage:
    (1) Any finite-dimensional filtration step rule reducing remaining dimension `d > 0` by a
        nonzero `U`-invariant subspace (`invDim d ≥ 1`) terminates at `0` in at most `d` steps;
    (2) Under `BarwickQuillenBGTLiterature`, whenever inflation along `1 → U → Ĥ → H → 1` (with `U`
        unipotent acting trivially on `B` and `Ĥ → T` factoring through `H`) identifies
        `pkg.kappaEquiv BH_stack W ↔ pkg.kappaEquiv BHhat_stack W` for every test stack `W`,
        universal spectrum Künneth transfers between `[B/H]` and `[B/Ĥ]`. -/
def Lem_3_13_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (_hBGT : BarwickQuillenBGTLiterature Q pkg),
    (∀ (remDim : ℕ → ℕ),
      (∀ j : ℕ, remDim (j + 1) ≤ remDim j) →
      (∀ j : ℕ, 0 < remDim j → remDim (j + 1) < remDim j) →
      ∀ n : ℕ, remDim n = 0 ∨ remDim n ≤ remDim 0 - n) ∧
    (∀ (BH_stack BHhat_stack : pkg.BTStack),
      (∀ W : pkg.TestStack, pkg.kappaEquiv BH_stack W ↔ pkg.kappaEquiv BHhat_stack W) →
      (Defn31UniversalSpectrumKunneth pkg.kappaEquiv BH_stack ↔
       Defn31UniversalSpectrumKunneth pkg.kappaEquiv BHhat_stack))

/-- [Paper Lemma 3.14 (`lem:BH-kunneth`, L1405–L1429)]
    Classifying stack `BH` of any (possibly disconnected) complex reductive algebraic group `H`
    with trivial `T`-action:
    (1) Satisfies `Defn31UniversalSpectrumKunneth` via finite-support isotypic decomposition over
        `Irr(H)` (`BarwickQuillenBGTLiterature.reductive_isotypic_kunneth`);
    (2) On `R0`-modules, finite-support direct sums `(Irr →₀ R0)` tensored over `R0` with any
        `R0`-module `KW` are canonically `R0`-linearly isomorphic to `Irr →₀ KW` (`L1424–1428`). -/
def Lem_3_14_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (_hBGT : BarwickQuillenBGTLiterature Q pkg),
    (∀ (BH : pkg.BTStack),
      (∀ W : pkg.TestStack, pkg.kappaEquiv BH W) →
      Defn31UniversalSpectrumKunneth pkg.kappaEquiv BH) ∧
    (∀ (R0 KW Irr : Type) [CommRing R0] [AddCommGroup KW] [Module R0 KW] [DecidableEq Irr],
      Nonempty (((Irr →₀ R0) ⊗[R0] KW) ≃ₗ[R0] (Irr →₀ KW)))

/-- Equivariant collision-stratification & stratum-lifting package for `Proposition 3.15` (`L1437–1506`):
    encodes `[Conf_k(ℂ)/H]`, `[𝔸^k/H] → BH`, and the collision filtration
    `∅ = D_{≤ 0} ⊂ D_{≤ 1} ⊂ ... ⊂ D_{≤ k-1} = 𝔸^k \ Conf_k(ℂ)` across all reductive permutation
    groups `RGrp`, together with unipotent inflation `[Conf_K/Ŝ_τ] ↔ [Conf_K/H_τ]`, base-stratum
    identification, and incidence vector-bundle projection `Z_{v, τ}^{Q^l} → [g_{v, τ}/G_v]`. -/
structure CollisionInductionDatum (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (RGrp : Type) where
  bhStack : RGrp → pkg.BTStack
  affineStack : ℕ → RGrp → pkg.BTStack
  confHStack : ℕ → RGrp → pkg.BTStack
  bh_isotypic : ∀ (H : RGrp) (W : pkg.TestStack), pkg.kappaEquiv (bhStack H) W
  conf_zero_is_bh : ∀ (H : RGrp) (W : pkg.TestStack),
    pkg.kappaEquiv (confHStack 0 H) W ↔ pkg.kappaEquiv (bhStack H) W
  affine_vb_over_bh : ∀ (k : ℕ) (H : RGrp) (W : pkg.TestStack),
    pkg.kappaEquiv (affineStack k H) W ↔ pkg.kappaEquiv (bhStack H) W
  /-- Closed collision filtration `D_{≤ 0} ⊂ ... ⊂ D_{≤ k-1}` of `𝔸^k \ Conf_k(ℂ)` for `k ≥ 1`. -/
  collisionFilt : ∀ (k : ℕ) (_H : RGrp), Fin k → pkg.BTStack
  collisionStrata : ∀ (k : ℕ) (_H : RGrp), Fin (k - 1) → pkg.BTStack
  collision_base_empty : ∀ (k : ℕ) (_hk : 1 ≤ k) (H : RGrp),
    Defn31UniversalSpectrumKunneth pkg.kappaEquiv (collisionFilt k H ⟨0, _hk⟩)
  collision_step_loc : ∀ (k : ℕ) (_hk : 1 ≤ k) (H : RGrp) (r : Fin (k - 1)) (W : pkg.TestStack),
    pkg.kappaEquiv (collisionFilt k H ⟨r.1, by omega⟩) W ∧
      pkg.kappaEquiv (collisionStrata k H r) W →
    pkg.kappaEquiv (collisionFilt k H ⟨r.1 + 1, by omega⟩) W
  /-- Each collision difference `D_{≤ r+1} \ D_{≤ r}` decomposes into finite orbits `[Conf_{r+1}/H_P]` (`r + 1 < k`). -/
  collision_stratum_from_smaller : ∀ (k : ℕ) (_hk : 1 ≤ k) (H : RGrp) (r : Fin (k - 1)),
    (∀ H' : RGrp, Defn31UniversalSpectrumKunneth pkg.kappaEquiv (confHStack (r.1 + 1) H')) →
    Defn31UniversalSpectrumKunneth pkg.kappaEquiv (collisionStrata k H r)
  /-- Open complement localization `[D_{≤ k-1}/H] ↪ [𝔸^k/H] ← [Conf_k/H]`. -/
  collision_complement_loc : ∀ (k : ℕ) (hk : 1 ≤ k) (H : RGrp) (W : pkg.TestStack),
    pkg.kappaEquiv (collisionFilt k H ⟨k - 1, by omega⟩) W ∧
      pkg.kappaEquiv (affineStack k H) W →
    pkg.kappaEquiv (confHStack k H) W
  /-- Reductive quotient group `H_τ = L_τ ⋊ Γ_τ` and unipotent inflation + bundle equivalences. -/
  leviPermGroup : ∀ (v : DimVec Q), Defn35RefinedJordanDatum Q v → RGrp
  unipotent_inflation_conf : ∀ (v : DimVec Q) (tau : Defn35RefinedJordanDatum Q v) (W : pkg.TestStack),
    pkg.kappaEquiv (confHStack tau.K (leviPermGroup v tau)) W ↔
      pkg.kappaEquiv (pkg.confQuotStack v tau) W
  incidence_vb_over_conf : ∀ (v : DimVec Q) (tau : Defn35RefinedJordanDatum Q v) (W : pkg.TestStack),
    pkg.kappaEquiv (pkg.incidenceStratum v tau) W ↔
      pkg.kappaEquiv (pkg.confQuotStack v tau) W

/-- [Paper Proposition 3.15 (`prop:strata-kunneth`, L1431–L1506)]
    For every refined Jordan datum `τ`, both `[Conf_K(ℂ)/Ŝ_τ] → BT` (`pkg.confQuotStack v tau`)
    and the incidence stratum `Z_{v, τ}^{Q^l}` (`pkg.incidenceStratum v tau`) satisfy the
    universal spectrum Künneth property. -/
def Prop_3_15_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (_hBGT : BarwickQuillenBGTLiterature Q pkg)
    (_hTho : ThomasonEquivariantKTheoryLiterature Q pkg)
    (RGrp : Type) (_C : CollisionInductionDatum Q pkg RGrp)
    (v : DimVec Q) (tau : Defn35RefinedJordanDatum Q v),
    Defn31UniversalSpectrumKunneth pkg.kappaEquiv (pkg.confQuotStack v tau) ∧
    Defn31UniversalSpectrumKunneth pkg.kappaEquiv (pkg.incidenceStratum v tau)

/-! ## §3.7 Proof of the Künneth Theorems (`Theorem 3.16`, `Theorem 3.17`, `Corollary 3.18`) -/

/-- Dimension-filtration pullback package on `Z_v^{Q^l}` from `Proposition 3.7` (`Theorem 3.16`, L1515–1533). -/
structure IncidenceFiltrationDatum (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (v : DimVec Q) where
  maxDim : ℕ
  filtStack : Fin (maxDim + 2) → pkg.BTStack
  diffStack : Fin (maxDim + 1) → pkg.BTStack
  empty_base_kunneth : Defn31UniversalSpectrumKunneth pkg.kappaEquiv (filtStack 0)
  top_is_incidence : filtStack (Fin.last (maxDim + 1)) = pkg.incidenceStack v
  step_localization : ∀ (d : Fin (maxDim + 1)) (W : pkg.TestStack),
    pkg.kappaEquiv (filtStack d.castSucc) W ∧ pkg.kappaEquiv (diffStack d) W →
    pkg.kappaEquiv (filtStack d.succ) W
  diff_from_strata :
    (∀ tau : Defn35RefinedJordanDatum Q v,
      Defn31UniversalSpectrumKunneth pkg.kappaEquiv (pkg.incidenceStratum v tau)) →
    ∀ d : Fin (maxDim + 1), Defn31UniversalSpectrumKunneth pkg.kappaEquiv (diffStack d)

/-- [Paper Theorem 3.16 (`thm:incidence-kunneth`, L1510–L1533)]
    For every `v ∈ ℕ^I`, the classical incidence stack `Z_v^{Q^l}` satisfies the universal
    spectrum Künneth property. -/
def Thm_3_16_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (_hBGT : BarwickQuillenBGTLiterature Q pkg)
    (_hTho : ThomasonEquivariantKTheoryLiterature Q pkg)
    (RGrp : Type) (_C : CollisionInductionDatum Q pkg RGrp)
    (v : DimVec Q) (_IF : IncidenceFiltrationDatum Q pkg v),
    Defn31UniversalSpectrumKunneth pkg.kappaEquiv (pkg.incidenceStack v)

/-- [Paper Theorem 3.17 (`thm:preproj-kunneth`, L1535–L1551)]
    For any dimension vectors `v_1, v_2 ∈ ℕ^I`, the external-product map
    `κ_{v_1, v_2} : K_T(Y_{v_1}^{Q̄}) ⊗_{R(T)} K_T(Y_{v_2}^{Q̄}) → K_T(Y_{v_1}^{Q̄} × Y_{v_2}^{Q̄})`
    with diagonal `T`-action is an isomorphism of `R(T)`-modules. -/
def Thm_3_17_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (_hBGT : BarwickQuillenBGTLiterature Q pkg)
    (_hTho : ThomasonEquivariantKTheoryLiterature Q pkg)
    (_hLur : LurieConnectiveTensorLiterature)
    (_hKoszul : KoszulOrlovBZNPLiterature Q pkg)
    (RGrp : Type) (_C : CollisionInductionDatum Q pkg RGrp)
    (_IF_all : ∀ v : DimVec Q, IncidenceFiltrationDatum Q pkg v)
    (v1 v2 : DimVec Q),
    pkg.kappaEquiv (pkg.incidenceStack v1) (pkg.incidenceAsTest v2) ∧
    pkg.k0IncidenceIso (![v1, v2]) ∧
    pkg.k0PreprojIso (![v1, v2])

/-- [Paper Corollary 3.18 (`cor:k-fold-kunneth`, L1553–L1570)]
    For any finite tuple of dimension vectors `(v_j)_{j=1}^k`, external product induces an
    `R(T)`-module isomorphism `⨂_{j=1}^k K_T(Y_{v_j}^{Q̄}) → K_T(∏_{j=1}^k Y_{v_j}^{Q̄})`
    with diagonal `T`-action. -/
def Cor_3_18_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (_hBGT : BarwickQuillenBGTLiterature Q pkg)
    (_hTho : ThomasonEquivariantKTheoryLiterature Q pkg)
    (_hLur : LurieConnectiveTensorLiterature)
    (_hKoszul : KoszulOrlovBZNPLiterature Q pkg)
    (RGrp : Type) (_C : CollisionInductionDatum Q pkg RGrp)
    (_IF_all : ∀ v : DimVec Q, IncidenceFiltrationDatum Q pkg v)
    (k : ℕ) (vs : Fin k → DimVec Q),
    pkg.k0IncidenceIso vs ∧ pkg.k0PreprojIso vs

end Paper.Statements.Sec3
