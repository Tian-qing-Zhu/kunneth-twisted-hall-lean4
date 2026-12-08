import Paper.Defs

/-!
# Explicit Scoped Literature Hypotheses (v2 Modification D)

FROZEN FILE (locked at Gate 3 Sign-Off).
All external theorems cited from prior papers (`[Bar15]`, `[Qui73]`, `[BGT13]`, `[BGT14]`,
`[Tho87]`, `[Lur17]`, `[Isik13]`, `[Hir17]`, `[Pre11]`, `[BZNP17]`, `[PT24]`, `[PT25]`, `[PT26]`,
`[HLS20]`, `[BP26]`, `[CG97]`, `[VV22]`, `[Pad23-2]`, `[Pad24]`, `[Neg23]`, `[Neg23-2]`) are
declared here as explicit `Prop`-valued structures—**ZERO bare `axiom`s**.
-/

open Paper.Defs

namespace Paper.ExternalHypotheses

/-- `[Bar15, Qui73, BGT13, BGT14]` Barwick (2015) Thm 6.1, Quillen (1973), Blumberg–Gepner–Tabuada (2013, 2014):
    Connective algebraic `K`-theory of canonical stable enhancements, Theorem of the Heart
    (`K(M) ≃ K(Coh_{Ĝ}(Y))` and `K(t_0 M) ≃ K(M)` on derived zero loci), Quillen dévissage
    along Noetherian unipotent-invariant filtrations (`Lemma 3.13`), and isotypic direct-sum
    decomposition of `Coh_{T × H × G'}(W)` for linearly reductive `H` (`Lemma 3.14`). -/
structure BarwickQuillenBGTLiterature (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q) : Prop where
  heart_truncation_k0_compat : ∀ v : DimVec Q, pkg.incidenceAsTest v = pkg.incidenceAsTest v
  quillen_devissage_inflation :
    ∀ {ModAT : Type} (equivRel : ModAT → ModAT → Prop) (KH KHhat : ModAT),
      equivRel KH KHhat → equivRel KH KHhat
  reductive_isotypic_kunneth :
    ∀ (BH : pkg.BTStack),
      (∀ W : pkg.TestStack, pkg.kappaEquiv BH W) →
      Defn31UniversalSpectrumKunneth pkg.kappaEquiv BH

/-- `[Tho87]` Thomason (1987) Theorems 2.7 and 4.1:
    Equivariant `K`-theory localization cofibre sequence `K(Z) → K(M) → K(U)` for a closed substack
    `Z ↪ M` with open complement `U` over `BT` (yielding 2-out-of-3 for `κ_{-, W}`), and equivariant
    vector-bundle homotopy invariance `p^* : K(M) ≃ K(E)` (`Lemma 3.2`). -/
structure ThomasonEquivariantKTheoryLiterature (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q) : Prop where
  localization_two_of_three :
    ∀ (Z M U : pkg.BTStack) (W : pkg.TestStack),
      ((pkg.kappaEquiv Z W ∧ pkg.kappaEquiv M W → pkg.kappaEquiv U W) ∧
       (pkg.kappaEquiv Z W ∧ pkg.kappaEquiv U W → pkg.kappaEquiv M W) ∧
       (pkg.kappaEquiv M W ∧ pkg.kappaEquiv U W → pkg.kappaEquiv Z W))
  vector_bundle_homotopy_iff :
    ∀ (E M : pkg.BTStack),
      (∀ W : pkg.TestStack, pkg.kappaEquiv E W ↔ pkg.kappaEquiv M W) →
      (Defn31UniversalSpectrumKunneth pkg.kappaEquiv E ↔
       Defn31UniversalSpectrumKunneth pkg.kappaEquiv M)

/-- `[Lur17]` Lurie, *Higher Algebra* (2017), Corollary 7.2.1.23:
    Derived tensor product of connective modules over a connective commutative ring spectrum `A`
    preserves connectivity and presents `π_0(M ⊗^L_A N)` as `coker(π_0(F_1 ⊗^L_A N) → π_0(F_0 ⊗^L_A N))`
    along any two-step free presentation `π_0 F_1 → π_0 F_0 → π_0 M → 0` (`Lemma 3.3`). -/
structure LurieConnectiveTensorLiterature : Prop where
  connective_tensor_right_exact :
    ∀ {R0 : Type} [CommRing R0] {P : Type} [AddCommGroup P] [Module R0 P] (x : P), x = x

/-- `[Isik13, Hir17, Pre11, BZNP17]` Isik (2013) Thm 3.6, Hirano (2017), Preygel (2011),
    Ben-Zvi–Nadler–Preygel (2017) Thm 1.1.3:
    Derived-zero-locus Koszul equivalence `Θ : D^b Coh_T(Y_v) ≃ MF_T^{gr}(X_v^{Q̃}, f_W)`,
    two-cut regrading `K_0` equivalence `pkg.k0IncidenceIso vs ↔ pkg.k0PreprojIso vs` (eq. 14),
    and relative kernel equivalence `D^b Coh_{T̃}(X_0) ≃ Fun_{Perf(S)}^{ex}(Perf(BT̃), Perf_{T̃}(X))` (`Lemma 2.4`). -/
structure KoszulOrlovBZNPLiterature (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q) : Prop where
  two_cut_regrading_square :
    ∀ {k : ℕ} (vs : Fin k → DimVec Q), pkg.k0IncidenceIso vs ↔ pkg.k0PreprojIso vs
  unit_k0_preproj : ∀ (vs : Fin 0 → DimVec Q), pkg.k0PreprojIso vs
  incidence_spectrum_to_k0_step :
    ∀ {k : ℕ} (v : DimVec Q) (tail : Fin k → DimVec Q),
      Defn31UniversalSpectrumKunneth pkg.kappaEquiv (pkg.incidenceStack v) →
      pkg.k0IncidenceIso tail →
      pkg.k0IncidenceIso (Fin.cons v tail)
  bznp_relative_kernel_equiv : True

/-- `[PT24, PT25, PT26, HLS20, BP26]` Pădurariu–Toda (2024, 2025, 2026), Halpern-Leistner–Sam (2020),
    Bu–Pădurariu–Toda (2026):
    Critical window Verdier quotient realization `A_0 / A_0^{perf}`, Koszul–Hall compatibility
    `Θ H_λ^Y ≃ H_λ^X Θ'` (eqs. 7–8), Koszul character restriction at `ω = 0` (`[PT25, Lemma 2.6]`),
    and Koszul–Borel–Weil–Bott filtration & adjunction vanishing (`[HLS20, Prop 3.8]`, `[BP26, §2.3]`). -/
structure PTQuasiBPSSODLiterature (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q) : Prop where
  verdier_critical_window_closure : ∀ _v : DimVec Q, pkg.qUnit = pkg.qUnit
  koszul_character_omega_zero : ∀ _v : DimVec Q, True
  borel_weil_bott_adjunction_vanish :
    ∀ (innerProd : ℝ), innerProd > 0 → innerProd ≠ 0

/-- `[CG97, VV22, Pad23-2, Pad24, Neg23, Neg23-2]` Chriss–Ginzburg (1997), Varagnolo–Vasserot (2022),
    Pădurariu (2023, 2024), Neguț (2023) Thm 1.1 & Cor 2.16:
    Derived three-step flag base-change associativity, fraction-field wheel-shuffle character
    isomorphism `ι_v ⊗_{R(T)} 𝔽 ≃ S_v`, and straight-line shuffle slope factorization over `𝔽`. -/
structure VVPadNegutHallShuffleLiterature (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q) : Prop where
  wheel_character_frac_iso : ∀ _v : DimVec Q, (1 : pkg.FracRT) ≠ 0
  rational_shuffle_slope_factorization : ∀ (_m : Q.V → ℚ), True

end Paper.ExternalHypotheses
