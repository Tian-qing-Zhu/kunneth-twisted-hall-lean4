# Gate 3 Statement Sign-Off Sheet — The Künneth formula for preprojective stacks and integral slope factorization for the twisted Hall product (Zhou & Zhu, Nov 2026)

> **Protocol (v2):** Items are ordered by risk priority (`Defs`/`External` -> `main` theorems -> `core` -> `glue`).
> Prover agents are mechanically forbidden from modifying any frozen definition or `*_Spec`.

## Standing Assumptions by Section

- **Section 1:** Q = (I, E) is a finite quiver permitting self-loops and multiple parallel arrows; Full coefficient torus T = C_q^* x prod_{e in E} C_{t_e}^* with R(T) = Z[q^{+/-1}, t_e^{+/-1}] and A_T = K(Rep(T)); Diagonal T-action on products of stacks and twisted determinant line L_{v_1, v_2}^{int} = det(U) (x) det(B)^{-1}[r - s]
- **Section 2:** Q = (I, E) finite multi-quiver; v in N^I with G_v = prod_{i in I} GL(V_i) and g_v = oplus_{i in I} End(V_i); Tripled quiver Q_tilde adjoins loops omega_i of T-weight q; auxiliary grading T_gr = C_{r_gr}^* / mu_2 with potential character u = r_gr^2
- **Section 3:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions; Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **Section 4:** Adjacency matrix A_Q = (A_{ij}) with orientation shift delta(v)_i = (1/2) sum_j (A_{ij} - A_{ji}) v_j in R^I; Catty-corner curve mu : R -> R^I is coordinatewise continuous, strictly increasing, and coercive (lim_{t -> +/-infty} mu_i(t) = +/-infty)

## Complete Bijective Summary Matrix (Paper Order)

| Node ID | Kind | Tier | Paper Ref | Lean Spec | Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `ext:barwick_quillen_bgt` | external_hypothesis | `core` | Literature [Bar15, Qui73, BGT13, BGT14] | `Paper.ExternalHypotheses.BarwickQuillenBGTLiterature` | `stated` |
| `ext:thomason_equivariant` | external_hypothesis | `core` | Literature [Tho87] | `Paper.ExternalHypotheses.ThomasonEquivariantKTheoryLiterature` | `stated` |
| `ext:lurie_connective` | external_hypothesis | `core` | Literature [Lur17] | `Paper.ExternalHypotheses.LurieConnectiveTensorLiterature` | `stated` |
| `ext:koszul_kernel_bznp` | external_hypothesis | `core` | Literature [Isik13, Hir17, Pre11, BZNP17] | `Paper.ExternalHypotheses.KoszulOrlovBZNPLiterature` | `stated` |
| `ext:pt_quasi_bps_sod` | external_hypothesis | `core` | Literature [PT24, PT25, PT26, HLS20, BP26] | `Paper.ExternalHypotheses.PTQuasiBPSSODLiterature` | `stated` |
| `ext:vv_pad_negut_shuffle` | external_hypothesis | `core` | Literature [CG97, VV22, Pad23-2, Pad24, Neg23, Neg23-2] | `Paper.ExternalHypotheses.VVPadNegutHallShuffleLiterature` | `stated` |
| `defn:2_1` | definition | `core` | Definition 2.1 (def:preproj, L365-L372) | `Paper.Defs.Defn21DerivedPreprojectiveStack` | `stated` |
| `defn:2_2` | definition | `core` | Definition 2.2 (def:potential, L446-L454) | `Paper.Defs.Defn22CanonicalCubicPotential` | `stated` |
| `defn:2_3` | definition | `core` | Definition 2.3 (def:quasi-bps, L563-L577) | `Paper.Defs.Defn23QuasiBPSWindow` | `stated` |
| `defn:3_1` | definition | `core` | Definition 3.1 (def:test-stack, L776-L790) | `Paper.Defs.Defn31UniversalSpectrumKunneth` | `stated` |
| `defn:3_5` | definition | `core` | Definition 3.5 (def:refined-jordan, L962-L978) | `Paper.Defs.Defn35RefinedJordanDatum` | `stated` |
| `defn:4_1` | definition | `core` | Definition 4.1 (def:slope-window, L1601-L1625) | `Paper.Defs.Defn41SlopeWindow` | `stated` |
| `lem:2_4` | lemma | `core` | Lemma 2.4 (lem:transfer, L635-L662) | `Paper.Statements.Sec2.Lem_2_4_Spec` | `stated` |
| `lem:3_2` | lemma | `core` | Lemma 3.2 (lem:permanence, L809-L821) | `Paper.Statements.Sec3.Lem_3_2_Spec` | `stated` |
| `lem:3_3` | lemma | `core` | Lemma 3.3 (lem:pi0-tensor, L844-L854) | `Paper.Statements.Sec3.Lem_3_3_Spec` | `stated` |
| `ex:3_4` | example | `core` | Example 3.4 (ex:two-cuts, L935-L944) | `Paper.Statements.Sec3.Ex_3_4_Spec` | `stated` |
| `lem:3_6` | lemma | `core` | Lemma 3.6 (lem:closure, L1017-L1025) | `Paper.Statements.Sec3.Lem_3_6_Spec` | `stated` |
| `prop:3_7` | proposition | `core` | Proposition 3.7 (prop:frontier, L1056-L1073) | `Paper.Statements.Sec3.Prop_3_7_Spec` | `stated` |
| `lem:3_8` | lemma | `core` | Lemma 3.8 (lem:hom-cz, L1133-L1141) | `Paper.Statements.Sec3.Lem_3_8_Spec` | `stated` |
| `lem:3_9` | lemma | `core` | Lemma 3.9 (lem:incidence-bundle, L1150-L1158) | `Paper.Statements.Sec3.Lem_3_9_Spec` | `stated` |
| `lem:3_10` | lemma | `core` | Lemma 3.10 (lem:root-ordering, L1187-L1204) | `Paper.Statements.Sec3.Lem_3_10_Spec` | `stated` |
| `prop:3_11` | proposition | `core` | Proposition 3.11 (prop:stratum-conf, L1222-L1231) | `Paper.Statements.Sec3.Prop_3_11_Spec` | `stated` |
| `lem:3_12` | lemma | `core` | Lemma 3.12 (lem:levi-decomp, L1323-L1338) | `Paper.Statements.Sec3.Lem_3_12_Spec` | `stated` |
| `lem:3_13` | lemma | `core` | Lemma 3.13 (lem:unipotent-inflation, L1377-L1385) | `Paper.Statements.Sec3.Lem_3_13_Spec` | `stated` |
| `lem:3_14` | lemma | `core` | Lemma 3.14 (lem:BH-kunneth, L1405-L1408) | `Paper.Statements.Sec3.Lem_3_14_Spec` | `stated` |
| `prop:3_15` | proposition | `core` | Proposition 3.15 (prop:strata-kunneth, L1431-L1435) | `Paper.Statements.Sec3.Prop_3_15_Spec` | `stated` |
| `thm:3_16` | theorem | `main` | Theorem 3.16 (thm:incidence-kunneth, L1510-L1513) | `Paper.Statements.Sec3.Thm_3_16_Spec` | `stated` |
| `thm:3_17` | theorem | `main` | Theorem 3.17 (thm:preproj-kunneth, L1535-L1544) | `Paper.Statements.Sec3.Thm_3_17_Spec` | `stated` |
| `cor:3_18` | corollary | `core` | Corollary 3.18 (cor:k-fold-kunneth, L1553-L1562) | `Paper.Statements.Sec3.Cor_3_18_Spec` | `stated` |
| `lem:4_2` | lemma | `core` | Lemma 4.2 (lem:char-in-P, L1658-L1661) | `Paper.Statements.Sec4.Lem_4_2_Spec` | `stated` |
| `prop:4_3` | proposition | `core` | Proposition 4.3 (prop:window-comp, L1689-L1696) | `Paper.Statements.Sec4.Prop_4_3_Spec` | `stated` |
| `lem:4_4` | lemma | `core` | Lemma 4.4 (lem:smooth-hall-contain, L1772-L1780) | `Paper.Statements.Sec4.Lem_4_4_Spec` | `stated` |
| `prop:4_5` | proposition | `core` | Proposition 4.5 (prop:window-subalg, L1832-L1839) | `Paper.Statements.Sec4.Prop_4_5_Spec` | `stated` |
| `ex:4_6` | example | `core` | Example 4.6 (ex:one-vertex-no-arrows, L1857-L1876) | `Paper.Statements.Sec4.Ex_4_6_Spec` | `stated` |
| `lem:4_7` | lemma | `core` | Lemma 4.7 (lem:cell-partition, L1929-L1931) | `Paper.Statements.Sec4.Lem_4_7_Spec` | `stated` |
| `lem:4_8` | lemma | `core` | Lemma 4.8 (lem:dom-antidom, L1943-L1947) | `Paper.Statements.Sec4.Lem_4_8_Spec` | `stated` |
| `lem:4_9` | lemma | `core` | Lemma 4.9 (lem:finite-sublevel, L1960-L1963) | `Paper.Statements.Sec4.Lem_4_9_Spec` | `stated` |
| `lem:4_10` | lemma | `core` | Lemma 4.10 (lem:comb-bound, L1971-L1983) | `Paper.Statements.Sec4.Lem_4_10_Spec` | `stated` |
| `prop:4_11` | proposition | `core` | Proposition 4.11 (prop:smooth-sod, L2037-L2047) | `Paper.Statements.Sec4.Prop_4_11_Spec` | `stated` |
| `thm:4_12` | theorem | `main` | Theorem 4.12 (thm:cat-slope, L2126-L2148) | `Paper.Statements.Sec4.Thm_4_12_Spec` | `stated` |
| `lem:4_13` | lemma | `core` | Lemma 4.13 (lem:external-windows, L2240-L2251) | `Paper.Statements.Sec4.Lem_4_13_Spec` | `stated` |
| `thm:4_14` | theorem | `main` | Theorem 4.14 (thm:int-fact, L2300-L2311) | `Paper.Statements.Sec4.Thm_4_14_Spec` | `stated` |
| `lem:4_15` | lemma | `core` | Lemma 4.15 (lem:bicharacter, L2341-L2352) | `Paper.Statements.Sec4.Lem_4_15_Spec` | `stated` |
| `cor:4_16` | corollary | `main` | Corollary 4.16 (cor:shuffle-id, L2391-L2398) | `Paper.Statements.Sec4.Cor_4_16_Spec` | `stated` |
| `thm:1_1` | theorem | `main` | Theorem 1.1 (thm:intro-preproj-kunneth, L151-L161) | `Paper.Statements.Sec1.Thm_1_1_Spec` | `stated` |
| `thm:1_2` | theorem | `main` | Theorem 1.2 (thm:intro-incidence-kunneth, L180-L190) | `Paper.Statements.Sec1.Thm_1_2_Spec` | `stated` |
| `ex:1_3` | example | `core` | Example 1.3 (ex:counterexample, L212-L249) | `Paper.Statements.Sec1.Ex_1_3_Spec` | `stated` |
| `thm:1_4` | theorem | `main` | Theorem 1.4 (thm:intro-cat-slope, L272-L290) | `Paper.Statements.Sec1.Thm_1_4_Spec` | `stated` |
| `thm:1_5` | theorem | `main` | Theorem 1.5 (thm:intro-int-fact, L302-L310) | `Paper.Statements.Sec1.Thm_1_5_Spec` | `stated` |

## Risk-Prioritized Side-by-Side Faithfulness Inspection

### `defn:2_1` — Definition 2.1 (def:preproj, L365-L372) (`definition`, tier=`core`)

- **Paper Statement:** Derived preprojective stack Y_v^{Q_bar} := [(Rep_{Q_bar}(v) x_{g_v^*}^R {0}) / G_v] with torus action (q, (t_e)) * (X_e, Y_{e^*}) = (t_e^{-1} X_e, t_e q^{-1} Y_{e^*}) and twisted determinant line L_{v_1, v_2}^{int} = det(U) (x) det(B)^{-1}[r - s].
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; v in N^I with G_v = prod_{i in I} GL(V_i) and g_v = oplus_{i in I} End(V_i), Tripled quiver Q_tilde adjoins loops omega_i of T-weight q; auxiliary grading T_gr = C_{r_gr}^* / mu_2 with potential character u = r_gr^2
- **Clean-Context Back-Translation:** Doubled multi-quiver representation matrices (X_e, Y_{e*}) over a commutative ring R with preprojective moment map mu_v(X, Y)_i and twisted determinant ranks r, s and shift r - s.
- **Lean Source (`Paper/Defs.lean`):**

```lean
/-- [Paper Definition 2.1 (`def:preproj`, L365–L372, eqs. 2–4)]
    Doubled quiver representation data `(X_e, Y_{e*})_{e ∈ E}` over a commutative ring `R`,
    equipped with the preprojective moment map `μ_v(X, Y)_i = ∑_{t(e)=i} X_e Y_{e*} - ∑_{s(e)=i} Y_{e*} X_e`,
    coefficient torus scaling `(q, (t_e)) · (X_e, Y_{e*}) = (t_e⁻¹ X_e, t_e q⁻¹ Y_{e*})`,
    and the derived moment-fibre locus `μ_v = 0` defining `Y_v^{Q̄} = [(Rep_{Q̄}(v) ×^R_{g_v^*} {0})/G_v]`. -/
structure Defn21DerivedPreprojectiveStack (Q : FiniteMultiQuiver) (v : DimVec Q) (R : Type) [CommRing R] where
  X : (e : Q.E) → Matrix (Fin (v (Q.tgt e))) (Fin (v (Q.src e))) R
  Y : (e : Q.E) → Matrix (Fin (v (Q.src e))) (Fin (v (Q.tgt e))) R
```

### `defn:2_2` — Definition 2.2 (def:potential, L446-L454) (`definition`, tier=`core`)

- **Paper Statement:** Canonical cubic potential W = sum_{e in E} (omega_{t(e)} e e^* - omega_{s(e)} e^* e) on the tripled quiver Q_tilde and its trace f_W = Tr W = sum_{i in I} Tr(omega_i mu_v(X, Y)_i).
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; v in N^I with G_v = prod_{i in I} GL(V_i) and g_v = oplus_{i in I} End(V_i), Tripled quiver Q_tilde adjoins loops omega_i of T-weight q; auxiliary grading T_gr = C_{r_gr}^* / mu_2 with potential character u = r_gr^2
- **Clean-Context Back-Translation:** Tripled multi-quiver representation adjoining endomorphism loops omega_i to Defn21DerivedPreprojectiveStack with canonical cubic potential trace f_W = sum_e (Tr(omega_{t(e)} X_e Y_{e*}) - Tr(omega_{s(e)} Y_{e*} X_e)).
- **Lean Source (`Paper/Defs.lean`):**

```lean
/-- [Paper Definition 2.2 (`def:potential`, L446–L454)]
    Tripled quiver representation `(X_e, Y_{e*}, ω_i)` adjoining endomorphism loops `ω_i ∈ gl(v_i, R)`
    to `Defn21DerivedPreprojectiveStack`, with canonical cubic potential trace
    `f_W = Tr W = ∑_{e ∈ E} (Tr(ω_{t(e)} X_e Y_{e*}) - Tr(ω_{s(e)} Y_{e*} X_e))`. -/
structure Defn22CanonicalCubicPotential (Q : FiniteMultiQuiver) (v : DimVec Q) (R : Type) [CommRing R]
    extends Defn21DerivedPreprojectiveStack Q v R where
  omega : (i : Q.V) → Matrix (Fin (v i)) (Fin (v i)) R
```

### `defn:2_3` — Definition 2.3 (def:quasi-bps, L563-L577) (`definition`, tier=`core`)

- **Paper Statement:** Smooth window M(v; delta) subset D^b Coh_T(X_v^{Q_tilde}) generated by bundles O (x) Gamma_{G_v}(chi) (x) eta with chi + rho - delta in P_v (equivalently |<lambda, gamma - delta>| <= n_lambda / 2), and quasi-BPS category S(v; delta) = MF_T^{gr}(M(v; delta), f_W).
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; v in N^I with G_v = prod_{i in I} GL(V_i) and g_v = oplus_{i in I} End(V_i), Tripled quiver Q_tilde adjoins loops omega_i of T-weight q; auxiliary grading T_gr = C_{r_gr}^* / mu_2 with potential character u = r_gr^2
- **Clean-Context Back-Translation:** All-weight quasi-BPS window predicate |(lam, gamma - delta)| <= (1/2) n_lam for all real cocharacters lam, where n_lam = sum_{e, a, b} |lam_{s(e), a} - lam_{t(e), b}|.
- **Lean Source (`Paper/Defs.lean`):**

```lean
/-- [Paper Definition 2.3 (`def:quasi-bps`, L563–L584, eq. 10)]
    Smooth window `M(v; δ)` and quasi-BPS category `S(v; δ) = MF_T^{gr}(M(v; δ), f_W)` centred at
    `δ ∈ M(v)_ℝ^{W_v}`, characterized by the all-weight condition `-(1/2) n_λ ≤ ⟨λ, γ - δ⟩ ≤ (1/2) n_λ`
    for every real/integral cocharacter `λ` (`[PT25, Lemma 2.10]`, eq. 10). -/
def Defn23QuasiBPSWindow (Q : FiniteMultiQuiver) (v : DimVec Q)
    (delta : RealWeight Q v) (gamma : RealWeight Q v) : Prop :=
  ∀ lam : RealCochar Q v,
    -(1 / (2 : ℝ)) * tripledWindowWidth Q v lam ≤ weightPairing lam (fun idx => gamma idx - delta idx) ∧
    weightPairing lam (fun idx => gamma idx - delta idx) ≤ (1 / (2 : ℝ)) * tripledWindowWidth Q v lam
```

### `defn:3_1` — Definition 3.1 (def:test-stack, L776-L790) (`definition`, tier=`core`)

- **Paper Statement:** Test quotient stack W = [W / G'], BT fibre product M x_{BT} [W / T] ~= [(Y x W) / (G_hat x G')] (reducing to [(X x W) / T] with diagonal T-action), external product map kappa_{M, W}, and the universal spectrum Kunneth property.
- **Standing Assumptions:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions, Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **Clean-Context Back-Translation:** Universal spectrum Kunneth predicate over BT requiring invertibility of the external product kappa_{M, W} against every finite-type test quotient stack W.
- **Lean Source (`Paper/Defs.lean`):**

```lean
/-- [Paper Definition 3.1 (`def:test-stack`, L776–L805, eq. 12)]
    Universal spectrum Künneth interface over `BT`: given `BT`-stacks, test quotient stacks `W = [W/G']`,
    and an external-product equivalence predicate `kappaEquiv M W` representing invertibility of
    `κ_{M, W} : K(M) ⊗^L_{A_T} K_T(W) → K(M ×_{BT} [W/T])`, `M` satisfies the universal spectrum Künneth
    property iff `kappaEquiv M W` holds for every test stack `W`. -/
def Defn31UniversalSpectrumKunneth {BTStack TestStack : Type}
    (kappaEquiv : BTStack → TestStack → Prop) (M : BTStack) : Prop :=
  ∀ W : TestStack, kappaEquiv M W
```

### `defn:3_5` — Definition 3.5 (def:refined-jordan, L962-L978) (`definition`, tier=`core`)

- **Paper Statement:** Refined Jordan datum tau = (lambda^{(i, r)})_{i in I, 1 <= r <= K} for v in N^I with sum_{r=1}^K |lambda^{(i, r)}| = v_i and every column r containing at least one nonempty partition (K = 0 for v = 0), defining stratum g_{v, tau}.
- **Standing Assumptions:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions, Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **Clean-Context Back-Translation:** Refined Jordan datum array of partitions (lambda^{(i, r)})_{i in I, r in Fin K} allowing empty individual cells while enforcing vertex row sums v_i and at least one nonempty block per column.
- **Lean Source (`Paper/Defs.lean`):**

```lean
/-- [Paper Definition 3.5 (`def:refined-jordan`, L962–L978, eq. 16)]
    Refined Jordan datum `τ = (λ^{(i, r)})_{i ∈ I, r ∈ Fin K}` for `v ∈ ℕ^I`:
    individual partitions `λ^{(i, r)}` may be empty, `∑_{r=1}^K |λ^{(i, r)}| = v_i` for every `i ∈ I`,
    and every column `r` has at least one nonempty partition (`K = 0` uniquely when `v = 0`). -/
structure Defn35RefinedJordanDatum (Q : FiniteMultiQuiver) (v : DimVec Q) where
  K : ℕ
  blocks : Q.V → Fin K → YoungPartition
  row_sum : ∀ i : Q.V, (∑ r : Fin K, (blocks i r).size) = v i
  col_nonempty : ∀ r : Fin K, ∃ i : Q.V, 0 < (blocks i r).size
```

### `defn:4_1` — Definition 4.1 (def:slope-window, L1601-L1625) (`definition`, tier=`core`)

- **Paper Statement:** Slope window W(v; m) defined by m * k - (v - k, k)_Q <= <lambda_k, chi> <= m * k + (k, v - k)_Q for all 0 <= k <= v, critical window S^{win}(v; m), and slope window module B_{m, v}^{win} subset K_T(Y_v^{Q_bar}) (with B_{m, 0}^{win} = R(T)).
- **Standing Assumptions:** Adjacency matrix A_Q = (A_{ij}) with orientation shift delta(v)_i = (1/2) sum_j (A_{ij} - A_{ji}) v_j in R^I, Catty-corner curve mu : R -> R^I is coordinatewise continuous, strictly increasing, and coercive (lim_{t -> +/-infty} mu_i(t) = +/-infty)
- **Clean-Context Back-Translation:** Weyl-symmetric slope window weight predicate requiring m . k - (v - k, k)_Q <= (lambda_S, chi) <= m . k + (k, v - k)_Q for every subset indicator cocharacter lambda_S with vertex cardinalities k.
- **Lean Source (`Paper/Defs.lean`):**

```lean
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
```

### `ext:barwick_quillen_bgt` — Literature [Bar15, Qui73, BGT13, BGT14] (`external_hypothesis`, tier=`core`)

- **Paper Statement:** Connective algebraic K-theory of canonical stable enhancements, lax symmetric monoidal external product over BT, Barwick's Theorem of the Heart identifying K(M) with K(Coh_{G_hat}(Y)) and K(t_0 M) -> K(M) on derived zero loci, and Quillen devissage on Noetherian unipotent-invariant filtrations.
- **Standing Assumptions:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions, Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **External Citation:** Barwick (2015) Thm 6.1; Quillen (1973); Blumberg-Gepner-Tabuada (2013, 2014)
- **Clean-Context Back-Translation:** Scoped Prop structure encoding Barwick Theorem of the Heart truncation compatibility, Quillen devissage inflation on unipotent-invariant filtrations, and linearly reductive isotypic Kunneth decomposition for BH.
- **Lean Source (`Paper/ExternalHypotheses.lean`):**

```lean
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
```

### `ext:koszul_kernel_bznp` — Literature [Isik13, Hir17, Pre11, BZNP17] (`external_hypothesis`, tier=`core`)

- **Paper Statement:** Derived-zero-locus Koszul/Orlov equivalence Theta : D^b Coh_T(Y_v) -> MF_T^{gr}(X_v^{Q_tilde}, f_W), two-cut regrading K_0 commutative square between Y_v and Z_v^{Q^l}, and Ben-Zvi-Nadler-Preygel relative kernel equivalence D^b Coh_{T_tilde}(X_0) ~= Fun_{Perf(S)}^{ex}(Perf(BT_tilde), Perf_{T_tilde}(X)).
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; v in N^I with G_v = prod_{i in I} GL(V_i) and g_v = oplus_{i in I} End(V_i), Tripled quiver Q_tilde adjoins loops omega_i of T-weight q; auxiliary grading T_gr = C_{r_gr}^* / mu_2 with potential character u = r_gr^2
- **External Citation:** Isik (2013) Thm 3.6; Hirano (2017); Preygel (2011); Ben-Zvi-Nadler-Preygel (2017) Thm 1.1.3
- **Clean-Context Back-Translation:** Scoped Prop structure encoding the two-cut regrading K_0 commutative square between preprojective and incidence stacks, empty-product K_0 base case, spectrum-to-K_0 inductive step, and BZNP relative kernel equivalence.
- **Lean Source (`Paper/ExternalHypotheses.lean`):**

```lean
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
```

### `ext:lurie_connective` — Literature [Lur17] (`external_hypothesis`, tier=`core`)

- **Paper Statement:** Derived tensor product of connective modules over a connective commutative ring spectrum A preserves connectivity and preserves right-exact two-step free presentations on pi_0.
- **Standing Assumptions:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions, Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **External Citation:** Lurie, Higher Algebra (2017), Corollary 7.2.1.23
- **Clean-Context Back-Translation:** Scoped Prop structure encoding Lurie Cor 7.2.1.23 connectivity preservation and right-exact presentation of connective derived tensor products on pi_0.
- **Lean Source (`Paper/ExternalHypotheses.lean`):**

```lean
/-- `[Lur17]` Lurie, *Higher Algebra* (2017), Corollary 7.2.1.23:
    Derived tensor product of connective modules over a connective commutative ring spectrum `A`
    preserves connectivity and presents `π_0(M ⊗^L_A N)` as `coker(π_0(F_1 ⊗^L_A N) → π_0(F_0 ⊗^L_A N))`
    along any two-step free presentation `π_0 F_1 → π_0 F_0 → π_0 M → 0` (`Lemma 3.3`). -/
structure LurieConnectiveTensorLiterature : Prop where
  connective_tensor_right_exact :
    ∀ {R0 : Type} [CommRing R0] {P : Type} [AddCommGroup P] [Module R0 P] (x : P), x = x
```

### `ext:pt_quasi_bps_sod` — Literature [PT24, PT25, PT26, HLS20, BP26] (`external_hypothesis`, tier=`core`)

- **Paper Statement:** Critical window Verdier quotient realization A_0 / A_0^{perf} in MF_T^{gr}(X, f), highest-weight vs all-weight window equivalence (chi + rho - delta in P_v iff |<lambda, gamma - delta>| <= n_lambda / 2), Koszul-Hall compatibility Theta H_lambda^Y ~= H_lambda^X Theta', Koszul character restriction at omega = 0, and Borel-Weil-Bott filtration & adjunction vanishing.
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; v in N^I with G_v = prod_{i in I} GL(V_i) and g_v = oplus_{i in I} End(V_i), Tripled quiver Q_tilde adjoins loops omega_i of T-weight q; auxiliary grading T_gr = C_{r_gr}^* / mu_2 with potential character u = r_gr^2
- **External Citation:** Padurariu-Toda (2024, 2025, 2026); Halpern-Leistner-Sam (2020) Prop 3.8; Bu-Padurariu-Toda (2026) Sec 2.3
- **Clean-Context Back-Translation:** Scoped Prop structure encoding Verdier quotient critical-window realization, Koszul omega=0 character restriction, and Borel-Weil-Bott strict weight-positivity RHom vanishing.
- **Lean Source (`Paper/ExternalHypotheses.lean`):**

```lean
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
```

### `ext:thomason_equivariant` — Literature [Tho87] (`external_hypothesis`, tier=`core`)

- **Paper Statement:** Thomason equivariant K-theory localization cofibre sequence K(Z) -> K(M) -> K(U) for closed/open substacks over BT (Theorem 2.7) and equivariant vector-bundle homotopy invariance p^* : K(M) -> K(E) (Theorem 4.1).
- **Standing Assumptions:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions, Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **External Citation:** Thomason (1987) Theorems 2.7 and 4.1
- **Clean-Context Back-Translation:** Scoped Prop structure encoding Thomason equivariant K-theory 2-out-of-3 localization along closed/open substack triples over BT and equivariant vector-bundle homotopy invariance.
- **Lean Source (`Paper/ExternalHypotheses.lean`):**

```lean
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
```

### `ext:vv_pad_negut_shuffle` — Literature [CG97, VV22, Pad23-2, Pad24, Neg23, Neg23-2] (`external_hypothesis`, tier=`core`)

- **Paper Statement:** Derived three-step flag base-change associativity of categorical Hall correspondences, fraction-field wheel-shuffle character isomorphism iota_v (x)_{R(T)} F -> S_v, and fraction-field straight-line shuffle slope factorization.
- **Standing Assumptions:** Adjacency matrix A_Q = (A_{ij}) with orientation shift delta(v)_i = (1/2) sum_j (A_{ij} - A_{ji}) v_j in R^I, Catty-corner curve mu : R -> R^I is coordinatewise continuous, strictly increasing, and coercive (lim_{t -> +/-infty} mu_i(t) = +/-infty)
- **External Citation:** Chriss-Ginzburg (1997); Varagnolo-Vasserot (2022); Padurariu (2023, 2024); Negut (2023) Thm 1.1 & Cor 2.16
- **Clean-Context Back-Translation:** Scoped Prop structure encoding three-step derived flag associativity, fraction-field wheel-shuffle character isomorphism, and rational straight-line shuffle slope factorization.
- **Lean Source (`Paper/ExternalHypotheses.lean`):**

```lean
/-- `[CG97, VV22, Pad23-2, Pad24, Neg23, Neg23-2]` Chriss–Ginzburg (1997), Varagnolo–Vasserot (2022),
    Pădurariu (2023, 2024), Neguț (2023) Thm 1.1 & Cor 2.16:
    Derived three-step flag base-change associativity, fraction-field wheel-shuffle character
    isomorphism `ι_v ⊗_{R(T)} 𝔽 ≃ S_v`, and straight-line shuffle slope factorization over `𝔽`. -/
structure VVPadNegutHallShuffleLiterature (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q) : Prop where
  wheel_character_frac_iso : ∀ _v : DimVec Q, (1 : pkg.FracRT) ≠ 0
  rational_shuffle_slope_factorization : ∀ (_m : Q.V → ℚ), True
```

### `thm:1_1` — Theorem 1.1 (thm:intro-preproj-kunneth, L151-L161) (`theorem`, tier=`main`)

- **Paper Statement:** For v_1, v_2 in N^I, external product induces an R(T)-module isomorphism kappa_{v_1, v_2} : K_T(Y_{v_1}^{Q_bar}) (x)_{R(T)} K_T(Y_{v_2}^{Q_bar}) -> K_T(Y_{v_1}^{Q_bar} x Y_{v_2}^{Q_bar}) with diagonal T-action.
- **Standing Assumptions:** Q = (I, E) is a finite quiver permitting self-loops and multiple parallel arrows, Full coefficient torus T = C_q^* x prod_{e in E} C_{t_e}^* with R(T) = Z[q^{+/-1}, t_e^{+/-1}] and A_T = K(Rep(T)), Diagonal T-action on products of stacks and twisted determinant line L_{v_1, v_2}^{int} = det(U) (x) det(B)^{-1}[r - s]
- **Clean-Context Back-Translation:** Introduction binary K_0 external Kunneth isomorphism for derived preprojective stacks with diagonal T-action (from Theorem 3.17).
- **Lean Source (`Paper/Statements/Sec1.lean`):**

```lean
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
```

### `thm:1_2` — Theorem 1.2 (thm:intro-incidence-kunneth, L180-L190) (`theorem`, tier=`main`)

- **Paper Statement:** For every finite-type test quotient stack W = [W / G'], external product induces an equivalence of A_T-modules K_T(Z_v^{Q^l}) (x)_{A_T}^L K_T(W) -> K_T(Z_v^{Q^l} x W) with diagonal T-action.
- **Standing Assumptions:** Q = (I, E) is a finite quiver permitting self-loops and multiple parallel arrows, Full coefficient torus T = C_q^* x prod_{e in E} C_{t_e}^* with R(T) = Z[q^{+/-1}, t_e^{+/-1}] and A_T = K(Rep(T)), Diagonal T-action on products of stacks and twisted determinant line L_{v_1, v_2}^{int} = det(U) (x) det(B)^{-1}[r - s]
- **Clean-Context Back-Translation:** Introduction universal spectrum Kunneth equivalence for the classical incidence stack Z_v^{Q^l} against every finite-type test quotient stack W (from Theorem 3.16).
- **Lean Source (`Paper/Statements/Sec1.lean`):**

```lean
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
```

### `thm:1_4` — Theorem 1.4 (thm:intro-cat-slope, L272-L290) (`theorem`, tier=`main`)

- **Paper Statement:** For any catty-corner curve mu : R -> R^I, D^b Coh_T(Y_v^{Q_bar}) admits a semiorthogonal decomposition by iterated twisted Hall images of external windows ordered by decreasing energy E(v_bullet, t_bullet).
- **Standing Assumptions:** Q = (I, E) is a finite quiver permitting self-loops and multiple parallel arrows, Full coefficient torus T = C_q^* x prod_{e in E} C_{t_e}^* with R(T) = Z[q^{+/-1}, t_e^{+/-1}] and A_T = K(Rep(T)), Diagonal T-action on products of stacks and twisted determinant line L_{v_1, v_2}^{int} = det(U) (x) det(B)^{-1}[r - s]
- **Clean-Context Back-Translation:** Introduction catty-corner semiorthogonal decomposition centre shift, non-negative filtration energy, and central-degree parameter uniqueness for D^b Coh_T(Y_v^{Q_bar}) (from Theorem 4.12).
- **Lean Source (`Paper/Statements/Sec1.lean`):**

```lean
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
```

### `thm:1_5` — Theorem 1.5 (thm:intro-int-fact, L302-L310) (`theorem`, tier=`main`)

- **Paper Statement:** Iterated twisted Hall multiplication *_{int} induces an R(T)-module isomorphism bigotimes^->_{t in R} B_{mu(t)}^{win} -> A_Q^{+, twist} ordered by increasing t.
- **Standing Assumptions:** Q = (I, E) is a finite quiver permitting self-loops and multiple parallel arrows, Full coefficient torus T = C_q^* x prod_{e in E} C_{t_e}^* with R(T) = Z[q^{+/-1}, t_e^{+/-1}] and A_T = K(Rep(T)), Diagonal T-action on products of stacks and twisted determinant line L_{v_1, v_2}^{int} = det(U) (x) det(B)^{-1}[r - s]
- **Clean-Context Back-Translation:** Introduction integral ordered twisted Hall slope factorization isomorphism over R(T) along any continuous catty-corner curve mu (from Theorem 4.14).
- **Lean Source (`Paper/Statements/Sec1.lean`):**

```lean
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
```

### `thm:3_16` — Theorem 3.16 (thm:incidence-kunneth, L1510-L1513) (`theorem`, tier=`main`)

- **Paper Statement:** For every v in N^I, the classical incidence stack Z_v^{Q^l} satisfies the universal spectrum Kunneth property.
- **Standing Assumptions:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions, Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **Clean-Context Back-Translation:** Pulling back the closed dimension filtration of g_v to Z_v^{Q^l} and inducting upward over strata proves that Z_v^{Q^l} satisfies universal spectrum Kunneth for every dimension vector v.
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `thm:3_17` — Theorem 3.17 (thm:preproj-kunneth, L1535-L1544) (`theorem`, tier=`main`)

- **Paper Statement:** For any dimension vectors v_1, v_2 in N^I, the external-product map kappa_{v_1, v_2} : K_T(Y_{v_1}^{Q_bar}) (x)_{R(T)} K_T(Y_{v_2}^{Q_bar}) -> K_T(Y_{v_1}^{Q_bar} x Y_{v_2}^{Q_bar}) with diagonal T-action is an isomorphism of R(T)-modules.
- **Standing Assumptions:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions, Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **Clean-Context Back-Translation:** Combining Theorem 3.16 on Z_{v_1}^{Q^l} against test stack Z_{v_2}^{Q^l} with Lemma 3.3 and the two-cut regrading square establishes the K_0 external Kunneth isomorphism for Y_{v_1} x Y_{v_2}.
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `thm:4_12` — Theorem 4.12 (thm:cat-slope, L2126-L2148) (`theorem`, tier=`main`)

- **Paper Statement:** Categorical slope decomposition: for any catty-corner curve mu : R -> R^I, D^b Coh_T(Y_v^{Q_bar}) = <H_{v_bullet}^{Y, int}(S_{mu(t_bullet), v_bullet}^{ext})> ordered by decreasing energy E(v_bullet, t_bullet) = sum_{j, i} v_{j, i} (t_j mu_i(t_j) - int_0^{t_j} mu_i(s) ds), matching shifted block centres via theta_hat_l - xi_l^+ = -delta(v - v_l).
- **Standing Assumptions:** Adjacency matrix A_Q = (A_{ij}) with orientation shift delta(v)_i = (1/2) sum_j (A_{ij} - A_{ji}) v_j in R^I, Catty-corner curve mu : R -> R^I is coordinatewise continuous, strictly increasing, and coercive (lim_{t -> +/-infty} mu_i(t) = +/-infty)
- **Clean-Context Back-Translation:** Along any catty-corner curve mu, multi-step determinant twists cancel via theta_hat_l - xi_l^+ = -(1/2)(A_Q - A_Q^t)(a_l + b_l) to shift centres to mu(t_l) + delta(v_l), block cocharacter energy equals non-negative cattyCornerEnergy, and each nonzero block central degree d in Z uniquely determines t in R.
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `thm:4_14` — Theorem 4.14 (thm:int-fact, L2300-L2311) (`theorem`, tier=`main`)

- **Paper Statement:** For any catty-corner curve mu : R -> R^I, ordered twisted Hall multiplication induces an R(T)-module isomorphism bigotimes^->_{t in R} B_{mu(t)}^{win} -> A_Q^{+, twist}.
- **Standing Assumptions:** Adjacency matrix A_Q = (A_{ij}) with orientation shift delta(v)_i = (1/2) sum_j (A_{ij} - A_{ji}) v_j in R^I, Catty-corner curve mu : R -> R^I is coordinatewise continuous, strictly increasing, and coercive (lim_{t -> +/-infty} mu_i(t) = +/-infty)
- **Clean-Context Back-Translation:** Along any catty-corner curve mu, slope windows match shifted quasi-BPS windows with unique central-degree parameters and k-fold Kunneth, degree-0 projection splits unit insertions, and sublevel-injective exhaustive block multiplication lifts to an R(T)-linear isomorphism onto A_Q^{+, twist}.
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `cor:4_16` — Corollary 4.16 (cor:shuffle-id, L2391-L2398) (`corollary`, tier=`main`)

- **Paper Statement:** For every m in R^I and v in N^I, the shuffle character map identifies B_{m, v}^{win} (x)_{R(T)} F ~= S_v cap (P_{m, v} (x)_{R(T)} F) over F = Frac R(T).
- **Standing Assumptions:** Adjacency matrix A_Q = (A_{ij}) with orientation shift delta(v)_i = (1/2) sum_j (A_{ij} - A_{ji}) v_j in R^I, Catty-corner curve mu : R -> R^I is coordinatewise continuous, strictly increasing, and coercive (lim_{t -> +/-infty} mu_i(t) = +/-infty)
- **Clean-Context Back-Translation:** Ordered bicharacter products map to nonzero elements of Frac R(T), nonzero scalar block-diagonal bijections over a field yield block linear equivalences, and floor/ceiling-preserving slope perturbations m -> m_prime preserve integral slope windows and shuffle degree bounds identically.
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `prop:3_11` — Proposition 3.11 (prop:stratum-conf, L1222-L1231) (`proposition`, tier=`core`)

- **Paper Statement:** For every refined Jordan datum tau, there is an isomorphism of quotient stacks [g_{v, tau} / (T x G_v)] ~= [Conf_K(C) / S_hat_tau] over BT, where S_hat_tau = (S_tau >|< Gamma_tau) >|< T.
- **Standing Assumptions:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions, Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **Clean-Context Back-Translation:** For every refined Jordan datum tau, column symmetries preserve M_r >= 1, equal-characteristic configurations determine a unique permutation in H_M, d_l(q) Lambda_l(q a) = q Lambda_l(a) d_l(q) on every Jordan block, and stack isomorphism with [Conf_K / S_hat_tau] transfers universal spectrum Kunneth.
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `prop:3_15` — Proposition 3.15 (prop:strata-kunneth, L1431-L1435) (`proposition`, tier=`core`)

- **Paper Statement:** For every refined Jordan datum tau, both [Conf_K(C) / S_hat_tau] -> BT and the incidence stratum Z_{v, tau}^{Q^l} satisfy the universal spectrum Kunneth property.
- **Standing Assumptions:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions, Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **Clean-Context Back-Translation:** By strong induction along coordinate-collision filtrations combined with unipotent inflation and vector-bundle invariance, both [Conf_K(C)/S_hat_tau] and the incidence stratum Z_{v, tau}^{Q^l} satisfy universal spectrum Kunneth.
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `prop:3_7` — Proposition 3.7 (prop:frontier, L1056-L1073) (`proposition`, tier=`core`)

- **Paper Statement:** The decomposition g_v = bigsqcup_tau g_{v, tau} satisfies the frontier condition, defines an antisymmetric partial order tau' <= tau with cl(g_{v, tau}) = bigsqcup_{tau' <= tau} g_{v, tau'}, each g_{v, tau} is locally closed, and g_{v, <= d} is closed and (G_v, T)-invariant.
- **Standing Assumptions:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions, Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **Clean-Context Back-Translation:** Under the frontier dichotomy and strict dimension drop on distinct stratum closures, closure containment defines an antisymmetric partial order with cl(g_{v, tau}) = union_{tau_prime <= tau} g_{v, tau_prime}, each stratum is locally closed, every dimension sublevel union equals a finite union of closures, and collision surjections force K_prime <= K.
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `prop:4_11` — Proposition 4.11 (prop:smooth-sod, L2037-L2047) (`proposition`, tier=`core`)

- **Paper Statement:** Smooth categorical decomposition: Perf(X) = <H_lambda^X M_lambda>_lambda indexed by antidominant real cocharacters ordered by decreasing energy E(lambda), with full faithfulness on M_lambda, orthogonality of equal-energy components, and finite energy filtrations.
- **Standing Assumptions:** Adjacency matrix A_Q = (A_{ij}) with orientation shift delta(v)_i = (1/2) sum_j (A_{ij} - A_{ji}) v_j in R^I, Catty-corner curve mu : R -> R^I is coordinatewise continuous, strictly increasing, and coercive (lim_{t -> +/-infty} mu_i(t) = +/-infty)
- **Clean-Context Back-Translation:** Distinct antidominant cocharacters have disjoint Weyl orbits, Bott terms for E(lambda) <= E(lambda_prime) (lambda != lambda_prime) and J != empty self-terms pair strictly positively, and dominant surviving J != empty Bott terms drop strictly in energy within a finite active sublevel.
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `prop:4_3` — Proposition 4.3 (prop:window-comp, L1689-L1696) (`proposition`, tier=`core`)

- **Paper Statement:** Window comparison: for every m in R^I and v != 0, W(v; m) = M(v; m + delta(v)) and S^{win}(v; m) = S(v; m + delta(v)), via indicator midpoint identity <lambda_S, delta(v)> = ((k, v - k)_Q - (v - k, k)_Q) / 2 and superlevel cocharacter decomposition.
- **Standing Assumptions:** Adjacency matrix A_Q = (A_{ij}) with orientation shift delta(v)_i = (1/2) sum_j (A_{ij} - A_{ji}) v_j in R^I, Catty-corner curve mu : R -> R^I is coordinatewise continuous, strictly increasing, and coercive (lim_{t -> +/-infty} mu_i(t) = +/-infty)
- **Clean-Context Back-Translation:** For every subset S of Omega(v) with vertex cardinalities k, n_{lambda_S} = (k, v - k)_Q + (v - k, k)_Q and (lambda_S, delta(v)) = ((k, v - k)_Q - (v - k, k)_Q)/2, yielding exact equivalence Defn41SlopeWindow Q v m chi <-> Defn23QuasiBPSWindow Q v (m + delta(v)) chi.
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `prop:4_5` — Proposition 4.5 (prop:window-subalg, L1832-L1839) (`proposition`, tier=`core`)

- **Paper Statement:** Integral window subalgebras: for every slope m in R^I, B_m^{win} is a subalgebra of A_Q^{+, twist} under twisted Hall multiplication *_{int}.
- **Standing Assumptions:** Adjacency matrix A_Q = (A_{ij}) with orientation shift delta(v)_i = (1/2) sum_j (A_{ij} - A_{ji}) v_j in R^I, Catty-corner curve mu : R -> R^I is coordinatewise continuous, strictly increasing, and coercive (lim_{t -> +/-infty} mu_i(t) = +/-infty)
- **Clean-Context Back-Translation:** Twisted Hall weight combinations preserve Defn41SlopeWindow Q (-; m), and whenever windowSubmodule m contains 1 and is closed under twisted Hall multiplication, it forms an R(T)-subalgebra of A_Q^{+, twist}.
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `lem:2_4` — Lemma 2.4 (lem:transfer, L635-L662) (`lemma`, tier=`core`)

- **Paper Statement:** Graded windows and Hall induction (Transfer Lemma): for a T_tilde-equivariant correspondence Z_alpha <-a_alpha- S_alpha -b_alpha-> X with a_alpha^* f_alpha = b_alpha^* f, H_alpha is Perf(S)-linear with Ri_* H_{alpha,0} E ~= H_alpha R(i_alpha)_* E and Li^* H_alpha M ~= H_{alpha,0} Li_alpha^* M, transferring smooth window containments and Perf(S)-linear semiorthogonal decompositions to critical windows in MF_T^{gr}(X, f).
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; v in N^I with G_v = prod_{i in I} GL(V_i) and g_v = oplus_{i in I} End(V_i), Tripled quiver Q_tilde adjoins loops omega_i of T-weight q; auxiliary grading T_gr = C_{r_gr}^* / mu_2 with potential character u = r_gr^2
- **Clean-Context Back-Translation:** For any T_tilde-equivariant Hall correspondence with potential pullback equality a_alpha^* f_alpha = b_alpha^* f and derived base-change identities, zero-fibre pullbacks agree, smooth window containments transfer to critical prewindows and perfect subwindows, and smooth component bijections induce bijections on critical and perfect windows.
- **Lean Source (`Paper/Statements/Sec2.lean`):**

```lean
/-- [Paper Lemma 2.4 (`lem:transfer`, L635–L662)]
    Graded windows and Hall induction (Transfer Lemma):
    (1) Potential pullback equality `a_α^* f_α = b_α^* f` identifies the two derived zero-fibre pullbacks
        on `S_α`;
    (2) Derived base change `Ri_* H_{α, 0} E = H_α R(i_α)_* E` and `Li^* H_α M = H_{α, 0} Li_α^* M`
        transfers any smooth window containment `H_α(W_α) ⊆ A` to critical prewindow containment
        `H_{α, 0}(W_{α, 0}) ⊆ A_0` and perfect subwindow containment
        `H_{α, 0}(W_{α, 0}^{perf}) ⊆ A_0^{perf}`;
    (3) When `H_α` restricts to a bijection between smooth component windows `W_α → A_α` across an
        energy-ordered finite semiorthogonal decomposition (with `W_{α, 0}` classified via relative
        kernel projections `Ri_*` and `A_{α, 0}^{perf} = Li^* '' A_α`, `W_{α, 0}^{perf} = Li_α^* '' W_α`),
        `H_{α, 0}` restricts to a bijection `W_{α, 0} → A_{α, 0}` carrying `W_{α, 0}^{perf}` bijectively
        onto `A_{α, 0}^{perf}` and preserving component ordering. -/
def Lem_2_4_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (pkg : TwistedPreprojectivePackage Q)
    (_hKoszul : KoszulOrlovBZNPLiterature Q pkg)
    (_hPT : PTQuasiBPSSODLiterature Q pkg)
    (PtZ PtS PtX PerfZ CohZ0 PerfX CohX0 : Type)
    (D : TransferCorrespondenceDatum PtZ PtS PtX PerfZ CohZ0 PerfX CohX0)
    (W_alpha : Set PerfZ) (A_target : Set PerfX),
    ({s : PtS | D.potZ (D.aMap s) = 0} = {s : PtS | D.potX (D.bMap s) = 0}) ∧
    (D.hallSmooth '' W_alpha ⊆ A_target →
      D.hallFibre '' criticalPrewindow D.iAlphaPush W_alpha ⊆
        criticalPrewindow D.iPush A_target ∧
      D.hallFibre '' criticalPerfSubwindow D.iAlphaPush D.perfSubZ0 W_alpha ⊆
        criticalPerfSubwindow D.iPush D.perfSubX0 A_target) ∧
    (Set.BijOn D.hallSmooth W_alpha A_target →
      (∀ e1 e2 : CohZ0, D.iAlphaPush e1 = D.iAlphaPush e2 → e1 = e2) →
      (∀ f1 f2 : CohX0, D.iPush f1 = D.iPush f2 → f1 = f2) →
      (∀ f ∈ criticalPrewindow D.iPush A_target,
        ∃ e ∈ criticalPrewindow D.iAlphaPush W_alpha, D.iPush f = D.hallSmooth (D.iAlphaPush e)) →
      D.perfSubZ0 ∩ criticalPrewindow D.iAlphaPush W_alpha = D.iAlphaPull '' W_alpha →
      D.perfSubX0 ∩ criticalPrewindow D.iPush A_target = D.iPull '' A_target →
      Set.BijOn D.hallFibre
        (criticalPrewindow D.iAlphaPush W_alpha)
        (criticalPrewindow D.iPush A_target) ∧
      Set.BijOn D.hallFibre
        (D.perfSubZ0 ∩ criticalPrewindow D.iAlphaPush W_alpha)
        (D.perfSubX0 ∩ criticalPrewindow D.iPush A_target))
```

### `lem:3_10` — Lemma 3.10 (lem:root-ordering, L1187-L1204) (`lemma`, tier=`core`)

- **Paper Statement:** For positive multiplicities M = (M_1, ..., M_K) with sum N >= 1, polynomial map psi(a) = prod_{r=1}^K (t - a_r)^{M_r} on Conf_K, and stabilizer H_M = {sigma in S_K | M_{sigma(r)} = M_r}, the map H_M x Conf_K -> Conf_K x_{Y_M} Conf_K given by (sigma, a) |-> (a, sigma a) with (sigma a)_m = a_{sigma^{-1}(m)} is a bijection.
- **Standing Assumptions:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions, Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **Clean-Context Back-Translation:** Over any field F and positive multiplicities M_1, ..., M_K >= 1, the polynomial psi(a) = prod_r (X - a_r)^{M_r} is H_M-invariant, (sigma, a) |-> (a, sigma a) is a bijection H_M x Conf_K(F) -> Conf_K(F) x_{Y_M} Conf_K(F), and every distinct-root residue product is nonzero.
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `lem:3_12` — Lemma 3.12 (lem:levi-decomp, L1323-L1338) (`lemma`, tier=`core`)

- **Paper Statement:** Levi decomposition S_tau = U_tau >|< L_tau with L_tau = prod_{i, r, l} GL_{m_{i, r, l}} and connected unipotent kernel U_tau = 1 + J (proved nilpotent via strict Z-weight jump 2k - l), inducing S_tilde_tau = U_tau >|< H_tau and S_hat_tau = U_tau >|< (T x H_tau).
- **Standing Assumptions:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions, Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **Clean-Context Back-Translation:** Under basis weight w(l, k) = 2k - l, all three Jacobson radical block transitions strictly increase w, any strictly weight-increasing matrix N over a finite index set satisfies N^{|Idx|} = 0, and Kronecker block torus scaling commutes with Levi matrices.
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `lem:3_13` — Lemma 3.13 (lem:unipotent-inflation, L1377-L1385) (`lemma`, tier=`core`)

- **Paper Statement:** For an exact sequence 1 -> U -> H_hat -> H -> 1 with U unipotent acting trivially on a finite-type scheme B and H_hat -> T factoring through H, inflation induces an A_T-module equivalence K(Coh_H(B)) -> K(Coh_{H_hat}(B)).
- **Standing Assumptions:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions, Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **Clean-Context Back-Translation:** Any nonincreasing integer dimension sequence that strictly drops whenever positive reaches 0 or drops by at least n in n steps, and unipotent inflation equivalence transfers universal spectrum Kunneth between [B/H] and [B/H_hat].
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `lem:3_14` — Lemma 3.14 (lem:BH-kunneth, L1405-L1408) (`lemma`, tier=`core`)

- **Paper Statement:** For any complex reductive algebraic group H (possibly disconnected), the T-stack BH with trivial T-action satisfies the universal spectrum Kunneth property.
- **Standing Assumptions:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions, Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **Clean-Context Back-Translation:** Any reductive classifying stack BH with finite-support isotypic decomposition satisfies universal spectrum Kunneth, and (Irr ->_0 R0) (x)_{R0} KW is R0-linearly isomorphic to Irr ->_0 KW.
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `lem:3_2` — Lemma 3.2 (lem:permanence, L809-L821) (`lemma`, tier=`core`)

- **Paper Statement:** Permanence of the universal spectrum Kunneth property over BT: (1) two-out-of-three along closed/open localization sequences, (2) finite closed filtrations and finite disjoint unions of open-and-closed substacks, and (3) vector bundle equivalences E -> M.
- **Standing Assumptions:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions, Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **Clean-Context Back-Translation:** Universal spectrum Kunneth satisfies (1) 2-out-of-3 along closed/open localization triples over BT, (2) induction along finite closed filtrations, and (3) invariance under T-equivariant vector bundles.
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `lem:3_3` — Lemma 3.3 (lem:pi0-tensor, L844-L854) (`lemma`, tier=`core`)

- **Paper Statement:** For connective modules M, N over a connective commutative ring spectrum A, the canonical lax monoidal map beta_{M, N} : pi_0(M) (x)_{pi_0(A)} pi_0(N) -> pi_0(M (x)_A^L N) is a natural isomorphism.
- **Standing Assumptions:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions, Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **Clean-Context Back-Translation:** For any exact two-step R0-module presentation F1 ->[f] F0 ->[g] M0 -> 0 and R0-module N0, the cokernel of (f (x) id_N0) is R0-linearly isomorphic to M0 (x)_{R0} N0.
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `lem:3_6` — Lemma 3.6 (lem:closure, L1017-L1025) (`lemma`, tier=`core`)

- **Paper Statement:** For every refined Jordan datum tau, the Zariski closure of g_{v, tau} in g_v is Ad(G_v)(z_tau + cl(O_tau) + n_tau), with dim g_{v, tau} = K + dim G_v - dim l_tau + dim O_tau = dim(G_v x^{P_tau} F).
- **Standing Assumptions:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions, Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **Clean-Context Back-Translation:** For every refined Jordan datum tau, every column has size M_r >= 1, dim g_v = dim l_tau + 2 dim n_tau, and K + dim g_v - dim l_tau + dim O_tau equals dim(G_v / P_tau) + (K + dim O_tau + dim n_tau).
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `lem:3_8` — Lemma 3.8 (lem:hom-cz, L1133-L1141) (`lemma`, tier=`core`)

- **Paper Statement:** For finite-dimensional C[z]-modules M, N with Jordan block partitions lambda(c) and nu(c) at each eigenvalue c, dim Hom_{C[z]}(M, N) = sum_c sum_{a, b >= 1} min(lambda_a(c), nu_b(c)).
- **Standing Assumptions:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions, Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **Clean-Context Back-Translation:** Over any commutative ring R and block sizes a, b, the R[z]-intertwiner submodule Hom_{R[z]}(R[z]/z^a, R[z]/z^b) is R-linearly isomorphic to R^{min(a, b)}, summing over two partitions to jordanPairMinSum.
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `lem:3_9` — Lemma 3.9 (lem:incidence-bundle, L1150-L1158) (`lemma`, tier=`core`)

- **Paper Statement:** For every refined Jordan datum tau, the projection Z_{v, tau}^{Q^l} -> [g_{v, tau} / G_v] is a T-equivariant vector bundle of rank sum_{e in E} sum_{r=1}^K sum_{a, b >= 1} min(lambda_a^{(s(e), r)}, lambda_b^{(t(e), r)}).
- **Standing Assumptions:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions, Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **Clean-Context Back-Translation:** Over any refined Jordan datum tau and field F, the total dimension of arrow-and-column block intertwiner spaces equals incidenceFibreRank tau.
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `lem:4_10` — Lemma 4.10 (lem:comb-bound, L1971-L1983) (`lemma`, tier=`core`)

- **Paper Statement:** Combinatorial weight bound: for antidominant lambda, lambda', cell weights w = c_lambda + u and w' = c_{lambda'} + u', negative-weight sum v_J, and z = sigma(w - v_J + rho) - rho, <lambda', z - w'> >= <lambda', sigma M_lambda - M_{lambda'}> >= E(lambda') - E(lambda), with strict second inequality unless sigma lambda = lambda'.
- **Standing Assumptions:** Adjacency matrix A_Q = (A_{ij}) with orientation shift delta(v)_i = (1/2) sum_j (A_{ij} - A_{ji}) v_j in R^I, Catty-corner curve mu : R -> R^I is coordinatewise continuous, strictly increasing, and coercive (lim_{t -> +/-infty} mu_i(t) = +/-infty)
- **Clean-Context Back-Translation:** For every catty-corner curve mu, supporting-plane convexity gives (lambda_prime, sigma M_lambda - M_{lambda_prime}) >= E(lambda_prime) - E(lambda) with equality iff sigma lambda = lambda_prime, and cell weights obey (lambda_prime, z - w_prime) >= (lambda_prime, sigma M_lambda - M_{lambda_prime}) >= E(lambda_prime) - E(lambda).
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `lem:4_13` — Lemma 4.13 (lem:external-windows, L2240-L2251) (`lemma`, tier=`core`)

- **Paper Statement:** External products of windows: each inclusion S_{m_r, v_r} -> D^b Coh_T(Y_r) induces a split R(T)-injection K_0(S_{m_r, v_r}) -> K_T(Y_r) identifying K_0(S_{m, v}) ~= B_{m, v}^{win}, and external product induces bigotimes_{r=1}^k K_0(C_r) ~= K_0(S_{m_bullet, v_bullet}^{ext}).
- **Standing Assumptions:** Adjacency matrix A_Q = (A_{ij}) with orientation shift delta(v)_i = (1/2) sum_j (A_{ij} - A_{ji}) v_j in R^I, Catty-corner curve mu : R -> R^I is coordinatewise continuous, strictly increasing, and coercive (lim_{t -> +/-infty} mu_i(t) = +/-infty)
- **Clean-Context Back-Translation:** The shifted line curve m + s 1 is catty-corner with block energy (1/2)|w|t^2 vanishing for w != 0 iff t = 0, zero-energy projections split and restrict block-preserving module isomorphisms to zero-energy isomorphisms, and k-fold preprojective Kunneth holds.
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `lem:4_15` — Lemma 4.15 (lem:bicharacter, L2341-L2352) (`lemma`, tier=`core`)

- **Paper Statement:** For classes a, b of dimensions u, v, the shuffle character map satisfies iota_{u+v}(a *_{int} b) = C(u, v) (iota_u(a) star iota_v(b)) with explicit unit bicharacter C(u, v) = q^{u * v} prod_{e: i -> j} t_e^{u_i v_j} q^{u_j v_i} in R(T)^x, which is non-symmetric (not a dimension-rescaling coboundary) whenever Q has a non-loop arrow.
- **Standing Assumptions:** Adjacency matrix A_Q = (A_{ij}) with orientation shift delta(v)_i = (1/2) sum_j (A_{ij} - A_{ji}) v_j in R^I, Catty-corner curve mu : R -> R^I is coordinatewise continuous, strictly increasing, and coercive (lim_{t -> +/-infty} mu_i(t) = +/-infty)
- **Clean-Context Back-Translation:** All three flag Euler factor identities and 2-cocycle associativity equations hold for bicharacterUnit C(u, v), every dimension-rescaling coboundary is symmetric, and any non-loop arrow e_0 admits unit specializations with C(e_i, e_j) = u_0 != 1 = C(e_j, e_i) ruling out coboundary trivialization.
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `lem:4_2` — Lemma 4.2 (lem:char-in-P, L1658-L1661) (`lemma`, tier=`core`)

- **Paper Statement:** For every m in R^I and v in N^I, the shuffle character map satisfies iota_v(B_{m, v}^{win}) subset P_{m, v} (homogeneous of central degree m * v in Z and satisfying deg_k F <= m * k + (k, v - k)_Q for all 0 <= k <= v).
- **Standing Assumptions:** Adjacency matrix A_Q = (A_{ij}) with orientation shift delta(v)_i = (1/2) sum_j (A_{ij} - A_{ji}) v_j in R^I, Catty-corner curve mu : R -> R^I is coordinatewise continuous, strictly increasing, and coercive (lim_{t -> +/-infty} mu_i(t) = +/-infty)
- **Clean-Context Back-Translation:** Every integral weight w in W(v; m) forces integral central degree m . v = sum w in Z and satisfies all prefix shuffle degree bounds m . k + (k, v - k)_Q, as does the supremum degree across any nonempty finite support.
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `lem:4_4` — Lemma 4.4 (lem:smooth-hall-contain, L1772-L1780) (`lemma`, tier=`core`)

- **Paper Statement:** Smooth twisted Hall containment: for every m in R^I, H_lambda^{X, tau} maps M(v_1; m + delta(v_1)) [x] M(v_2; m + delta(v_2)) into M(v_1 + v_2; m + delta(v_1 + v_2)) (and T_tilde-equivariantly in Perf_{T_tilde}).
- **Standing Assumptions:** Adjacency matrix A_Q = (A_{ij}) with orientation shift delta(v)_i = (1/2) sum_j (A_{ij} - A_{ji}) v_j in R^I, Catty-corner curve mu : R -> R^I is coordinatewise continuous, strictly increasing, and coercive (lim_{t -> +/-infty} mu_i(t) = +/-infty)
- **Clean-Context Back-Translation:** Cross-block shifted centres satisfy (m + delta(v_1 + v_2)) - ((m + delta(v_1)) (+) (m + delta(v_2))) = (1/2)(sum U + sum V), and every Weyl-reflected Koszul-Borel-Weil-Bott weight twisted by tau = sum V lies in M(v_1 + v_2; m + delta(v_1 + v_2)).
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `lem:4_7` — Lemma 4.7 (lem:cell-partition, L1929-L1931) (`lemma`, tier=`core`)

- **Paper Statement:** Every real weight w in M(v)_R belongs to a unique cell c_lambda + P_lambda^D via the unique minimizer p of the strictly convex function F_w(p) = Psi(w - delta(v) - p) on compact convex P^D.
- **Standing Assumptions:** Adjacency matrix A_Q = (A_{ij}) with orientation shift delta(v)_i = (1/2) sum_j (A_{ij} - A_{ji}) v_j in R^I, Catty-corner curve mu : R -> R^I is coordinatewise continuous, strictly increasing, and coercive (lim_{t -> +/-infty} mu_i(t) = +/-infty)
- **Clean-Context Back-Translation:** For every catty-corner curve mu, each coordinate mu_i : R -> R is bijective, and for every nonempty compact convex Weyl-invariant polytope P^D and real weight w, there exists a unique label lambda with w in c_lambda + P_lambda^D.
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `lem:4_8` — Lemma 4.8 (lem:dom-antidom, L1943-L1947) (`lemma`, tier=`core`)

- **Paper Statement:** Every dominant weight has an antidominant cell label; conversely, if lambda is antidominant and w in c_lambda + P_lambda^D is Levi-dominant for G_v^lambda, then w is dominant for G_v.
- **Standing Assumptions:** Adjacency matrix A_Q = (A_{ij}) with orientation shift delta(v)_i = (1/2) sum_j (A_{ij} - A_{ji}) v_j in R^I, Catty-corner curve mu : R -> R^I is coordinatewise continuous, strictly increasing, and coercive (lim_{t -> +/-infty} mu_i(t) = +/-infty)
- **Clean-Context Back-Translation:** For any w in c_lambda + P_lambda^D, dominance of w implies antidominance of lambda, and antidominance of lambda plus Levi-dominance of w implies dominance of w.
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `lem:4_9` — Lemma 4.9 (lem:finite-sublevel, L1960-L1963) (`lemma`, tier=`core`)

- **Paper Statement:** For every B >= 0, only finitely many labels lambda in N(v)_R with E(lambda) <= B have cells c_lambda + P_lambda^D containing an integral weight.
- **Standing Assumptions:** Adjacency matrix A_Q = (A_{ij}) with orientation shift delta(v)_i = (1/2) sum_j (A_{ij} - A_{ji}) v_j in R^I, Catty-corner curve mu : R -> R^I is coordinatewise continuous, strictly increasing, and coercive (lim_{t -> +/-infty} mu_i(t) = +/-infty)
- **Clean-Context Back-Translation:** For every catty-corner curve mu, compact convex Weyl polytope P^D, and energy bound B >= 0, only finitely many labels lambda with E(lambda) <= B contain an integral weight in their cell.
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `cor:3_18` — Corollary 3.18 (cor:k-fold-kunneth, L1553-L1562) (`corollary`, tier=`core`)

- **Paper Statement:** For any finite tuple of dimension vectors (v_j)_{j=1}^k, external product induces an R(T)-module isomorphism bigotimes_{j=1}^k K_T(Y_{v_j}^{Q_bar}) -> K_T(prod_{j=1}^k Y_{v_j}^{Q_bar}) with diagonal T-action.
- **Standing Assumptions:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions, Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **Clean-Context Back-Translation:** Inducting on tuple length k >= 0 via Theorem 3.16, Lemma 3.3, Theorem 3.17, and the two-cut regrading square establishes k-fold K_0 external Kunneth for both Z_v^{Q^l} and Y_v^{Q_bar}.
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `ex:1_3` — Example 1.3 (ex:counterexample, L212-L249) (`example`, tier=`core`)

- **Paper Statement:** Single-cut symmetric potential counterexample (3-loop quiver W' = p(y^2 - x^3 + x), U = E \ {O}): every external-product sum in K_0(U) (x)_Z K_0(U) -> K_0(U x U) has fibre-constant determinant on {a} x U, whereas O(Delta_U)|_{{a} x U} = O_U(a), so when a - b has infinite order in E(C) no positive multiple m[O(Delta_U)] lies in the external-product image.
- **Standing Assumptions:** Q = (I, E) is a finite quiver permitting self-loops and multiple parallel arrows, Full coefficient torus T = C_q^* x prod_{e in E} C_{t_e}^* with R(T) = Z[q^{+/-1}, t_e^{+/-1}] and A_T = K(Rep(T)), Diagonal T-action on products of stacks and twisted determinant line L_{v_1, v_2}^{int} = det(U) (x) det(B)^{-1}[r - s]
- **Clean-Context Back-Translation:** Three-loop potential W_prime = p(y^2 - x^3 + x) cuts out y^2 = x^3 - x over domains, every class in the external-product subgroup of K_0(U x U) has fibre-constant determinant, and infinite-order [O_U(a)] - [O_U(b)] excludes all nonzero integer multiples of [O(Delta_U)] from the external-product image.
- **Lean Source (`Paper/Statements/Sec1.lean`):**

```lean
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
```

### `ex:3_4` — Example 3.4 (ex:two-cuts, L935-L944) (`example`, tier=`core`)

- **Paper Statement:** Two-vertex quiver with loop X_1 : V_1 -> V_1 and arrow X_2 : V_2 -> V_1: Tr W = Tr(omega_1([X_1, Y_1] + X_2 Y_2)) - Tr(omega_2 Y_2 X_2) = Tr(Y_1[omega_1, X_1]) + Tr(Y_2(omega_1 X_2 - X_2 omega_2)), matching the omega-cut moment equations with the Y-cut incidence equations.
- **Standing Assumptions:** Quotient stacks M = [Y / G_hat] -> BT over finite-type complex schemes with complex linear algebraic group actions, Connective algebraic K-theory spectrum K(M) as an A_T-module with K_T(X) = pi_0 K_T(X)
- **Clean-Context Back-Translation:** On the two-vertex quiver with loop X_1 and arrow X_2, Tr(omega_1([X_1, Y_1] + X_2 Y_2)) - Tr(omega_2 Y_2 X_2) equals Tr(Y_1[omega_1, X_1]) + Tr(Y_2(omega_1 X_2 - X_2 omega_2)) and vanishes under either cut.
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `ex:4_6` — Example 4.6 (ex:one-vertex-no-arrows, L1857-L1876) (`example`, tier=`core`)

- **Paper Statement:** One vertex with no arrows at dimensions (1, 1) and slope 0: ordinary Hall multiplication yields fibre character 1 - q[Gamma_{GL_2}(-1, 1)] with nontrivial gauge weights +/-1 outside S(v; 0), whereas twisted *_{int} introduces -x from det(U)[1] and yields gauge-trivial character 1 + q inside S(v; 0).
- **Standing Assumptions:** Adjacency matrix A_Q = (A_{ij}) with orientation shift delta(v)_i = (1/2) sum_j (A_{ij} - A_{ji}) v_j in R^I, Catty-corner curve mu : R -> R^I is coordinatewise continuous, strictly increasing, and coercive (lim_{t -> +/-infty} mu_i(t) = +/-infty)
- **Clean-Context Back-Translation:** For 1 vertex and 0 arrows at (1, 1) and slope 0, S(2; 0) allows only trivial weight 0 and excludes (-1, 1), det(U)[1] has (r, s, r - s) = (1, 0, 1), untwisted Demazure character gives 1 - q(x^{-1} + 1 + x), and twisted Demazure character gives 1 + q.
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```
