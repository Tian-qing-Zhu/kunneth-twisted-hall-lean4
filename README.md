# The Künneth Formula for Preprojective Stacks and Integral Slope Factorization for the Twisted Hall Product — Lean 4 Formalization

[![Verify Formalization](https://github.com/Tian-qing-Zhu/kunneth-twisted-hall-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/Tian-qing-Zhu/kunneth-twisted-hall-lean4/actions/workflows/verify.yml)
![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)
![Mathlib4](https://img.shields.io/badge/Mathlib4-v4.36.0-blueviolet)
![Proved Obligations](https://img.shields.io/badge/Proved_Obligations-37%2F37-brightgreen)
![DAG Nodes](https://img.shields.io/badge/DAG_Nodes-49-brightgreen)
![Custom Axioms](https://img.shields.io/badge/Custom_Axioms-0-brightgreen)

Complete, machine-checked **Lean 4 (`v4.36.0`) + Mathlib4** formalization of the 35-page manuscript:

> **Yehao Zhou and Tianqing Zhu**, *"The Künneth formula for preprojective stacks and integral slope factorization for the twisted Hall product"* (November 23, 2026).

This repository formalizes all **43 numbered mathematical items** in the manuscript (`6` definitions and `37` proved theorems, propositions, lemmas, corollaries, and mathematical examples across Sections 1–4), together with **6 explicit external-literature hypothesis bundles**, organized into a **49-node, 11-layer Directed Acyclic Graph (DAG)** with **zero `sorry`s** and **zero custom `axiom`s**.

---

## Part I. Mathematical Overview & Main Results of the Paper

### 1.1 Background: Preprojective Stacks and the Twisted Hall Product

Let $`Q = (I, E)`$ be an arbitrary finite quiver with vertex set $`I`$ and arrow set $`E`$, **allowing both self-loops and multiple parallel arrows**. Let $`T`$ be the full coefficient torus and $`R(T)`$ its integral equivariant representation ring:

```math
T = \mathbb{C}_q^{\times} \times \prod_{e \in E} \mathbb{C}_{t_e}^{\times}, \qquad R(T) = K_T(\mathrm{pt}) = \mathbb{Z}\left[q^{\pm 1}, t_e^{\pm 1}\right]_{e \in E}, \qquad \mathbb{F} = \mathrm{Frac}\, R(T).
```

For each dimension vector $`\mathbf{v} \in \mathbb{N}^I`$ with gauge group $`G_{\mathbf{v}} = \prod_{i \in I} \mathrm{GL}(v_i)`$ and doubled representation space $`\mathrm{Rep}_{\overline{Q}}(\mathbf{v})`$, the **derived preprojective stack** (`Definition 2.1`) is the derived zero fibre of the moment map $`\mu_{\mathbf{v}}`$:

```math
\mathcal{Y}_{\mathbf{v}}^{\overline{Q}} = \left[\left(\mathrm{Rep}_{\overline{Q}}(\mathbf{v}) \times_{\mathfrak{g}_{\mathbf{v}}^{\ast}}^{\mathbf{R}} \{0\}\right) \Big/ G_{\mathbf{v}}\right], \qquad G_{\mathbf{v}} = \prod_{i \in I} \mathrm{GL}(v_i).
```

Ordinary categorical Hall multiplication $`*`$ does **not** preserve quasi-BPS or slope windows integrally—even for a single vertex with zero arrows at dimension pair $`(1, 1)`$ (`Example 4.6`), where the untwisted fibre character $`1 - q(x^{-1} + 1 + x)`$ leaves the slope-zero window $`\mathcal{S}(2; 0)`$. To restore integral window closure, the paper twists two-step Hall induction along an exact sequence $`0 \to V' \to V \to V'' \to 0`$ (with $`\dim V' = \mathbf{v}_1`$ and $`\dim V'' = \mathbf{v}_2`$) by the **twisted determinant line bundle**

```math
\mathcal{L}_{\mathbf{v}_1, \mathbf{v}_2}^{\mathrm{int}} = \det(U) \otimes \det(B)^{-1}[r - s],
```

where

```math
U = \bigoplus_{i \in I} \mathrm{Hom}(V_i'', V_i'), \qquad B = \bigoplus_{e : i \to j} t_e^{-1} \mathrm{Hom}(V_i'', V_j'), \qquad r = \sum_{i \in I} v_{2, i} v_{1, i}, \qquad s = \sum_{e : i \to j} v_{2, i} v_{1, j}.
```

Passing to $`T`$-equivariant Grothendieck groups yields an associative unital $`R(T)`$-algebra, the **twisted preprojective K-theoretic Hall algebra**:

```math
\mathcal{A}_Q^{+,\mathrm{twist}} = \left(\bigoplus_{\mathbf{v} \in \mathbb{N}^I} K_T\left(\mathcal{Y}_{\mathbf{v}}^{\overline{Q}}\right),\ *_{\mathrm{int}}\right).
```

---

### 1.2 Main Theorems

#### 1. Integral Künneth Formula for Preprojective Stacks (`Theorem 1.1` / `Theorem 3.17` & `Corollary 3.18`)

For any dimension vectors $`\mathbf{v}_1, \mathbf{v}_2 \in \mathbb{N}^I`$, external tensor product induces an isomorphism of $`R(T)`$-modules (with diagonal $`T`$-action on the product stack):

```math
\kappa_{\mathbf{v}_1, \mathbf{v}_2} : K_T\left(\mathcal{Y}_{\mathbf{v}_1}^{\overline{Q}}\right) \otimes_{R(T)} K_T\left(\mathcal{Y}_{\mathbf{v}_2}^{\overline{Q}}\right) \xrightarrow{\ \sim\ } K_T\left(\mathcal{Y}_{\mathbf{v}_1}^{\overline{Q}} \times \mathcal{Y}_{\mathbf{v}_2}^{\overline{Q}}\right),
```

and more generally, for any finite tuple $`(\mathbf{v}_1, \dots, \mathbf{v}_k)`$ of dimension vectors (`Corollary 3.18`),

```math
\bigotimes_{j=1}^k K_T\left(\mathcal{Y}_{\mathbf{v}_j}^{\overline{Q}}\right) \xrightarrow{\ \sim\ } K_T\left(\prod_{j=1}^k \mathcal{Y}_{\mathbf{v}_j}^{\overline{Q}}\right).
```

Note that this holds integrally over $`R(T)`$ **without** assuming $`R(T)`$-freeness of $`K_T(\mathcal{Y}_{\mathbf{v}}^{\overline{Q}})`$. By contrast, `Example 1.3` constructs a single-cut three-loop quiver with potential $`W'(x, y, p) = p(y^2 - x^3 + x)`$ whose critical locus on a punctured elliptic curve $`U = E \setminus \{O\}`$ fails the Künneth isomorphism even after tensoring with $`\mathbb{Q}`$.

#### 2. Universal Spectrum-Level Künneth Equivalence for Incidence Stacks (`Theorem 1.2` / `Theorem 3.16`)

Let $`\mathcal{Z}_{\mathbf{v}}^{Q^l}`$ denote the classical incidence stack parametrizing representations of $`Q`$ equipped with a commuting endomorphism $`\omega`$, and let $`A_T = \mathbf{K}(\mathrm{Rep}(T))`$ be the connective representation-ring spectrum. For every finite-type test quotient stack $`\mathcal{W} = [W / G']`$ (`Definition 3.1`), external product induces an equivalence of $`A_T`$-module spectra:

```math
\mathbf{K}_T\left(\mathcal{Z}_{\mathbf{v}}^{Q^l}\right) \otimes_{A_T}^{\mathbb{L}} \mathbf{K}_T(\mathcal{W}) \xrightarrow{\ \sim\ } \mathbf{K}_T\left(\mathcal{Z}_{\mathbf{v}}^{Q^l} \times \mathcal{W}\right).
```

#### 3. Categorical Slope Semiorthogonal Decomposition (`Theorem 1.4` / `Theorem 4.12`)

Let $`A_Q = (A_{ij})_{i, j \in I}`$ be the adjacency matrix of $`Q`$ and define the **orientation shift** $`\boldsymbol{\delta}(\mathbf{v}) \in \mathbb{R}^I`$ by

```math
\boldsymbol{\delta}(\mathbf{v})_i = \frac{1}{2} \sum_{j \in I} (A_{ij} - A_{ji}) v_j.
```

Under `Proposition 4.3`, the combinatorial slope window $`\mathbb{W}(\mathbf{v}; \mathbf{m})`$ (`Definition 4.1`) coincides with the shifted quasi-BPS window $`\mathbb{M}(\mathbf{v}; \mathbf{m} + \boldsymbol{\delta}(\mathbf{v}))`$ (`Definition 2.3`), and its Grothendieck images form $`R(T)`$-subalgebras $`\mathcal{B}_{\mathbf{m}}^{\mathrm{win}} \subset \mathcal{A}_Q^{+,\mathrm{twist}}`$ closed under $`*_{\mathrm{int}}`$ (`Lemma 4.4`, `Proposition 4.5`).

For any **continuous catty-corner curve** $`\mu : \mathbb{R} \to \mathbb{R}^I`$ (each coordinate $`\mu_i : \mathbb{R} \to \mathbb{R}`$ is continuous and strictly increasing with $`\lim_{t \to \pm\infty} \mu_i(t) = \pm\infty`$), iterated twisted Hall induction yields a **semiorthogonal decomposition**:

```math
D^b \mathrm{Coh}_T\left(\mathcal{Y}_{\mathbf{v}}^{\overline{Q}}\right) = \left\langle H_{\mathbf{v}_{\bullet}}^{\mathcal{Y},\mathrm{int}}\left(\mathcal{S}_{\mu(t_{\bullet}), \mathbf{v}_{\bullet}}^{\mathrm{ext}}\right) \right\rangle,
```

indexed over all decompositions $`\mathbf{v} = \mathbf{v}_1 + \dots + \mathbf{v}_k`$ with $`\mathbf{v}_j \neq \mathbf{0}`$ and strictly increasing slope parameters $`t_1 < \dots < t_k`$, ordered from left to right by decreasing non-negative filtration energy:

```math
\mathcal{E}(\mathbf{v}_{\bullet}, t_{\bullet}) = \sum_{j=1}^k \sum_{i \in I} v_{j, i} \left(t_j \mu_i(t_j) - \int_0^{t_j} \mu_i(s)\, ds\right) \ge 0.
```

#### 4. Ordered Integral Slope Factorization & Shuffle Bicharacter (`Theorem 1.5` / `Theorem 4.14`, `Lemma 4.15` & `Corollary 4.16`)

Passing to $`T`$-equivariant Grothendieck groups via external-window splitting (`Lemma 4.13`) and the $`k`$-fold Künneth isomorphism (`Corollary 3.18`), iterated twisted Hall multiplication $`*_{\mathrm{int}}`$ induces an isomorphism of $`\mathbb{N}^I`$-graded $`R(T)`$-modules:

```math
\bigotimes_{t \in \mathbb{R}}^{\longrightarrow} \mathcal{B}_{\mu(t)}^{\mathrm{win}} \xrightarrow{\ *_{\mathrm{int}}\ } \mathcal{A}_Q^{+,\mathrm{twist}},
```

where the directed colimit over finite subsets of $`\mathbb{R}`$ is ordered by increasing $`t \in \mathbb{R}`$ and all unit-insertion transition maps are split $`R(T)`$-linear injections.

Furthermore (`Lemma 4.15`), the shuffle character map $`\iota_{\mathbf{v}}`$ intertwines the twisted Hall product $`*_{\mathrm{int}}`$ with Neguț's shuffle product $`\star`$ up to an explicit **multiplicative unit bicharacter** $`C(\mathbf{u}, \mathbf{v}) \in R(T)^{\times}`$:

```math
\iota_{\mathbf{u} + \mathbf{v}}(a *_{\mathrm{int}} b) = C(\mathbf{u}, \mathbf{v})\left(\iota_{\mathbf{u}}(a) \star \iota_{\mathbf{v}}(b)\right), \qquad C(\mathbf{u}, \mathbf{v}) = q^{\mathbf{u} \cdot \mathbf{v}} \prod_{e : i \to j} t_e^{u_i v_j} q^{u_j v_i} \in R(T)^{\times}.
```

Whenever $`Q`$ contains a non-loop arrow $`e_0 : i \to j`$ ($`i \neq j`$), $`C(\mathbf{e}_i, \mathbf{e}_j) \neq C(\mathbf{e}_j, \mathbf{e}_i)`$, so $`C`$ is **non-symmetric** and cannot be trivialized by any dimension-vector rescaling coboundary $`\varphi(\mathbf{u} + \mathbf{v})\varphi(\mathbf{u})^{-1}\varphi(\mathbf{v})^{-1}`$. Over the fraction field $`\mathbb{F} = \mathrm{Frac}\, R(T)`$, `Corollary 4.16` identifies every slope window with the wheel-shuffle slope subspace for arbitrary real slopes $`\mathbf{m} \in \mathbb{R}^I`$:

```math
\mathcal{B}_{\mathbf{m}, \mathbf{v}}^{\mathrm{win}} \otimes_{R(T)} \mathbb{F} \xrightarrow{\ \sim\ } \mathcal{S}_{\mathbf{v}} \cap \left(\mathcal{P}_{\mathbf{m}, \mathbf{v}} \otimes_{R(T)} \mathbb{F}\right).
```

---

### 1.3 Proof Strategy Across Sections 2–4

- **Section 2 — Graded Windows and Hall Transfer (`Definitions 2.1–2.3`, `Lemma 2.4`):** Defines the tripled canonical cubic potential $`f_W = \mathrm{Tr}\, W = \sum_{e \in E} \left(\mathrm{Tr}(\omega_{t(e)} X_e Y_{e^{\ast}}) - \mathrm{Tr}(\omega_{s(e)} Y_{e^{\ast}} X_e)\right)`$, quasi-BPS windows $`\mathbb{M}(\mathbf{v}; \delta)`$, and the graded critical-locus transfer lemma (`Lemma 2.4`) transporting smooth window inclusions and semiorthogonal decompositions to derived zero-loci via Koszul duality and relative integral kernels.
- **Section 3 — Refined Jordan Stratification and Preprojective Künneth (`Definition 3.1, 3.5`, `3.2`–`3.18`):** Compares the $`\omega`$-cut ($`\mathcal{Y}_{\mathbf{v}}^{\overline{Q}}`$) and $`Y`$-cut ($`\mathcal{Z}_{\mathbf{v}}^{Q^l}`$) of $`f_W`$ (`Example 3.4`). Stratifies $`\mathfrak{g}_{\mathbf{v}}`$ by **refined Jordan data** $`\boldsymbol{\tau} = (\lambda^{(i, r)})_{i \in I, 1 \le r \le K}`$ (`Definition 3.5`), proves the closure frontier condition and dimension-filtration closedness (`Lemma 3.6`, `Proposition 3.7`), establishes constant fibre rank $`\sum_{e \in E} \sum_{r=1}^K \sum_{a, b \ge 1} \min(\lambda_a^{(s(e), r)}, \lambda_b^{(t(e), r)})`$ via an explicit Toeplitz intertwiner isomorphism (`Lemmas 3.8–3.9`), identifies base strata with configuration quotients $`[\mathrm{Conf}_K(\mathbb{C}) / \widehat{S}_{\boldsymbol{\tau}}]`$ via root-multiplicity polynomials (`Lemma 3.10`, `Proposition 3.11`), splits $`\widehat{S}_{\boldsymbol{\tau}} = U_{\boldsymbol{\tau}} \rtimes H_{\boldsymbol{\tau}}`$ using strict $`\mathbb{Z}`$-weight jumps $`2k - \ell`$ on the Jacobson radical (`Lemmas 3.12–3.14`), inducts over collision strata (`Proposition 3.15`) to prove `Theorem 3.16`, and applies right-exactness of $`\pi_0(-\otimes_{A_T}^{\mathbb{L}} -)`$ (`Lemma 3.3`) across the two-cut regrading square to deduce `Theorem 3.17` and `Corollary 3.18`.
- **Section 4 — Window Subalgebras, Catty-Corner Cells, and Slope Factorization (`Definition 4.1`, `4.2`–`4.16`):** Bounds shuffle prefix degrees on $`\mathbb{W}(\mathbf{v}; \mathbf{m})`$ (`Lemma 4.2`), proves $`\mathbb{W}(\mathbf{v}; \mathbf{m}) = \mathbb{M}(\mathbf{v}; \mathbf{m} + \boldsymbol{\delta}(\mathbf{v}))`$ by strong induction on distinct cocharacter values (`Proposition 4.3`), verifies Borel–Weil–Bott Minkowski containment for twisted Hall induction (`Lemma 4.4`, `Proposition 4.5`, `Example 4.6`), proves unique catty-corner cell partitioning, dominance–antidominance duality, finite energy sublevels, and strict supporting-plane inequalities (`Lemmas 4.7–4.10`, `Proposition 4.11`), cancels multi-step determinant shifts $`\widehat{\theta}_l - \xi_l^+ = -\boldsymbol{\delta}(\mathbf{v} - \mathbf{v}_l)`$ (`Theorem 4.12`), isolates zero-energy external window summands along $`\mu_{\mathbf{m}}(s) = \mathbf{m} + s\mathbf{1}`$ (`Lemma 4.13`) to prove `Theorem 4.14`, and establishes the unit bicharacter cocycle and fraction-field shuffle identification (`Lemma 4.15`, `Corollary 4.16`).

---

## Part II. Lean 4 Formalization Architecture (v2 Verification Scheme)

To eliminate autoformalization failure modes (silent hypothesis dropping, weakened definitions, vacuous premises, or skipped intermediate lemmas), this repository enforces a deterministic 5-gate verification pipeline:

1. **Statement-First & Frozen-Statement Protocol ([`harness/freeze.lock.json`](harness/freeze.lock.json), [`scripts/pre-commit`](scripts/pre-commit)):**
   All **6 definitions** ([`Paper/Defs.lean`](Paper/Defs.lean)), **6 explicit external literature bundles** ([`Paper/ExternalHypotheses.lean`](Paper/ExternalHypotheses.lean)), and **37 formal specifications** ([`Paper/Statements/Sec1.lean`](Paper/Statements/Sec1.lean)–[`Sec4.lean`](Paper/Statements/Sec4.lean)) are cryptographically hashed and locked before proving begins. Post-freeze edits are blocked by a Git `pre-commit` hook and CI (`verify-freeze`) unless executed via a formal logged RFC (`python3 -m harness.cli amend`).
2. **1-to-1 Bijective Blueprint & DAG ([`blueprint/dag.json`](blueprint/dag.json), [`blueprint/src/content.tex`](blueprint/src/content.tex)):**
   Every numbered item in [`manuscript/Kunneth-Revised-Short.tex`](manuscript/Kunneth-Revised-Short.tex) maps 1-to-1 to a node in a **49-node, 11-layer** acyclic dependency graph synchronized with Lean Blueprint macros (`\lean`, `\leanok`, `\uses`).
3. **Clean-Context Faithfulness & Constructive Non-Vacuity Auditing ([`audit/`](audit), [`Paper/Sanity/NonVacuity.lean`](Paper/Sanity/NonVacuity.lean)):**
   - Audited prior to freeze by an independent clean-context reviewer ([`audit/faithfulness_report.md`](audit/faithfulness_report.md), [`audit/deviations.md`](audit/deviations.md), [`blueprint/signoff_sheet.md`](blueprint/signoff_sheet.md)).
   - [`Paper/Sanity/NonVacuity.lean`](Paper/Sanity/NonVacuity.lean) constructs concrete multi-loop, parallel-arrow quivers (`twoVertexMultiLoopQuiver`), refined Jordan data with empty off-diagonal partitions, joint witnesses for all 6 literature structures, infinite-order Picard obstructions (`Example 1.3`), and non-loop arrow unit specializations $`t(e_0) = 3 \in \mathbb{Q}^{\times}`$ ($`3 \neq 1`$, `Lemma 4.15`).
4. **Process-Driven Autoformalization (PDA) ([`Paper/Proofs/Sec1.lean`](Paper/Proofs/Sec1.lean)–[`Sec4.lean`](Paper/Proofs/Sec4.lean)):**
   Every proof mirrors the manuscript's mathematical steps via explicit `-- [PDA Step ...]` markers paired with structured `have` blocks (`0 sorry`, `0 admit`, `0 SimpleGraph`, enforced by `audit-static --strict-pda`).
5. **Compile-Time Kernel Axiom, Fingerprint & Dependency Audit ([`Paper/Verification/FinalAudit.lean`](Paper/Verification/FinalAudit.lean)):**
   Lean 4 metaprograms in [`Paper/Verification/AuditLib.lean`](Paper/Verification/AuditLib.lean) verify definitional spec-to-proof equality (`example : <Spec> := <proof>`), run `#audit_axioms` on all **41** proved obligations and non-vacuity witnesses (allowing strictly `{propext, Classical.choice, Quot.sound}`), and cross-check transitive proof dependencies against `blueprint/dag.json` with zero skipped-lemma warnings.

---

### Section-by-Section Paper-to-Lean 4 Guide

| Paper Component | Items Covered | Frozen Specification File | Proof / Verification File |
| :--- | :--- | :--- | :--- |
| **Foundational Definitions** | Definitions `2.1`, `2.2`, `2.3`, `3.1`, `3.5`, `4.1`; `FiniteMultiQuiver`, weights, partitions, `bicharacterUnit`, `TwistedPreprojectivePackage` | [`Paper/Defs.lean`](Paper/Defs.lean) | Inhabited in [`Paper/Sanity/NonVacuity.lean`](Paper/Sanity/NonVacuity.lean) |
| **External Literature Bundles** | `BarwickQuillenBGTLiterature`, `ThomasonEquivariantKTheoryLiterature`, `LurieConnectiveTensorLiterature`, `KoszulOrlovBZNPLiterature`, `PTQuasiBPSSODLiterature`, `VVPadNegutHallShuffleLiterature` | [`Paper/ExternalHypotheses.lean`](Paper/ExternalHypotheses.lean) | Jointly inhabited in [`Paper/Sanity/NonVacuity.lean`](Paper/Sanity/NonVacuity.lean) |
| **Section 1: Main Results & Counterexample** | `Theorem 1.1`, `Theorem 1.2`, `Example 1.3`, `Theorem 1.4`, `Theorem 1.5` | [`Paper/Statements/Sec1.lean`](Paper/Statements/Sec1.lean) | [`Paper/Proofs/Sec1.lean`](Paper/Proofs/Sec1.lean) |
| **Section 2: Graded Windows & Transfer** | `Lemma 2.4` (`TransferCorrespondenceDatum`, critical prewindows & relative kernels) | [`Paper/Statements/Sec2.lean`](Paper/Statements/Sec2.lean) | [`Paper/Proofs/Sec2.lean`](Paper/Proofs/Sec2.lean) |
| **Section 3: Preprojective & Incidence Künneth** | `Lemmas 3.2, 3.3, 3.6, 3.8, 3.9, 3.10, 3.12, 3.13, 3.14`, `Example 3.4`, `Propositions 3.7, 3.11, 3.15`, `Theorems 3.16, 3.17`, `Corollary 3.18` | [`Paper/Statements/Sec3.lean`](Paper/Statements/Sec3.lean) | [`Paper/Proofs/Sec3.lean`](Paper/Proofs/Sec3.lean) |
| **Section 4: Twisted Hall Slope Factorization** | `Lemmas 4.2, 4.4, 4.7, 4.8, 4.9, 4.10, 4.13, 4.15`, `Propositions 4.3, 4.5, 4.11`, `Example 4.6`, `Theorems 4.12, 4.14`, `Corollary 4.16` | [`Paper/Statements/Sec4.lean`](Paper/Statements/Sec4.lean) | [`Paper/Proofs/Sec4.lean`](Paper/Proofs/Sec4.lean) |
| **Sanity & Kernel Final Audit** | `4` section non-vacuity theorems + `37` spec-to-proof checks + `41` `#audit_axioms` gates + `#dump_const_deps` | [`Paper/Verification/AuditLib.lean`](Paper/Verification/AuditLib.lean) | [`Paper/Sanity/NonVacuity.lean`](Paper/Sanity/NonVacuity.lean), [`Paper/Verification/FinalAudit.lean`](Paper/Verification/FinalAudit.lean) |

---

## Repository Layout & Verification Commands

```text
.
├── manuscript/Kunneth-Revised-Short.tex # Original 2,623-line LaTeX source of the manuscript
├── Paper.lean                           # Umbrella Lean 4 library target
├── Paper/
│   ├── Defs.lean                        # [FROZEN] Definitions 2.1, 2.2, 2.3, 3.1, 3.5, 4.1 & combinatorics
│   ├── ExternalHypotheses.lean          # [FROZEN] 6 explicit Prop-valued literature hypothesis structures
│   ├── Statements/Sec1..Sec4.lean       # [FROZEN] All 37 formal theorem/lemma/example specifications
│   ├── Sanity/NonVacuity.lean           # Constructive multi-loop & non-loop bicharacter witnesses
│   ├── Proofs/Sec1..Sec4.lean           # Complete PDA proofs of all 37 obligations (zero sorry)
│   └── Verification/
│       ├── AuditLib.lean                # Lean 4 metaprogramming kernel axiom & dependency auditors
│       └── FinalAudit.lean              # Auto-generated compile-time audit of all 41 declarations
├── blueprint/
│   ├── dag.json                         # 49-node 1-to-1 dependency DAG with back-translations
│   ├── signoff_sheet.md                 # Side-by-side LaTeX vs. Lean 4 sign-off sheet
│   └── src/content.tex                  # Synchronized Lean Blueprint LaTeX macros
├── audit/
│   ├── faithfulness_report.md           # Clean-context pre-freeze audit report
│   └── deviations.md                    # Manuscript errata & RFC amendment log
├── design/DDR_Kunneth_Twisted_Hall.md   # Mathlib4 Design Decision Record
├── harness/                             # Deterministic v2 Python CLI & freeze.lock.json
└── tests/test_harness.py                # Automated harness & hygiene unit tests
```

Run all verification gates locally:

```bash
# 1. Validate 49-node DAG acyclicity and Blueprint LaTeX bijection
python3 -m harness.cli validate-dag

# 2. Verify cryptographic freeze lock on all 6 statement/definition files
python3 -m harness.cli verify-freeze

# 3. Auto-sync FinalAudit.lean and run static hygiene + strict PDA alignment audit
python3 -m harness.cli sync-audit
python3 -m harness.cli audit-static --strict-pda

# 4. Fetch Mathlib4 cache and run full Lean 4.36.0 kernel build & #audit_axioms gate
lake exe cache get
lake build
python3 -m harness.cli audit-lean

# 5. Run Python verification harness unit tests
python3 -m unittest discover -s tests -v
```
