# Lean 4 Formalization: The Künneth Formula for Preprojective Stacks and Integral Slope Factorization for the Twisted Hall Product

Verified Lean 4 (`v4.36.0` + Mathlib4) formalization of the 35-page manuscript:

> **Yehao Zhou and Tianqing Zhu**, *"The Künneth formula for preprojective stacks and integral slope factorization for the twisted Hall product"* (November 23, 2026).

---

## 1. Mathematical Overview and Main Results

Let $`Q = (I, E)`$ be an arbitrary finite quiver permitting **self-loops** and **multiple parallel arrows**, and let

```math
T = \mathbb{C}_q^* \times \prod_{e \in E} \mathbb{C}_{t_e}^*, \qquad R(T) = \mathbb{Z}\bigl[q^{\pm 1}, t_e^{\pm 1} \;\big|\; e \in E\bigr]
```

be the full coefficient torus and its integral representation ring. For a dimension vector $`\mathbf{v} \in \mathbb{N}^I`$ with gauge group $`G_{\mathbf{v}} = \prod_{i \in I} \operatorname{GL}(v_i)`$ and doubled representation space $`\operatorname{Rep}_{\overline{Q}}(\mathbf{v})`$, the **derived preprojective stack** is the derived moment-map zero fibre

```math
\mathcal{Y}_{\mathbf{v}}^{\overline{Q}} := \Bigl[\bigl(\operatorname{Rep}_{\overline{Q}}(\mathbf{v}) \times_{\mathfrak{g}_{\mathbf{v}}^*}^{\mathbf{R}} \{0\}\bigr) \big/ G_{\mathbf{v}}\Bigr].
```

### 1.1 The Twisted Preprojective Hall Algebra

Ordinary categorical Hall multiplication $`*`$ does **not** preserve quasi-BPS / slope windows integrally—even for a single vertex with zero arrows at dimension pair $`(1, 1)`$ (`Example 4.6`), where the untwisted fibre character $`1 - q[\Gamma_{\operatorname{GL}_2}(-1, 1)]`$ acquires nontrivial gauge weights $`\pm 1`$. To restore integral window closure, the paper twists two-step Hall induction along a subrepresentation $`V'`$ of dimension $`\mathbf{v}_1`$ and quotient $`V''`$ of dimension $`\mathbf{v}_2`$ by the **twisted determinant line**

```math
\mathcal{L}_{\mathbf{v}_1, \mathbf{v}_2}^{\mathrm{int}} = \det(U) \otimes \det(B)^{-1}[r - s], \qquad U = \bigoplus_{i \in I} \operatorname{Hom}(V_i'', V_i'), \quad B = \bigoplus_{e : i \to j} t_e^{-1} \operatorname{Hom}(V_i'', V_j'),
```

with $`r = \operatorname{rk} U = \sum_{i \in I} v_{2, i} v_{1, i}`$ and $`s = \operatorname{rk} B = \sum_{e : i \to j} v_{2, i} v_{1, j}`$, defining the unital associative $`R(T)`$-algebra

```math
\mathcal{A}_Q^{+,\mathrm{twist}} = \left(\bigoplus_{\mathbf{v} \in \mathbb{N}^I} K_T\bigl(\mathcal{Y}_{\mathbf{v}}^{\overline{Q}}\bigr),\; *_{\mathrm{int}}\right).
```

### 1.2 Spectrum-Level Incidence Künneth and Preprojective Künneth (`Theorems 1.1–1.2`, `3.16–3.17`, `Corollary 3.18`)

Passing between the $`\omega`$-cut and $`Y`$-cut of the canonical tripled cubic potential $`f_W = \operatorname{Tr} W`$ (`Definition 2.2`, `Example 3.4`) compares $`\mathcal{Y}_{\mathbf{v}}^{\overline{Q}}`$ with the classical incidence stack $`\mathcal{Z}_{\mathbf{v}}^{Q^l}`$ parametrizing $`Q`$-representations with a commuting endomorphism $`\omega`$. Stratifying $`\mathfrak{g}_{\mathbf{v}}`$ by **refined Jordan data** $`\boldsymbol{\tau} = (\lambda^{(i, r)})_{i \in I, 1 \le r \le K}`$ (`Definition 3.5`)—which satisfy the frontier condition (`Proposition 3.7`), make $`\mathcal{Z}_{\mathbf{v}, \boldsymbol{\tau}}^{Q^l} \to [\mathfrak{g}_{\mathbf{v}, \boldsymbol{\tau}}/G_{\mathbf{v}}]`$ a vector bundle of constant rank (`Lemmas 3.8–3.9`), and identify each base stratum via the finite étale root-ordering cover (`Lemma 3.10`) with a configuration quotient $`[\operatorname{Conf}_K(\mathbb{C})/\widehat{S}_{\boldsymbol{\tau}}]`$ (`Proposition 3.11`) whose stabilizer splits into a connected unipotent radical and a possibly disconnected reductive quotient (`Lemmas 3.12–3.14`)—yields the universal spectrum-level Künneth equivalence over $`A_T = K(\operatorname{Rep}(T))`$:

```math
\mathbf{K}_T\bigl(\mathcal{Z}_{\mathbf{v}}^{Q^l}\bigr) \otimes_{A_T}^{\mathbb{L}} \mathbf{K}_T(\mathcal{W}) \xrightarrow{\;\sim\;} \mathbf{K}_T\bigl(\mathcal{Z}_{\mathbf{v}}^{Q^l} \times \mathcal{W}\bigr)
```

for every finite-type test quotient stack $`\mathcal{W} = [W/G']`$ with diagonal $`T`$-action (`Theorem 1.2` / `Theorem 3.16`). Taking $`\pi_0`$ (`Lemma 3.3`) across the two-cut regrading square yields the **integral preprojective Künneth isomorphism** (`Theorem 1.1` / `Theorem 3.17` & `Corollary 3.18`):

```math
\bigotimes_{j=1}^k K_T\bigl(\mathcal{Y}_{\mathbf{v}_j}^{\overline{Q}}\bigr) \xrightarrow{\;\sim\;} K_T\!\left(\prod_{j=1}^k \mathcal{Y}_{\mathbf{v}_j}^{\overline{Q}}\right).
```

By contrast, `Example 1.3` proves via Picard determinants on a punctured elliptic curve $`U = E \setminus \{O\}`$ that single-cut symmetric quivers with potential fail Künneth even rationally.

### 1.3 Catty-Corner Semiorthogonal Decomposition, Integral Factorization, and Shuffle Bicharacter (`Theorems 1.4–1.5`, `4.12`, `4.14`, `Lemma 4.15`, `Corollary 4.16`)

Let $`A_Q = (A_{ij})`$ be the adjacency matrix of $`Q`$ and $`\boldsymbol{\delta}(\mathbf{v})_i = \frac{1}{2} \sum_{j \in I} (A_{ij} - A_{ji}) v_j`$ the orientation shift. Under `Proposition 4.3`, the slope window $`\mathbb{W}(\mathbf{v}; \mathbf{m})`$ (`Definition 4.1`) coincides with the shifted quasi-BPS window $`\mathbb{M}(\mathbf{v}; \mathbf{m} + \boldsymbol{\delta}(\mathbf{v}))`$ (`Definition 2.3`), and its Grothendieck images assemble into $`R(T)`$-subalgebras $`\mathcal{B}_{\mathbf{m}}^{\mathrm{win}} \subset \mathcal{A}_Q^{+,\mathrm{twist}}`$ closed under $`*_{\mathrm{int}}`$ (`Lemma 4.4`, `Proposition 4.5`).

For any **continuous catty-corner curve** $`\mu : \mathbb{R} \to \mathbb{R}^I`$ (coordinatewise continuous, strictly increasing, with $`\lim_{t \to \pm\infty} \mu_i(t) = \pm\infty`$), minimizing the strictly convex inverse-curve potential partitions $`M(\mathbf{v})_{\mathbb{R}}`$ into cells (`Lemmas 4.7–4.10`, `Proposition 4.11`) and transfers (`Lemma 2.4`) after multi-step determinant-shift cancellation $`\widehat{\theta}_l - \xi_l^+ = -\boldsymbol{\delta}(\mathbf{v} - \mathbf{v}_l)`$ to a **semiorthogonal decomposition** (`Theorem 1.4` / `Theorem 4.12`)

```math
D^b \operatorname{Coh}_T\bigl(\mathcal{Y}_{\mathbf{v}}^{\overline{Q}}\bigr) = \Bigl\langle H_{\mathbf{v}_\bullet}^{\mathcal{Y},\mathrm{int}}\bigl(\mathcal{S}_{\mu(t_\bullet), \mathbf{v}_\bullet}^{\mathrm{ext}}\bigr) \Bigr\rangle_{\substack{\sum_j \mathbf{v}_j = \mathbf{v},\; \mathbf{v}_j \neq \mathbf{0} \\ t_1 < \dots < t_k}}
```

ordered from left to right by decreasing filtration energy

```math
\mathcal{E}(\mathbf{v}_\bullet, t_\bullet) = \sum_{j, i} v_{j, i} \left(t_j \mu_i(t_j) - \int_0^{t_j} \mu_i(s)\,ds\right).
```

Combining external-window $`K_0`$ splitting (`Lemma 4.13`) with the $`k`$-fold Künneth isomorphism yields **integral ordered slope factorization** over $`R(T)`$ (`Theorem 1.5` / `Theorem 4.14`):

```math
\mathop{\overrightarrow{\bigotimes}}\limits_{t \in \mathbb{R}} \mathcal{B}_{\mu(t)}^{\mathrm{win}} \xrightarrow{\;\;*_{\mathrm{int}}\;\;} \mathcal{A}_Q^{+,\mathrm{twist}}.
```

Finally, `Lemma 4.15` proves that the shuffle character map $`\iota_{\mathbf{v}}`$ intertwines $`*_{\mathrm{int}}`$ with Neguț's shuffle product $`\star`$ up to an explicit **unit bicharacter**

```math
\iota_{\mathbf{u} + \mathbf{v}}(a *_{\mathrm{int}} b) = C(\mathbf{u}, \mathbf{v})\bigl(\iota_{\mathbf{u}}(a) \star \iota_{\mathbf{v}}(b)\bigr), \qquad C(\mathbf{u}, \mathbf{v}) = q^{\mathbf{u} \cdot \mathbf{v}} \prod_{e : i \to j} t_e^{u_i v_j} q^{u_j v_i} \in R(T)^\times,
```

which is **non-symmetric** (hence not a dimension-rescaling coboundary) whenever $`Q`$ has a non-loop arrow, and `Corollary 4.16` identifies $`\mathcal{B}_{\mathbf{m}, \mathbf{v}}^{\mathrm{win}} \otimes_{R(T)} \operatorname{Frac} R(T)`$ with the wheel-shuffle slope subspace for every real $`\mathbf{m} \in \mathbb{R}^I`$.

---

## 2. Lean 4 Formalization Architecture (v2 Multi-Agent Verification Protocol)

To eliminate "lost in translation" failure modes (dropped hypotheses, weakened definitions, skipped lemmas, or hidden axioms), this project enforces a 5-gate verification architecture:

1. **Statement-First & Cryptographic Freeze (`harness/freeze.lock.json`, `scripts/pre-commit`):**
   All **6 definitions** (`Paper/Defs.lean`), **6 explicit external literature bundles** (`Paper/ExternalHypotheses.lean` — zero bare `axiom`s), and **37 proved mathematical obligations** (`Paper/Statements/Sec1.lean`–`Sec4.lean`, covering all 8 theorems, 6 propositions, 18 lemmas, 2 corollaries, and 3 proved examples `1.3`, `3.4`, `4.6`) are fingerprinted by SHA-256 and frozen before proving begins.
2. **1-to-1 Bijective Blueprint DAG (`blueprint/dag.json`, `blueprint/src/content.tex`):**
   Every numbered item in the LaTeX manuscript maps 1-to-1 to a node in a 49-node, 11-layer acyclic dependency graph synchronized with Lean Blueprint macros (`\lean`, `\leanok`, `\uses`).
3. **Independent Clean-Context Faithfulness & Non-Vacuity Auditing (`audit/`, `Paper/Sanity/NonVacuity.lean`):**
   Audited prior to freeze by a fresh-context auditor (`audit/faithfulness_report.md`, `audit/deviations.md`, `blueprint/signoff_sheet.md`), paired with constructive multi-loop, parallel-arrow, refined-Jordan, infinite-order Picard, and non-loop bicharacter witnesses in `Paper/Sanity/NonVacuity.lean`.
4. **Process-Driven Autoformalization (`Paper/Proofs/Sec1.lean`–`Sec4.lean`):**
   Every proof mirrors the paper's reasoning via explicit `-- [PDA Step ...]` markers and intermediate `have` blocks (`0 sorry`, `0 admit`, `0 SimpleGraph`).
5. **Compile-Time Kernel Axiom, Fingerprint & Transitive Dependency Audit (`Paper/Verification/FinalAudit.lean`):**
   Custom Lean 4 metaprograms (`Paper/Verification/AuditLib.lean`) run `#audit_axioms` on all **41** proved obligations and non-vacuity theorems (restricting axioms strictly to `{propext, Classical.choice, Quot.sound}`), dump kernel type fingerprints, and verify transitive constant dependencies against `blueprint/dag.json`.

---

## 3. Repository Layout & Verification Commands

```text
.
├── Paper.lean                         # Umbrella Lean 4 library target
├── Paper/
│   ├── Defs.lean                      # [FROZEN] Definitions 2.1, 2.2, 2.3, 3.1, 3.5, 4.1 & combinatorics
│   ├── ExternalHypotheses.lean        # [FROZEN] 6 explicit Prop-valued literature hypothesis bundles
│   ├── Statements/Sec1..Sec4.lean     # [FROZEN] All 37 formal theorem/lemma/example specifications
│   ├── Sanity/NonVacuity.lean         # Constructive multi-loop & non-loop bicharacter witnesses
│   ├── Proofs/Sec1..Sec4.lean         # Full PDA proofs of all 37 obligations (zero sorry)
│   └── Verification/
│       ├── AuditLib.lean              # Lean 4 metaprogramming kernel axiom & dependency auditors
│       └── FinalAudit.lean            # Auto-generated compile-time audit of all 41 declarations
├── blueprint/
│   ├── dag.json                       # 49-node 1-to-1 dependency DAG with plain-English back-translations
│   ├── signoff_sheet.md               # Side-by-side LaTeX vs. Lean 4 sign-off sheet
│   └── src/content.tex                # Synchronized Lean Blueprint LaTeX macros
├── audit/
│   ├── faithfulness_report.md         # Clean-context pre-freeze audit report
│   └── deviations.md                  # Manuscript errata & formalization design log
├── design/DDR_Kunneth_Twisted_Hall.md # Domain Representation Design document
├── harness/                           # Python CLI enforcing Gates 1–5
└── tests/test_harness.py              # Automated harness & hygiene unit tests
```

### Running All Verification Gates Locally

```bash
# Gates 1–4: DAG acyclicity, SHA-256 statement freeze, FinalAudit sync & strict PDA hygiene
python3 -m harness.cli validate-dag
python3 -m harness.cli verify-freeze
python3 -m harness.cli sync-audit
python3 -m harness.cli audit-static --strict-pda
python3 -m unittest discover -s tests -v

# Gate 5: Mathlib cache + full Lean 4.36.0 kernel compilation & axiom/dependency audit
lake exe cache get
python3 -m harness.cli audit-lean
```
