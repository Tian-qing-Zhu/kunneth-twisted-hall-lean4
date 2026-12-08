# Manuscript Errata & Formalization Design Deviations Log

This document records manuscript errata uncovered during the clean-context audit of `manuscript/Kunneth-Revised-Short.tex` alongside transparent formalization design choices in `Paper/Defs.lean`, `Paper/ExternalHypotheses.lean`, and `Paper/Statements/Sec1..Sec4.lean`.

---

## 1. Manuscript Erratum: Unresolved Cross-Reference `Remark~\ref{rem:integral-intersection}` (§1.2, Line 320)

- **Location:** `manuscript/Kunneth-Revised-Short.tex`, Line 320 (PDF p. 5, end of Section 1.2):
  > *"Integrally, the character image of each window equals the intersection of the ambient character image with the slope bounds (Remark~\ref{rem:integral-intersection})."*
- **Observation:** No `\label{rem:integral-intersection}` exists anywhere in `Kunneth-Revised-Short.tex` (rendering as `Remark ??` in the compiled PDF). In the formalization, the integral degree-bound inclusion $\iota_{\mathbf{v}}(\mathcal{B}_{\mathbf{m},\mathbf{v}}^{\mathrm{win}}) \subset \mathscr{P}_{\mathbf{m},\mathbf{v}}$ is formalized in `Lem_4_2_Spec` (`Lemma 4.2`) and the fraction-field intersection isomorphism $\mathcal{B}_{\mathbf{m},\mathbf{v}}^{\mathrm{win}} \otimes_{R(T)} \mathbb{F} \xrightarrow{\sim} \mathscr{S}_{\mathbf{v}} \cap (\mathscr{P}_{\mathbf{m},\mathbf{v}} \otimes_{R(T)} \mathbb{F})$ is formalized in `Cor_4_16_Spec` (`Corollary 4.16`).

---

## 2. Formalization Design Note 1: Weyl-Symmetric Indicator Formulation of `Defn41SlopeWindow` (`Paper/Defs.lean:241–247`)

- In Definition 4.1 (`L1601–1612`), the paper imposes eq. `(22)` on leading prefix cocharacters $\lambda_{\mathbf{k}}$ across *all* $T_{\mathbf{v}}$-weights $\chi$ of an irreducible $G_{\mathbf{v}}$-representation $\Gamma$ (whose weight multiset is $W_{\mathbf{v}}$-invariant).
- To state the slope-window condition pointwise on an arbitrary individual weight `chi : RealWeight Q v` without wrapping in a $W_{\mathbf{v}}$-orbit, `Defn41SlopeWindow` quantifies eq. `(22)` over all subset indicator cocharacters `indicatorCochar S` (`S : Finset (GaugeIndex Q v)` with `k = subsetDimVec S`, matching `L1713–1719` of the proof of Proposition 4.3). This makes `Prop_4_3_Spec` (`Defn41SlopeWindow Q v m chi ↔ Defn23QuasiBPSWindow Q v (m + δ(v)) chi`) hold pointwise for every `chi : RealWeight Q v` and extend cleanly to `v = 0`.

---

## 3. Formalization Design Note 2: All-Weight Polytope Realization in `Defn23QuasiBPSWindow` & `Lem_4_4_Spec` (`Paper/Defs.lean:182–186`, `Paper/Statements/Sec4.lean:125–165`)

- By `[PT25, Lemma 2.10]` (`L579–584`), the highest-weight condition $\chi + \rho_{\mathbf{v}} - \delta \in \mathcal{P}_{\mathbf{v}} = \mathcal{P}^D + Z(\mathfrak{g}_{\mathbf{v}})$ (`eq. 9`) is equivalent to the all-weight inequality $-\frac{1}{2} n_\lambda \le \langle \lambda, \gamma - \delta \rangle \le \frac{1}{2} n_\lambda$ (`eq. 10`), where the tripled-quiver loop weights cancel the Lie-algebra roots $\mathscr{R}$ and Weyl shift $\rho_{\mathbf{v}}$ (`L559–561`, `L1701–1705`).
- `Defn23QuasiBPSWindow` directly formalizes eq. `(10)`, and `Lem_4_4_Spec` proves the cross-block Minkowski containment directly in the $\rho$-cancelled coordinates with cross-block arrow roots $\mathscr{U}, \mathscr{V}$, residual parabolic character $\tau = \sum_{\nu \in \mathscr{V}} \nu$ (`eq. 28`), $\{0,1\}$ Koszul subset weights, and arbitrary $W_{\mathbf{v}_1 + \mathbf{v}_2}$ Weyl reflections.

---

## 4. Formalization Design Note 3: Scoped Interface Packaging of Derived Artin Stacks, 2-Periodic Matrix Factorizations & Connective `K`-Theory Spectra

- Derived Artin stacks over $BT$, 2-periodic graded dg-categories $\MF_T^{\mathrm{gr}}(\mathcal{X}_{\mathbf{v}}^{\widetilde{Q}}, f_W)$, and connective algebraic $K$-theory spectra $\mathbf{K}_T(-)$ over $A_T = K(\Rep(T))$ are outside Mathlib4 `v4.36.0`.
- Following **v2 Modification D**, stack/spectrum functoriality and cited external literature results (`[Bar15]`, `[Qui73]`, `[BGT13/14]`, `[Tho87]`, `[Lur17]`, `[Isik13]`, `[Hir17]`, `[Pre11]`, `[BZNP17]`, `[PT24/25/26]`, `[HLS20]`, `[BP26]`, `[VV22]`, `[Pad24]`, `[Neg23/23-2]`) are isolated into `TwistedPreprojectivePackage` and 6 explicit `Prop`-valued structures in `Paper/ExternalHypotheses.lean` (**zero bare `axiom`s**), while 100% of the paper's quiver, matrix-trace, polynomial root-ordering, Jordan intertwiner, Jacobson-radical weight-jump, polytope superlevel, strictly-convex catty-corner energy, determinant-shift, Demazure-character, Picard-obstruction, and non-symmetric bicharacter arguments are proved constructively over Mathlib4 types.

## RFC Amendment — `lem:4_4` (2026-12-08 10:04 UTC)

- **Approver:** Gate 5 Kernel Elaboration RFC
- **Reason / Blocking Evidence:** Lean 4.36 omega treats def dimAdd as opaque in Fin (dimAdd v1 v2 idx.1) bound on Paper/Statements/Sec4.lean:42; also silence unused binder linter on Paper/Statements/Sec3.lean:412-413.
- **Statement/Definition Diff:** Paper/Statements/Sec4.lean:32 def dimAdd -> abbrev dimAdd and explicit idx.2.isLt unfolding on L42; Paper/Statements/Sec3.lean:412-413 (H : RGrp) -> (_H : RGrp)
- **Downstream Blast Radius:** `cor:4_16`, `prop:4_5`, `thm:1_5`, `thm:4_14`
- **Nodes Invalidated to `stale`:** `lem:4_4`, `cor:4_16`, `prop:4_5`, `thm:1_5`, `thm:4_14`
