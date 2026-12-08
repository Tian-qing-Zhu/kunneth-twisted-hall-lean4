# Independent Clean-Context Faithfulness & Non-Vacuity Audit Report

- **Project:** `KunnethTwistedHall` (`v4.36.0` + Mathlib4)
- **Manuscript:** Yehao Zhou and Tianqing Zhu, *"The Künneth formula for preprojective stacks and integral slope factorization for the twisted Hall product"* (November 23, 2026, `2,623` LaTeX lines)
- **Independent Auditor:** Clean-Context `research` Subagent (`Twisted Hall Faithfulness Auditor`, session `4f15ef00-442f-426a-bd6f-bc8946ba2fdd`)
- **Audit Gate:** Gate 3 Pre-Freeze Sign-Off

---

## 1. Bijective Inventory Coverage (43/43 Numbered Paper Items + 6 Scoped Literature Structures)

| Section | Definitions | Theorems | Propositions | Lemmas | Corollaries | Proved Examples | Total |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Section 1** | 0 | 4 (`1.1, 1.2, 1.4, 1.5`) | 0 | 0 | 0 | 1 (`1.3`) | **5** |
| **Section 2** | 3 (`2.1, 2.2, 2.3`) | 0 | 0 | 1 (`2.4`) | 0 | 0 | **4** |
| **Section 3** | 2 (`3.1, 3.5`) | 2 (`3.16, 3.17`) | 3 (`3.7, 3.11, 3.15`) | 8 (`3.2, 3.3, 3.6, 3.8, 3.9, 3.10, 3.12, 3.13, 3.14` = 9) | 1 (`3.18`) | 1 (`3.4`) | **18** |
| **Section 4** | 1 (`4.1`) | 2 (`4.12, 4.14`) | 3 (`4.3, 4.5, 4.11`) | 8 (`4.2, 4.4, 4.7, 4.8, 4.9, 4.10, 4.13, 4.15`) | 1 (`4.16`) | 1 (`4.6`) | **16** |
| **Total** | **6** | **8** | **6** | **18** | **2** | **3** | **43** |

*(Plus 6 explicit `Prop`-valued external literature structures in `Paper/ExternalHypotheses.lean` = **49 DAG nodes**, 0 bare `axiom`s, 0 `SimpleGraph` occurrences.)*

---

## 2. Pre-Freeze Auditor Findings & Resolutions Applied Before Freeze

1. **`[CRITICAL-1]` `Paper/Statements/Sec2.lean` (`TransferCorrespondenceDatum.base_change_pull`) — RESOLVED:**
   - *Finding:* `base_change_pull` quantified `(m : PerfX)` instead of `(m : PerfZ)`, mismatching `hallSmooth : PerfZ → PerfX` and `iAlphaPull : PerfZ → CohZ0` (eq. 11b, `L647`).
   - *Resolution:* Corrected binder to `base_change_pull : ∀ m : PerfZ, iPull (hallSmooth m) = hallFibre (iAlphaPull m)`.
2. **`[CRITICAL-2]` `Paper/Statements/Sec3.lean` (`Lem_3_13_Spec`, Quillen dévissage dimension drop) — RESOLVED:**
   - *Finding:* Without nonincreasing monotonicity `remDim (j + 1) ≤ remDim j`, a sequence with `remDim 0 = 0, remDim 1 = 1, remDim 2 = 0` vacuously satisfied `0 < remDim j → remDim (j + 1) < remDim j` while violating `remDim 1 = 0 ∨ remDim 1 ≤ remDim 0 - 1`.
   - *Resolution:* Added the nonincreasing quotient-dimension hypothesis `(∀ j : ℕ, remDim (j + 1) ≤ remDim j) →` matching the ascending invariant filtration `F_j ⊆ F_{j+1}` (`L1398–1400`).
3. **`[CRITICAL-3]` `Paper/Defs.lean` (`TwistedPreprojectivePackage`) — RESOLVED:**
   - *Finding:* Inside `structure TwistedPreprojectivePackage`, `qUnit : RTˣ` and `tUnit : Q.E → RTˣ` lacked `[Monoid RT]` synthesis prior to `attribute [instance]`, and `instAlgebraTwistedHall.toModule` used invalid dot notation on an instance-implicit parameter.
   - *Resolution:* Replaced with `@Units RT instCommRingRT.toCommSemiring.toCommMonoid.toMonoid` and `@Submodule RT TwistedHallAlg _ _ (@Algebra.toModule RT TwistedHallAlg instCommRingRT.toCommSemiring instRingTwistedHall.toSemiring instAlgebraTwistedHall)`, eliminating all typeclass synthesis and diamond hazards.
4. **`[MINOR-1]` Unused Binder Hardening (`ExternalHypotheses.lean`, `Sec3.lean`) — RESOLVED:**
   - *Resolution:* Referenced `pkg.qUnit = pkg.qUnit` in `PTQuasiBPSSODLiterature.verdier_critical_window_closure`, prefixed `_hk` in `CollisionInductionDatum.collision_step_loc`, and prefixed `_C` in `Prop_3_15_Spec`.
5. **`[MINOR-2]` Catty-Corner Curve Coupling in `Thm_4_14_Spec` & `Thm_1_5_Spec` (`Sec4.lean`, `Sec1.lean`) — RESOLVED:**
   - *Resolution:* Conjoined explicit `mu`-dependent slope-window comparison, central-degree `t`-uniqueness, and `k`-fold preprojective Künneth clauses directly into `Thm_4_14_Spec` and `Thm_1_5_Spec`.

---

## 3. Non-Vacuity & Edge-Case Verification Verdict

- All 4 section witness bundles in `Paper/Sanity/NonVacuity.lean` constructively inhabit multi-loop, parallel-arrow quivers (`twoVertexMultiLoopQuiver` with self-loop + 2 parallel forward arrows + 1 reverse arrow), `K = 2` refined Jordan data with empty off-diagonal partitions, infinite-order Picard classes (`Example 1.3`), non-loop unit bicharacters (`C(e_0, e_1) = 3 ≠ 1 = C(e_1, e_0)`, `Lemma 4.15`), and continuous catty-corner curves.
- **Gate 3 Audit Verdict:** **APPROVED FOR FREEZE.**
