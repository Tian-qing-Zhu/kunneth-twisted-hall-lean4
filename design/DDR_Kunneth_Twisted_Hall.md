# Design Decision Record (DDR) — Preprojective Künneth & Twisted Hall Slope Factorization

**Manuscript:** Yehao Zhou & Tianqing Zhu, *"The Künneth formula for preprojective stacks and integral slope factorization for the twisted Hall product"* (November 23, 2026, 35 pp., 43 numbered items).
**Toolchain:** Lean 4 (`v4.36.0`) + Mathlib4 (`v4.36.0`).

---

## 1. Finite Quivers Allowing Self-Loops and Parallel Arrows (`SimpleGraph` Ban)

- **Paper Requirement (§1, L121; Example 1.3; Example 3.4; Lemma 4.15):** `Q = (I, E)` is a finite quiver explicitly allowing edge loops (`s(e) = t(e)`) and multiple parallel arrows between vertices.
- **Representation:** `FiniteMultiQuiver` (`V : Type`, `E : Type`, `src tgt : E → V`, `[Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]`), with adjacency matrix entry `Q.adjCount i j = #{e ∈ E : src e = i ∧ tgt e = j}`.
- **Mechanical Guardrail:** `SimpleGraph` is banned by `harness/config.py` across all statement, definition, proof, and sanity modules.

## 2. Exact `ℝ` / `ℤ` Coercions and Signed `intervalIntegral`

- **Dimension Subtraction (`dimSub`):** Lean's `ℕ` subtraction truncates at `0`. In eq. (22) `m · k - (v - k, k)_Q ≤ ⟨λ_k, χ⟩ ≤ m · k + (k, v - k)_Q`, `v - k` is defined as `dimSub v k : Q.V → ℝ := fun i => (v i : ℝ) - (k i : ℝ)`.
- **Orientation Shift (`orientationShift`):** Defined as `fun i => (1 / (2 : ℝ)) * ∑ j : Q.V, ((Q.adjCount i j : ℝ) - (Q.adjCount j i : ℝ)) * (v j : ℝ)` so division by `2` never truncates in `ℕ` or `ℤ`.
- **Jacobson Radical Grading (`2 * (k : ℤ) - (l : ℤ)`):** In `Lemma 3.12`, the nilpotency grading on `z^k e_{l, j}` is typed in `ℤ` because `2k - l` can be negative when `2k < l`.
- **Signed Catty-Corner Energy (`cattyCornerEnergy`):** Uses Mathlib's signed `intervalIntegral` (`∫ s in (0 : ℝ)..t_j, mu s i`) so negative parameters `t_j < 0` satisfy `t_j * mu_i(t_j) - ∫_0^{t_j} mu_i(s) ds ≥ 0` faithfully.

## 3. Twisted Determinant Line `L_{v_1, v_2}^{int}` and Unit Bicharacter `C(u, v) ∈ R(T)^×`

- **Twisted Hall Induction (§2.1, eq. 4):** Encodes `rk U = ∑_i v_{2, i} v_{1, i}`, `rk B = ∑_{e: i → j} v_{2, i} v_{1, j}`, cohomological shift `r - s : ℤ`, and 3-step flag bilinearity `L_{1,2}^{int} ⊗ L_{12,3}^{int} ≃ L_{1,2}^{int} ⊗ L_{1,3}^{int} ⊗ L_{2,3}^{int} ≃ L_{2,3}^{int} ⊗ L_{1,23}^{int}`.
- **Unit Bicharacter (`Lemma 4.15`, eq. 45):** Over any `CommRing R` with units `q : Rˣ` and `t : Q.E → Rˣ`, `bicharacterUnit q t u v : Rˣ` is defined directly in the unit group `Rˣ`:
  `q ^ (∑ i, (u i : ℤ) * (v i : ℤ)) * ∏ e : Q.E, ((t e) ^ ((u (Q.src e) : ℤ) * (v (Q.tgt e) : ℤ)) * q ^ ((u (Q.tgt e) : ℤ) * (v (Q.src e) : ℤ)))`.
  This guarantees `C(u, v) ∈ R(T)^×` by type construction while enabling 100% constructive proofs of its 2-cocycle bilinearity and non-symmetry (non-coboundary) whenever `Q` has a non-loop arrow `e : i → j` (`i ≠ j`).

## 4. Refined Jordan Data & Constructive Polynomial Root-Ordering (`Lemma 3.10`)

- **`Defn35RefinedJordanDatum Q v`:** Represents `τ = (λ^{(i, r)})_{i ∈ I, r ∈ Fin K}` allowing empty individual partitions (`parts = []`) while enforcing `∑_r |λ^{(i, r)}| = v_i` and `∀ r : Fin K, ∃ i : Q.V, 0 < |λ^{(i, r)}|`. When `v = 0`, `K = 0` is uniquely forced.
- **`Lemma 3.10` (`Polynomial.rootMultiplicity`):** Formalizes and proves constructively over Mathlib's `Polynomial F` (`[Field F]`) that for positive multiplicities `M : Fin K → ℕ` (`0 < M r`) and `ψ(a) = ∏_{r : Fin K} (X - C (a r))^{M_r}` on `Conf_K(F)`, `(σ, a) ↦ (a, a ∘ σ⁻¹)` is a bijection `H_M × Conf_K(F) ≃ Conf_K(F) ×_{Y_M} Conf_K(F)`.

## 5. Ambient Stack / Connective `K`-Theory Interface & Scoped Literature Hypotheses

- Derived Artin stacks over `BT`, graded matrix factorizations `MF_T^{gr}`, and connective `K`-theory spectra are packaged in `TwistedPreprojectivePackage Q` (`Paper/Defs.lean`), while external theorems (`[Bar15]`, `[Qui73]`, `[BGT13/14]`, `[Tho87]`, `[Lur17]`, `[Isik13]`, `[Hir17]`, `[Pre11]`, `[BZNP17]`, `[PT24/25/26]`, `[HLS20]`, `[BP26]`, `[VV22]`, `[Pad24]`, `[Neg23/23-2]`) are explicit `Prop`-valued structures in `Paper/ExternalHypotheses.lean` (**0 bare `axiom`s**).
