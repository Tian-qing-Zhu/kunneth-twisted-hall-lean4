import Paper.Defs
import Paper.ExternalHypotheses
import Paper.Statements.Sec1
import Paper.Statements.Sec3
import Paper.Statements.Sec4
import Paper.Proofs.Sec3
import Paper.Proofs.Sec4

/-!
# Section 1 Proofs: Main Results & Single-Cut Counterexample

Process-Driven Autoformalization (PDA) proofs of all 5 obligations in Section 1:
`thm_1_1`, `thm_1_2`, `ex_1_3`, `thm_1_4`, and `thm_1_5`.
Zero `sorry`, zero bare `axiom`s.
-/

open scoped BigOperators
open Paper.Defs
open Paper.ExternalHypotheses
open Paper.Statements.Sec1
open Paper.Statements.Sec3
open Paper.Statements.Sec4
open Paper.Proofs.Sec3
open Paper.Proofs.Sec4

namespace Paper.Proofs.Sec1

/-- Proof of Paper Theorem 1.1 (`thm:intro-preproj-kunneth`, L151–L161). -/
theorem thm_1_1 : Thm_1_1_Spec := by
  have h_3_17 : Thm_3_17_Spec := thm_3_17
  intro Q pkg hBGT hTho hLur hKoszul RGrp C IF_all v1 v2
  -- [PDA Step 1] Deduce the binary preprojective K_0 Künneth isomorphism from Theorem 3.17
  have h_res := h_3_17 Q pkg hBGT hTho hLur hKoszul RGrp C IF_all v1 v2
  exact h_res.2.2

/-- Proof of Paper Theorem 1.2 (`thm:intro-incidence-kunneth`, L180–L190). -/
theorem thm_1_2 : Thm_1_2_Spec := by
  have h_3_16 : Thm_3_16_Spec := thm_3_16
  intro Q pkg hBGT hTho RGrp C v IF W
  -- [PDA Step 1] Deduce the universal spectrum Künneth equivalence for Z_v^{Q^l} from Theorem 3.16
  have h_univ := h_3_16 Q pkg hBGT hTho RGrp C v IF
  exact h_univ W

/-- Proof of Paper Example 1.3 (`ex:counterexample`, L212–L249). -/
theorem ex_1_3 : Ex_1_3_Spec := by
  -- [PDA Step 1] Critical p-cut locus of W'(x, y, p) = p(y² - x³ + x)
  have h_crit :
      ∀ (R : Type) [CommRing R] [NoZeroDivisors R] (x y : R),
        (∀ p : R, threeLoopPotential x y p = 0) ↔ y ^ 2 = x ^ 3 - x := by
    intro R _ _ x y
    constructor
    · intro hAll
      have h1 : (1 : R) * (y ^ 2 - x ^ 3 + x) = 0 := hAll 1
      rw [one_mul] at h1
      calc
        y ^ 2 = (y ^ 2 - x ^ 3 + x) + (x ^ 3 - x) := by ring
        _ = 0 + (x ^ 3 - x) := by rw [h1]
        _ = x ^ 3 - x := zero_add _
    · intro hy p
      unfold threeLoopPotential
      rw [hy]
      ring
  -- [PDA Step 2] Fibre-constant determinant on AddSubgroup.closure of external products & torsion-free obstruction
  have h_pic_obs :
      ∀ (U PicU K0U K0UU : Type)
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
              AddSubgroup.closure {c : K0UU | ∃ alpha beta : K0U, extProd alpha beta = c})) := by
    intro U PicU K0U K0UU _ _ _ rk detU extProd fibreDet diagClass ptClass hExtDet hDiagDet
    let extSet : Set K0UU := {c : K0UU | ∃ alpha beta : K0U, extProd alpha beta = c}
    have h_const_on_closure :
        ∀ (a b : U) (gamma : K0UU),
          gamma ∈ AddSubgroup.closure extSet →
          fibreDet a gamma = fibreDet b gamma := by
      intro a b gamma hMem
      let diffHom : K0UU →+ PicU :=
        { toFun := fun g => fibreDet a g - fibreDet b g
          map_zero' := by simp
          map_add' := fun g1 g2 => by
            simp only [map_add]
            abel }
      have h_gen_sub : extSet ⊆ (diffHom.ker : Set K0UU) := by
        rintro _ ⟨alpha, beta, rfl⟩
        change fibreDet a (extProd alpha beta) - fibreDet b (extProd alpha beta) = 0
        rw [hExtDet a alpha beta, hExtDet b alpha beta, sub_self]
      have h_cl_le : AddSubgroup.closure extSet ≤ diffHom.ker := by
        rw [AddSubgroup.closure_le]
        exact h_gen_sub
      have h_in_ker : gamma ∈ diffHom.ker := h_cl_le hMem
      change fibreDet a gamma - fibreDet b gamma = 0 at h_in_ker
      exact sub_eq_zero.mp h_in_ker
    refine ⟨h_const_on_closure, ?_⟩
    intro a b hInfOrd
    have h_nz_not_mem : ∀ n : ℤ, n ≠ 0 → n • diagClass ∉ AddSubgroup.closure extSet := by
      intro n hn hMem
      have hEq := h_const_on_closure a b (n • diagClass) hMem
      rw [map_zsmul, map_zsmul, hDiagDet a, hDiagDet b] at hEq
      have hSub0 : n • (ptClass a - ptClass b) = 0 := by
        rw [zsmul_sub, hEq, sub_self]
      have hAbsPos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
      rcases lt_or_gt_of_ne hn with hNeg | hPos
      · have hCast : (n.natAbs : ℤ) = -n := by omega
        have hBad : (n.natAbs : ℤ) • (ptClass a - ptClass b) = 0 := by
          rw [hCast, neg_zsmul, hSub0, neg_zero]
        exact hInfOrd n.natAbs hAbsPos hBad
      · have hCast : (n.natAbs : ℤ) = n := by omega
        have hBad : (n.natAbs : ℤ) • (ptClass a - ptClass b) = 0 := by
          rw [hCast]
          exact hSub0
        exact hInfOrd n.natAbs hAbsPos hBad
    refine ⟨?_, h_nz_not_mem⟩
    intro m hm
    exact h_nz_not_mem (m : ℤ) (by omega)
  exact ⟨h_crit, h_pic_obs⟩

/-- Proof of Paper Theorem 1.4 (`thm:intro-cat-slope`, L272–L290). -/
theorem thm_1_4 : Thm_1_4_Spec := by
  have h_4_12 : Thm_4_12_Spec := thm_4_12
  intro Q pkg hKoszul hPT mu hmu
  -- [PDA Step 1] Deduce block-centre matching, non-negative energy & parameter uniqueness from Theorem 4.12
  have h_full := h_4_12 Q pkg hKoszul hPT mu hmu
  exact ⟨fun k vs ts l i => (h_full.1 k vs ts l i).2, h_full.2.2.1, h_full.2.2.2⟩

/-- Proof of Paper Theorem 1.5 (`thm:intro-int-fact`, L302–L310). -/
theorem thm_1_5 : Thm_1_5_Spec := by
  have h_4_14 : Thm_4_14_Spec := thm_4_14
  intro Q pkg hBGT hTho hLur hKoszul hPT RGrp C IF_all mu hmu
  -- [PDA Step 1] Deduce the ordered integral twisted Hall slope factorization from Theorem 4.14
  exact h_4_14 Q pkg hBGT hTho hLur hKoszul hPT RGrp C IF_all mu hmu

end Paper.Proofs.Sec1
