import Paper.Defs
import Paper.ExternalHypotheses
import Paper.Statements.Sec2

/-!
# Section 2 Proofs: Graded Windows and Hall Induction (Transfer Lemma)

Process-Driven Autoformalization (PDA) proof of `Lemma 2.4` (`lem:transfer`, L635–L662).
Zero `sorry`, zero bare `axiom`s.
-/

open scoped BigOperators
open Paper.Defs
open Paper.ExternalHypotheses
open Paper.Statements.Sec2

namespace Paper.Proofs.Sec2

/-- Proof of Paper Lemma 2.4 (`lem:transfer`, L635–L729). -/
theorem lem_2_4 : Lem_2_4_Spec := by
  intro Q pkg _hKoszul _hPT PtZ PtS PtX PerfZ CohZ0 PerfX CohX0 D W_alpha A_target
  -- [PDA Step 1] Derived zero-fibre pullback coincidence from potential equality a_α^* f_α = b_α^* f
  have h_zero_fibre : {s : PtS | D.potZ (D.aMap s) = 0} = {s : PtS | D.potX (D.bMap s) = 0} := by
    ext s
    change (D.potZ (D.aMap s) = 0) ↔ (D.potX (D.bMap s) = 0)
    rw [D.pot_pullback_eq s]
  -- [PDA Step 2] Transfer of smooth window containment to critical prewindows and perfect subwindows
  have h_contain :
      D.hallSmooth '' W_alpha ⊆ A_target →
      D.hallFibre '' criticalPrewindow D.iAlphaPush W_alpha ⊆
        criticalPrewindow D.iPush A_target ∧
      D.hallFibre '' criticalPerfSubwindow D.iAlphaPush D.perfSubZ0 W_alpha ⊆
        criticalPerfSubwindow D.iPush D.perfSubX0 A_target := by
    intro hWA
    have h_pre :
        D.hallFibre '' criticalPrewindow D.iAlphaPush W_alpha ⊆
          criticalPrewindow D.iPush A_target := by
      rintro _ ⟨e, he, rfl⟩
      change D.iPush (D.hallFibre e) ∈ A_target
      rw [D.base_change_push e]
      exact hWA ⟨D.iAlphaPush e, he, rfl⟩
    have h_perf :
        D.hallFibre '' criticalPerfSubwindow D.iAlphaPush D.perfSubZ0 W_alpha ⊆
          criticalPerfSubwindow D.iPush D.perfSubX0 A_target := by
      rintro _ ⟨e, ⟨heW, heP⟩, rfl⟩
      exact ⟨h_pre ⟨e, heW, rfl⟩, D.hallFibre_preserves_perf e heP⟩
    exact ⟨h_pre, h_perf⟩
  -- [PDA Step 3] Full faithfulness & perfect-subwindow bijection via relative kernel projections
  have h_bij :
      Set.BijOn D.hallSmooth W_alpha A_target →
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
        (D.perfSubX0 ∩ criticalPrewindow D.iPush A_target) := by
    intro hBij hInjZ hInjX hSurjRel hPerfZ hPerfX
    have hBij0 :
        Set.BijOn D.hallFibre
          (criticalPrewindow D.iAlphaPush W_alpha)
          (criticalPrewindow D.iPush A_target) := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        change D.iPush (D.hallFibre e) ∈ A_target
        rw [D.base_change_push e]
        exact hBij.mapsTo he
      · intro e1 he1 e2 he2 hEq
        have hPushEq : D.iPush (D.hallFibre e1) = D.iPush (D.hallFibre e2) :=
          congrArg D.iPush hEq
        rw [D.base_change_push e1, D.base_change_push e2] at hPushEq
        exact hInjZ e1 e2 (hBij.injOn he1 he2 hPushEq)
      · intro f hf
        rcases hSurjRel f hf with ⟨e, he, hfe⟩
        rw [← D.base_change_push e] at hfe
        exact ⟨e, he, (hInjX f (D.hallFibre e) hfe).symm⟩
    have hBijPerf :
        Set.BijOn D.hallFibre
          (D.perfSubZ0 ∩ criticalPrewindow D.iAlphaPush W_alpha)
          (D.perfSubX0 ∩ criticalPrewindow D.iPush A_target) := by
      refine ⟨?_, ?_, ?_⟩
      · rintro e ⟨heP, heW⟩
        exact ⟨D.hallFibre_preserves_perf e heP, hBij0.mapsTo heW⟩
      · rintro e1 ⟨_, heW1⟩ e2 ⟨_, heW2⟩ hEq
        exact hBij0.injOn heW1 heW2 hEq
      · intro f hf
        have hfImg : f ∈ D.iPull '' A_target := by
          rw [← hPerfX]
          exact hf
        rcases hfImg with ⟨a, ha, rfl⟩
        rcases hBij.surjOn ha with ⟨m, hm, rfl⟩
        have hmMem : D.iAlphaPull m ∈ D.perfSubZ0 ∩ criticalPrewindow D.iAlphaPush W_alpha := by
          rw [hPerfZ]
          exact ⟨m, hm, rfl⟩
        exact ⟨D.iAlphaPull m, hmMem, (D.base_change_pull m).symm⟩
    exact ⟨hBij0, hBijPerf⟩
  exact ⟨h_zero_fibre, h_contain, h_bij⟩

end Paper.Proofs.Sec2
