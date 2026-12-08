import Paper.Defs
import Paper.ExternalHypotheses

/-!
# Section 2 Statements: Preprojective Stacks, Dimensional Reduction & Transfer Lemma

FROZEN FILE (locked at Gate 3 Sign-Off).
Formalizes `Lemma 2.4` (`lem:transfer`, L635–L662) on transferring smooth window containments and
`Perf(S)`-linear semiorthogonal decompositions along `T̃`-equivariant Hall correspondences to
critical windows in graded matrix factorization categories `MF_T^{gr}(X, f)`.
-/

open scoped BigOperators
open Paper.Defs
open Paper.ExternalHypotheses

namespace Paper.Statements.Sec2

/-- Abstract `T̃`-equivariant correspondence & derived zero-fibre package for `Lemma 2.4` (`L635–L662`):
    models `Z_α ←a_α- S_α -b_α→ X` with potentials `f_α, f` of character `u`, smooth/coherent
    object models, pushforwards/pullbacks `i_* , i^*` along the derived potential zero fibres
    `i_α : Z_{α, 0} → Z_α` and `i : X_0 → X`, Hall functor `H_α`, and its fibre pullback `H_{α, 0}`. -/
structure TransferCorrespondenceDatum (PtZ PtS PtX : Type)
    (PerfZ CohZ0 PerfX CohX0 : Type) where
  aMap : PtS → PtZ
  bMap : PtS → PtX
  potZ : PtZ → ℝ
  potX : PtX → ℝ
  pot_pullback_eq : ∀ s : PtS, potZ (aMap s) = potX (bMap s)
  iAlphaPush : CohZ0 → PerfZ
  iAlphaPull : PerfZ → CohZ0
  iPush : CohX0 → PerfX
  iPull : PerfX → CohX0
  hallSmooth : PerfZ → PerfX
  hallFibre : CohZ0 → CohX0
  /-- First derived base-change identity `Ri_* H_{α, 0} E ≃ H_α R(i_α)_* E` (eq. 11a, L646). -/
  base_change_push : ∀ e : CohZ0, iPush (hallFibre e) = hallSmooth (iAlphaPush e)
  /-- Second proper derived base-change identity `Li^* H_α M ≃ H_{α, 0} Li_α^* M` (eq. 11b, L647). -/
  base_change_pull : ∀ m : PerfZ, iPull (hallSmooth m) = hallFibre (iAlphaPull m)
  /-- `b_{α, 0}` is proper of finite Tor-amplitude, so `H_{α, 0}` preserves perfect complexes (L670). -/
  perfSubZ0 : Set CohZ0
  perfSubX0 : Set CohX0
  hallFibre_preserves_perf : ∀ e ∈ perfSubZ0, hallFibre e ∈ perfSubX0

/-- Critical coherent preimage window `A_0 = {E ∈ D^b Coh_{T̃}(X_0) | Ri_* E ∈ A}` (L591). -/
def criticalPrewindow {Perf Obj0 : Type} (iPush : Obj0 → Perf) (W : Set Perf) : Set Obj0 :=
  {e : Obj0 | iPush e ∈ W}

/-- Perfect subwindow `A_0^{perf} = A_0 ∩ Perf_{T̃}(X_0)` (L593). -/
def criticalPerfSubwindow {Perf Obj0 : Type} (iPush : Obj0 → Perf)
    (perfSub : Set Obj0) (W : Set Perf) : Set Obj0 :=
  criticalPrewindow iPush W ∩ perfSub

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

end Paper.Statements.Sec2
