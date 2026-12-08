import Paper.Defs
import Paper.ExternalHypotheses
import Paper.Statements.Sec2
import Paper.Statements.Sec3
import Paper.Statements.Sec4
import Paper.Proofs.Sec2
import Paper.Proofs.Sec3

/-!
# Section 4 Proofs: Integral Slope Factorization for the Twisted Preprojective Hall Algebra

Process-Driven Autoformalization (PDA) proofs of all 15 obligations in Section 4:
`lem_4_2`, `prop_4_3`, `lem_4_4`, `prop_4_5`, `ex_4_6`, `lem_4_7`, `lem_4_8`, `lem_4_9`,
`lem_4_10`, `prop_4_11`, `thm_4_12`, `lem_4_13`, `thm_4_14`, `lem_4_15`, and `cor_4_16`.
Zero `sorry`, zero bare `axiom`s.
-/

open scoped BigOperators
open Paper.Defs
open Paper.ExternalHypotheses
open Paper.Statements.Sec2
open Paper.Statements.Sec3
open Paper.Statements.Sec4
open Paper.Proofs.Sec2
open Paper.Proofs.Sec3

namespace Paper.Proofs.Sec4

/-! ## §4.1–4.2 Helper Lemmas: Edge-to-Adjacency Reindexing & Subset Cardinalities -/

/-- Reindexing an edge sum `∑_{e ∈ E} f(s(e), t(e))` into `∑_{i, j ∈ I} A_{ij} f(i, j)`. -/
private lemma sum_edges_eq_adjCount {Q : FiniteMultiQuiver} (f : Q.V → Q.V → ℝ) :
    (∑ e : Q.E, f (Q.src e) (Q.tgt e)) =
      ∑ i : Q.V, ∑ j : Q.V, (Q.adjCount i j : ℝ) * f i j := by
  have h_point : ∀ e : Q.E,
      f (Q.src e) (Q.tgt e) =
        ∑ i : Q.V, ∑ j : Q.V, if Q.src e = i ∧ Q.tgt e = j then f i j else 0 := by
    intro e
    rw [Finset.sum_eq_single (Q.src e)]
    · rw [Finset.sum_eq_single (Q.tgt e)]
      · simp
      · intro j _ hj
        have hne : Q.tgt e ≠ j := hj.symm
        simp [hne]
      · intro hnot; exact (hnot (Finset.mem_univ (Q.tgt e))).elim
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : Q.src e ≠ i := hi.symm
      simp [hne]
    · intro hnot; exact (hnot (Finset.mem_univ (Q.src e))).elim
  calc
    (∑ e : Q.E, f (Q.src e) (Q.tgt e))
        = ∑ e : Q.E, ∑ i : Q.V, ∑ j : Q.V,
            if Q.src e = i ∧ Q.tgt e = j then f i j else 0 :=
      Finset.sum_congr rfl fun e _ => h_point e
    _ = ∑ i : Q.V, ∑ e : Q.E, ∑ j : Q.V,
          if Q.src e = i ∧ Q.tgt e = j then f i j else 0 := Finset.sum_comm
    _ = ∑ i : Q.V, ∑ j : Q.V, ∑ e : Q.E,
          if Q.src e = i ∧ Q.tgt e = j then f i j else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Q.V, ∑ j : Q.V, (Q.adjCount i j : ℝ) * f i j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl

/-- Every subset cardinality vector satisfies `0 ≤ subsetDimVec S ≤ v`. -/
private lemma subsetDimVec_le {Q : FiniteMultiQuiver} {v : DimVec Q}
    (S : Finset (GaugeIndex Q v)) : dimLe (subsetDimVec S) v := by
  intro i
  simpa [subsetDimVec] using
    (Finset.card_le_univ (Finset.univ.filter fun a : Fin (v i) => (⟨i, a⟩ : GaugeIndex Q v) ∈ S))

/-- Proof of Paper Lemma 4.2 (`lem:char-in-P`, L1658–L1676). -/
theorem lem_4_2 : Lem_4_2_Spec := by
  intro Q _pkg _hPT m v
  -- [PDA Step 1] Evaluate Defn41SlopeWindow at S = Ω(v) and prefix sets S_k (0 ≤ k ≤ v)
  have h_single :
      ∀ w : WeightLattice Q v,
        Defn41SlopeWindow Q v m (intToRealWeight w) →
        dotI m v.toReal = ((∑ idx : GaugeIndex Q v, w idx : ℤ) : ℝ) ∧
        ObeysShuffleSlopeBound Q m v (∑ idx : GaugeIndex Q v, w idx)
          (fun k => weightPairing (prefixCochar k) (intToRealWeight w)) := by
    intro w hWin
    have h_univ_dim : subsetDimVec (Finset.univ : Finset (GaugeIndex Q v)) = v := by
      ext i
      simp [subsetDimVec]
    have h_sub_vv : dimSub v v = fun _ => 0 := by
      ext i
      simp [dimSub]
    have h_at_univ := hWin Finset.univ
    rw [h_univ_dim, h_sub_vv] at h_at_univ
    have h_af0L : arrowForm (fun _ : Q.V => (0 : ℝ)) v.toReal = 0 := by simp [arrowForm]
    have h_af0R : arrowForm v.toReal (fun _ : Q.V => (0 : ℝ)) = 0 := by simp [arrowForm]
    rw [h_af0L, h_af0R, sub_zero, add_zero] at h_at_univ
    have h_pair_univ :
        weightPairing (indicatorCochar (Finset.univ : Finset (GaugeIndex Q v))) (intToRealWeight w) =
          ((∑ idx : GaugeIndex Q v, w idx : ℤ) : ℝ) := by
      simp [weightPairing, indicatorCochar, intToRealWeight, Int.cast_sum]
    rw [h_pair_univ] at h_at_univ
    have h_deg_eq : dotI m v.toReal = ((∑ idx : GaugeIndex Q v, w idx : ℤ) : ℝ) :=
      le_antisymm h_at_univ.1 h_at_univ.2
    refine ⟨h_deg_eq, h_deg_eq, ?_⟩
    intro k hk
    let Sk : Finset (GaugeIndex Q v) :=
      Finset.univ.filter fun idx : GaugeIndex Q v => idx.2.val < k idx.1
    have h_ind_eq : indicatorCochar Sk = prefixCochar k := by
      ext idx
      simp [indicatorCochar, prefixCochar, Sk]
    have h_sub_eq : subsetDimVec Sk = k := by
      ext i
      unfold subsetDimVec
      have h_card :
          (Finset.univ.filter fun a : Fin (v i) => (⟨i, a⟩ : GaugeIndex Q v) ∈ Sk).card =
            (Finset.range (k i)).card := by
        symm
        refine Finset.card_bij
          (fun (b : ℕ) (hb : b ∈ Finset.range (k i)) =>
            (⟨b, Nat.lt_of_lt_of_le (Finset.mem_range.mp hb) (hk i)⟩ : Fin (v i)))
          ?_ ?_ ?_
        · intro b hb
          simp [Sk, Finset.mem_range.mp hb]
        · intro b1 _ b2 _ hEq
          exact congrArg Fin.val hEq
        · intro a ha
          have hlt : a.val < k i := by
            simpa [Sk] using ha
          exact ⟨a.val, Finset.mem_range.mpr hlt, Fin.ext rfl⟩
      rw [h_card, Finset.card_range]
    have h_k_bound := (hWin Sk).2
    rw [h_ind_eq, h_sub_eq] at h_k_bound
    exact h_k_bound
  -- [PDA Step 2] Extend prefix bounds and central-degree uniqueness to finite nonempty R(T)-supports
  have h_supp :
      ∀ (supp : Finset (WeightLattice Q v)) (hNe : supp.Nonempty),
        (∀ w ∈ supp, Defn41SlopeWindow Q v m (intToRealWeight w)) →
        ∃! d : ℤ,
          ObeysShuffleSlopeBound Q m v d
            (fun k => supp.sup' hNe (fun w => weightPairing (prefixCochar k) (intToRealWeight w))) := by
    intro supp hNe hAll
    rcases hNe with ⟨w0, hw0⟩
    let d0 : ℤ := ∑ idx : GaugeIndex Q v, w0 idx
    have hd0 : dotI m v.toReal = (d0 : ℝ) := (h_single w0 (hAll w0 hw0)).1
    refine ⟨d0, ⟨hd0, ?_⟩, ?_⟩
    · intro k hk
      refine Finset.sup'_le ⟨w0, hw0⟩ _ fun w hw => ?_
      exact (h_single w (hAll w hw)).2.2 k hk
    · intro d' hd'
      have hcast : (d' : ℝ) = (d0 : ℝ) := by
        rw [← hd'.1, hd0]
      exact Int.cast_injective hcast
  exact ⟨h_single, h_supp⟩

/-- Proof of Paper Proposition 4.3 (`prop:window-comp`, L1689–L1734). -/
theorem prop_4_3 : Prop_4_3_Spec := by
  intro Q v m
  have h_sum_in : ∀ (S : Finset (GaugeIndex Q v)) (i : Q.V),
      (∑ a : Fin (v i), if (⟨i, a⟩ : GaugeIndex Q v) ∈ S then (1 : ℝ) else 0) =
        (subsetDimVec S i : ℝ) := by
    intro S i
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  have h_sum_out : ∀ (S : Finset (GaugeIndex Q v)) (i : Q.V),
      (∑ a : Fin (v i), if (⟨i, a⟩ : GaugeIndex Q v) ∉ S then (1 : ℝ) else 0) =
        dimSub v (subsetDimVec S) i := by
    intro S i
    have h_tot :
        (∑ a : Fin (v i), if (⟨i, a⟩ : GaugeIndex Q v) ∈ S then (1 : ℝ) else 0) +
        (∑ a : Fin (v i), if (⟨i, a⟩ : GaugeIndex Q v) ∉ S then (1 : ℝ) else 0) =
        (v i : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have h_one : ∀ a : Fin (v i),
          (if (⟨i, a⟩ : GaugeIndex Q v) ∈ S then (1 : ℝ) else 0) +
          (if (⟨i, a⟩ : GaugeIndex Q v) ∉ S then (1 : ℝ) else 0) = 1 := by
        intro a
        by_cases ha : (⟨i, a⟩ : GaugeIndex Q v) ∈ S <;> simp [ha]
      simp_rw [h_one]
      simp
    rw [h_sum_in S i] at h_tot
    unfold dimSub
    linarith
  -- [PDA Step 1] Indicator window width identity n_{λ_S} = (k, v - k)_Q + (v - k, k)_Q
  have h_width :
      ∀ S : Finset (GaugeIndex Q v),
        tripledWindowWidth Q v (indicatorCochar S) =
          arrowForm (subsetDimVec S).toReal (dimSub v (subsetDimVec S)) +
          arrowForm (dimSub v (subsetDimVec S)) (subsetDimVec S).toReal := by
    intro S
    unfold tripledWindowWidth
    have h_abs_split : ∀ (x y : GaugeIndex Q v),
        |indicatorCochar S x - indicatorCochar S y| =
          (if x ∈ S then (1 : ℝ) else 0) * (if y ∉ S then (1 : ℝ) else 0) +
          (if x ∉ S then (1 : ℝ) else 0) * (if y ∈ S then (1 : ℝ) else 0) := by
      intro x y
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [indicatorCochar, hx, hy]
    have h_edge : ∀ e : Q.E,
        (∑ a : Fin (v (Q.src e)), ∑ b : Fin (v (Q.tgt e)),
          |indicatorCochar S ⟨Q.src e, a⟩ - indicatorCochar S ⟨Q.tgt e, b⟩|) =
        ((subsetDimVec S).toReal (Q.src e) * dimSub v (subsetDimVec S) (Q.tgt e) +
         dimSub v (subsetDimVec S) (Q.src e) * (subsetDimVec S).toReal (Q.tgt e)) := by
      intro e
      simp_rw [h_abs_split, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        h_sum_in, h_sum_out, DimVec.toReal]
    calc
      (∑ e : Q.E, ∑ a : Fin (v (Q.src e)), ∑ b : Fin (v (Q.tgt e)),
          |indicatorCochar S ⟨Q.src e, a⟩ - indicatorCochar S ⟨Q.tgt e, b⟩|)
          = ∑ e : Q.E,
              ((subsetDimVec S).toReal (Q.src e) * dimSub v (subsetDimVec S) (Q.tgt e) +
               dimSub v (subsetDimVec S) (Q.src e) * (subsetDimVec S).toReal (Q.tgt e)) :=
        Finset.sum_congr rfl fun e _ => h_edge e
      _ = ∑ i : Q.V, ∑ j : Q.V,
            (Q.adjCount i j : ℝ) *
              ((subsetDimVec S).toReal i * dimSub v (subsetDimVec S) j +
               dimSub v (subsetDimVec S) i * (subsetDimVec S).toReal j) :=
        sum_edges_eq_adjCount (Q := Q)
          (fun i j =>
            (subsetDimVec S).toReal i * dimSub v (subsetDimVec S) j +
            dimSub v (subsetDimVec S) i * (subsetDimVec S).toReal j)
      _ = arrowForm (subsetDimVec S).toReal (dimSub v (subsetDimVec S)) +
          arrowForm (dimSub v (subsetDimVec S)) (subsetDimVec S).toReal := by
        unfold arrowForm
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
  -- [PDA Step 2] Indicator midpoint identity ⟨λ_S, δ(v)⟩ = ((k, v - k)_Q - (v - k, k)_Q) / 2
  have h_pair_vertex : ∀ (S : Finset (GaugeIndex Q v)) (u : Q.V → ℝ),
      weightPairing (indicatorCochar S) (vertexToRealWeight u) =
        dotI u (subsetDimVec S).toReal := by
    intro S u
    unfold weightPairing indicatorCochar vertexToRealWeight dotI DimVec.toReal
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp
    rw [← Finset.sum_mul, h_sum_in S i, mul_comm]
  have h_midpoint :
      ∀ S : Finset (GaugeIndex Q v),
        weightPairing (indicatorCochar S) (vertexToRealWeight (orientationShift Q v)) =
          (1 / (2 : ℝ)) *
            (arrowForm (subsetDimVec S).toReal (dimSub v (subsetDimVec S)) -
             arrowForm (dimSub v (subsetDimVec S)) (subsetDimVec S).toReal) := by
    intro S
    rw [h_pair_vertex S (orientationShift Q v)]
    let k := subsetDimVec S
    have h_lhs : dotI (orientationShift Q v) k.toReal =
        (1 / (2 : ℝ)) * (arrowForm k.toReal v.toReal - arrowForm v.toReal k.toReal) := by
      unfold dotI orientationShift arrowForm DimVec.toReal
      have h1 :
          (∑ i : Q.V, ((1 / (2 : ℝ)) * ∑ j : Q.V,
              ((Q.adjCount i j : ℝ) - (Q.adjCount j i : ℝ)) * (v j : ℝ)) * (k i : ℝ)) =
          (1 / (2 : ℝ)) * ∑ i : Q.V, ∑ j : Q.V,
            ((Q.adjCount i j : ℝ) * (k i : ℝ) * (v j : ℝ) -
             (Q.adjCount j i : ℝ) * (k i : ℝ) * (v j : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [h1]
      congr 1
      simp only [Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have h_rhs :
        arrowForm k.toReal (dimSub v k) - arrowForm (dimSub v k) k.toReal =
          arrowForm k.toReal v.toReal - arrowForm v.toReal k.toReal := by
      have ha : arrowForm k.toReal (dimSub v k) =
          arrowForm k.toReal v.toReal - arrowForm k.toReal k.toReal := by
        unfold arrowForm dimSub DimVec.toReal
        simp only [mul_sub, Finset.sum_sub_distrib]
      have hb : arrowForm (dimSub v k) k.toReal =
          arrowForm v.toReal k.toReal - arrowForm k.toReal k.toReal := by
        unfold arrowForm dimSub DimVec.toReal
        have hsub : ∀ i j : Q.V,
            (Q.adjCount i j : ℝ) * ((v i : ℝ) - (k i : ℝ)) * (k j : ℝ) =
            (Q.adjCount i j : ℝ) * (v i : ℝ) * (k j : ℝ) -
            (Q.adjCount i j : ℝ) * (k i : ℝ) * (k j : ℝ) := by
          intro i j; ring
        simp only [hsub, Finset.sum_sub_distrib]
      rw [ha, hb]
      ring
    change dotI (orientationShift Q v) k.toReal =
      (1 / (2 : ℝ)) * (arrowForm k.toReal (dimSub v k) - arrowForm (dimSub v k) k.toReal)
    rw [h_lhs, h_rhs]
  -- [PDA Step 3] Superlevel cocharacter decomposition proving Defn41SlopeWindow ↔ Defn23QuasiBPSWindow
  have h_equiv :
      ∀ chi : RealWeight Q v,
        Defn41SlopeWindow Q v m chi ↔
        Defn23QuasiBPSWindow Q v
          (vertexToRealWeight (fun i => m i + orientationShift Q v i)) chi := by
    intro chi
    let dVec : Q.V → ℝ := fun i => m i + orientationShift Q v i
    let dchi : RealWeight Q v := fun idx => chi idx - vertexToRealWeight dVec idx
    have h_ind_iff : ∀ S : Finset (GaugeIndex Q v),
        (dotI m (subsetDimVec S).toReal -
            arrowForm (dimSub v (subsetDimVec S)) (subsetDimVec S).toReal ≤
          weightPairing (indicatorCochar S) chi ∧
         weightPairing (indicatorCochar S) chi ≤
          dotI m (subsetDimVec S).toReal +
            arrowForm (subsetDimVec S).toReal (dimSub v (subsetDimVec S))) ↔
        (-(1 / (2 : ℝ)) * tripledWindowWidth Q v (indicatorCochar S) ≤
          weightPairing (indicatorCochar S) dchi ∧
         weightPairing (indicatorCochar S) dchi ≤
          (1 / (2 : ℝ)) * tripledWindowWidth Q v (indicatorCochar S)) := by
      intro S
      have h_pdiff :
          weightPairing (indicatorCochar S) dchi =
            weightPairing (indicatorCochar S) chi -
            dotI m (subsetDimVec S).toReal -
            weightPairing (indicatorCochar S) (vertexToRealWeight (orientationShift Q v)) := by
        have h1 :
            weightPairing (indicatorCochar S) dchi =
              weightPairing (indicatorCochar S) chi -
              weightPairing (indicatorCochar S) (vertexToRealWeight dVec) := by
          unfold weightPairing dchi
          simp only [mul_sub, Finset.sum_sub_distrib]
        have h2 :
            weightPairing (indicatorCochar S) (vertexToRealWeight dVec) =
              dotI m (subsetDimVec S).toReal +
              weightPairing (indicatorCochar S) (vertexToRealWeight (orientationShift Q v)) := by
          rw [h_pair_vertex S dVec, h_pair_vertex S (orientationShift Q v)]
          unfold dotI dVec
          simp only [add_mul, Finset.sum_add_distrib]
        linarith
      rw [h_pdiff, h_width S, h_midpoint S]
      constructor <;> (intro h; constructor <;> linarith)
    constructor
    · intro hSlope
      have hInd : ∀ S : Finset (GaugeIndex Q v),
          -(1 / (2 : ℝ)) * tripledWindowWidth Q v (indicatorCochar S) ≤
            weightPairing (indicatorCochar S) dchi ∧
          weightPairing (indicatorCochar S) dchi ≤
            (1 / (2 : ℝ)) * tripledWindowWidth Q v (indicatorCochar S) :=
        fun S => (h_ind_iff S).mp (hSlope S)
      have hSumZero : (∑ idx : GaugeIndex Q v, dchi idx) = 0 := by
        have hU := hInd Finset.univ
        have hW0 : tripledWindowWidth Q v (indicatorCochar Finset.univ) = 0 := by
          unfold tripledWindowWidth indicatorCochar
          simp
        rw [hW0] at hU
        have hP : weightPairing (indicatorCochar Finset.univ) dchi =
            ∑ idx : GaugeIndex Q v, dchi idx := by
          unfold weightPairing indicatorCochar
          simp
        rw [hP] at hU
        linarith
      have h_card_ind : ∀ (n : ℕ) (lam : RealCochar Q v),
          (Finset.univ.image lam).card = n →
          -(1 / (2 : ℝ)) * tripledWindowWidth Q v lam ≤ weightPairing lam dchi ∧
          weightPairing lam dchi ≤ (1 / (2 : ℝ)) * tripledWindowWidth Q v lam := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro lam hcard
          by_cases hn0 : n = 0
          · subst hn0
            have hEmptyImg : Finset.univ.image lam = ∅ := Finset.card_eq_zero.mp hcard
            have hEmptyUniv : (Finset.univ : Finset (GaugeIndex Q v)) = ∅ :=
              Finset.image_eq_empty.mp hEmptyImg
            have hP0 : weightPairing lam dchi = 0 := by
              unfold weightPairing
              rw [hEmptyUniv, Finset.sum_empty]
            have hW0 : tripledWindowWidth Q v lam = 0 := by
              unfold tripledWindowWidth
              refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun a _ => ?_
              have hMem : (⟨Q.src e, a⟩ : GaugeIndex Q v) ∈ (Finset.univ : Finset (GaugeIndex Q v)) :=
                Finset.mem_univ _
              rw [hEmptyUniv] at hMem
              simp at hMem
            rw [hP0, hW0]
            norm_num
          · by_cases hn1 : n = 1
            · subst hn1
              rcases Finset.card_eq_one.mp hcard with ⟨c, hc⟩
              have hConst : ∀ idx : GaugeIndex Q v, lam idx = c := by
                intro idx
                have hmem : lam idx ∈ (Finset.univ.image lam) :=
                  Finset.mem_image_of_mem lam (Finset.mem_univ idx)
                rw [hc] at hmem
                exact Finset.mem_singleton.mp hmem
              have hP0 : weightPairing lam dchi = 0 := by
                unfold weightPairing
                simp_rw [hConst, ← Finset.mul_sum, hSumZero, mul_zero]
              have hW0 : tripledWindowWidth Q v lam = 0 := by
                unfold tripledWindowWidth
                simp [hConst]
              rw [hP0, hW0]
              norm_num
            · have hn2 : 2 ≤ n := by omega
              let img := Finset.univ.image lam
              have hImgNe : img.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
              let M : ℝ := img.max' hImgNe
              let img2 := img.erase M
              have hM_mem : M ∈ img := Finset.max'_mem img hImgNe
              have hImg2Card : img2.card = n - 1 := by
                rw [Finset.card_erase_of_mem hM_mem, hcard]
              have hImg2Ne : img2.Nonempty := Finset.card_pos.mp (by rw [hImg2Card]; omega)
              let M2 : ℝ := img2.max' hImg2Ne
              have hM2_mem_erase : M2 ∈ img.erase M := Finset.max'_mem img2 hImg2Ne
              have hM2_lt_M : M2 < M :=
                lt_of_le_of_ne
                  (Finset.le_max' img M2 (Finset.mem_erase.mp hM2_mem_erase).2)
                  (Finset.mem_erase.mp hM2_mem_erase).1
              have h_le_M2 : ∀ idx : GaugeIndex Q v, lam idx ≠ M → lam idx ≤ M2 := by
                intro idx hne
                have h_in_img : lam idx ∈ img :=
                  Finset.mem_image_of_mem lam (Finset.mem_univ idx)
                exact Finset.le_max' img2 (lam idx) (Finset.mem_erase.mpr ⟨hne, h_in_img⟩)
              let Stop : Finset (GaugeIndex Q v) := Finset.univ.filter fun idx => lam idx = M
              let lam' : RealCochar Q v := fun idx => if lam idx = M then M2 else lam idx
              have h_img_sub : Finset.univ.image lam' ⊆ img2 := by
                intro y hy
                rcases Finset.mem_image.mp hy with ⟨idx, _, rfl⟩
                dsimp [lam']
                by_cases hEq : lam idx = M
                · rw [if_pos hEq]; exact hM2_mem_erase
                · rw [if_neg hEq]
                  exact Finset.mem_erase.mpr ⟨hEq, Finset.mem_image_of_mem lam (Finset.mem_univ idx)⟩
              have h_card_lt : (Finset.univ.image lam').card < n := by
                have hle := Finset.card_le_card h_img_sub
                omega
              have h_ih := ih (Finset.univ.image lam').card h_card_lt lam' rfl
              have h_top := hInd Stop
              have h_lam_decomp : ∀ idx : GaugeIndex Q v,
                  lam idx = lam' idx + (M - M2) * indicatorCochar Stop idx := by
                intro idx
                dsimp [lam', indicatorCochar, Stop]
                by_cases hEq : lam idx = M
                · have hMem : idx ∈ Finset.univ.filter (fun x => lam x = M) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩
                  rw [if_pos hEq, if_pos hMem, hEq]; ring
                · have hNotMem : idx ∉ Finset.univ.filter (fun x => lam x = M) :=
                    fun h => hEq (Finset.mem_filter.mp h).2
                  rw [if_neg hEq, if_neg hNotMem]; ring
              have h_pair_decomp :
                  weightPairing lam dchi =
                    weightPairing lam' dchi + (M - M2) * weightPairing (indicatorCochar Stop) dchi := by
                unfold weightPairing
                calc
                  (∑ idx : GaugeIndex Q v, lam idx * dchi idx)
                      = ∑ idx : GaugeIndex Q v,
                          (lam' idx * dchi idx + (M - M2) * (indicatorCochar Stop idx * dchi idx)) := by
                    refine Finset.sum_congr rfl fun idx _ => ?_
                    rw [h_lam_decomp idx]; ring
                  _ = weightPairing lam' dchi +
                      (M - M2) * weightPairing (indicatorCochar Stop) dchi := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
              have h_abs_decomp : ∀ x y : GaugeIndex Q v,
                  |lam x - lam y| =
                    |lam' x - lam' y| +
                    (M - M2) * |indicatorCochar Stop x - indicatorCochar Stop y| := by
                intro x y
                dsimp [lam', indicatorCochar, Stop]
                by_cases hx : lam x = M <;> by_cases hy : lam y = M
                · have hxM : x ∈ Finset.univ.filter (fun z => lam z = M) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
                  have hyM : y ∈ Finset.univ.filter (fun z => lam z = M) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
                  rw [if_pos hx, if_pos hy, if_pos hxM, if_pos hyM, hx, hy]; simp
                · have hxM : x ∈ Finset.univ.filter (fun z => lam z = M) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
                  have hyM : y ∉ Finset.univ.filter (fun z => lam z = M) :=
                    fun h => hy (Finset.mem_filter.mp h).2
                  have hyLe : lam y ≤ M2 := h_le_M2 y hy
                  rw [if_pos hx, if_neg hy, if_pos hxM, if_neg hyM, hx]
                  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
                      show |(1 : ℝ) - 0| = 1 by norm_num]
                  ring
                · have hxM : x ∉ Finset.univ.filter (fun z => lam z = M) :=
                    fun h => hx (Finset.mem_filter.mp h).2
                  have hyM : y ∈ Finset.univ.filter (fun z => lam z = M) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
                  have hxLe : lam x ≤ M2 := h_le_M2 x hx
                  rw [if_neg hx, if_pos hy, if_neg hxM, if_pos hyM, hy]
                  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
                      show |(0 : ℝ) - 1| = 1 by norm_num]
                  ring
                · have hxM : x ∉ Finset.univ.filter (fun z => lam z = M) :=
                    fun h => hx (Finset.mem_filter.mp h).2
                  have hyM : y ∉ Finset.univ.filter (fun z => lam z = M) :=
                    fun h => hy (Finset.mem_filter.mp h).2
                  rw [if_neg hx, if_neg hy, if_neg hxM, if_neg hyM]
                  simp
              have h_width_decomp :
                  tripledWindowWidth Q v lam =
                    tripledWindowWidth Q v lam' +
                    (M - M2) * tripledWindowWidth Q v (indicatorCochar Stop) := by
                unfold tripledWindowWidth
                simp_rw [h_abs_decomp, Finset.sum_add_distrib, ← Finset.mul_sum]
              rw [h_pair_decomp, h_width_decomp]
              have hDiffPos : 0 ≤ M - M2 := by linarith
              have hTopL := mul_le_mul_of_nonneg_left h_top.1 hDiffPos
              have hTopR := mul_le_mul_of_nonneg_left h_top.2 hDiffPos
              constructor <;> linarith [h_ih.1, h_ih.2, hTopL, hTopR]
      intro lam
      exact h_card_ind (Finset.univ.image lam).card lam rfl
    · intro hBps S
      exact (h_ind_iff S).mpr (hBps (indicatorCochar S))
  exact ⟨h_width, h_midpoint, h_equiv⟩

/-- Proof of Paper Lemma 4.4 (`lem:smooth-hall-contain`, L1772–L1830). -/
theorem lem_4_4 : Lem_4_4_Spec := by
  intro Q _pkg _hPT m v1 v2
  -- [PDA Step 1] Cross-block centre shift identity (m + δ(v₁ + v₂)) - ((m + δ(v₁)) ⊕ (m + δ(v₂))) = (1/2)(∑ 𝒰 + ∑ 𝒱)
  have h_sum_U : ∀ idx : GaugeIndex Q (dimAdd v1 v2),
      (∑ e : Q.E, ∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
        crossArrowWeightU (v1 := v1) (v2 := v2) e a b idx) =
      if idx.2.val < v1 idx.1 then
        ∑ j : Q.V, (Q.adjCount idx.1 j : ℝ) * (v2 j : ℝ)
      else
        -(∑ j : Q.V, (Q.adjCount j idx.1 : ℝ) * (v1 j : ℝ)) := by
    intro idx
    by_cases hlt : idx.2.val < v1 idx.1
    · rw [if_pos hlt]
      have h_edge : ∀ e : Q.E,
          (∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
            crossArrowWeightU (v1 := v1) (v2 := v2) e a b idx) =
          if Q.src e = idx.1 then (v2 (Q.tgt e) : ℝ) else 0 := by
        intro e
        have h_no_tgt : ∀ b : Fin (v2 (Q.tgt e)),
            idx ≠ ⟨Q.tgt e, Fin.natAdd (v1 (Q.tgt e)) b⟩ := by
          intro b hEq
          have h1 : idx.1 = Q.tgt e := congrArg Sigma.fst hEq
          have h2 : idx.2.val = v1 (Q.tgt e) + b.val := by
            simpa [Fin.natAdd] using congrArg (fun z : GaugeIndex Q (dimAdd v1 v2) => z.2.val) hEq
          have hv1 : v1 idx.1 = v1 (Q.tgt e) := congrArg v1 h1
          omega
        by_cases hsrc : Q.src e = idx.1
        · rw [if_pos hsrc]
          have h_each : ∀ a : Fin (v1 (Q.src e)),
              (∑ b : Fin (v2 (Q.tgt e)), crossArrowWeightU (v1 := v1) (v2 := v2) e a b idx) =
              if a.val = idx.2.val then (v2 (Q.tgt e) : ℝ) else 0 := by
            intro a
            have h_b : ∀ b : Fin (v2 (Q.tgt e)),
                crossArrowWeightU (v1 := v1) (v2 := v2) e a b idx =
                  if a.val = idx.2.val then 1 else 0 := by
              intro b
              unfold crossArrowWeightU
              rw [if_neg (h_no_tgt b), sub_zero]
              by_cases ha : a.val = idx.2.val
              · have hIdxEq : idx = ⟨Q.src e, Fin.castAdd (v2 (Q.src e)) a⟩ := by
                  rcases idx with ⟨i, x⟩
                  dsimp at hsrc ha
                  subst hsrc
                  congr 1
                  ext
                  simpa using ha.symm
                rw [if_pos hIdxEq, if_pos ha]
              · have hIdxNe : idx ≠ ⟨Q.src e, Fin.castAdd (v2 (Q.src e)) a⟩ := by
                  intro hEq
                  apply ha
                  simpa using (congrArg (fun z : GaugeIndex Q (dimAdd v1 v2) => z.2.val) hEq).symm
                rw [if_neg hIdxNe, if_neg ha]
            simp_rw [h_b]
            by_cases ha : a.val = idx.2.val <;> simp [ha]
          simp_rw [h_each]
          let aSrc : Fin (v1 (Q.src e)) := ⟨idx.2.val, by rw [hsrc]; exact hlt⟩
          rw [Finset.sum_eq_single aSrc]
          · simp [aSrc]
          · intro a _ ha
            have hne : a.val ≠ idx.2.val := fun hv => ha (Fin.ext hv)
            simp [hne]
          · intro hnot; exact (hnot (Finset.mem_univ aSrc)).elim
        · rw [if_neg hsrc]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          unfold crossArrowWeightU
          rw [if_neg (h_no_tgt b), sub_zero]
          have hIdxNe : idx ≠ ⟨Q.src e, Fin.castAdd (v2 (Q.src e)) a⟩ :=
            fun hEq => hsrc (congrArg Sigma.fst hEq).symm
          rw [if_neg hIdxNe]
      calc
        (∑ e : Q.E, ∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
            crossArrowWeightU (v1 := v1) (v2 := v2) e a b idx)
            = ∑ e : Q.E, if Q.src e = idx.1 then (v2 (Q.tgt e) : ℝ) else 0 :=
          Finset.sum_congr rfl fun e _ => h_edge e
        _ = ∑ i : Q.V, ∑ j : Q.V,
              (Q.adjCount i j : ℝ) * (if i = idx.1 then (v2 j : ℝ) else 0) :=
          sum_edges_eq_adjCount (fun i j => if i = idx.1 then (v2 j : ℝ) else 0)
        _ = ∑ j : Q.V, (Q.adjCount idx.1 j : ℝ) * (v2 j : ℝ) := by
          rw [Finset.sum_eq_single idx.1]
          · simp
          · intro i _ hi
            simp [hi]
          · intro hnot; exact (hnot (Finset.mem_univ idx.1)).elim
    · rw [if_neg hlt]
      have hge : v1 idx.1 ≤ idx.2.val := not_lt.mp hlt
      have h_edge : ∀ e : Q.E,
          (∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
            crossArrowWeightU (v1 := v1) (v2 := v2) e a b idx) =
          if Q.tgt e = idx.1 then -(v1 (Q.src e) : ℝ) else 0 := by
        intro e
        have h_no_src : ∀ a : Fin (v1 (Q.src e)),
            idx ≠ ⟨Q.src e, Fin.castAdd (v2 (Q.src e)) a⟩ := by
          intro a hEq
          have h1 : idx.1 = Q.src e := congrArg Sigma.fst hEq
          have h2 : idx.2.val = a.val := by
            simpa using congrArg (fun z : GaugeIndex Q (dimAdd v1 v2) => z.2.val) hEq
          have ha_lt : a.val < v1 (Q.src e) := a.isLt
          have hv1 : v1 idx.1 = v1 (Q.src e) := congrArg v1 h1
          omega
        by_cases htgt : Q.tgt e = idx.1
        · rw [if_pos htgt]
          let bTgt : Fin (v2 (Q.tgt e)) :=
            ⟨idx.2.val - v1 (Q.tgt e), by
              have hbound : idx.2.val < v1 idx.1 + v2 idx.1 := idx.2.isLt
              rw [htgt]
              omega⟩
          have h_a : ∀ a : Fin (v1 (Q.src e)),
              (∑ b : Fin (v2 (Q.tgt e)), crossArrowWeightU (v1 := v1) (v2 := v2) e a b idx) = -1 := by
            intro a
            rw [Finset.sum_eq_single bTgt]
            · unfold crossArrowWeightU
              rw [if_neg (h_no_src a)]
              have hIdxEq : idx = ⟨Q.tgt e, Fin.natAdd (v1 (Q.tgt e)) bTgt⟩ := by
                rcases idx with ⟨i, x⟩
                dsimp at htgt hge bTgt
                subst htgt
                congr 1
                ext
                simp [Fin.natAdd, bTgt]
                omega
              rw [if_pos hIdxEq]
              ring
            · intro b _ hb
              unfold crossArrowWeightU
              rw [if_neg (h_no_src a)]
              have hIdxNe : idx ≠ ⟨Q.tgt e, Fin.natAdd (v1 (Q.tgt e)) b⟩ := by
                intro hEq
                apply hb
                ext
                have h2 : idx.2.val = v1 (Q.tgt e) + b.val := by
                  simpa [Fin.natAdd] using congrArg (fun z : GaugeIndex Q (dimAdd v1 v2) => z.2.val) hEq
                simp [bTgt]
                omega
              rw [if_neg hIdxNe, sub_zero]
            · intro hnot; exact (hnot (Finset.mem_univ bTgt)).elim
          simp_rw [h_a]
          simp
        · rw [if_neg htgt]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          unfold crossArrowWeightU
          rw [if_neg (h_no_src a)]
          have hIdxNe : idx ≠ ⟨Q.tgt e, Fin.natAdd (v1 (Q.tgt e)) b⟩ :=
            fun hEq => htgt (congrArg Sigma.fst hEq).symm
          rw [if_neg hIdxNe, sub_zero]
      calc
        (∑ e : Q.E, ∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
            crossArrowWeightU (v1 := v1) (v2 := v2) e a b idx)
            = ∑ e : Q.E, if Q.tgt e = idx.1 then -(v1 (Q.src e) : ℝ) else 0 :=
          Finset.sum_congr rfl fun e _ => h_edge e
        _ = ∑ i : Q.V, ∑ j : Q.V,
              (Q.adjCount i j : ℝ) * (if j = idx.1 then -(v1 i : ℝ) else 0) :=
          sum_edges_eq_adjCount (fun i j => if j = idx.1 then -(v1 i : ℝ) else 0)
        _ = -(∑ i : Q.V, (Q.adjCount i idx.1 : ℝ) * (v1 i : ℝ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single idx.1]
          · simp
          · intro j _ hj; simp [hj]
          · intro hnot; exact (hnot (Finset.mem_univ idx.1)).elim
  have h_sum_V : ∀ idx : GaugeIndex Q (dimAdd v1 v2),
      (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
        crossArrowWeightV (v1 := v1) (v2 := v2) e a b idx) =
      if idx.2.val < v1 idx.1 then
        -(∑ j : Q.V, (Q.adjCount j idx.1 : ℝ) * (v2 j : ℝ))
      else
        ∑ j : Q.V, (Q.adjCount idx.1 j : ℝ) * (v1 j : ℝ) := by
    intro idx
    by_cases hlt : idx.2.val < v1 idx.1
    · rw [if_pos hlt]
      have h_edge : ∀ e : Q.E,
          (∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
            crossArrowWeightV (v1 := v1) (v2 := v2) e a b idx) =
          if Q.tgt e = idx.1 then -(v2 (Q.src e) : ℝ) else 0 := by
        intro e
        have h_no_src : ∀ a : Fin (v2 (Q.src e)),
            idx ≠ ⟨Q.src e, Fin.natAdd (v1 (Q.src e)) a⟩ := by
          intro a hEq
          have h1 : idx.1 = Q.src e := congrArg Sigma.fst hEq
          have h2 : idx.2.val = v1 (Q.src e) + a.val := by
            simpa [Fin.natAdd] using congrArg (fun z : GaugeIndex Q (dimAdd v1 v2) => z.2.val) hEq
          have hv1 : v1 idx.1 = v1 (Q.src e) := congrArg v1 h1
          omega
        by_cases htgt : Q.tgt e = idx.1
        · rw [if_pos htgt]
          let bTgt : Fin (v1 (Q.tgt e)) := ⟨idx.2.val, by rw [htgt]; exact hlt⟩
          have h_a : ∀ a : Fin (v2 (Q.src e)),
              (∑ b : Fin (v1 (Q.tgt e)), crossArrowWeightV (v1 := v1) (v2 := v2) e a b idx) = -1 := by
            intro a
            rw [Finset.sum_eq_single bTgt]
            · unfold crossArrowWeightV
              rw [if_neg (h_no_src a)]
              have hIdxEq : idx = ⟨Q.tgt e, Fin.castAdd (v2 (Q.tgt e)) bTgt⟩ := by
                rcases idx with ⟨i, x⟩
                dsimp at htgt bTgt
                subst htgt
                congr 1
              rw [if_pos hIdxEq]
              ring
            · intro b _ hb
              unfold crossArrowWeightV
              rw [if_neg (h_no_src a)]
              have hIdxNe : idx ≠ ⟨Q.tgt e, Fin.castAdd (v2 (Q.tgt e)) b⟩ := by
                intro hEq
                apply hb
                ext
                simpa [bTgt] using (congrArg (fun z : GaugeIndex Q (dimAdd v1 v2) => z.2.val) hEq).symm
              rw [if_neg hIdxNe, sub_zero]
            · intro hnot; exact (hnot (Finset.mem_univ bTgt)).elim
          simp_rw [h_a]
          simp
        · rw [if_neg htgt]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          unfold crossArrowWeightV
          rw [if_neg (h_no_src a)]
          have hIdxNe : idx ≠ ⟨Q.tgt e, Fin.castAdd (v2 (Q.tgt e)) b⟩ :=
            fun hEq => htgt (congrArg Sigma.fst hEq).symm
          rw [if_neg hIdxNe, sub_zero]
      calc
        (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
            crossArrowWeightV (v1 := v1) (v2 := v2) e a b idx)
            = ∑ e : Q.E, if Q.tgt e = idx.1 then -(v2 (Q.src e) : ℝ) else 0 :=
          Finset.sum_congr rfl fun e _ => h_edge e
        _ = ∑ i : Q.V, ∑ j : Q.V,
              (Q.adjCount i j : ℝ) * (if j = idx.1 then -(v2 i : ℝ) else 0) :=
          sum_edges_eq_adjCount (fun i j => if j = idx.1 then -(v2 i : ℝ) else 0)
        _ = -(∑ i : Q.V, (Q.adjCount i idx.1 : ℝ) * (v2 i : ℝ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single idx.1]
          · simp
          · intro j _ hj; simp [hj]
          · intro hnot; exact (hnot (Finset.mem_univ idx.1)).elim
    · rw [if_neg hlt]
      have hge : v1 idx.1 ≤ idx.2.val := not_lt.mp hlt
      have h_edge : ∀ e : Q.E,
          (∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
            crossArrowWeightV (v1 := v1) (v2 := v2) e a b idx) =
          if Q.src e = idx.1 then (v1 (Q.tgt e) : ℝ) else 0 := by
        intro e
        have h_no_tgt : ∀ b : Fin (v1 (Q.tgt e)),
            idx ≠ ⟨Q.tgt e, Fin.castAdd (v2 (Q.tgt e)) b⟩ := by
          intro b hEq
          have h1 : idx.1 = Q.tgt e := congrArg Sigma.fst hEq
          have h2 : idx.2.val = b.val := by
            simpa using congrArg (fun z : GaugeIndex Q (dimAdd v1 v2) => z.2.val) hEq
          have hb_lt : b.val < v1 (Q.tgt e) := b.isLt
          have hv1 : v1 idx.1 = v1 (Q.tgt e) := congrArg v1 h1
          omega
        by_cases hsrc : Q.src e = idx.1
        · rw [if_pos hsrc]
          let aSrc : Fin (v2 (Q.src e)) :=
            ⟨idx.2.val - v1 (Q.src e), by
              have hbound : idx.2.val < v1 idx.1 + v2 idx.1 := idx.2.isLt
              rw [hsrc]
              omega⟩
          have h_each : ∀ a : Fin (v2 (Q.src e)),
              (∑ b : Fin (v1 (Q.tgt e)), crossArrowWeightV (v1 := v1) (v2 := v2) e a b idx) =
              if a = aSrc then (v1 (Q.tgt e) : ℝ) else 0 := by
            intro a
            have h_b : ∀ b : Fin (v1 (Q.tgt e)),
                crossArrowWeightV (v1 := v1) (v2 := v2) e a b idx =
                  if a = aSrc then 1 else 0 := by
              intro b
              unfold crossArrowWeightV
              rw [if_neg (h_no_tgt b), sub_zero]
              by_cases ha : a = aSrc
              · subst ha
                have hIdxEq : idx = ⟨Q.src e, Fin.natAdd (v1 (Q.src e)) aSrc⟩ := by
                  rcases idx with ⟨i, x⟩
                  dsimp at hsrc hge aSrc
                  subst hsrc
                  congr 1
                  ext
                  simp [Fin.natAdd, aSrc]
                  omega
                rw [if_pos hIdxEq, if_pos rfl]
              · have hIdxNe : idx ≠ ⟨Q.src e, Fin.natAdd (v1 (Q.src e)) a⟩ := by
                  intro hEq
                  apply ha
                  ext
                  have h2 : idx.2.val = v1 (Q.src e) + a.val := by
                    simpa [Fin.natAdd] using congrArg (fun z : GaugeIndex Q (dimAdd v1 v2) => z.2.val) hEq
                  simp [aSrc]
                  omega
                rw [if_neg hIdxNe, if_neg ha]
            simp_rw [h_b]
            by_cases ha : a = aSrc <;> simp [ha]
          simp_rw [h_each]
          rw [Finset.sum_eq_single aSrc]
          · simp
          · intro a _ ha; simp [ha]
          · intro hnot; exact (hnot (Finset.mem_univ aSrc)).elim
        · rw [if_neg hsrc]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          unfold crossArrowWeightV
          rw [if_neg (h_no_tgt b), sub_zero]
          have hIdxNe : idx ≠ ⟨Q.src e, Fin.natAdd (v1 (Q.src e)) a⟩ :=
            fun hEq => hsrc (congrArg Sigma.fst hEq).symm
          rw [if_neg hIdxNe]
      calc
        (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
            crossArrowWeightV (v1 := v1) (v2 := v2) e a b idx)
            = ∑ e : Q.E, if Q.src e = idx.1 then (v1 (Q.tgt e) : ℝ) else 0 :=
          Finset.sum_congr rfl fun e _ => h_edge e
        _ = ∑ i : Q.V, ∑ j : Q.V,
              (Q.adjCount i j : ℝ) * (if i = idx.1 then (v1 j : ℝ) else 0) :=
          sum_edges_eq_adjCount (fun i j => if i = idx.1 then (v1 j : ℝ) else 0)
        _ = ∑ j : Q.V, (Q.adjCount idx.1 j : ℝ) * (v1 j : ℝ) := by
          rw [Finset.sum_eq_single idx.1]
          · simp
          · intro i _ hi; simp [hi]
          · intro hnot; exact (hnot (Finset.mem_univ idx.1)).elim
  have h_centre_shift :
      ∀ idx : GaugeIndex Q (dimAdd v1 v2),
        vertexToRealWeight (v := dimAdd v1 v2)
            (fun i => m i + orientationShift Q (dimAdd v1 v2) i) idx =
          blockDirectSumWeight
            (vertexToRealWeight (fun i => m i + orientationShift Q v1 i))
            (vertexToRealWeight (fun i => m i + orientationShift Q v2 i)) idx +
          (1 / (2 : ℝ)) *
            ((∑ e : Q.E, ∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
                crossArrowWeightU (v1 := v1) (v2 := v2) e a b idx) +
             (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
                crossArrowWeightV (v1 := v1) (v2 := v2) e a b idx)) := by
    intro idx
    rw [h_sum_U idx, h_sum_V idx]
    have h_orient_add :
        orientationShift Q (dimAdd v1 v2) idx.1 =
          orientationShift Q v1 idx.1 + orientationShift Q v2 idx.1 := by
      unfold orientationShift dimAdd
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    unfold blockDirectSumWeight vertexToRealWeight
    by_cases hlt : idx.2.val < v1 idx.1
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, h_orient_add]
      unfold orientationShift
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, h_orient_add]
      unfold orientationShift
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
  -- [PDA Step 2] Weyl-invariant Koszul-Borel-Weil-Bott Minkowski containment in Defn23QuasiBPSWindow
  have h_bwb :
      ∀ (chi1 : RealWeight Q v1) (chi2 : RealWeight Q v2)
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
              (fun i => m i + orientationShift Q (dimAdd v1 v2) i) idx) := by
    intro chi1 chi2 epsU epsV sigma hWin1 hWin2 hEpsU hEpsV lam
    let dAll := vertexToRealWeight (v := dimAdd v1 v2)
      (fun i => m i + orientationShift Q (dimAdd v1 v2) i)
    let d1 := vertexToRealWeight (v := v1) (fun i => m i + orientationShift Q v1 i)
    let d2 := vertexToRealWeight (v := v2) (fun i => m i + orientationShift Q v2 i)
    let rawDiff : RealWeight Q (dimAdd v1 v2) := fun x =>
      blockDirectSumWeight chi1 chi2 x +
      tauTwistWeight v1 v2 x +
      (∑ e : Q.E, ∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
        epsU e a b * crossArrowWeightU (v1 := v1) (v2 := v2) e a b x) -
      (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
        epsV e a b * crossArrowWeightV (v1 := v1) (v2 := v2) e a b x) -
      dAll x
    let lamRot : RealCochar Q (dimAdd v1 v2) := fun idx => lam ⟨idx.1, sigma idx.1 idx.2⟩
    have h_weyl_pair :
        weightPairing lam (fun idx => (weylActWeight sigma rawDiff idx + dAll idx) - dAll idx) =
          weightPairing lamRot rawDiff := by
      unfold weightPairing weylActWeight lamRot
      simp only [add_sub_cancel_right]
      rw [Fintype.sum_sigma, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp (sigma i) (fun a => lam ⟨i, a⟩ * rawDiff ⟨i, (sigma i).symm a⟩)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [(sigma i).symm_apply_apply a]
    have h_weyl_width :
        tripledWindowWidth Q (dimAdd v1 v2) lam =
          tripledWindowWidth Q (dimAdd v1 v2) lamRot := by
      unfold tripledWindowWidth lamRot
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Equiv.sum_comp (sigma (Q.src e))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Equiv.sum_comp (sigma (Q.tgt e))]
    change -(1 / (2 : ℝ)) * tripledWindowWidth Q (dimAdd v1 v2) lam ≤
        weightPairing lam (fun idx => (weylActWeight sigma rawDiff idx + dAll idx) - dAll idx) ∧
      weightPairing lam (fun idx => (weylActWeight sigma rawDiff idx + dAll idx) - dAll idx) ≤
        (1 / (2 : ℝ)) * tripledWindowWidth Q (dimAdd v1 v2) lam
    rw [h_weyl_pair, h_weyl_width]
    let lam1 : RealCochar Q v1 := fun idx => lamRot ⟨idx.1, Fin.castAdd (v2 idx.1) idx.2⟩
    let lam2 : RealCochar Q v2 := fun idx => lamRot ⟨idx.1, Fin.natAdd (v1 idx.1) idx.2⟩
    have h_raw_simp : ∀ x : GaugeIndex Q (dimAdd v1 v2),
        rawDiff x =
          blockDirectSumWeight (fun z => chi1 z - d1 z) (fun z => chi2 z - d2 z) x +
          (∑ e : Q.E, ∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
            (epsU e a b - (1 / (2 : ℝ))) * crossArrowWeightU (v1 := v1) (v2 := v2) e a b x) +
          (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
            ((1 / (2 : ℝ)) - epsV e a b) * crossArrowWeightV (v1 := v1) (v2 := v2) e a b x) := by
      intro x
      dsimp [rawDiff, dAll]
      rw [h_centre_shift x]
      unfold tauTwistWeight
      have h_bd_sub :
          blockDirectSumWeight chi1 chi2 x - blockDirectSumWeight d1 d2 x =
            blockDirectSumWeight (fun z => chi1 z - d1 z) (fun z => chi2 z - d2 z) x := by
        unfold blockDirectSumWeight
        by_cases h : x.2.val < v1 x.1 <;> simp [h]
      have h_combU :
          (∑ e : Q.E, ∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
            epsU e a b * crossArrowWeightU (v1 := v1) (v2 := v2) e a b x) -
          (1 / (2 : ℝ)) *
            (∑ e : Q.E, ∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
              crossArrowWeightU (v1 := v1) (v2 := v2) e a b x) =
          (∑ e : Q.E, ∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
            (epsU e a b - (1 / (2 : ℝ))) * crossArrowWeightU (v1 := v1) (v2 := v2) e a b x) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, sub_mul]
      have h_combV :
          (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
            crossArrowWeightV (v1 := v1) (v2 := v2) e a b x) -
          (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
            epsV e a b * crossArrowWeightV (v1 := v1) (v2 := v2) e a b x) -
          (1 / (2 : ℝ)) *
            (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
              crossArrowWeightV (v1 := v1) (v2 := v2) e a b x) =
          (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
            ((1 / (2 : ℝ)) - epsV e a b) * crossArrowWeightV (v1 := v1) (v2 := v2) e a b x) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => ?_
        ring
      linarith
    have h_pair_block :
        weightPairing lamRot
          (blockDirectSumWeight (fun z => chi1 z - d1 z) (fun z => chi2 z - d2 z)) =
        weightPairing lam1 (fun z => chi1 z - d1 z) +
        weightPairing lam2 (fun z => chi2 z - d2 z) := by
      unfold weightPairing
      rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ∑ c : Fin (v1 i + v2 i),
          lamRot ⟨i, c⟩ *
            blockDirectSumWeight (fun z => chi1 z - d1 z) (fun z => chi2 z - d2 z) ⟨i, c⟩ = _
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        unfold blockDirectSumWeight
        have ha : (Fin.castAdd (v2 i) a).val < v1 i := a.isLt
        rw [dif_pos ha]
        rfl
      · refine Finset.sum_congr rfl fun b _ => ?_
        unfold blockDirectSumWeight
        have hb : ¬ ((Fin.natAdd (v1 i) b).val < v1 i) := by
          simp [Fin.natAdd]
        rw [dif_neg hb]
        have hFin :
            (⟨(Fin.natAdd (v1 i) b).val - v1 i, by
              have h2 := (Fin.natAdd (v1 i) b).isLt; dsimp [dimAdd] at h2; omega⟩ : Fin (v2 i)) = b := by
          apply Fin.ext
          simp [Fin.natAdd]
        rw [hFin]
    have h_pair_U : ∀ (e : Q.E) (a : Fin (v1 (Q.src e))) (b : Fin (v2 (Q.tgt e))),
        weightPairing lamRot (crossArrowWeightU (v1 := v1) (v2 := v2) e a b) =
          lam1 ⟨Q.src e, a⟩ - lam2 ⟨Q.tgt e, b⟩ := by
      intro e a b
      unfold weightPairing crossArrowWeightU
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      simp [lam1, lam2]
    have h_pair_V : ∀ (e : Q.E) (a : Fin (v2 (Q.src e))) (b : Fin (v1 (Q.tgt e))),
        weightPairing lamRot (crossArrowWeightV (v1 := v1) (v2 := v2) e a b) =
          lam2 ⟨Q.src e, a⟩ - lam1 ⟨Q.tgt e, b⟩ := by
      intro e a b
      unfold weightPairing crossArrowWeightV
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      simp [lam1, lam2]
    have h_pair_tot :
        weightPairing lamRot rawDiff =
          weightPairing lam1 (fun z => chi1 z - d1 z) +
          weightPairing lam2 (fun z => chi2 z - d2 z) +
          (∑ e : Q.E, ∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
            (epsU e a b - (1 / (2 : ℝ))) * (lam1 ⟨Q.src e, a⟩ - lam2 ⟨Q.tgt e, b⟩)) +
          (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
            ((1 / (2 : ℝ)) - epsV e a b) * (lam2 ⟨Q.src e, a⟩ - lam1 ⟨Q.tgt e, b⟩)) := by
      have h_split :
          weightPairing lamRot rawDiff =
            weightPairing lamRot
              (blockDirectSumWeight (fun z => chi1 z - d1 z) (fun z => chi2 z - d2 z)) +
            (∑ x : GaugeIndex Q (dimAdd v1 v2),
              lamRot x *
                (∑ e : Q.E, ∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
                  (epsU e a b - (1 / (2 : ℝ))) * crossArrowWeightU (v1 := v1) (v2 := v2) e a b x)) +
            (∑ x : GaugeIndex Q (dimAdd v1 v2),
              lamRot x *
                (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
                  ((1 / (2 : ℝ)) - epsV e a b) * crossArrowWeightV (v1 := v1) (v2 := v2) e a b x)) := by
        unfold weightPairing
        simp_rw [h_raw_simp, mul_add, Finset.sum_add_distrib]
      have h_termU :
          (∑ x : GaugeIndex Q (dimAdd v1 v2),
            lamRot x *
              (∑ e : Q.E, ∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
                (epsU e a b - (1 / (2 : ℝ))) * crossArrowWeightU (v1 := v1) (v2 := v2) e a b x)) =
          (∑ e : Q.E, ∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
            (epsU e a b - (1 / (2 : ℝ))) * (lam1 ⟨Q.src e, a⟩ - lam2 ⟨Q.tgt e, b⟩)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        calc
          (∑ x : GaugeIndex Q (dimAdd v1 v2),
              lamRot x * ((epsU e a b - (1 / (2 : ℝ))) *
                crossArrowWeightU (v1 := v1) (v2 := v2) e a b x))
              = (epsU e a b - (1 / (2 : ℝ))) *
                weightPairing lamRot (crossArrowWeightU (v1 := v1) (v2 := v2) e a b) := by
            unfold weightPairing
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
          _ = (epsU e a b - (1 / (2 : ℝ))) * (lam1 ⟨Q.src e, a⟩ - lam2 ⟨Q.tgt e, b⟩) := by
            rw [h_pair_U]
      have h_termV :
          (∑ x : GaugeIndex Q (dimAdd v1 v2),
            lamRot x *
              (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
                ((1 / (2 : ℝ)) - epsV e a b) * crossArrowWeightV (v1 := v1) (v2 := v2) e a b x)) =
          (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
            ((1 / (2 : ℝ)) - epsV e a b) * (lam2 ⟨Q.src e, a⟩ - lam1 ⟨Q.tgt e, b⟩)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        calc
          (∑ x : GaugeIndex Q (dimAdd v1 v2),
              lamRot x * (((1 / (2 : ℝ)) - epsV e a b) *
                crossArrowWeightV (v1 := v1) (v2 := v2) e a b x))
              = ((1 / (2 : ℝ)) - epsV e a b) *
                weightPairing lamRot (crossArrowWeightV (v1 := v1) (v2 := v2) e a b) := by
            unfold weightPairing
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
          _ = ((1 / (2 : ℝ)) - epsV e a b) * (lam2 ⟨Q.src e, a⟩ - lam1 ⟨Q.tgt e, b⟩) := by
            rw [h_pair_V]
      rw [h_split, h_pair_block, h_termU, h_termV]
    have h_width_tot :
        tripledWindowWidth Q (dimAdd v1 v2) lamRot =
          tripledWindowWidth Q v1 lam1 +
          tripledWindowWidth Q v2 lam2 +
          (∑ e : Q.E, ∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
            |lam1 ⟨Q.src e, a⟩ - lam2 ⟨Q.tgt e, b⟩|) +
          (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
            |lam2 ⟨Q.src e, a⟩ - lam1 ⟨Q.tgt e, b⟩|) := by
      unfold tripledWindowWidth
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      change ∑ a : Fin (v1 (Q.src e) + v2 (Q.src e)),
        ∑ b : Fin (v1 (Q.tgt e) + v2 (Q.tgt e)),
          |lamRot ⟨Q.src e, a⟩ - lamRot ⟨Q.tgt e, b⟩| = _
      rw [Fin.sum_univ_add]
      simp_rw [Fin.sum_univ_add, Finset.sum_add_distrib]
      dsimp [lam1, lam2]
      ring
    have h_eps_bound : ∀ (eps diff : ℝ),
        (eps = 0 ∨ eps = 1) →
        -(1 / (2 : ℝ)) * |diff| ≤ (eps - (1 / (2 : ℝ))) * diff ∧
        (eps - (1 / (2 : ℝ))) * diff ≤ (1 / (2 : ℝ)) * |diff| ∧
        -(1 / (2 : ℝ)) * |diff| ≤ ((1 / (2 : ℝ)) - eps) * diff ∧
        ((1 / (2 : ℝ)) - eps) * diff ≤ (1 / (2 : ℝ)) * |diff| := by
      intro eps diff h01
      have h1 : -|diff| ≤ diff := neg_abs_le diff
      have h2 : diff ≤ |diff| := le_abs_self diff
      rcases h01 with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    have h_sumU_L :
        -(1 / (2 : ℝ)) *
          (∑ e : Q.E, ∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
            |lam1 ⟨Q.src e, a⟩ - lam2 ⟨Q.tgt e, b⟩|) ≤
        (∑ e : Q.E, ∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
          (epsU e a b - (1 / (2 : ℝ))) * (lam1 ⟨Q.src e, a⟩ - lam2 ⟨Q.tgt e, b⟩)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        (h_eps_bound (epsU e a b) _ (hEpsU e a b)).1
    have h_sumU_R :
        (∑ e : Q.E, ∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
          (epsU e a b - (1 / (2 : ℝ))) * (lam1 ⟨Q.src e, a⟩ - lam2 ⟨Q.tgt e, b⟩)) ≤
        (1 / (2 : ℝ)) *
          (∑ e : Q.E, ∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
            |lam1 ⟨Q.src e, a⟩ - lam2 ⟨Q.tgt e, b⟩|) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        (h_eps_bound (epsU e a b) _ (hEpsU e a b)).2.1
    have h_sumV_L :
        -(1 / (2 : ℝ)) *
          (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
            |lam2 ⟨Q.src e, a⟩ - lam1 ⟨Q.tgt e, b⟩|) ≤
        (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
          ((1 / (2 : ℝ)) - epsV e a b) * (lam2 ⟨Q.src e, a⟩ - lam1 ⟨Q.tgt e, b⟩)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        (h_eps_bound (epsV e a b) _ (hEpsV e a b)).2.2.1
    have h_sumV_R :
        (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
          ((1 / (2 : ℝ)) - epsV e a b) * (lam2 ⟨Q.src e, a⟩ - lam1 ⟨Q.tgt e, b⟩)) ≤
        (1 / (2 : ℝ)) *
          (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
            |lam2 ⟨Q.src e, a⟩ - lam1 ⟨Q.tgt e, b⟩|) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        (h_eps_bound (epsV e a b) _ (hEpsV e a b)).2.2.2
    have hB1 := hWin1 lam1
    have hB2 := hWin2 lam2
    rw [h_pair_tot, h_width_tot]
    constructor <;> linarith [hB1.1, hB1.2, hB2.1, hB2.2, h_sumU_L, h_sumU_R, h_sumV_L, h_sumV_R]
  exact ⟨h_centre_shift, h_bwb⟩

/-- Proof of Paper Proposition 4.5 (`prop:window-subalg`, L1832–L1852). -/
theorem prop_4_5 : Prop_4_5_Spec := by
  have _h_2_4 : Lem_2_4_Spec := lem_2_4
  have h_4_3 : Prop_4_3_Spec := prop_4_3
  have h_4_4 : Lem_4_4_Spec := lem_4_4
  intro Q pkg _hKoszul hPT m
  -- [PDA Step 1] Transfer smooth twisted Hall containment across Proposition 4.3 window comparison
  have h_wt_closed :
      ∀ (v1 v2 : DimVec Q) (chi1 : RealWeight Q v1) (chi2 : RealWeight Q v2),
        Defn41SlopeWindow Q v1 m chi1 →
        Defn41SlopeWindow Q v2 m chi2 →
        Defn41SlopeWindow Q (dimAdd v1 v2) m
          (fun idx => blockDirectSumWeight chi1 chi2 idx + tauTwistWeight v1 v2 idx) := by
    intro v1 v2 chi1 chi2 h1 h2
    have hBps1 := ((h_4_3 Q v1 m).2.2 chi1).mp h1
    have hBps2 := ((h_4_3 Q v2 m).2.2 chi2).mp h2
    have hId := (h_4_4 Q pkg hPT m v1 v2).2 chi1 chi2
      (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ => Equiv.refl _)
      hBps1 hBps2 (fun _ _ _ => Or.inl rfl) (fun _ _ _ => Or.inl rfl)
    have hSimp :
        (fun idx =>
          weylActWeight (fun _ => Equiv.refl _)
            (fun x =>
              blockDirectSumWeight chi1 chi2 x +
              tauTwistWeight v1 v2 x +
              (∑ e : Q.E, ∑ a : Fin (v1 (Q.src e)), ∑ b : Fin (v2 (Q.tgt e)),
                (0 : ℝ) * crossArrowWeightU (v1 := v1) (v2 := v2) e a b x) -
              (∑ e : Q.E, ∑ a : Fin (v2 (Q.src e)), ∑ b : Fin (v1 (Q.tgt e)),
                (0 : ℝ) * crossArrowWeightV (v1 := v1) (v2 := v2) e a b x) -
              vertexToRealWeight (v := dimAdd v1 v2)
                (fun i => m i + orientationShift Q (dimAdd v1 v2) i) x) idx +
          vertexToRealWeight (v := dimAdd v1 v2)
            (fun i => m i + orientationShift Q (dimAdd v1 v2) i) idx) =
        (fun idx => blockDirectSumWeight chi1 chi2 idx + tauTwistWeight v1 v2 idx) := by
      ext idx
      simp [weylActWeight]
    rw [hSimp] at hId
    exact ((h_4_3 Q (dimAdd v1 v2) m).2.2 _).mpr hId
  -- [PDA Step 2] Upgrade windowSubmodule m to an R(T)-Subalgebra of TwistedHallAlg
  have h_subalg :
      ((1 : pkg.TwistedHallAlg) ∈ pkg.windowSubmodule m) →
      (∀ a ∈ pkg.windowSubmodule m, ∀ b ∈ pkg.windowSubmodule m,
        a * b ∈ pkg.windowSubmodule m) →
      ∃ subalg : Subalgebra pkg.RT pkg.TwistedHallAlg,
        (subalg : Set pkg.TwistedHallAlg) = (pkg.windowSubmodule m : Set pkg.TwistedHallAlg) := by
    intro hOne hMul
    refine ⟨{
      carrier := (pkg.windowSubmodule m : Set pkg.TwistedHallAlg)
      mul_mem' := fun {a b} ha hb => hMul a ha b hb
      one_mem' := hOne
      add_mem' := fun {a b} ha hb => (pkg.windowSubmodule m).add_mem ha hb
      zero_mem' := (pkg.windowSubmodule m).zero_mem
      algebraMap_mem' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (pkg.windowSubmodule m).smul_mem r hOne
    }, rfl⟩
  exact ⟨h_wt_closed, h_subalg⟩

/-- Proof of Paper Example 4.6 (`ex:one-vertex-no-arrows`, L1857–L1876). -/
theorem ex_4_6 : Ex_4_6_Spec := by
  -- [PDA Step 1] Slope-zero window S(2; 0) on 1 vertex, 0 arrows allows only trivial gauge weight 0
  have h_zero_only :
      ∀ gamma : RealWeight oneVertexNoArrowQuiver (fun _ => 2),
        Defn23QuasiBPSWindow oneVertexNoArrowQuiver (fun _ => 2)
          (vertexToRealWeight (fun _ => 0)) gamma ↔
        (∀ idx, gamma idx = 0) := by
    intro gamma
    have h_w0 : ∀ lam : RealCochar oneVertexNoArrowQuiver (fun _ => 2),
        tripledWindowWidth oneVertexNoArrowQuiver (fun _ => 2) lam = 0 := by
      intro lam
      unfold tripledWindowWidth
      exact Finset.sum_eq_zero fun e _ => Empty.elim e
    constructor
    · intro hWin idx
      let eIdx : RealCochar oneVertexNoArrowQuiver (fun _ => 2) :=
        fun j => if j = idx then 1 else 0
      have hB := hWin eIdx
      rw [h_w0 eIdx] at hB
      have hP :
          weightPairing eIdx (fun x => gamma x - vertexToRealWeight (fun _ => 0) x) =
            gamma idx := by
        unfold weightPairing eIdx vertexToRealWeight
        simp
      rw [hP] at hB
      linarith
    · intro hZero lam
      rw [h_w0 lam]
      have hP0 :
          weightPairing lam (fun x => gamma x - vertexToRealWeight (fun _ => 0) x) = 0 := by
        unfold weightPairing vertexToRealWeight
        simp [hZero]
      rw [hP0]
      norm_num
  -- [PDA Step 2] Adjoint weight (-1, 1) violates Defn41SlopeWindow at slope 0
  have h_adj_out :
      ¬ Defn41SlopeWindow oneVertexNoArrowQuiver (fun _ => 2) (fun _ => 0) adjointWeight11 := by
    intro hSlope
    let idx1 : GaugeIndex oneVertexNoArrowQuiver (fun _ => 2) := ⟨(), ⟨1, by decide⟩⟩
    let S1 : Finset (GaugeIndex oneVertexNoArrowQuiver (fun _ => 2)) := {idx1}
    have hB := (hSlope S1).2
    have hDot0 : dotI (Q := oneVertexNoArrowQuiver) (fun _ => 0) (subsetDimVec S1).toReal = 0 := by
      simp [dotI]
    have hAdj0 : oneVertexNoArrowQuiver.adjCount () () = 0 := by decide
    have hAf0 :
        arrowForm (Q := oneVertexNoArrowQuiver)
          (subsetDimVec S1).toReal (dimSub (fun _ => 2) (subsetDimVec S1)) = 0 := by
      unfold arrowForm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      cases i
      cases j
      rw [hAdj0]
      simp
    have hPair1 : weightPairing (indicatorCochar S1) adjointWeight11 = 1 := by
      unfold weightPairing indicatorCochar
      rw [Finset.sum_eq_single idx1]
      · simp [S1, adjointWeight11, idx1]
      · intro j _ hj
        have hnot : j ∉ S1 := by simpa [S1] using hj
        simp [hnot]
      · intro hnot; exact (hnot (Finset.mem_univ idx1)).elim
    rw [hDot0, hAf0, hPair1] at hB
    linarith
  -- [PDA Step 3] Twisted determinant ranks (r, s, r - s) = (1, 0, 1) and Demazure Euler identities
  have h_ranks :
      twistedVertexHomRank (Q := oneVertexNoArrowQuiver) (fun _ => 1) (fun _ => 1) = 1 ∧
      twistedArrowHomRank (Q := oneVertexNoArrowQuiver) (fun _ => 1) (fun _ => 1) = 0 ∧
      twistedDetShift (Q := oneVertexNoArrowQuiver) (fun _ => 1) (fun _ => 1) = 1 := by
    refine ⟨by decide, by decide, by decide⟩
  have h_demazure :
      ∀ (R : Type) [CommRing R] (q : R) (x : Rˣ),
        (((1 : R) - q * (↑x⁻¹ : R)) - (↑x : R) * ((1 : R) - q * (↑x : R)) =
          ((1 : R) - (↑x : R)) * ((1 : R) - q * ((↑x⁻¹ : R) + 1 + (↑x : R)))) ∧
        ((-(↑x : R)) * ((1 : R) - q * (↑x⁻¹ : R)) = q - (↑x : R)) ∧
        ((q - (↑x : R)) - (↑x : R) * (q - (↑x⁻¹ : R)) =
          ((1 : R) - (↑x : R)) * (1 + q)) := by
    intro R _ q x
    refine ⟨?_, ?_, ?_⟩
    · calc
        ((1 : R) - q * (↑x⁻¹ : R)) - (↑x : R) * ((1 : R) - q * (↑x : R))
            = ((1 : R) - (↑x : R)) * ((1 : R) - q * ((↑x⁻¹ : R) + 1 + (↑x : R))) +
              q * ((1 : R) - (↑x : R) * (↑x⁻¹ : R)) := by ring
        _ = ((1 : R) - (↑x : R)) * ((1 : R) - q * ((↑x⁻¹ : R) + 1 + (↑x : R))) := by
          rw [Units.mul_inv, sub_self, mul_zero, add_zero]
    · calc
        (-(↑x : R)) * ((1 : R) - q * (↑x⁻¹ : R))
            = q * ((↑x : R) * (↑x⁻¹ : R)) - (↑x : R) := by ring
        _ = q - (↑x : R) := by rw [Units.mul_inv, mul_one]
    · calc
        (q - (↑x : R)) - (↑x : R) * (q - (↑x⁻¹ : R))
            = ((1 : R) - (↑x : R)) * (1 + q) - ((1 : R) - (↑x : R) * (↑x⁻¹ : R)) := by ring
        _ = ((1 : R) - (↑x : R)) * (1 + q) := by
          rw [Units.mul_inv, sub_self, sub_zero]
  exact ⟨h_zero_only, h_adj_out, h_ranks, h_demazure⟩

/-! ## §4.3 Catty-Corner Convexity, Cell Partition & Semiorthogonal Decomposition (`4.7`–`4.12`) -/

/-- Continuity of finite sums `x ↦ ∑ i ∈ s, f i x` into `ℝ` (`§4.3`). -/
private lemma finset_sum_continuous {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous fun _ : X => (0 : ℝ))
  | @insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h_eq : (fun x => ∑ i ∈ insert a s, f i x) =
        (fun x => f a x + ∑ i ∈ s, f i x) := by
      funext x
      exact Finset.sum_insert ha
    rw [h_eq]
    exact h1.add h2

/-- Each coordinate `t ↦ μ_i(t)` of a catty-corner curve is bijective `ℝ → ℝ`. -/
private lemma catty_coord_bijective {Q : FiniteMultiQuiver} {mu : ℝ → Q.V → ℝ}
    (hmu : IsCattyCornerCurve Q mu) (i : Q.V) :
    Function.Bijective (fun t : ℝ => mu t i) := by
  refine ⟨(hmu.strictMono_coord i).injective, ?_⟩
  intro y
  have h_bot : ∀ᶠ t in Filter.atBot, mu t i ≤ y :=
    (hmu.tendsto_atBot i).eventually (Filter.eventually_le_atBot y)
  have h_top : ∀ᶠ t in Filter.atTop, y ≤ mu t i :=
    (hmu.tendsto_atTop i).eventually (Filter.eventually_ge_atTop y)
  rcases Filter.eventually_atBot.mp h_bot with ⟨a, ha⟩
  rcases Filter.eventually_atTop.mp h_top with ⟨b, hb⟩
  let L : ℝ := min a b
  let U : ℝ := max a b
  have hLU : L ≤ U := le_trans (min_le_left a b) (le_max_left a b)
  have hL : mu L i ≤ y :=
    le_trans ((hmu.strictMono_coord i).monotone (min_le_left a b)) (ha a (le_refl a))
  have hU : y ≤ mu U i :=
    le_trans (hb b (le_refl b)) ((hmu.strictMono_coord i).monotone (le_max_right a b))
  have h_mem : y ∈ (fun t : ℝ => mu t i) '' Set.Icc L U :=
    intermediate_value_Icc hLU (hmu.continuous_coord i).continuousOn ⟨hL, hU⟩
  rcases h_mem with ⟨t, _, ht⟩
  exact ⟨t, ht⟩

/-- Two-sided supporting-plane & strict convexity inequalities for `cattyCoordEnergy`. -/
private lemma cattyCoordEnergy_supporting_plane {Q : FiniteMultiQuiver} {mu : ℝ → Q.V → ℝ}
    (hmu : IsCattyCornerCurve Q mu) (i : Q.V) (t1 t2 : ℝ) :
    (0 ≤ (cattyCoordEnergy mu i t2 - cattyCoordEnergy mu i t1) - t1 * (mu t2 i - mu t1 i)) ∧
    (t1 ≠ t2 →
      0 < (cattyCoordEnergy mu i t2 - cattyCoordEnergy mu i t1) - t1 * (mu t2 i - mu t1 i)) ∧
    (cattyCoordEnergy mu i t2 - cattyCoordEnergy mu i t1 ≤ t2 * (mu t2 i - mu t1 i)) ∧
    (0 ≤ cattyCoordEnergy mu i t2) := by
  have h_int_repr : ∀ a b : ℝ,
      (cattyCoordEnergy mu i b - cattyCoordEnergy mu i a) - a * (mu b i - mu a i) =
        ∫ s in a..b, (mu b i - mu s i) := by
    intro a b
    have h_adj : (∫ s in (0 : ℝ)..a, mu s i) + (∫ s in a..b, mu s i) =
        ∫ s in (0 : ℝ)..b, mu s i :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hmu.continuous_coord i).intervalIntegrable 0 a)
        ((hmu.continuous_coord i).intervalIntegrable a b)
    have h_alg :
        (cattyCoordEnergy mu i b - cattyCoordEnergy mu i a) - a * (mu b i - mu a i) =
          (b - a) * mu b i - ∫ s in a..b, mu s i := by
      unfold cattyCoordEnergy
      linarith [h_adj]
    have h_const : (∫ _ in a..b, mu b i) = (b - a) * mu b i := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    have h_sub : (∫ s in a..b, (mu b i - mu s i)) =
        (∫ _ in a..b, mu b i) - (∫ s in a..b, mu s i) :=
      intervalIntegral.integral_sub
        (continuous_const.intervalIntegrable a b)
        ((hmu.continuous_coord i).intervalIntegrable a b)
    linarith [h_alg, h_const, h_sub]
  have h_pos_core : ∀ a b : ℝ, a ≠ b →
      0 < (cattyCoordEnergy mu i b - cattyCoordEnergy mu i a) - a * (mu b i - mu a i) := by
    intro a b hne
    rw [h_int_repr a b]
    rcases lt_or_gt_of_ne hne with hab | hba
    · let mid : ℝ := (a + b) / 2
      have h_am : a < mid := by dsimp [mid]; linarith
      have h_mb : mid < b := by dsimp [mid]; linarith
      have h_cont_g : Continuous (fun s : ℝ => mu b i - mu s i) :=
        continuous_const.sub (hmu.continuous_coord i)
      have h_split : (∫ s in a..b, (mu b i - mu s i)) =
          (∫ s in a..mid, (mu b i - mu s i)) + (∫ s in mid..b, (mu b i - mu s i)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (h_cont_g.intervalIntegrable a mid)
          (h_cont_g.intervalIntegrable mid b)).symm
      rw [h_split]
      have h_right_nonneg : 0 ≤ ∫ s in mid..b, (mu b i - mu s i) := by
        refine intervalIntegral.integral_nonneg (le_of_lt h_mb) fun s hs => ?_
        have hle : mu s i ≤ mu b i := (hmu.strictMono_coord i).monotone hs.2
        linarith
      have h_left_pos : 0 < ∫ s in a..mid, (mu b i - mu s i) := by
        let cPos : ℝ := mu b i - mu mid i
        have hcPos : 0 < cPos := by
          dsimp [cPos]
          have hlt := hmu.strictMono_coord i h_mb
          linarith
        have h_mono : (∫ _ in a..mid, cPos) ≤ ∫ s in a..mid, (mu b i - mu s i) :=
          intervalIntegral.integral_mono_on (le_of_lt h_am)
            (continuous_const.intervalIntegrable a mid)
            (h_cont_g.intervalIntegrable a mid)
            (fun s hs => by
              dsimp [cPos]
              have hle : mu s i ≤ mu mid i := (hmu.strictMono_coord i).monotone hs.2
              linarith)
        have h_c_int : (∫ _ in a..mid, cPos) = (mid - a) * cPos := by
          simp [intervalIntegral.integral_const, smul_eq_mul]
        rw [h_c_int] at h_mono
        have h_prod_pos : 0 < (mid - a) * cPos := mul_pos (by linarith) hcPos
        linarith
      linarith
    · let mid : ℝ := (b + a) / 2
      have h_bm : b < mid := by dsimp [mid]; linarith
      have h_ma : mid < a := by dsimp [mid]; linarith
      have h_cont_h : Continuous (fun s : ℝ => mu s i - mu b i) :=
        (hmu.continuous_coord i).sub continuous_const
      have h_flip : (∫ s in a..b, (mu b i - mu s i)) = ∫ s in b..a, (mu s i - mu b i) := by
        rw [intervalIntegral.integral_symm b a]
        have h_neg : (∫ s in b..a, -(mu b i - mu s i)) = - ∫ s in b..a, (mu b i - mu s i) :=
          intervalIntegral.integral_neg
        have h_eq_fn : (fun s : ℝ => -(mu b i - mu s i)) = (fun s : ℝ => mu s i - mu b i) := by
          ext s; ring
        rw [← h_neg, h_eq_fn]
      rw [h_flip]
      have h_split : (∫ s in b..a, (mu s i - mu b i)) =
          (∫ s in b..mid, (mu s i - mu b i)) + (∫ s in mid..a, (mu s i - mu b i)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (h_cont_h.intervalIntegrable b mid)
          (h_cont_h.intervalIntegrable mid a)).symm
      rw [h_split]
      have h_left_nonneg : 0 ≤ ∫ s in b..mid, (mu s i - mu b i) := by
        refine intervalIntegral.integral_nonneg (le_of_lt h_bm) fun s hs => ?_
        have hle : mu b i ≤ mu s i := (hmu.strictMono_coord i).monotone hs.1
        linarith
      have h_right_pos : 0 < ∫ s in mid..a, (mu s i - mu b i) := by
        let cPos : ℝ := mu mid i - mu b i
        have hcPos : 0 < cPos := by
          dsimp [cPos]
          have hlt := hmu.strictMono_coord i h_bm
          linarith
        have h_mono : (∫ _ in mid..a, cPos) ≤ ∫ s in mid..a, (mu s i - mu b i) :=
          intervalIntegral.integral_mono_on (le_of_lt h_ma)
            (continuous_const.intervalIntegrable mid a)
            (h_cont_h.intervalIntegrable mid a)
            (fun s hs => by
              dsimp [cPos]
              have hle : mu mid i ≤ mu s i := (hmu.strictMono_coord i).monotone hs.1
              linarith)
        have h_c_int : (∫ _ in mid..a, cPos) = (a - mid) * cPos := by
          simp [intervalIntegral.integral_const, smul_eq_mul]
        rw [h_c_int] at h_mono
        have h_prod_pos : 0 < (a - mid) * cPos := mul_pos (by linarith) hcPos
        linarith
      linarith
  have h_nonneg_core : ∀ a b : ℝ,
      0 ≤ (cattyCoordEnergy mu i b - cattyCoordEnergy mu i a) - a * (mu b i - mu a i) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · exact le_of_lt (h_pos_core a b hab)
  have h_upper : cattyCoordEnergy mu i t2 - cattyCoordEnergy mu i t1 ≤ t2 * (mu t2 i - mu t1 i) := by
    have h_rev := h_nonneg_core t2 t1
    linarith
  have h_e0 : cattyCoordEnergy mu i 0 = 0 := by
    unfold cattyCoordEnergy
    simp
  have h_e_nonneg : 0 ≤ cattyCoordEnergy mu i t2 := by
    have h0 := h_nonneg_core 0 t2
    rw [h_e0] at h0
    linarith
  exact ⟨h_nonneg_core t1 t2, h_pos_core t1 t2, h_upper, h_e_nonneg⟩

/-- Proof of Paper Lemma 4.7 (`lem:cell-partition`, L1929–L1941). -/
theorem lem_4_7 : Lem_4_7_Spec := by
  intro Q v mu hmu
  -- [PDA Step 1] Coordinatewise bijectivity and continuous inverse μ_i⁻¹ : ℝ → ℝ
  have h_bij : ∀ i : Q.V, Function.Bijective (fun t : ℝ => mu t i) :=
    catty_coord_bijective hmu
  let invMu (i : Q.V) : ℝ → ℝ := Function.surjInv (h_bij i).2
  have h_rinv : ∀ (i : Q.V) (z : ℝ), mu (invMu i z) i = z :=
    fun i => Function.surjInv_eq (h_bij i).2
  have h_linv : ∀ (i : Q.V) (t : ℝ), invMu i (mu t i) = t :=
    fun i t => (h_bij i).1 (h_rinv i (mu t i))
  have h_inv_cont : ∀ i : Q.V, Continuous (invMu i) := by
    intro i
    rw [continuous_iff_continuousAt]
    intro z0
    rw [Metric.continuousAt_iff]
    intro eps heps
    let t0 : ℝ := invMu i z0
    have hz0 : mu t0 i = z0 := h_rinv i z0
    have h_low_lt : mu (t0 - eps / 2) i < z0 := by
      rw [← hz0]
      exact hmu.strictMono_coord i (by linarith)
    have h_high_gt : z0 < mu (t0 + eps / 2) i := by
      rw [← hz0]
      exact hmu.strictMono_coord i (by linarith)
    let delta : ℝ := min (z0 - mu (t0 - eps / 2) i) (mu (t0 + eps / 2) i - z0)
    have hdelta : 0 < delta := lt_min (by linarith) (by linarith)
    refine ⟨delta, hdelta, ?_⟩
    intro z hz
    rw [Real.dist_eq] at hz ⊢
    have h1 : delta ≤ z0 - mu (t0 - eps / 2) i := min_le_left _ _
    have h2 : delta ≤ mu (t0 + eps / 2) i - z0 := min_le_right _ _
    have hz_low : mu (t0 - eps / 2) i < mu (invMu i z) i := by
      rw [h_rinv i z]
      linarith [abs_lt.mp hz]
    have hz_high : mu (invMu i z) i < mu (t0 + eps / 2) i := by
      rw [h_rinv i z]
      linarith [abs_lt.mp hz]
    have ht_low : t0 - eps / 2 < invMu i z := (hmu.strictMono_coord i).lt_iff_lt.mp hz_low
    have ht_high : invMu i z < t0 + eps / 2 := (hmu.strictMono_coord i).lt_iff_lt.mp hz_high
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  -- [PDA Step 2] Existence of minimizer of F_w(p) = Ψ(w - δ(v) - p) on compact convex P^D
  let psiCoord (i : Q.V) (z : ℝ) : ℝ := cattyCoordEnergy mu i (invMu i z)
  have h_psi_bounds : ∀ (i : Q.V) (z1 z2 : ℝ),
      invMu i z1 * (z2 - z1) ≤ psiCoord i z2 - psiCoord i z1 ∧
      psiCoord i z2 - psiCoord i z1 ≤ invMu i z2 * (z2 - z1) := by
    intro i z1 z2
    have hsp := cattyCoordEnergy_supporting_plane hmu i (invMu i z1) (invMu i z2)
    have hz1 : mu (invMu i z1) i = z1 := h_rinv i z1
    have hz2 : mu (invMu i z2) i = z2 := h_rinv i z2
    dsimp [psiCoord]
    rw [hz1, hz2] at hsp
    exact ⟨by linarith [hsp.1], hsp.2.2.1⟩
  have h_psi_cont : ∀ i : Q.V, Continuous (psiCoord i) := by
    intro i
    rw [continuous_iff_continuousAt]
    intro z0
    rw [Metric.continuousAt_iff]
    intro eps heps
    have h_ic := Metric.continuousAt_iff.mp ((h_inv_cont i).continuousAt (x := z0)) 1 one_pos
    rcases h_ic with ⟨d1, hd1, h_near⟩
    let Mbound : ℝ := |invMu i z0| + 1
    have hM_pos : 0 < Mbound := by positivity
    let delta : ℝ := min d1 (eps / Mbound)
    have hdelta : 0 < delta := lt_min hd1 (div_pos heps hM_pos)
    refine ⟨delta, hdelta, ?_⟩
    intro z hz
    have hz_d1 : dist z z0 < d1 := lt_of_lt_of_le hz (min_le_left _ _)
    have hz_eps : dist z z0 < eps / Mbound := lt_of_lt_of_le hz (min_le_right _ _)
    have h_inv_near : |invMu i z - invMu i z0| < 1 := by
      simpa [Real.dist_eq] using h_near hz_d1
    have h_t_abs : |invMu i z| ≤ Mbound := by
      dsimp [Mbound]
      linarith [abs_sub_abs_le_abs_sub (invMu i z) (invMu i z0)]
    have h_t0_abs : |invMu i z0| ≤ Mbound := by
      dsimp [Mbound]; linarith
    have hb := h_psi_bounds i z0 z
    rw [Real.dist_eq] at hz_eps ⊢
    have h_up : |psiCoord i z - psiCoord i z0| ≤ Mbound * |z - z0| := by
      rw [abs_le]
      have hL : -(Mbound * |z - z0|) ≤ invMu i z0 * (z - z0) := by
        have h_abs := abs_mul (invMu i z0) (z - z0)
        have h_le : |invMu i z0| * |z - z0| ≤ Mbound * |z - z0| :=
          mul_le_mul_of_nonneg_right h_t0_abs (abs_nonneg _)
        linarith [neg_abs_le (invMu i z0 * (z - z0))]
      have hR : invMu i z * (z - z0) ≤ Mbound * |z - z0| := by
        have h_abs := abs_mul (invMu i z) (z - z0)
        have h_le : |invMu i z| * |z - z0| ≤ Mbound * |z - z0| :=
          mul_le_mul_of_nonneg_right h_t_abs (abs_nonneg _)
        linarith [le_abs_self (invMu i z * (z - z0))]
      exact ⟨le_trans hL hb.1, le_trans hb.2 hR⟩
    have h_strict : Mbound * |z - z0| < Mbound * (eps / Mbound) :=
      mul_lt_mul_of_pos_left hz_eps hM_pos
    have h_cancel : Mbound * (eps / Mbound) = eps := mul_div_cancel₀ eps (ne_of_gt hM_pos)
    linarith
  -- [PDA Step 3] First-order optimality p₀ ∈ MinFace P^D λ₀ and strict-monotonicity uniqueness
  have h_cell :
      ∀ (PD : CompactConvexWeylPolytope Q v) (w : RealWeight Q v),
        ∃! lam : RealCochar Q v, InCattyCell Q mu PD.carrier lam w := by
    intro PD w
    let Fw : RealWeight Q v → ℝ :=
      fun p => ∑ idx : GaugeIndex Q v, psiCoord idx.1 (w idx - orientationShift Q v idx.1 - p idx)
    have hFw_cont : Continuous Fw := by
      refine finset_sum_continuous Finset.univ _ fun idx _ => ?_
      exact (h_psi_cont idx.1).comp (continuous_const.sub (continuous_apply idx))
    rcases PD.isCompact.exists_isMinOn PD.nonempty hFw_cont.continuousOn with ⟨p0, hp0_mem, hp0_min⟩
    have hMin : ∀ p ∈ PD.carrier, Fw p0 ≤ Fw p := isMinOn_iff.mp hp0_min
    let lam0 : RealCochar Q v :=
      fun idx => - invMu idx.1 (w idx - orientationShift Q v idx.1 - p0 idx)
    have h_p0_eq :
        (fun idx => w idx - orientationShift Q v idx.1 - cocharSlopePoint Q mu lam0 idx) = p0 := by
      ext idx
      unfold cocharSlopePoint
      dsimp [lam0]
      rw [neg_neg, h_rinv idx.1]
      ring
    have h_in_face : p0 ∈ MinFace PD.carrier lam0 := by
      refine ⟨hp0_mem, ?_⟩
      intro q hq_mem
      by_contra h_not_le
      have h_lt : weightPairing lam0 q < weightPairing lam0 p0 := lt_of_not_ge h_not_le
      let gap : ℝ := weightPairing lam0 p0 - weightPairing lam0 q
      have h_gap_pos : 0 < gap := by dsimp [gap]; linarith
      let ps (s : ℝ) : RealWeight Q v := fun idx => (1 - s) * p0 idx + s * q idx
      let dirFn (s : ℝ) : ℝ :=
        ∑ idx : GaugeIndex Q v,
          (- invMu idx.1 (w idx - orientationShift Q v idx.1 - ps s idx)) * (q idx - p0 idx)
      have h_dir_cont : Continuous dirFn := by
        refine finset_sum_continuous Finset.univ _ fun idx _ => ?_
        have h_arg : Continuous (fun s : ℝ => w idx - orientationShift Q v idx.1 - ps s idx) := by
          dsimp [ps]
          continuity
        exact ((h_inv_cont idx.1).comp h_arg).neg.mul continuous_const
      have h_dir0 : dirFn 0 = -gap := by
        dsimp [dirFn, ps, gap, lam0]
        unfold weightPairing
        simp only [sub_zero, one_mul, zero_mul, add_zero]
        rw [← Finset.sum_sub_distrib]
        calc
          (∑ idx : GaugeIndex Q v,
              -invMu idx.1 (w idx - orientationShift Q v idx.1 - p0 idx) * (q idx - p0 idx))
              = -(∑ idx : GaugeIndex Q v,
                  (-invMu idx.1 (w idx - orientationShift Q v idx.1 - p0 idx) * p0 idx -
                   -invMu idx.1 (w idx - orientationShift Q v idx.1 - p0 idx) * q idx)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun idx _ => by ring
          _ = _ := rfl
      rcases Metric.continuousAt_iff.mp (h_dir_cont.continuousAt (x := 0)) (gap / 2) (by linarith)
        with ⟨d0, hd0, h_close⟩
      let s0 : ℝ := min (d0 / 2) (1 / 2)
      have hs0_pos : 0 < s0 := lt_min (by linarith) (by norm_num)
      have hs0_le1 : s0 ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
      have hs0_dist : dist s0 0 < d0 := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs0_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have h_dir_neg : dirFn s0 < 0 := by
        have hc := h_close hs0_dist
        rw [Real.dist_eq, h_dir0] at hc
        linarith [(abs_lt.mp hc).2]
      have h_ps_mem : ps s0 ∈ PD.carrier := by
        have h_conv : (1 - s0) • p0 + s0 • q ∈ PD.carrier :=
          PD.convex hp0_mem hq_mem (by linarith) (le_of_lt hs0_pos) (by ring)
        exact h_conv
      have h_F_ge : 0 ≤ Fw (ps s0) - Fw p0 := sub_nonneg.mpr (hMin (ps s0) h_ps_mem)
      have h_F_le : Fw (ps s0) - Fw p0 ≤ s0 * dirFn s0 := by
        dsimp [Fw, dirFn]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun idx _ => ?_
        have hb := (h_psi_bounds idx.1
          (w idx - orientationShift Q v idx.1 - p0 idx)
          (w idx - orientationShift Q v idx.1 - ps s0 idx)).2
        have h_diff_z :
            (w idx - orientationShift Q v idx.1 - ps s0 idx) -
            (w idx - orientationShift Q v idx.1 - p0 idx) =
            -s0 * (q idx - p0 idx) := by
          dsimp [ps]; ring
        rw [h_diff_z] at hb
        linarith
      have h_prod_neg : s0 * dirFn s0 < 0 := mul_neg_of_pos_of_neg hs0_pos h_dir_neg
      linarith
    have h_lam0_cell : InCattyCell Q mu PD.carrier lam0 w := by
      unfold InCattyCell
      rw [h_p0_eq]
      exact h_in_face
    refine ⟨lam0, h_lam0_cell, ?_⟩
    intro lam1 h_lam1_cell
    unfold InCattyCell at h_lam0_cell h_lam1_cell
    let pA := fun idx : GaugeIndex Q v =>
      w idx - orientationShift Q v idx.1 - cocharSlopePoint Q mu lam1 idx
    let pB := fun idx : GaugeIndex Q v =>
      w idx - orientationShift Q v idx.1 - cocharSlopePoint Q mu lam0 idx
    have h1 := h_lam1_cell.2 pB h_lam0_cell.1
    have h2 := h_lam0_cell.2 pA h_lam1_cell.1
    have h_pair_nonpos :
        (∑ idx : GaugeIndex Q v, (lam1 idx - lam0 idx) * (pA idx - pB idx)) ≤ 0 := by
      have h_exp :
          (∑ idx : GaugeIndex Q v, (lam1 idx - lam0 idx) * (pA idx - pB idx)) =
            (weightPairing lam1 pA - weightPairing lam1 pB) +
            (weightPairing lam0 pB - weightPairing lam0 pA) := by
        unfold weightPairing
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun idx _ => by ring
      linarith
    have h_p_diff : ∀ idx : GaugeIndex Q v,
        pA idx - pB idx = mu (-lam0 idx) idx.1 - mu (-lam1 idx) idx.1 := by
      intro idx
      dsimp [pA, pB, cocharSlopePoint]
      ring
    simp_rw [h_p_diff] at h_pair_nonpos
    have h_term_nonneg : ∀ idx : GaugeIndex Q v,
        0 ≤ (lam1 idx - lam0 idx) * (mu (-lam0 idx) idx.1 - mu (-lam1 idx) idx.1) := by
      intro idx
      rcases lt_trichotomy (lam1 idx) (lam0 idx) with hlt | heq | hgt
      · have hm : mu (-lam0 idx) idx.1 < mu (-lam1 idx) idx.1 :=
          hmu.strictMono_coord idx.1 (by linarith)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · rw [heq]; simp
      · have hm : mu (-lam1 idx) idx.1 < mu (-lam0 idx) idx.1 :=
          hmu.strictMono_coord idx.1 (by linarith)
        exact mul_nonneg (by linarith) (by linarith)
    ext idx
    by_contra hne
    have h_strict_idx :
        0 < (lam1 idx - lam0 idx) * (mu (-lam0 idx) idx.1 - mu (-lam1 idx) idx.1) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm : mu (-lam0 idx) idx.1 < mu (-lam1 idx) idx.1 :=
          hmu.strictMono_coord idx.1 (by linarith)
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · have hm : mu (-lam1 idx) idx.1 < mu (-lam0 idx) idx.1 :=
          hmu.strictMono_coord idx.1 (by linarith)
        exact mul_pos (by linarith) (by linarith)
    have h_le_sum :
        (lam1 idx - lam0 idx) * (mu (-lam0 idx) idx.1 - mu (-lam1 idx) idx.1) ≤
          ∑ j : GaugeIndex Q v,
            (lam1 j - lam0 j) * (mu (-lam0 j) j.1 - mu (-lam1 j) j.1) :=
      Finset.single_le_sum (fun j _ => h_term_nonneg j) (Finset.mem_univ idx)
    linarith
  exact ⟨h_bij, h_cell⟩

/-- Proof of Paper Lemma 4.8 (`lem:dom-antidom`, L1943–L1958). -/
theorem lem_4_8 : Lem_4_8_Spec := by
  have _h_4_7 : Lem_4_7_Spec := lem_4_7
  intro Q v mu hmu PD lam w hCell
  -- [PDA Step 1] Coordinate-swap face inequality (λ_{ia} - λ_{ib})(p_{ib} - p_{ia}) ≥ 0
  let p : RealWeight Q v :=
    fun idx => w idx - orientationShift Q v idx.1 - cocharSlopePoint Q mu lam idx
  have hp_face : p ∈ MinFace PD.carrier lam := hCell
  have h_swap_ineq : ∀ (i : Q.V) (a b : Fin (v i)),
      0 ≤ (lam ⟨i, a⟩ - lam ⟨i, b⟩) * (p ⟨i, b⟩ - p ⟨i, a⟩) := by
    intro i a b
    by_cases hab : a = b
    · subst hab; simp
    · have h_sw_mem : swapGaugeWeight i a b p ∈ PD.carrier :=
        PD.swap_inv i a b p hp_face.1
      have h_le : weightPairing lam p ≤ weightPairing lam (swapGaugeWeight i a b p) :=
        hp_face.2 _ h_sw_mem
      have h_diff :
          weightPairing lam (swapGaugeWeight i a b p) - weightPairing lam p =
            (lam ⟨i, a⟩ - lam ⟨i, b⟩) * (p ⟨i, b⟩ - p ⟨i, a⟩) := by
        unfold weightPairing
        rw [← Finset.sum_sub_distrib]
        let ia : GaugeIndex Q v := ⟨i, a⟩
        let ib : GaugeIndex Q v := ⟨i, b⟩
        have h_ne_idx : ia ≠ ib := fun h => hab (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ia)]
        rw [← Finset.add_sum_erase (Finset.univ.erase ia) _
          (Finset.mem_erase.mpr ⟨h_ne_idx.symm, Finset.mem_univ ib⟩)]
        have h_rest0 :
            (∑ idx ∈ (Finset.univ.erase ia).erase ib,
              (lam idx * swapGaugeWeight i a b p idx - lam idx * p idx)) = 0 := by
          refine Finset.sum_eq_zero fun idx hmem => ?_
          have h1 : idx ≠ ib := (Finset.mem_erase.mp hmem).1
          have h2 : idx ≠ ia := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
          unfold swapGaugeWeight
          rw [if_neg h2, if_neg h1, sub_self]
        rw [h_rest0, add_zero]
        unfold swapGaugeWeight
        change (lam ia * (if ia = ia then p ib else if ia = ib then p ia else p ia) - lam ia * p ia) +
          (lam ib * (if ib = ia then p ib else if ib = ib then p ia else p ib) - lam ib * p ib) = _
        rw [if_pos (rfl : ia = ia), if_neg h_ne_idx.symm, if_pos (rfl : ib = ib)]
        dsimp [ia, ib]
        ring
      linarith
  have h_strict_order : ∀ (i : Q.V) (a b : Fin (v i)),
      lam ⟨i, b⟩ < lam ⟨i, a⟩ → w ⟨i, a⟩ < w ⟨i, b⟩ := by
    intro i a b hlt
    have h_pair := h_swap_ineq i a b
    have hp_le : p ⟨i, a⟩ ≤ p ⟨i, b⟩ := by
      by_contra hnot
      have hneg : (lam ⟨i, a⟩ - lam ⟨i, b⟩) * (p ⟨i, b⟩ - p ⟨i, a⟩) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
    have hmu_lt : mu (-lam ⟨i, a⟩) i < mu (-lam ⟨i, b⟩) i :=
      hmu.strictMono_coord i (by linarith)
    have hwa : w ⟨i, a⟩ = orientationShift Q v i + mu (-lam ⟨i, a⟩) i + p ⟨i, a⟩ := by
      dsimp [p, cocharSlopePoint]; ring
    have hwb : w ⟨i, b⟩ = orientationShift Q v i + mu (-lam ⟨i, b⟩) i + p ⟨i, b⟩ := by
      dsimp [p, cocharSlopePoint]; ring
    linarith
  -- [PDA Step 2] Deduce both dominance ↔ antidominance implications
  refine ⟨?_, ?_⟩
  · intro hDom i a b hab
    have hw_le : w ⟨i, a⟩ ≤ w ⟨i, b⟩ := hDom i a b hab
    by_contra hnot
    have hlt : lam ⟨i, a⟩ < lam ⟨i, b⟩ := lt_of_not_ge hnot
    have hw_gt : w ⟨i, b⟩ < w ⟨i, a⟩ := h_strict_order i b a hlt
    linarith
  · intro hAnti hLevi i a b hab
    have hlam_ge : lam ⟨i, b⟩ ≤ lam ⟨i, a⟩ := hAnti i a b hab
    rcases lt_or_eq_of_le hlam_ge with hlt | heq
    · exact le_of_lt (h_strict_order i a b hlt)
    · exact hLevi i a b hab heq.symm

/-- Proof of Paper Lemma 4.9 (`lem:finite-sublevel`, L1960–L1969). -/
theorem lem_4_9 : Lem_4_9_Spec := by
  have h_4_7 : Lem_4_7_Spec := lem_4_7
  intro Q v mu hmu PD B hB
  -- [PDA Step 1] Bound p ∈ P^D and -λ_{ia} on the energy sublevel E(λ) ≤ B
  have h_p_bound : ∀ idx : GaugeIndex Q v,
      ∃ Rp : ℝ, 0 ≤ Rp ∧ ∀ p ∈ PD.carrier, |p idx| ≤ Rp := by
    intro idx
    have h_cont : ContinuousOn (fun p : RealWeight Q v => |p idx|) PD.carrier :=
      (continuous_abs.comp (continuous_apply idx)).continuousOn
    rcases PD.isCompact.exists_isMaxOn PD.nonempty h_cont with ⟨pMax, hpMax_mem, hpMax⟩
    exact ⟨|pMax idx|, abs_nonneg _, isMaxOn_iff.mp hpMax⟩
  choose Rp hRp_nonneg hRp using h_p_bound
  have h_t_bound : ∀ i : Q.V,
      ∃ Mmu : ℝ, 0 ≤ Mmu ∧ ∀ t : ℝ, cattyCoordEnergy mu i t ≤ B → |mu t i| ≤ Mmu := by
    intro i
    have h_top : ∀ᶠ t in Filter.atTop, mu 1 i + cattyCoordEnergy mu i 1 + B + 1 ≤ mu t i :=
      (hmu.tendsto_atTop i).eventually (Filter.eventually_ge_atTop _)
    have h_bot : ∀ᶠ t in Filter.atBot, mu t i ≤ mu (-1) i - cattyCoordEnergy mu i (-1) - B - 1 :=
      (hmu.tendsto_atBot i).eventually (Filter.eventually_le_atBot _)
    rcases Filter.eventually_atTop.mp h_top with ⟨Tpos, hTpos⟩
    rcases Filter.eventually_atBot.mp h_bot with ⟨Tneg, hTneg⟩
    let T1 : ℝ := max 1 Tpos
    let T2 : ℝ := min (-1) Tneg
    let Mmu : ℝ := max |mu T1 i| |mu T2 i|
    refine ⟨Mmu, by positivity, ?_⟩
    intro t htB
    have h_le_T1 : t ≤ T1 := by
      by_contra hgt
      have ht_gt : T1 < t := lt_of_not_ge hgt
      have h_ge_Tpos : Tpos ≤ t := le_trans (le_max_right 1 Tpos) (le_of_lt ht_gt)
      have h_mu_big := hTpos t h_ge_Tpos
      have hsp := (cattyCoordEnergy_supporting_plane hmu i 1 t).1
      have hE1_nonneg := (cattyCoordEnergy_supporting_plane hmu i 0 1).2.2.2
      linarith
    have h_ge_T2 : T2 ≤ t := by
      by_contra hlt
      have ht_lt : t < T2 := lt_of_not_ge hlt
      have h_le_Tneg : t ≤ Tneg := le_trans (le_of_lt ht_lt) (min_le_right (-1) Tneg)
      have h_mu_small := hTneg t h_le_Tneg
      have hsp := (cattyCoordEnergy_supporting_plane hmu i (-1) t).1
      have hEm1_nonneg := (cattyCoordEnergy_supporting_plane hmu i 0 (-1)).2.2.2
      linarith
    have h_mu_low : mu T2 i ≤ mu t i := (hmu.strictMono_coord i).monotone h_ge_T2
    have h_mu_high : mu t i ≤ mu T1 i := (hmu.strictMono_coord i).monotone h_le_T1
    rw [abs_le]
    have hA : -Mmu ≤ -|mu T2 i| := neg_le_neg (le_max_right _ _)
    have hC : |mu T1 i| ≤ Mmu := le_max_left _ _
    exact ⟨by linarith [neg_abs_le (mu T2 i)], by linarith [le_abs_self (mu T1 i)]⟩
  choose Mmu hMmu_nonneg hMmu using h_t_bound
  -- [PDA Step 2] Inject active energy-≤-B cell labels into a finite lattice box via Lemma 4.7 uniqueness
  let boxBound (idx : GaugeIndex Q v) : ℤ :=
    ⌈|orientationShift Q v idx.1| + Mmu idx.1 + Rp idx⌉
  let latticeBox : Finset (WeightLattice Q v) :=
    Fintype.piFinset fun idx : GaugeIndex Q v => Finset.Icc (-boxBound idx) (boxBound idx)
  let labelOf (w : WeightLattice Q v) : RealCochar Q v :=
    Classical.choose ((h_4_7 Q v mu hmu).2 PD (intToRealWeight w)).exists
  have h_sub :
      {lam : RealCochar Q v |
        cocharEnergy Q mu lam ≤ B ∧
        ∃ w : WeightLattice Q v, InCattyCell Q mu PD.carrier lam (intToRealWeight w)} ⊆
      (latticeBox.image labelOf : Set (RealCochar Q v)) := by
    rintro lam ⟨hEB, w, hwCell⟩
    have hw_in_box : w ∈ latticeBox := by
      rw [Fintype.mem_piFinset]
      intro idx
      rw [Finset.mem_Icc]
      have h_coord_E : cattyCoordEnergy mu idx.1 (-lam idx) ≤ B := by
        have h_le_sum :
            cattyCoordEnergy mu idx.1 (-lam idx) ≤ cocharEnergy Q mu lam :=
          Finset.single_le_sum
            (f := fun j : GaugeIndex Q v => cattyCoordEnergy mu j.1 (-lam j))
            (fun j _ => (cattyCoordEnergy_supporting_plane hmu j.1 0 (-lam j)).2.2.2)
            (Finset.mem_univ idx)
        linarith
      have h_mu_abs : |mu (-lam idx) idx.1| ≤ Mmu idx.1 := hMmu idx.1 (-lam idx) h_coord_E
      have h_p_abs :
          |intToRealWeight w idx - orientationShift Q v idx.1 - cocharSlopePoint Q mu lam idx| ≤
            Rp idx :=
        hRp idx _ hwCell.1
      have h_w_abs :
          |(w idx : ℝ)| ≤ |orientationShift Q v idx.1| + Mmu idx.1 + Rp idx := by
        dsimp [intToRealWeight, cocharSlopePoint] at h_p_abs
        have h_tri :
            |(w idx : ℝ)| ≤
              |(w idx : ℝ) - orientationShift Q v idx.1 - mu (-lam idx) idx.1| +
              |orientationShift Q v idx.1| + |mu (-lam idx) idx.1| := by
          have h_tri_aux : ∀ x y : ℝ, |x + y| ≤ |x| + |y| := fun x y =>
            abs_le.mpr ⟨by linarith [neg_abs_le x, neg_abs_le y],
                        by linarith [le_abs_self x, le_abs_self y]⟩
          have h1 := h_tri_aux
            ((w idx : ℝ) - orientationShift Q v idx.1 - mu (-lam idx) idx.1)
            (orientationShift Q v idx.1 + mu (-lam idx) idx.1)
          have h2 := h_tri_aux (orientationShift Q v idx.1) (mu (-lam idx) idx.1)
          have h_eq :
              ((w idx : ℝ) - orientationShift Q v idx.1 - mu (-lam idx) idx.1) +
              (orientationShift Q v idx.1 + mu (-lam idx) idx.1) = (w idx : ℝ) := by ring
          rw [h_eq] at h1
          linarith
        linarith
      have h_le_ceil :
          |orientationShift Q v idx.1| + Mmu idx.1 + Rp idx ≤ (boxBound idx : ℝ) :=
        Int.le_ceil _
      have h_cast_abs : |(w idx : ℝ)| ≤ (boxBound idx : ℝ) := le_trans h_w_abs h_le_ceil
      rw [abs_le] at h_cast_abs
      have hL : (-boxBound idx : ℤ) ≤ w idx := by
        exact_mod_cast h_cast_abs.1
      have hR : w idx ≤ boxBound idx := by
        exact_mod_cast h_cast_abs.2
      exact ⟨hL, hR⟩
    have h_choose_spec :
        InCattyCell Q mu PD.carrier (labelOf w) (intToRealWeight w) :=
      Classical.choose_spec ((h_4_7 Q v mu hmu).2 PD (intToRealWeight w)).exists
    have h_eq : labelOf w = lam :=
      ((h_4_7 Q v mu hmu).2 PD (intToRealWeight w)).unique h_choose_spec hwCell
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w, hw_in_box, h_eq⟩)
  exact (Finset.finite_toSet (latticeBox.image labelOf)).subset h_sub

/-- Proof of Paper Lemma 4.10 (`lem:comb-bound`, L1971–L2006). -/
theorem lem_4_10 : Lem_4_10_Spec := by
  have _h_4_7 : Lem_4_7_Spec := lem_4_7
  intro Q v mu hmu
  -- [PDA Step 1] Weyl invariance of cocharEnergy and strict supporting-plane inequality (eq. 33)
  have h_weyl_energy : ∀ (lam : RealCochar Q v) (sigma : VertexWeylPerm Q v),
      cocharEnergy Q mu (weylActWeight sigma lam) = cocharEnergy Q mu lam := by
    intro lam sigma
    unfold cocharEnergy weylActWeight
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp (sigma i) (fun a => cattyCoordEnergy mu i (-lam ⟨i, (sigma i).symm a⟩))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(sigma i).symm_apply_apply a]
  have h_supp_plane :
      ∀ (lam lam' : RealCochar Q v) (sigma : VertexWeylPerm Q v),
        cocharEnergy Q mu lam' - cocharEnergy Q mu lam ≤
          weightPairing lam'
            (fun idx => weylActWeight sigma (cocharSlopePoint Q mu lam) idx -
              cocharSlopePoint Q mu lam' idx) ∧
        (weightPairing lam'
            (fun idx => weylActWeight sigma (cocharSlopePoint Q mu lam) idx -
              cocharSlopePoint Q mu lam' idx) =
          cocharEnergy Q mu lam' - cocharEnergy Q mu lam ↔
          weylActWeight sigma lam = lam') := by
    intro lam lam' sigma
    let term (idx : GaugeIndex Q v) : ℝ :=
      (cattyCoordEnergy mu idx.1 (-(weylActWeight sigma lam idx)) -
        cattyCoordEnergy mu idx.1 (-lam' idx)) -
      (-lam' idx) * (mu (-(weylActWeight sigma lam idx)) idx.1 - mu (-lam' idx) idx.1)
    have h_term_nonneg : ∀ idx : GaugeIndex Q v, 0 ≤ term idx :=
      fun idx => (cattyCoordEnergy_supporting_plane hmu idx.1 (-lam' idx) (-(weylActWeight sigma lam idx))).1
    have h_term_pos : ∀ idx : GaugeIndex Q v,
        weylActWeight sigma lam idx ≠ lam' idx → 0 < term idx := by
      intro idx hne
      refine (cattyCoordEnergy_supporting_plane hmu idx.1 (-lam' idx)
        (-(weylActWeight sigma lam idx))).2.1 ?_
      intro hEq
      exact hne (by linarith)
    have h_sum_term :
        (∑ idx : GaugeIndex Q v, term idx) =
          weightPairing lam'
            (fun idx => weylActWeight sigma (cocharSlopePoint Q mu lam) idx -
              cocharSlopePoint Q mu lam' idx) -
          (cocharEnergy Q mu lam' - cocharEnergy Q mu lam) := by
      rw [← h_weyl_energy lam sigma]
      unfold cocharEnergy weightPairing cocharSlopePoint weylActWeight
      dsimp [term]
      calc
        (∑ idx : GaugeIndex Q v,
            (cattyCoordEnergy mu idx.1 (-lam ⟨idx.1, (sigma idx.1).symm idx.2⟩) -
             cattyCoordEnergy mu idx.1 (-lam' idx) -
             -lam' idx * (mu (-lam ⟨idx.1, (sigma idx.1).symm idx.2⟩) idx.1 - mu (-lam' idx) idx.1)))
            = (∑ idx : GaugeIndex Q v,
                lam' idx * (mu (-lam ⟨idx.1, (sigma idx.1).symm idx.2⟩) idx.1 - mu (-lam' idx) idx.1)) -
              ((∑ idx : GaugeIndex Q v, cattyCoordEnergy mu idx.1 (-lam' idx)) -
               (∑ idx : GaugeIndex Q v, cattyCoordEnergy mu idx.1 (-lam ⟨idx.1, (sigma idx.1).symm idx.2⟩))) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun idx _ => by ring
        _ = _ := rfl
    have h_sum_nonneg : 0 ≤ ∑ idx : GaugeIndex Q v, term idx :=
      Finset.sum_nonneg fun idx _ => h_term_nonneg idx
    refine ⟨by linarith, ?_⟩
    constructor
    · intro hEq
      have hZero : (∑ idx : GaugeIndex Q v, term idx) = 0 := by linarith
      have hAll0 := (Finset.sum_eq_zero_iff_of_nonneg (fun idx _ => h_term_nonneg idx)).mp hZero
      ext idx
      by_contra hne
      have hp := h_term_pos idx hne
      have h0 := hAll0 idx (Finset.mem_univ idx)
      linarith
    · intro hSame
      have hZero : (∑ idx : GaugeIndex Q v, term idx) = 0 := by
        refine Finset.sum_eq_zero fun idx _ => ?_
        have hIdx : weylActWeight sigma lam idx = lam' idx := congrFun hSame idx
        dsimp [term]
        rw [hIdx]
        ring
      linarith
  -- [PDA Step 2] Full Koszul-Bott combinatorial weight bound (eq. 34, L1978–2005)
  have h_comb :
      ∀ (PD PV : CompactConvexWeylPolytope Q v)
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
              (weylActWeight sigma (fun x => w x - vJ x + rho x) idx - rho idx) - w' idx) := by
    intro PD PV rho lam lam' w w' vJ minPV sigma _hw _hw' h_in_PV h_minPV h_orth
    let hVec : RealWeight Q v := fun idx =>
      (w idx - orientationShift Q v idx.1 - cocharSlopePoint Q mu lam idx) - vJ idx + rho idx
    have h_sig_in_PV : weylActWeight sigma hVec ∈ PV.carrier :=
      PV.weyl_inv sigma hVec h_in_PV
    have h_min_ineq : weightPairing lam' minPV ≤ weightPairing lam' (weylActWeight sigma hVec) :=
      h_minPV.2 _ h_sig_in_PV
    have h_algebra :
        weightPairing lam'
          (fun idx =>
            (weylActWeight sigma (fun x => w x - vJ x + rho x) idx - rho idx) - w' idx) =
        weightPairing lam'
          (fun idx => weylActWeight sigma (cocharSlopePoint Q mu lam) idx -
            cocharSlopePoint Q mu lam' idx) +
        (weightPairing lam' (weylActWeight sigma hVec) - weightPairing lam' minPV) +
        weightPairing lam'
          (fun idx =>
            minPV idx - rho idx -
            (w' idx - orientationShift Q v idx.1 - cocharSlopePoint Q mu lam' idx)) := by
      unfold weightPairing weylActWeight
      dsimp [hVec]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => by ring
    have h_first :
        weightPairing lam'
          (fun idx => weylActWeight sigma (cocharSlopePoint Q mu lam) idx -
            cocharSlopePoint Q mu lam' idx) ≤
        weightPairing lam'
          (fun idx =>
            (weylActWeight sigma (fun x => w x - vJ x + rho x) idx - rho idx) - w' idx) := by
      linarith [h_algebra, h_min_ineq, h_orth]
    have h_second := le_trans (h_supp_plane lam lam' sigma).1 h_first
    exact ⟨h_first, h_second⟩
  exact ⟨h_supp_plane, h_comb⟩

/-- Proof of Paper Proposition 4.11 (`prop:smooth-sod`, L2037–L2114). -/
theorem prop_4_11 : Prop_4_11_Spec := by
  have h_4_7 : Lem_4_7_Spec := lem_4_7
  have h_4_8 : Lem_4_8_Spec := lem_4_8
  have _h_4_9 : Lem_4_9_Spec := lem_4_9
  have h_4_10 : Lem_4_10_Spec := lem_4_10
  intro Q pkg hPT v mu hmu
  -- [PDA Step 1] Disjointness of W_v-orbits of distinct antidominant cocharacters
  have h_orbit_sep :
      ∀ (lam lam' : RealCochar Q v),
        IsAntidominant lam → IsAntidominant lam' → lam ≠ lam' →
        ∀ sigma : VertexWeylPerm Q v, weylActWeight sigma lam ≠ lam' := by
    intro lam lam' hAnti hAnti' hNe sigma hEq
    apply hNe
    ext ⟨i, k⟩
    by_contra hDiff
    have h_not_lt : ∀ (f g : Fin (v i) → ℝ),
        (∀ a b : Fin (v i), a ≤ b → f b ≤ f a) →
        (∀ a b : Fin (v i), a ≤ b → g b ≤ g a) →
        (∃ pi : Equiv.Perm (Fin (v i)), ∀ a : Fin (v i), f (pi a) = g a) →
        ¬ (f k < g k) := by
      intro f g hf hg ⟨pi, hpi⟩ hlt
      let c : ℝ := g k
      let Sf : Finset (Fin (v i)) := Finset.univ.filter fun a => c ≤ f a
      let Sg : Finset (Fin (v i)) := Finset.univ.filter fun a => c ≤ g a
      have h_card_eq : Sg.card = Sf.card := by
        refine Finset.card_bij (fun a _ => pi a) ?_ ?_ ?_
        · intro a ha
          simp only [Sg, Sf, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          rw [hpi a]
          exact ha
        · intro a1 _ a2 _ h12
          exact pi.injective h12
        · intro b hb
          refine ⟨pi.symm b, ?_, pi.apply_symm_apply b⟩
          simp only [Sg, Sf, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          rw [← hpi (pi.symm b), pi.apply_symm_apply b]
          exact hb
      let lowSet : Finset (Fin (v i)) := Finset.univ.filter fun a => a ≤ k
      let strictLowSet : Finset (Fin (v i)) := Finset.univ.filter fun a => a < k
      have h_low_sub_Sg : lowSet ⊆ Sg := by
        intro a ha
        simp only [lowSet, Sg, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact hg a k ha
      have h_Sf_sub_strict : Sf ⊆ strictLowSet := by
        intro a ha
        simp only [Sf, strictLowSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        by_contra hnot
        have hka : k ≤ a := not_lt.mp hnot
        have hfa : f a ≤ f k := hf k a hka
        linarith
      have h_strict_ssub : strictLowSet ⊂ lowSet := by
        rw [Finset.ssubset_def]
        refine ⟨?_, ?_⟩
        · intro a ha
          simp only [strictLowSet, lowSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          exact le_of_lt ha
        · intro hrev
          have hk_in : k ∈ lowSet := by simp [lowSet]
          have hk_bad : k ∈ strictLowSet := hrev hk_in
          simp [strictLowSet] at hk_bad
      have h1 := Finset.card_le_card h_low_sub_Sg
      have h2 := Finset.card_le_card h_Sf_sub_strict
      have h3 := Finset.card_lt_card h_strict_ssub
      omega
    have hPerm1 : ∃ pi : Equiv.Perm (Fin (v i)),
        ∀ a : Fin (v i), lam ⟨i, pi a⟩ = lam' ⟨i, a⟩ :=
      ⟨(sigma i).symm, fun a => congrFun hEq ⟨i, a⟩⟩
    have hPerm2 : ∃ pi : Equiv.Perm (Fin (v i)),
        ∀ a : Fin (v i), lam' ⟨i, pi a⟩ = lam ⟨i, a⟩ :=
      ⟨sigma i, fun a => by
        have h := (congrFun hEq ⟨i, sigma i a⟩).symm
        simpa [weylActWeight] using h⟩
    rcases lt_or_gt_of_ne hDiff with hlt | hgt
    · exact h_not_lt (fun a => lam ⟨i, a⟩) (fun a => lam' ⟨i, a⟩)
        (hAnti i) (hAnti' i) hPerm1 hlt
    · exact h_not_lt (fun a => lam' ⟨i, a⟩) (fun a => lam ⟨i, a⟩)
        (hAnti' i) (hAnti i) hPerm2 hgt
  -- [PDA Step 2] Semiorthogonality & equal-energy mutual orthogonality via Lemma 4.10 + BWB vanishing
  have h_orth :
      ∀ (PD PV : CompactConvexWeylPolytope Q v) (rho : RealWeight Q v)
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
              (weylActWeight sigma (fun x => w x - vJ x + rho x) idx - rho idx) - w' idx) ≠ 0 := by
    intro PD PV rho lam lam' w w' vJ minPV sigma hA hA' hNe hE hw hw' hPV hMin hZero
    have h_sep : weylActWeight sigma lam ≠ lam' := h_orbit_sep lam lam' hA hA' hNe sigma
    have h_sp := (h_4_10 Q v mu hmu).1 lam lam' sigma
    have h_cb := (h_4_10 Q v mu hmu).2 PD PV rho lam lam' w w' vJ minPV sigma hw hw' hPV hMin hZero
    have h_strict_sp :
        cocharEnergy Q mu lam' - cocharEnergy Q mu lam <
          weightPairing lam'
            (fun idx => weylActWeight sigma (cocharSlopePoint Q mu lam) idx -
              cocharSlopePoint Q mu lam' idx) :=
      lt_of_le_of_ne h_sp.1 fun hEq => h_sep (h_sp.2.mp hEq.symm)
    have h_pos :
        0 < weightPairing lam'
              (fun idx =>
                (weylActWeight sigma (fun x => w x - vJ x + rho x) idx - rho idx) - w' idx) := by
      linarith [hE, h_strict_sp, h_cb.1]
    exact ⟨h_pos, hPT.borel_weil_bott_adjunction_vanish _ h_pos⟩
  -- [PDA Step 3] Full faithfulness on self-components (J ≠ ∅ positivity)
  have h_ff :
      ∀ (lam : RealCochar Q v) (w w' vJ rho : RealWeight Q v) (sigma : VertexWeylPerm Q v),
        weylActWeight sigma lam = lam →
        weightPairing lam (fun idx => w idx - w' idx) = 0 →
        weightPairing lam (fun idx => weylActWeight sigma rho idx - rho idx) = 0 →
        weightPairing lam vJ < 0 →
        0 < weightPairing lam
              (fun idx =>
                (weylActWeight sigma (fun x => w x - vJ x + rho x) idx - rho idx) - w' idx) := by
    intro lam w w' vJ rho sigma hFix hww' hRho hvJ
    have h_weyl_pair : ∀ u : RealWeight Q v,
        weightPairing lam (weylActWeight sigma u) = weightPairing lam u := by
      intro u
      calc
        weightPairing lam (weylActWeight sigma u)
            = ∑ i : Q.V, ∑ a : Fin (v i), lam ⟨i, a⟩ * u ⟨i, (sigma i).symm a⟩ := by
          unfold weightPairing weylActWeight
          rw [Fintype.sum_sigma]
        _ = ∑ i : Q.V, ∑ b : Fin (v i), lam ⟨i, sigma i b⟩ * u ⟨i, b⟩ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Equiv.sum_comp (sigma i) (fun a => lam ⟨i, a⟩ * u ⟨i, (sigma i).symm a⟩)]
          refine Finset.sum_congr rfl fun b _ => by rw [(sigma i).symm_apply_apply b]
        _ = weightPairing lam u := by
          unfold weightPairing
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
          have h_at := congrFun hFix ⟨i, sigma i b⟩
          dsimp [weylActWeight] at h_at
          rw [(sigma i).symm_apply_apply b] at h_at
          rw [← h_at]
    have h_expand :
        weightPairing lam
          (fun idx =>
            (weylActWeight sigma (fun x => w x - vJ x + rho x) idx - rho idx) - w' idx) =
        weightPairing lam (weylActWeight sigma w) -
        weightPairing lam (weylActWeight sigma vJ) +
        weightPairing lam (fun idx => weylActWeight sigma rho idx - rho idx) -
        weightPairing lam w' := by
      unfold weightPairing weylActWeight
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => by ring
    have h_w_sub : weightPairing lam w - weightPairing lam w' = 0 := by
      have h1 : weightPairing lam (fun idx => w idx - w' idx) =
          weightPairing lam w - weightPairing lam w' := by
        unfold weightPairing
        simp only [mul_sub, Finset.sum_sub_distrib]
      linarith
    rw [h_expand, h_weyl_pair w, h_weyl_pair vJ, hRho]
    linarith
  -- [PDA Step 4] Strict energy drop and unique antidominant cell label for surviving Bott terms
  have h_gen :
      ∀ (PD : CompactConvexWeylPolytope Q v) (lam : RealCochar Q v) (wz : WeightLattice Q v),
        0 ≤ cocharEnergy Q mu lam →
        IsDominantWeight (intToRealWeight wz) →
        (∀ lam_z : RealCochar Q v,
          InCattyCell Q mu PD.carrier lam_z (intToRealWeight wz) →
          cocharEnergy Q mu lam_z < cocharEnergy Q mu lam) →
        ∃! lam_z : RealCochar Q v,
          InCattyCell Q mu PD.carrier lam_z (intToRealWeight wz) ∧
          IsAntidominant lam_z ∧
          cocharEnergy Q mu lam_z < cocharEnergy Q mu lam := by
    intro PD lam wz _hE0 hDom hDrop
    rcases (h_4_7 Q v mu hmu).2 PD (intToRealWeight wz) with ⟨lam_z, hCell_z, hUniq_z⟩
    have hAnti_z : IsAntidominant lam_z :=
      (h_4_8 Q v mu hmu PD lam_z (intToRealWeight wz) hCell_z).1 hDom
    refine ⟨lam_z, ⟨hCell_z, hAnti_z, hDrop lam_z hCell_z⟩, ?_⟩
    rintro lam' ⟨hCell', _, _⟩
    exact hUniq_z lam' hCell'
  exact ⟨h_orbit_sep, h_orth, h_ff, h_gen⟩

/-- Proof of Paper Theorem 4.12 (`thm:cat-slope`, L2126–L2206). -/
theorem thm_4_12 : Thm_4_12_Spec := by
  have _h_2_4 : Lem_2_4_Spec := lem_2_4
  have _h_4_11 : Prop_4_11_Spec := prop_4_11
  intro Q _pkg _hKoszul _hPT mu hmu
  -- [PDA Step 1] Multi-step determinant shift cancellation θ̂_l - ξ_l^+ = -δ(v - v_l) (eqs. 39–41)
  have h_shift :
      ∀ (k : ℕ) (vs : Fin k → DimVec Q) (ts : Fin k → ℝ) (l : Fin k) (i : Q.V),
        (ordKoszulShift Q vs l i - allPairsDetTwist Q vs l i =
          -(1 / (2 : ℝ)) *
            (adjOp Q (fun j => prefixBlockSum vs l j + suffixBlockSum vs l j) i -
             adjTransposeOp Q (fun j => prefixBlockSum vs l j + suffixBlockSum vs l j) i)) ∧
        ((orientationShift Q (fun j => ∑ r : Fin k, vs r j) i +
            mu (ts l) i + ordKoszulShift Q vs l i) -
          allPairsDetTwist Q vs l i =
          mu (ts l) i + orientationShift Q (vs l) i) := by
    intro k vs ts l i
    have h_diff_eq :
        ordKoszulShift Q vs l i - allPairsDetTwist Q vs l i =
          -(1 / (2 : ℝ)) *
            (adjOp Q (fun j => prefixBlockSum vs l j + suffixBlockSum vs l j) i -
             adjTransposeOp Q (fun j => prefixBlockSum vs l j + suffixBlockSum vs l j) i) := by
      unfold ordKoszulShift allPairsDetTwist adjOp adjTransposeOp
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    have h_part_sum : ∀ j : Q.V,
        (prefixBlockSum vs l j + suffixBlockSum vs l j) + (vs l j : ℝ) =
          ((∑ r : Fin k, vs r j : ℕ) : ℝ) := by
      intro j
      push_cast
      unfold prefixBlockSum suffixBlockSum
      have h_each : ∀ r : Fin k,
          (vs r j : ℝ) =
            (if r < l then (vs r j : ℝ) else 0) +
            (if l < r then (vs r j : ℝ) else 0) +
            (if r = l then (vs r j : ℝ) else 0) := by
        intro r
        rcases lt_trichotomy r l with hlt | rfl | hgt
        · have h1 : ¬ (l < r) := not_lt.mpr (le_of_lt hlt)
          have h2 : r ≠ l := ne_of_lt hlt
          simp [hlt, h1, h2]
        · simp
        · have h1 : ¬ (r < l) := not_lt.mpr (le_of_lt hgt)
          have h2 : r ≠ l := ne_of_gt hgt
          simp [hgt, h1, h2]
      calc
        (∑ r ∈ Finset.univ.filter (· < l), (vs r j : ℝ)) +
          (∑ r ∈ Finset.univ.filter (l < ·), (vs r j : ℝ)) + (vs l j : ℝ)
            = (∑ r : Fin k, if r < l then (vs r j : ℝ) else 0) +
              (∑ r : Fin k, if l < r then (vs r j : ℝ) else 0) +
              (∑ r : Fin k, if r = l then (vs r j : ℝ) else 0) := by
          rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_ite_eq']
          simp
        _ = ∑ r : Fin k, (vs r j : ℝ) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ => (h_each r).symm
    have h_centre :
        (orientationShift Q (fun j => ∑ r : Fin k, vs r j) i +
            mu (ts l) i + ordKoszulShift Q vs l i) -
          allPairsDetTwist Q vs l i =
          mu (ts l) i + orientationShift Q (vs l) i := by
      have h_step :
          (orientationShift Q (fun j => ∑ r : Fin k, vs r j) i +
              mu (ts l) i + ordKoszulShift Q vs l i) -
            allPairsDetTwist Q vs l i =
          mu (ts l) i + orientationShift Q (fun j => ∑ r : Fin k, vs r j) i +
            (ordKoszulShift Q vs l i - allPairsDetTwist Q vs l i) := by ring
      rw [h_step, h_diff_eq]
      unfold orientationShift adjOp adjTransposeOp
      simp_rw [← h_part_sum]
      simp only [← Finset.sum_sub_distrib]
      have h_lin :
          (∑ j : Q.V,
              ((Q.adjCount i j : ℝ) - (Q.adjCount j i : ℝ)) *
                (prefixBlockSum vs l j + suffixBlockSum vs l j + (vs l j : ℝ))) -
          (∑ j : Q.V,
              ((Q.adjCount i j : ℝ) * (prefixBlockSum vs l j + suffixBlockSum vs l j) -
               (Q.adjCount j i : ℝ) * (prefixBlockSum vs l j + suffixBlockSum vs l j))) =
          ∑ j : Q.V, ((Q.adjCount i j : ℝ) - (Q.adjCount j i : ℝ)) * (vs l j : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    exact ⟨h_diff_eq, h_centre⟩
  -- [PDA Step 2] Block cocharacter energy identity and non-negativity of cattyCornerEnergy
  have h_block_energy :
      ∀ (w : DimVec Q) (t : ℝ),
        cocharEnergy Q mu (v := w) (fun _ => -t) = cattyCornerBlockEnergy Q mu w t ∧
        0 ≤ cattyCornerBlockEnergy Q mu w t := by
    intro w t
    have h_eq : cocharEnergy Q mu (v := w) (fun _ => -t) = cattyCornerBlockEnergy Q mu w t := by
      unfold cocharEnergy cattyCornerBlockEnergy cattyCoordEnergy
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
      ring
    have h_nn : 0 ≤ cattyCornerBlockEnergy Q mu w t := by
      unfold cattyCornerBlockEnergy
      refine Finset.sum_nonneg fun i _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _)
        (cattyCoordEnergy_supporting_plane hmu i 0 t).2.2.2
    exact ⟨h_eq, h_nn⟩
  have h_tot_energy :
      ∀ (k : ℕ) (vs : Fin k → DimVec Q) (ts : Fin k → ℝ),
        0 ≤ cattyCornerEnergy Q mu vs ts := by
    intro k vs ts
    unfold cattyCornerEnergy
    exact Finset.sum_nonneg fun j _ => (h_block_energy (vs j) (ts j)).2
  -- [PDA Step 3] Unique central-degree parameter t ∈ ℝ solving w · μ(t) = d ∈ ℤ for nonzero w
  have h_unique_t :
      ∀ (w : DimVec Q), (∃ i : Q.V, 0 < w i) →
        ∀ d : ℤ, ∃! t : ℝ, dotI w.toReal (mu t) = (d : ℝ) := by
    rintro w ⟨i0, hi0⟩ d
    let gFn : ℝ → ℝ := fun t => dotI w.toReal (mu t)
    have hg_strict : StrictMono gFn := by
      intro t1 t2 ht
      dsimp [gFn, dotI, DimVec.toReal]
      have h_le : ∀ i ∈ (Finset.univ : Finset Q.V),
          (w i : ℝ) * mu t1 i ≤ (w i : ℝ) * mu t2 i :=
        fun i _ => mul_le_mul_of_nonneg_left
          (le_of_lt (hmu.strictMono_coord i ht)) (Nat.cast_nonneg _)
      have h_lt : (w i0 : ℝ) * mu t1 i0 < (w i0 : ℝ) * mu t2 i0 :=
        mul_lt_mul_of_pos_left (hmu.strictMono_coord i0 ht) (Nat.cast_pos.mpr hi0)
      exact Finset.sum_lt_sum h_le ⟨i0, Finset.mem_univ i0, h_lt⟩
    have hg_cont : Continuous gFn := by
      refine finset_sum_continuous Finset.univ _ fun i _ => ?_
      exact continuous_const.mul (hmu.continuous_coord i)
    let restAt0 : ℝ := ∑ i ∈ Finset.univ.erase i0, (w i : ℝ) * mu 0 i
    have h_top : ∀ᶠ t in Filter.atTop, max 0 ((d : ℝ) - restAt0) ≤ mu t i0 :=
      (hmu.tendsto_atTop i0).eventually (Filter.eventually_ge_atTop _)
    have h_bot : ∀ᶠ t in Filter.atBot, mu t i0 ≤ min 0 ((d : ℝ) - restAt0) :=
      (hmu.tendsto_atBot i0).eventually (Filter.eventually_le_atBot _)
    rcases Filter.eventually_atTop.mp h_top with ⟨Ta, hTa⟩
    rcases Filter.eventually_atBot.mp h_bot with ⟨Tb, hTb⟩
    let U : ℝ := max 0 Ta
    let L : ℝ := min 0 Tb
    have hLU : L ≤ U := le_trans (min_le_left 0 Tb) (le_max_left 0 Ta)
    have h_wi0_ge1 : (1 : ℝ) ≤ (w i0 : ℝ) := by exact_mod_cast hi0
    have h_gU : (d : ℝ) ≤ gFn U := by
      dsimp [gFn, dotI, DimVec.toReal]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have h_rest_ge : restAt0 ≤ ∑ i ∈ Finset.univ.erase i0, (w i : ℝ) * mu U i := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left
          ((hmu.strictMono_coord i).monotone (le_max_left 0 Ta)) (Nat.cast_nonneg _)
      have h_muU_max : max 0 ((d : ℝ) - restAt0) ≤ mu U i0 := hTa U (le_max_right 0 Ta)
      have h_muU_nonneg : 0 ≤ mu U i0 := le_trans (le_max_left _ _) h_muU_max
      have h_muU_val : (d : ℝ) - restAt0 ≤ mu U i0 := le_trans (le_max_right _ _) h_muU_max
      have h_mul : mu U i0 ≤ (w i0 : ℝ) * mu U i0 := by nlinarith
      linarith
    have h_gL : gFn L ≤ (d : ℝ) := by
      dsimp [gFn, dotI, DimVec.toReal]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have h_rest_le : (∑ i ∈ Finset.univ.erase i0, (w i : ℝ) * mu L i) ≤ restAt0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left
          ((hmu.strictMono_coord i).monotone (min_le_left 0 Tb)) (Nat.cast_nonneg _)
      have h_muL_min : mu L i0 ≤ min 0 ((d : ℝ) - restAt0) := hTb L (min_le_right 0 Tb)
      have h_muL_nonpos : mu L i0 ≤ 0 := le_trans h_muL_min (min_le_left _ _)
      have h_muL_val : mu L i0 ≤ (d : ℝ) - restAt0 := le_trans h_muL_min (min_le_right _ _)
      have h_mul : (w i0 : ℝ) * mu L i0 ≤ mu L i0 := by nlinarith
      linarith
    have h_ivt : (d : ℝ) ∈ gFn '' Set.Icc L U :=
      intermediate_value_Icc hLU hg_cont.continuousOn ⟨h_gL, h_gU⟩
    rcases h_ivt with ⟨t0, _, ht0⟩
    refine ⟨t0, ht0, ?_⟩
    intro t1 ht1
    exact hg_strict.injective (ht1.trans ht0.symm)
  exact ⟨h_shift, h_block_energy, h_tot_energy, h_unique_t⟩

/-! ## §4.4–4.5 External Windows, Integral Factorization & Shuffle Bicharacter (`4.13`–`4.16`) -/

/-- Proof of Paper Lemma 4.13 (`lem:external-windows`, L2240–L2296). -/
theorem lem_4_13 : Lem_4_13_Spec := by
  have h_3_18 : Cor_3_18_Spec := cor_3_18
  have _h_4_3 : Prop_4_3_Spec := prop_4_3
  have _h_4_9 : Lem_4_9_Spec := lem_4_9
  have _h_4_12 : Thm_4_12_Spec := thm_4_12
  intro Q pkg hBGT hTho hLur hKoszul _hPT RGrp C IF_all m
  -- [PDA Step 1] Shifted line curve μ_m(s) = m + s 1 is catty-corner with quadratic energy (1/2)|w|t²
  have h_is_catty : IsCattyCornerCurve Q (shiftedLineCurve m) :=
    { continuous_coord := fun _ => continuous_const.add continuous_id
      strictMono_coord := fun _ _ _ hlt => by
        unfold shiftedLineCurve
        linarith
      tendsto_atTop := fun i => by
        rw [Filter.tendsto_atTop]
        intro b
        refine Filter.eventually_atTop.mpr ⟨b - m i, fun s hs => ?_⟩
        unfold shiftedLineCurve
        linarith
      tendsto_atBot := fun i => by
        rw [Filter.tendsto_atBot]
        intro b
        refine Filter.eventually_atBot.mpr ⟨b - m i, fun s hs => ?_⟩
        unfold shiftedLineCurve
        linarith }
  have h_quad_energy :
      ∀ (w : DimVec Q) (t : ℝ),
        cattyCornerBlockEnergy Q (shiftedLineCurve m) w t =
          (1 / (2 : ℝ)) * (w.totalDim : ℝ) * t ^ 2 := by
    intro w t
    have h_coord_int : ∀ i : Q.V,
        (∫ s in (0 : ℝ)..t, shiftedLineCurve m s i) = m i * t + (1 / (2 : ℝ)) * t ^ 2 := by
      intro i
      let prim : ℝ → ℝ := fun s => m i * s + (1 / (2 : ℝ)) * s ^ 2
      have h_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt prim (shiftedLineCurve m s i) s := by
        intro s _
        have d1 : HasDerivAt (fun x : ℝ => m i * x) (m i * 1) s :=
          (hasDerivAt_id s).const_mul (m i)
        have d2 : HasDerivAt (fun x : ℝ => (1 / (2 : ℝ)) * x ^ 2)
            ((1 / (2 : ℝ)) * ((2 : ℕ) * s ^ (2 - 1))) s :=
          (hasDerivAt_pow 2 s).const_mul (1 / (2 : ℝ))
        have dsum := d1.add d2
        have h_val : m i * 1 + (1 / (2 : ℝ)) * ((2 : ℕ) * s ^ (2 - 1)) =
            shiftedLineCurve m s i := by
          unfold shiftedLineCurve
          norm_num
          ring
        rw [h_val] at dsum
        exact dsum
      have h_int := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
        ((continuous_const.add continuous_id).intervalIntegrable 0 t)
      rw [h_int]
      dsimp [prim]
      ring
    unfold cattyCornerBlockEnergy DimVec.totalDim
    push_cast
    calc
      (∑ i : Q.V, (w i : ℝ) * (t * shiftedLineCurve m t i - ∫ s in (0 : ℝ)..t, shiftedLineCurve m s i))
          = ∑ i : Q.V, (w i : ℝ) * ((1 / (2 : ℝ)) * t ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h_coord_int i]
        unfold shiftedLineCurve
        ring
      _ = (1 / (2 : ℝ)) * (∑ i : Q.V, (w i : ℝ)) * t ^ 2 := by
        rw [← Finset.sum_mul]
        ring
  have h_zero_iff :
      ∀ (w : DimVec Q) (t : ℝ),
        0 < w.totalDim →
        (cattyCornerBlockEnergy Q (shiftedLineCurve m) w t = 0 ↔ t = 0) := by
    intro w t hw_pos
    rw [h_quad_energy w t]
    have hw_real_pos : (0 : ℝ) < (w.totalDim : ℝ) := Nat.cast_pos.mpr hw_pos
    constructor
    · intro h0
      have ht2 : t ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp ht2
    · intro rfl
      ring
  -- [PDA Step 2] Split zero-energy projection and zero-energy block restriction of R0-module isomorphisms
  have h_block_iso :
      ∀ (R0 C0 Cpos D0 Dpos : Type) [CommRing R0]
         [AddCommGroup C0] [Module R0 C0]
         [AddCommGroup Cpos] [Module R0 Cpos]
         [AddCommGroup D0] [Module R0 D0]
         [AddCommGroup Dpos] [Module R0 Dpos]
         (Phi : (C0 × Cpos) ≃ₗ[R0] (D0 × Dpos)),
        (∀ c0 : C0, (Phi (c0, 0)).2 = 0) →
        (∀ cp : Cpos, (Phi (0, cp)).1 = 0) →
        (Function.LeftInverse
          (LinearMap.fst R0 C0 Cpos) (LinearMap.inl R0 C0 Cpos)) ∧
        Nonempty (C0 ≃ₗ[R0] D0) := by
    intro R0 C0 Cpos D0 Dpos _ _ _ _ _ _ _ _ _ Phi hC0 hCpos
    have h_split : Function.LeftInverse (LinearMap.fst R0 C0 Cpos) (LinearMap.inl R0 C0 Cpos) :=
      fun _ => rfl
    let toD0 : C0 →ₗ[R0] D0 :=
      (LinearMap.fst R0 D0 Dpos).comp (Phi.toLinearMap.comp (LinearMap.inl R0 C0 Cpos))
    let fromD0 : D0 →ₗ[R0] C0 :=
      (LinearMap.fst R0 C0 Cpos).comp (Phi.symm.toLinearMap.comp (LinearMap.inl R0 D0 Dpos))
    have h_phi_decomp : ∀ (c0 : C0) (cp : Cpos),
        Phi (c0, cp) = ((Phi (c0, 0)).1, (Phi (0, cp)).2) := by
      intro c0 cp
      have h_sum : (c0, cp) = (c0, (0 : Cpos)) + ((0 : C0), cp) := by simp
      rw [h_sum, map_add]
      ext
      · simp [hCpos cp]
      · simp [hC0 c0]
    have h_left : ∀ c0 : C0, fromD0 (toD0 c0) = c0 := by
      intro c0
      change (Phi.symm ((Phi (c0, 0)).1, 0)).1 = c0
      have h_pair : ((Phi (c0, 0)).1, (0 : Dpos)) = Phi (c0, 0) := by
        ext
        · rfl
        · exact (hC0 c0).symm
      rw [h_pair, Phi.symm_apply_apply]
    have h_right : ∀ d0 : D0, toD0 (fromD0 d0) = d0 := by
      intro d0
      let pairC := Phi.symm (d0, 0)
      have h_apply : Phi pairC = (d0, 0) := Phi.apply_symm_apply (d0, 0)
      have h_split_pair : pairC = (pairC.1, pairC.2) := Prod.mk.eta.symm
      rw [h_split_pair, h_phi_decomp pairC.1 pairC.2] at h_apply
      change (Phi (pairC.1, 0)).1 = d0
      exact (Prod.mk.inj h_apply).1
    exact ⟨h_split, ⟨LinearEquiv.ofLinearMap toD0 fromD0
      (LinearMap.ext h_right) (LinearMap.ext h_left)⟩⟩
  -- [PDA Step 3] k-fold preprojective Künneth isomorphism via Corollary 3.18
  have h_kunneth : ∀ (k : ℕ) (vs : Fin k → DimVec Q), pkg.k0PreprojIso vs :=
    fun k vs => (h_3_18 Q pkg hBGT hTho hLur hKoszul RGrp C IF_all k vs).2
  exact ⟨⟨h_is_catty, h_quad_energy, h_zero_iff⟩, h_block_iso, h_kunneth⟩

/-- Proof of Paper Theorem 4.14 (`thm:int-fact`, L2300–L2327). -/
theorem thm_4_14 : Thm_4_14_Spec := by
  have h_4_3 : Prop_4_3_Spec := prop_4_3
  have _h_4_5 : Prop_4_5_Spec := prop_4_5
  have _h_4_9 : Lem_4_9_Spec := lem_4_9
  have h_4_12 : Thm_4_12_Spec := thm_4_12
  have h_4_13 : Lem_4_13_Spec := lem_4_13
  intro Q pkg hBGT hTho hLur hKoszul hPT RGrp C IF_all mu hmu
  -- [PDA Step 1] Curve-coupled slope window comparison, central-degree uniqueness & k-fold Künneth
  have h_win_comp :
      ∀ (t : ℝ) (w : DimVec Q) (chi : RealWeight Q w),
        Defn41SlopeWindow Q w (mu t) chi ↔
        Defn23QuasiBPSWindow Q w
          (vertexToRealWeight (fun i => mu t i + orientationShift Q w i)) chi :=
    fun t w chi => (h_4_3 Q w (mu t)).2.2 chi
  have h_uniq_param :
      ∀ (w : DimVec Q), (∃ i : Q.V, 0 < w i) →
        ∀ d : ℤ, ∃! t : ℝ, dotI w.toReal (mu t) = (d : ℝ) :=
    (h_4_12 Q pkg hKoszul hPT mu hmu).2.2.2
  have h_kfold : ∀ (k : ℕ) (vs : Fin k → DimVec Q), pkg.k0PreprojIso vs :=
    (h_4_13 Q pkg hBGT hTho hLur hKoszul hPT RGrp C IF_all (mu 0)).2.2
  -- [PDA Step 2] Degree-0 projection splitting of unit-insertion transition maps
  have h_unit_split :
      ∀ (M : Type) [AddCommGroup M] [Module pkg.RT M],
        Function.LeftInverse
          (LinearMap.snd pkg.RT pkg.RT M)
          (LinearMap.inr pkg.RT pkg.RT M) :=
    fun _ _ _ _ => rfl
  -- [PDA Step 3] Sublevel-injective & energy-exhaustive block multiplication isomorphism
  have h_mult_iso :
      ∀ (Idx BlockMod : Type) [DecidableEq Idx]
         [AddCommGroup BlockMod] [Module pkg.RT BlockMod]
         (energyOf : Idx → ℝ)
         (multMap : (Idx →₀ BlockMod) →ₗ[pkg.RT] pkg.TwistedHallAlg),
        (∀ (B : ℝ) (x : Idx →₀ BlockMod),
          (∀ i ∈ x.support, energyOf i ≤ B) → multMap x = 0 → x = 0) →
        (∀ a : pkg.TwistedHallAlg, ∃ (B : ℝ) (x : Idx →₀ BlockMod),
          0 ≤ B ∧ (∀ i ∈ x.support, energyOf i ≤ B) ∧ multMap x = a) →
        Nonempty ((Idx →₀ BlockMod) ≃ₗ[pkg.RT] pkg.TwistedHallAlg) := by
    intro Idx BlockMod _ _ _ energyOf multMap hSubInj hExh
    have hInj : Function.Injective multMap := by
      intro x1 x2 hEq
      let d := x1 - x2
      have hd_zero : multMap d = 0 := by
        dsimp [d]
        rw [map_sub, hEq, sub_self]
      by_cases hEmp : d.support.Nonempty
      · let B : ℝ := d.support.sup' hEmp energyOf
        have h_le : ∀ i ∈ d.support, energyOf i ≤ B :=
          fun i hi => Finset.le_sup' energyOf hi
        have hd0 : d = 0 := hSubInj B d h_le hd_zero
        exact sub_eq_zero.mp hd0
      · have hEmpty : d.support = ∅ := Finset.not_nonempty_iff_eq_empty.mp hEmp
        have hd0 : d = 0 := Finsupp.support_eq_empty.mp hEmpty
        exact sub_eq_zero.mp hd0
    have hSurj : Function.Surjective multMap := by
      intro a
      rcases hExh a with ⟨_B, x, _, _, hx⟩
      exact ⟨x, hx⟩
    exact ⟨LinearEquiv.ofBijective multMap ⟨hInj, hSurj⟩⟩
  exact ⟨⟨h_win_comp, h_uniq_param, h_kfold⟩, h_unit_split, h_mult_iso⟩

/-- Proof of Paper Lemma 4.15 (`lem:bicharacter`, L2341–L2379). -/
theorem lem_4_15 : Lem_4_15_Spec := by
  intro Q _pkg _hShuffle
  -- [PDA Step 1] Flag Euler factor identities (L2364–2366) over every CommRing R
  have h_flag_factors :
      ∀ (R : Type) [CommRing R] (q te x : Rˣ),
        (((1 : R) - (q : R) * (↑x⁻¹ : R)) * (-(↑x : R)) =
          (q : R) * ((1 : R) - (↑x : R) * (↑q⁻¹ : R))) ∧
        ((1 : R) - (te : R) * (x : R) =
          (te : R) * ((↑te⁻¹ : R) - (x : R))) ∧
        (((1 : R) - (q : R) * (x : R) * (↑te⁻¹ : R)) * (-(te : R) * (↑x⁻¹ : R)) =
          (q : R) * ((1 : R) - (te : R) * (↑q⁻¹ : R) * (↑x⁻¹ : R))) := by
    intro R _ q te x
    refine ⟨?_, ?_, ?_⟩
    · calc
        ((1 : R) - (q : R) * (↑x⁻¹ : R)) * (-(↑x : R))
            = (q : R) * ((↑x⁻¹ : R) * (↑x : R)) - (↑x : R) := by ring
        _ = (q : R) - (↑x : R) := by rw [Units.inv_mul, mul_one]
        _ = (q : R) - (↑x : R) * ((q : R) * (↑q⁻¹ : R)) := by rw [Units.mul_inv, mul_one]
        _ = (q : R) * ((1 : R) - (↑x : R) * (↑q⁻¹ : R)) := by ring
    · calc
        (1 : R) - (te : R) * (x : R)
            = (te : R) * (↑te⁻¹ : R) - (te : R) * (x : R) := by rw [Units.mul_inv]
        _ = (te : R) * ((↑te⁻¹ : R) - (x : R)) := by ring
    · calc
        ((1 : R) - (q : R) * (x : R) * (↑te⁻¹ : R)) * (-(te : R) * (↑x⁻¹ : R))
            = (q : R) * ((x : R) * (↑x⁻¹ : R)) * ((↑te⁻¹ : R) * (te : R)) -
              (te : R) * (↑x⁻¹ : R) := by ring
        _ = (q : R) - (te : R) * (↑x⁻¹ : R) := by
          rw [Units.mul_inv, Units.inv_mul, mul_one, mul_one]
        _ = (q : R) - ((q : R) * (↑q⁻¹ : R)) * (te : R) * (↑x⁻¹ : R) := by
          rw [Units.mul_inv, one_mul]
        _ = (q : R) * ((1 : R) - (te : R) * (↑q⁻¹ : R) * (↑x⁻¹ : R)) := by ring
  -- [PDA Step 2] Multiplicative bilinearity & 2-cocycle associativity of bicharacterUnit
  have h_bilin :
      ∀ (R : Type) [CommRing R] (q : Rˣ) (t : Q.E → Rˣ) (u1 u2 v1 v2 w : DimVec Q),
        bicharacterUnit q t (dimAdd u1 u2) v1 =
          bicharacterUnit q t u1 v1 * bicharacterUnit q t u2 v1 ∧
        bicharacterUnit q t u1 (dimAdd v1 v2) =
          bicharacterUnit q t u1 v1 * bicharacterUnit q t u1 v2 ∧
        bicharacterUnit q t (fun _ => 0) v1 = 1 ∧
        bicharacterUnit q t u1 (fun _ => 0) = 1 ∧
        bicharacterUnit q t u1 v1 * bicharacterUnit q t (dimAdd u1 v1) w =
          bicharacterUnit q t v1 w * bicharacterUnit q t u1 (dimAdd v1 w) := by
    intro R _ q t u1 u2 v1 v2 w
    have h_left_add : ∀ (a1 a2 b : DimVec Q),
        bicharacterUnit q t (dimAdd a1 a2) b =
          bicharacterUnit q t a1 b * bicharacterUnit q t a2 b := by
      intro a1 a2 b
      unfold bicharacterUnit dimAdd
      have h_dot :
          (∑ i : Q.V, (((a1 i + a2 i : ℕ) : ℤ) * (b i : ℤ))) =
            (∑ i : Q.V, (a1 i : ℤ) * (b i : ℤ)) +
            (∑ i : Q.V, (a2 i : ℤ) * (b i : ℤ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by push_cast; ring
      have h_prod :
          (∏ e : Q.E,
            ((t e) ^ (((a1 (Q.src e) + a2 (Q.src e) : ℕ) : ℤ) * (b (Q.tgt e) : ℤ)) *
             q ^ (((a1 (Q.tgt e) + a2 (Q.tgt e) : ℕ) : ℤ) * (b (Q.src e) : ℤ)))) =
          (∏ e : Q.E,
            ((t e) ^ ((a1 (Q.src e) : ℤ) * (b (Q.tgt e) : ℤ)) *
             q ^ ((a1 (Q.tgt e) : ℤ) * (b (Q.src e) : ℤ)))) *
          (∏ e : Q.E,
            ((t e) ^ ((a2 (Q.src e) : ℤ) * (b (Q.tgt e) : ℤ)) *
             q ^ ((a2 (Q.tgt e) : ℤ) * (b (Q.src e) : ℤ)))) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun e _ => ?_
        have he1 :
            (((a1 (Q.src e) + a2 (Q.src e) : ℕ) : ℤ) * (b (Q.tgt e) : ℤ)) =
              (a1 (Q.src e) : ℤ) * (b (Q.tgt e) : ℤ) +
              (a2 (Q.src e) : ℤ) * (b (Q.tgt e) : ℤ) := by push_cast; ring
        have he2 :
            (((a1 (Q.tgt e) + a2 (Q.tgt e) : ℕ) : ℤ) * (b (Q.src e) : ℤ)) =
              (a1 (Q.tgt e) : ℤ) * (b (Q.src e) : ℤ) +
              (a2 (Q.tgt e) : ℤ) * (b (Q.src e) : ℤ) := by push_cast; ring
        rw [he1, he2, zpow_add, zpow_add]
        exact mul_mul_mul_comm _ _ _ _
      rw [h_dot, zpow_add, h_prod]
      exact mul_mul_mul_comm _ _ _ _
    have h_right_add : ∀ (a b1 b2 : DimVec Q),
        bicharacterUnit q t a (dimAdd b1 b2) =
          bicharacterUnit q t a b1 * bicharacterUnit q t a b2 := by
      intro a b1 b2
      unfold bicharacterUnit dimAdd
      have h_dot :
          (∑ i : Q.V, ((a i : ℤ) * ((b1 i + b2 i : ℕ) : ℤ))) =
            (∑ i : Q.V, (a i : ℤ) * (b1 i : ℤ)) +
            (∑ i : Q.V, (a i : ℤ) * (b2 i : ℤ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by push_cast; ring
      have h_prod :
          (∏ e : Q.E,
            ((t e) ^ ((a (Q.src e) : ℤ) * ((b1 (Q.tgt e) + b2 (Q.tgt e) : ℕ) : ℤ)) *
             q ^ ((a (Q.tgt e) : ℤ) * ((b1 (Q.src e) + b2 (Q.src e) : ℕ) : ℤ)))) =
          (∏ e : Q.E,
            ((t e) ^ ((a (Q.src e) : ℤ) * (b1 (Q.tgt e) : ℤ)) *
             q ^ ((a (Q.tgt e) : ℤ) * (b1 (Q.src e) : ℤ)))) *
          (∏ e : Q.E,
            ((t e) ^ ((a (Q.src e) : ℤ) * (b2 (Q.tgt e) : ℤ)) *
             q ^ ((a (Q.tgt e) : ℤ) * (b2 (Q.src e) : ℤ)))) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun e _ => ?_
        have he1 :
            ((a (Q.src e) : ℤ) * ((b1 (Q.tgt e) + b2 (Q.tgt e) : ℕ) : ℤ)) =
              (a (Q.src e) : ℤ) * (b1 (Q.tgt e) : ℤ) +
              (a (Q.src e) : ℤ) * (b2 (Q.tgt e) : ℤ) := by push_cast; ring
        have he2 :
            ((a (Q.tgt e) : ℤ) * ((b1 (Q.src e) + b2 (Q.src e) : ℕ) : ℤ)) =
              (a (Q.tgt e) : ℤ) * (b1 (Q.src e) : ℤ) +
              (a (Q.tgt e) : ℤ) * (b2 (Q.src e) : ℤ) := by push_cast; ring
        rw [he1, he2, zpow_add, zpow_add]
        exact mul_mul_mul_comm _ _ _ _
      rw [h_dot, zpow_add, h_prod]
      exact mul_mul_mul_comm _ _ _ _
    have h_z1 : bicharacterUnit q t (fun _ => 0) v1 = 1 := by
      unfold bicharacterUnit; simp
    have h_z2 : bicharacterUnit q t u1 (fun _ => 0) = 1 := by
      unfold bicharacterUnit; simp
    have h_cocycle :
        bicharacterUnit q t u1 v1 * bicharacterUnit q t (dimAdd u1 v1) w =
          bicharacterUnit q t v1 w * bicharacterUnit q t u1 (dimAdd v1 w) := by
      rw [h_left_add u1 v1 w, h_right_add u1 v1 w]
      rw [← mul_assoc, mul_comm]
    exact ⟨h_left_add u1 u2 v1, h_right_add u1 v1 v2, h_z1, h_z2, h_cocycle⟩
  -- [PDA Step 3] Coboundary symmetry obstruction and non-loop arrow witness C(e_i, e_j) = u₀ ≠ 1 = C(e_j, e_i)
  have h_no_coboundary :
      ∀ (R : Type) [CommRing R] (q : Rˣ) (t : Q.E → Rˣ) (u v : DimVec Q),
        bicharacterUnit q t u v ≠ bicharacterUnit q t v u →
        ¬ ∃ phi : DimVec Q → Rˣ,
          ∀ a b : DimVec Q,
            bicharacterUnit q t a b = phi (dimAdd a b) * (phi a)⁻¹ * (phi b)⁻¹ := by
    intro R _ q t u v hNe ⟨phi, hPhi⟩
    apply hNe
    have h_comm_dim : dimAdd u v = dimAdd v u := by
      ext i; simp [dimAdd, add_comm]
    rw [hPhi u v, hPhi v u, h_comm_dim, mul_assoc, mul_assoc,
        mul_comm ((phi u)⁻¹) ((phi v)⁻¹)]
  have h_nonloop :
      ∀ (e0 : Q.E), Q.src e0 ≠ Q.tgt e0 →
        ∀ (R : Type) [CommRing R] (u0 : Rˣ), u0 ≠ 1 →
        bicharacterUnit (1 : Rˣ) (singleEdgeUnitSpec e0 u0)
          (vertexBasisDim Q (Q.src e0)) (vertexBasisDim Q (Q.tgt e0)) = u0 ∧
        bicharacterUnit (1 : Rˣ) (singleEdgeUnitSpec e0 u0)
          (vertexBasisDim Q (Q.tgt e0)) (vertexBasisDim Q (Q.src e0)) = 1 ∧
        ¬ ∃ phi : DimVec Q → Rˣ,
          ∀ a b : DimVec Q,
            bicharacterUnit (1 : Rˣ) (singleEdgeUnitSpec e0 u0) a b =
              phi (dimAdd a b) * (phi a)⁻¹ * (phi b)⁻¹ := by
    intro e0 hNeSrcTgt R _ u0 hu0
    have h_fwd :
        bicharacterUnit (1 : Rˣ) (singleEdgeUnitSpec e0 u0)
          (vertexBasisDim Q (Q.src e0)) (vertexBasisDim Q (Q.tgt e0)) = u0 := by
      unfold bicharacterUnit singleEdgeUnitSpec vertexBasisDim
      simp only [one_zpow, one_mul, mul_one]
      rw [Finset.prod_eq_single e0]
      · simp
      · intro e _ he
        simp [he]
      · intro hnot; exact (hnot (Finset.mem_univ e0)).elim
    have h_rev :
        bicharacterUnit (1 : Rˣ) (singleEdgeUnitSpec e0 u0)
          (vertexBasisDim Q (Q.tgt e0)) (vertexBasisDim Q (Q.src e0)) = 1 := by
      unfold bicharacterUnit singleEdgeUnitSpec vertexBasisDim
      simp only [one_zpow, one_mul, mul_one]
      rw [Finset.prod_eq_single e0]
      · simp [hNeSrcTgt]
      · intro e _ he
        simp [he]
      · intro hnot; exact (hnot (Finset.mem_univ e0)).elim
    have h_ne_pair :
        bicharacterUnit (1 : Rˣ) (singleEdgeUnitSpec e0 u0)
          (vertexBasisDim Q (Q.src e0)) (vertexBasisDim Q (Q.tgt e0)) ≠
        bicharacterUnit (1 : Rˣ) (singleEdgeUnitSpec e0 u0)
          (vertexBasisDim Q (Q.tgt e0)) (vertexBasisDim Q (Q.src e0)) := by
      rw [h_fwd, h_rev]
      exact hu0
    exact ⟨h_fwd, h_rev, h_no_coboundary R 1 (singleEdgeUnitSpec e0 u0) _ _ h_ne_pair⟩
  exact ⟨h_flag_factors, h_bilin, h_no_coboundary, h_nonloop⟩

/-- Proof of Paper Corollary 4.16 (`cor:shuffle-id`, L2391–L2438). -/
theorem cor_4_16 : Cor_4_16_Spec := by
  have _h_4_2 : Lem_4_2_Spec := lem_4_2
  have _h_4_14 : Thm_4_14_Spec := thm_4_14
  have _h_4_15 : Lem_4_15_Spec := lem_4_15
  intro Q pkg _hBGT _hTho _hLur _hKoszul _hPT hShuffle _RGrp _C _IF_all
  -- [PDA Step 1] Nonvanishing of ordered bicharacter products in Frac R(T) and block-diagonal linear equivalences
  have h_unit_ne :
      ∀ (k : ℕ) (vs : Fin k → DimVec Q),
        algebraMap pkg.RT pkg.FracRT
          ((∏ r : Fin k, ∏ s ∈ Finset.univ.filter (r < ·),
            bicharacterUnit pkg.qUnit pkg.tUnit (vs r) (vs s) : pkg.RTˣ) : pkg.RT) ≠ 0 := by
    intro k vs h0
    let U : pkg.RTˣ :=
      ∏ r : Fin k, ∏ s ∈ Finset.univ.filter (r < ·),
        bicharacterUnit pkg.qUnit pkg.tUnit (vs r) (vs s)
    have h_inv : (U : pkg.RT) * (↑U⁻¹ : pkg.RT) = 1 := Units.mul_inv U
    have h_map := congrArg (algebraMap pkg.RT pkg.FracRT) h_inv
    rw [map_mul, map_one] at h_map
    change algebraMap pkg.RT pkg.FracRT (U : pkg.RT) = 0 at h0
    rw [h0, zero_mul] at h_map
    exact (hShuffle.wheel_character_frac_iso (fun _ => 0)) h_map.symm
  have h_block_bij :
      ∀ (F BMod PMod : Type) [Field F]
         [AddCommGroup BMod] [Module F BMod]
         [AddCommGroup PMod] [Module F PMod]
         (c : F) (_hc : c ≠ 0) (iotaBlock : BMod →ₗ[F] PMod),
        Function.Bijective (c • iotaBlock) →
        Nonempty (BMod ≃ₗ[F] PMod) := by
    intro F BMod PMod _ _ _ _ _ c hc iotaBlock hBij
    have hInj : Function.Injective iotaBlock := by
      intro b1 b2 hEq
      apply hBij.1
      change c • iotaBlock b1 = c • iotaBlock b2
      rw [hEq]
    have hSurj : Function.Surjective iotaBlock := by
      intro p
      rcases hBij.2 (c • p) with ⟨b, hb⟩
      change c • iotaBlock b = c • p at hb
      refine ⟨b, ?_⟩
      calc
        iotaBlock b = (c⁻¹ * c) • iotaBlock b := by rw [inv_mul_cancel₀ hc, one_smul]
        _ = c⁻¹ • (c • iotaBlock b) := mul_smul c⁻¹ c (iotaBlock b)
        _ = c⁻¹ • (c • p) := by rw [hb]
        _ = (c⁻¹ * c) • p := (mul_smul c⁻¹ c p).symm
        _ = p := by rw [inv_mul_cancel₀ hc, one_smul]
    exact ⟨LinearEquiv.ofBijective iotaBlock ⟨hInj, hSurj⟩⟩
  -- [PDA Step 2] Open-face floor/ceiling perturbation invariance of integral slope windows & shuffle bounds
  have h_perturb :
      ∀ (v : DimVec Q) (m m' : Q.V → ℝ) (d : ℤ),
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
          ObeysShuffleSlopeBound Q m v d (fun k => (degInt k : ℝ))) := by
    intro v m m' d hdm hdm' hFC
    have h_af_int : ∀ (k : DimVec Q),
        (∃ aZ : ℤ, arrowForm (dimSub v k) k.toReal = (aZ : ℝ)) ∧
        (∃ bZ : ℤ, arrowForm k.toReal (dimSub v k) = (bZ : ℝ)) := by
      intro k
      refine ⟨⟨∑ i : Q.V, ∑ j : Q.V, (Q.adjCount i j : ℤ) * ((v i : ℤ) - (k i : ℤ)) * (k j : ℤ), ?_⟩,
              ⟨∑ i : Q.V, ∑ j : Q.V, (Q.adjCount i j : ℤ) * (k i : ℤ) * ((v j : ℤ) - (k j : ℤ)), ?_⟩⟩
      · unfold arrowForm dimSub DimVec.toReal
        push_cast
        rfl
      · unfold arrowForm dimSub DimVec.toReal
        push_cast
        rfl
    have h_pair_int : ∀ (S : Finset (GaugeIndex Q v)) (w : WeightLattice Q v),
        ∃ wZ : ℤ, weightPairing (indicatorCochar S) (intToRealWeight w) = (wZ : ℝ) := by
      intro S w
      refine ⟨∑ idx : GaugeIndex Q v, if idx ∈ S then w idx else 0, ?_⟩
      unfold weightPairing indicatorCochar intToRealWeight
      push_cast
      refine Finset.sum_congr rfl fun idx _ => ?_
      by_cases h : idx ∈ S <;> simp [h]
    have h_ineq_transfer : ∀ (k : DimVec Q), dimLe k v →
        (∀ z : ℤ, (dotI m' k.toReal ≤ (z : ℝ) ↔ dotI m k.toReal ≤ (z : ℝ))) ∧
        (∀ z : ℤ, ((z : ℝ) ≤ dotI m' k.toReal ↔ (z : ℝ) ≤ dotI m k.toReal)) := by
      intro k hk
      have hfc := hFC k hk
      refine ⟨fun z => ?_, fun z => ?_⟩
      · rw [← Int.ceil_le, ← Int.ceil_le, hfc.2]
      · rw [← Int.le_floor, ← Int.le_floor, hfc.1]
    refine ⟨?_, ?_⟩
    · intro w
      unfold Defn41SlopeWindow
      constructor <;> intro hS S
      · let k := subsetDimVec S
        have hk : dimLe k v := subsetDimVec_le S
        rcases (h_af_int k).1 with ⟨aZ, haZ⟩
        rcases (h_af_int k).2 with ⟨bZ, hbZ⟩
        rcases h_pair_int S w with ⟨wZ, hwZ⟩
        have hCur := hS S
        change dotI m' k.toReal - arrowForm (dimSub v k) k.toReal ≤
            weightPairing (indicatorCochar S) (intToRealWeight w) ∧
          weightPairing (indicatorCochar S) (intToRealWeight w) ≤
            dotI m' k.toReal + arrowForm k.toReal (dimSub v k) at hCur
        change dotI m k.toReal - arrowForm (dimSub v k) k.toReal ≤
            weightPairing (indicatorCochar S) (intToRealWeight w) ∧
          weightPairing (indicatorCochar S) (intToRealWeight w) ≤
            dotI m k.toReal + arrowForm k.toReal (dimSub v k)
        rw [haZ, hbZ, hwZ] at hCur ⊢
        have hL' : dotI m' k.toReal ≤ ((wZ + aZ : ℤ) : ℝ) := by push_cast; linarith [hCur.1]
        have hR' : ((wZ - bZ : ℤ) : ℝ) ≤ dotI m' k.toReal := by push_cast; linarith [hCur.2]
        have hL := ((h_ineq_transfer k hk).1 (wZ + aZ)).mp hL'
        have hR := ((h_ineq_transfer k hk).2 (wZ - bZ)).mp hR'
        push_cast at hL hR
        exact ⟨by linarith, by linarith⟩
      · let k := subsetDimVec S
        have hk : dimLe k v := subsetDimVec_le S
        rcases (h_af_int k).1 with ⟨aZ, haZ⟩
        rcases (h_af_int k).2 with ⟨bZ, hbZ⟩
        rcases h_pair_int S w with ⟨wZ, hwZ⟩
        have hCur := hS S
        change dotI m k.toReal - arrowForm (dimSub v k) k.toReal ≤
            weightPairing (indicatorCochar S) (intToRealWeight w) ∧
          weightPairing (indicatorCochar S) (intToRealWeight w) ≤
            dotI m k.toReal + arrowForm k.toReal (dimSub v k) at hCur
        change dotI m' k.toReal - arrowForm (dimSub v k) k.toReal ≤
            weightPairing (indicatorCochar S) (intToRealWeight w) ∧
          weightPairing (indicatorCochar S) (intToRealWeight w) ≤
            dotI m' k.toReal + arrowForm k.toReal (dimSub v k)
        rw [haZ, hbZ, hwZ] at hCur ⊢
        have hL : dotI m k.toReal ≤ ((wZ + aZ : ℤ) : ℝ) := by push_cast; linarith [hCur.1]
        have hR : ((wZ - bZ : ℤ) : ℝ) ≤ dotI m k.toReal := by push_cast; linarith [hCur.2]
        have hL' := ((h_ineq_transfer k hk).1 (wZ + aZ)).mpr hL
        have hR' := ((h_ineq_transfer k hk).2 (wZ - bZ)).mpr hR
        push_cast at hL' hR'
        exact ⟨by linarith, by linarith⟩
    · intro degInt
      unfold ObeysShuffleSlopeBound
      constructor <;> rintro ⟨_, hBound⟩
      · refine ⟨hdm, fun k hk => ?_⟩
        rcases (h_af_int k).2 with ⟨bZ, hbZ⟩
        have hCur := hBound k hk
        rw [hbZ] at hCur ⊢
        have hR' : ((degInt k - bZ : ℤ) : ℝ) ≤ dotI m' k.toReal := by push_cast; linarith
        have hR := ((h_ineq_transfer k hk).2 (degInt k - bZ)).mp hR'
        push_cast at hR
        linarith
      · refine ⟨hdm', fun k hk => ?_⟩
        rcases (h_af_int k).2 with ⟨bZ, hbZ⟩
        have hCur := hBound k hk
        rw [hbZ] at hCur ⊢
        have hR : ((degInt k - bZ : ℤ) : ℝ) ≤ dotI m k.toReal := by push_cast; linarith
        have hR' := ((h_ineq_transfer k hk).2 (degInt k - bZ)).mpr hR
        push_cast at hR'
        linarith
  exact ⟨h_unit_ne, h_block_bij, h_perturb⟩

end Paper.Proofs.Sec4
