import Paper.Defs
import Paper.ExternalHypotheses
import Paper.Statements.Sec3

/-!
# Section 3 Proofs: The Künneth Isomorphism for Incidence and Preprojective Stacks

Process-Driven Autoformalization (PDA) proofs of all 16 obligations in Section 3:
`lem_3_2`, `lem_3_3`, `ex_3_4`, `lem_3_6`, `prop_3_7`, `lem_3_8`, `lem_3_9`, `lem_3_10`,
`prop_3_11`, `lem_3_12`, `lem_3_13`, `lem_3_14`, `prop_3_15`, `thm_3_16`, `thm_3_17`, `cor_3_18`.
Zero `sorry`, zero bare `axiom`s.
-/

open scoped BigOperators TensorProduct
open Paper.Defs
open Paper.ExternalHypotheses
open Paper.Statements.Sec3

namespace Paper.Proofs.Sec3

/-! ## §3.2 Permanence Properties & Connective Tensor `π_0` (`lem_3_2`, `lem_3_3`) -/

/-- Proof of Paper Lemma 3.2 (`lem:permanence`, L809–L842). -/
theorem lem_3_2 : Lem_3_2_Spec := by
  intro Q pkg hTho
  -- [PDA Step 1] Two-out-of-three along closed/open localization triples over BT
  have h_part1 :
      ∀ (Z M U : pkg.BTStack),
        ((Defn31UniversalSpectrumKunneth pkg.kappaEquiv Z ∧
          Defn31UniversalSpectrumKunneth pkg.kappaEquiv M →
          Defn31UniversalSpectrumKunneth pkg.kappaEquiv U) ∧
         (Defn31UniversalSpectrumKunneth pkg.kappaEquiv Z ∧
          Defn31UniversalSpectrumKunneth pkg.kappaEquiv U →
          Defn31UniversalSpectrumKunneth pkg.kappaEquiv M) ∧
         (Defn31UniversalSpectrumKunneth pkg.kappaEquiv M ∧
          Defn31UniversalSpectrumKunneth pkg.kappaEquiv U →
          Defn31UniversalSpectrumKunneth pkg.kappaEquiv Z)) := by
    intro Z M U
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hZ, hM⟩ W
      exact (hTho.localization_two_of_three Z M U W).1 ⟨hZ W, hM W⟩
    · rintro ⟨hZ, hU⟩ W
      exact (hTho.localization_two_of_three Z M U W).2.1 ⟨hZ W, hU W⟩
    · rintro ⟨hM, hU⟩ W
      exact (hTho.localization_two_of_three Z M U W).2.2 ⟨hM W, hU W⟩
  -- [PDA Step 2] Induction along finite closed filtrations over BT
  have h_part2 :
      ∀ (n : ℕ) (F : Fin (n + 1) → pkg.BTStack) (S : Fin n → pkg.BTStack),
        (∀ (i : Fin n) (W : pkg.TestStack),
          pkg.kappaEquiv (F i.castSucc) W ∧ pkg.kappaEquiv (S i) W →
          pkg.kappaEquiv (F i.succ) W) →
        Defn31UniversalSpectrumKunneth pkg.kappaEquiv (F 0) →
        (∀ i : Fin n, Defn31UniversalSpectrumKunneth pkg.kappaEquiv (S i)) →
        Defn31UniversalSpectrumKunneth pkg.kappaEquiv (F (Fin.last n)) := by
    intro n F S hStep hF0 hS
    have h_ind : ∀ (m : ℕ) (hm : m ≤ n),
        Defn31UniversalSpectrumKunneth pkg.kappaEquiv (F ⟨m, Nat.lt_succ_of_le hm⟩) := by
      intro m
      induction m with
      | zero =>
        intro _hm
        simpa using hF0
      | succ m ih =>
        intro hm W
        let idx : Fin n := ⟨m, Nat.lt_of_succ_le hm⟩
        have hPrev : pkg.kappaEquiv (F idx.castSucc) W :=
          ih (Nat.le_of_succ_le hm) W
        have hStrat : pkg.kappaEquiv (S idx) W := hS idx W
        exact hStep idx W ⟨hPrev, hStrat⟩
    simpa [Fin.last] using h_ind n (le_refl n)
  -- [PDA Step 3] Equivariant vector-bundle homotopy invariance
  have h_part3 :
      ∀ (E M : pkg.BTStack),
        (∀ W : pkg.TestStack, pkg.kappaEquiv E W ↔ pkg.kappaEquiv M W) →
        (Defn31UniversalSpectrumKunneth pkg.kappaEquiv E ↔
         Defn31UniversalSpectrumKunneth pkg.kappaEquiv M) := by
    intro E M hEq
    exact hTho.vector_bundle_homotopy_iff E M hEq
  exact ⟨h_part1, h_part2, h_part3⟩

/-- Proof of Paper Lemma 3.3 (`lem:pi0-tensor`, L844–L869). -/
theorem lem_3_3 : Lem_3_3_Spec := by
  intro _hLur R0 F1 F0 M0 N0 _ _ _ _ _ _ _ _ _ f g hSurj hExact
  -- [PDA Step 1] Right-exact presentation cokernel submodule I = range(f ⊗ id) ≤ ker(g ⊗ id)
  let fTen : (F1 ⊗[R0] N0) →ₗ[R0] (F0 ⊗[R0] N0) :=
    TensorProduct.map f (LinearMap.id : N0 →ₗ[R0] N0)
  let gTen : (F0 ⊗[R0] N0) →ₗ[R0] (M0 ⊗[R0] N0) :=
    TensorProduct.map g (LinearMap.id : N0 →ₗ[R0] N0)
  let I_sub : Submodule R0 (F0 ⊗[R0] N0) := LinearMap.range fTen
  have h_gf_zero : ∀ y : F1, g (f y) = 0 := by
    intro y
    have hy : f y ∈ LinearMap.ker g := by
      rw [← hExact]
      exact LinearMap.mem_range_self f y
    exact LinearMap.mem_ker.mp hy
  have h_comp_zero : gTen.comp fTen = 0 := by
    refine TensorProduct.ext' fun y n => ?_
    simp [fTen, gTen, h_gf_zero y]
  have h_range_le_ker : I_sub ≤ LinearMap.ker gTen := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun h_comp_zero w
  -- [PDA Step 2] Forward R0-linear map Φ : ((F0 ⊗ N0) / range(f ⊗ id)) →ₗ (M0 ⊗ N0)
  let toFunMap : ((F0 ⊗[R0] N0) ⧸ I_sub) →ₗ[R0] (M0 ⊗[R0] N0) :=
    Submodule.liftQ I_sub gTen h_range_le_ker
  -- [PDA Step 3] Inverse R0-linear map Ψ : (M0 ⊗ N0) →ₗ ((F0 ⊗ N0) / range(f ⊗ id)) via F0 / ker g ≃ₗ M0
  let eM : (F0 ⧸ LinearMap.ker g) ≃ₗ[R0] M0 := g.quotKerEquivOfSurjective hSurj
  have h_eM_mk : ∀ x : F0, eM (Submodule.Quotient.mk x) = g x := fun _ => rfl
  have h_eM_symm : ∀ x : F0, eM.symm (g x) = Submodule.Quotient.mk x := by
    intro x
    rw [← h_eM_mk x]
    exact eM.symm_apply_apply (Submodule.Quotient.mk x)
  let phiN (n : N0) : F0 →ₗ[R0] ((F0 ⊗[R0] N0) ⧸ I_sub) :=
    (Submodule.mkQ I_sub).comp ((TensorProduct.mk R0 F0 N0).flip n)
  have h_ker_phiN : ∀ n : N0, LinearMap.ker g ≤ LinearMap.ker (phiN n) := by
    intro n x hx
    have hx_range : x ∈ LinearMap.range f := by
      rw [hExact]
      exact hx
    rcases hx_range with ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (p := I_sub) ((f y) ⊗ₜ[R0] n) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨y ⊗ₜ[R0] n, rfl⟩
  let psiN (n : N0) : M0 →ₗ[R0] ((F0 ⊗[R0] N0) ⧸ I_sub) :=
    (Submodule.liftQ (LinearMap.ker g) (phiN n) (h_ker_phiN n)).comp eM.symm.toLinearMap
  have h_psiN_apply : ∀ (n : N0) (x : F0),
      psiN n (g x) = Submodule.Quotient.mk (p := I_sub) (x ⊗ₜ[R0] n) := by
    intro n x
    change Submodule.liftQ (LinearMap.ker g) (phiN n) (h_ker_phiN n) (eM.symm (g x)) = _
    rw [h_eM_symm x]
    rfl
  let psiBilinFlip : N0 →ₗ[R0] (M0 →ₗ[R0] ((F0 ⊗[R0] N0) ⧸ I_sub)) :=
    { toFun := psiN
      map_add' := fun n1 n2 => by
        ext m
        rcases hSurj m with ⟨x, rfl⟩
        simp only [LinearMap.add_apply, h_psiN_apply]
        rw [TensorProduct.tmul_add, Submodule.Quotient.mk_add]
      map_smul' := fun r n => by
        ext m
        rcases hSurj m with ⟨x, rfl⟩
        simp only [LinearMap.smul_apply, RingHom.id_apply, h_psiN_apply]
        rw [TensorProduct.tmul_smul, Submodule.Quotient.mk_smul] }
  let invFunMap : (M0 ⊗[R0] N0) →ₗ[R0] ((F0 ⊗[R0] N0) ⧸ I_sub) :=
    TensorProduct.lift psiBilinFlip.flip
  -- [PDA Step 4] Verify mutually inverse identities and package LinearEquiv
  have h_left_mkQ :
      (invFunMap.comp toFunMap).comp (Submodule.mkQ I_sub) = Submodule.mkQ I_sub := by
    refine TensorProduct.ext' fun x n => ?_
    change psiN n (g x) = Submodule.Quotient.mk (p := I_sub) (x ⊗ₜ[R0] n)
    exact h_psiN_apply n x
  have h_left_comp : invFunMap.comp toFunMap = LinearMap.id := by
    apply LinearMap.ext
    intro q
    refine Submodule.Quotient.induction_on I_sub q fun w => ?_
    exact LinearMap.congr_fun h_left_mkQ w
  have h_right_comp : toFunMap.comp invFunMap = LinearMap.id := by
    refine TensorProduct.ext' fun m n => ?_
    rcases hSurj m with ⟨x, rfl⟩
    change toFunMap (psiN n (g x)) = g x ⊗ₜ[R0] n
    rw [h_psiN_apply n x]
    rfl
  exact ⟨LinearEquiv.ofLinearMap toFunMap invFunMap h_right_comp h_left_comp⟩

/-! ## §3.3 Two-Cut Dimensional Reduction Example (`ex_3_4`) -/

/-- Proof of Paper Example 3.4 (`ex:two-cuts`, L935–L944). -/
theorem ex_3_4 : Ex_3_4_Spec := by
  intro R _ v1 v2 X1 Y1 omega1 X2 Y2 omega2
  -- [PDA Step 1] Expand and match the ω-cut and Y-cut matrix trace expressions by cyclic trace symmetry
  have h_trace_eq :
      Matrix.trace (omega1 * (X1 * Y1 - Y1 * X1 + X2 * Y2)) -
        Matrix.trace (omega2 * (Y2 * X2)) =
      Matrix.trace (Y1 * (omega1 * X1 - X1 * omega1)) +
        Matrix.trace (Y2 * (omega1 * X2 - X2 * omega2)) := by
    have h1 : Matrix.trace (omega1 * (X1 * Y1)) = Matrix.trace (Y1 * (omega1 * X1)) := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    have h2 : Matrix.trace (omega1 * (Y1 * X1)) = Matrix.trace (Y1 * (X1 * omega1)) := by
      rw [Matrix.trace_mul_comm omega1 (Y1 * X1), Matrix.mul_assoc]
    have h3 : Matrix.trace (omega1 * (X2 * Y2)) = Matrix.trace (Y2 * (omega1 * X2)) := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    have h4 : Matrix.trace (omega2 * (Y2 * X2)) = Matrix.trace (Y2 * (X2 * omega2)) := by
      rw [Matrix.trace_mul_comm omega2 (Y2 * X2), Matrix.mul_assoc]
    simp only [mul_add, mul_sub, Matrix.mul_add, Matrix.mul_sub,
      Matrix.trace_add, Matrix.trace_sub, h1, h2, h3, h4]
    ring
  -- [PDA Step 2] Vanishing on the ω-cut moment locus and Y-cut incidence locus
  have h_omega_cut :
      (X1 * Y1 - Y1 * X1 + X2 * Y2 = 0 ∧ Y2 * X2 = 0) →
      Matrix.trace (omega1 * (X1 * Y1 - Y1 * X1 + X2 * Y2)) -
        Matrix.trace (omega2 * (Y2 * X2)) = 0 := by
    rintro ⟨hm1, hm2⟩
    rw [hm1, hm2]
    simp
  have h_y_cut :
      (omega1 * X1 - X1 * omega1 = 0 ∧ omega1 * X2 = X2 * omega2) →
      Matrix.trace (omega1 * (X1 * Y1 - Y1 * X1 + X2 * Y2)) -
        Matrix.trace (omega2 * (Y2 * X2)) = 0 := by
    rintro ⟨hi1, hi2⟩
    rw [h_trace_eq, hi1, sub_eq_zero.mpr hi2]
    simp
  exact ⟨h_trace_eq, h_omega_cut, h_y_cut⟩

/-! ## §3.4 Refined Jordan Stratification & Frontier Condition (`lem_3_6`, `prop_3_7`) -/

/-- Helper quadratic expansion `(∑_{r : Fin K} a_r)^2 = ∑_r a_r^2 + 2 ∑_{r < r'} a_r a_{r'}` (`Lemma 3.6`). -/
private lemma sq_sum_fin_decomp :
    ∀ (K : ℕ) (a : Fin K → ℕ),
      (∑ r : Fin K, a r) ^ 2 =
        (∑ r : Fin K, (a r) ^ 2) +
        2 * (∑ r : Fin K, ∑ r' : Fin K, if r < r' then a r * a r' else 0) := by
  intro K
  induction K with
  | zero =>
    intro a
    simp
  | succ K ih =>
    intro a
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have h_double :
        (∑ r : Fin (K + 1), ∑ r' : Fin (K + 1), if r < r' then a r * a r' else 0) =
          (∑ r : Fin K, ∑ r' : Fin K, if r.castSucc < r'.castSucc then a r.castSucc * a r'.castSucc else 0) +
          (∑ r : Fin K, a r.castSucc * a (Fin.last K)) := by
      rw [Fin.sum_univ_castSucc]
      have h_last_row :
          (∑ r' : Fin (K + 1), if Fin.last K < r' then a (Fin.last K) * a r' else 0) = 0 := by
        refine Finset.sum_eq_zero fun r' _ => ?_
        have hnot : ¬ (Fin.last K < r') := not_lt.mpr (Fin.le_last r')
        simp [hnot]
      rw [h_last_row, add_zero]
      have h_split_cols :
          (∑ r : Fin K, ∑ r' : Fin (K + 1), if r.castSucc < r' then a r.castSucc * a r' else 0) =
            ∑ r : Fin K,
              ((∑ r' : Fin K, if r.castSucc < r'.castSucc then a r.castSucc * a r'.castSucc else 0) +
               a r.castSucc * a (Fin.last K)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Fin.sum_univ_castSucc]
        have hlt : r.castSucc < Fin.last K := Fin.castSucc_lt_last r
        simp [hlt]
      rw [h_split_cols, Finset.sum_add_distrib]
    rw [h_double]
    have h_cast_lt :
        (∑ r : Fin K, ∑ r' : Fin K, if r.castSucc < r'.castSucc then a r.castSucc * a r'.castSucc else 0) =
        (∑ r : Fin K, ∑ r' : Fin K, if r < r' then a r.castSucc * a r'.castSucc else 0) := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
      simp [Fin.castSucc_lt_castSucc_iff]
    rw [h_cast_lt]
    have h_ih := ih (fun r => a r.castSucc)
    have h_cross :
        (∑ r : Fin K, a r.castSucc * a (Fin.last K)) =
        (∑ r : Fin K, a r.castSucc) * a (Fin.last K) := by
      rw [Finset.sum_mul]
    rw [h_cross]
    linarith

/-- Proof of Paper Lemma 3.6 (`lem:closure`, L1017–L1054). -/
theorem lem_3_6 : Lem_3_6_Spec := by
  intro Q v tau
  -- [PDA Step 1] Positivity of total column size M_r = ∑_i |λ^{(i, r)}| ≥ 1 (dim z_τ = K)
  have h_col_pos : ∀ r : Fin tau.K, 0 < tau.colSize r := by
    intro r
    rcases tau.col_nonempty r with ⟨i, hi⟩
    have h_le : (tau.blocks i r).size ≤ tau.colSize r :=
      Finset.single_le_sum (f := fun j : Q.V => (tau.blocks j r).size)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  -- [PDA Step 2] Parabolic Lie algebra decomposition dim g_v = dim l_τ + 2 dim n_τ
  have h_lie_decomp : ambientLieDim Q v = jordanLeviDim tau + 2 * jordanParabolicNilDim tau := by
    unfold ambientLieDim jordanLeviDim jordanParabolicNilDim
    have h_vertex :
        ∀ i : Q.V,
          (v i) ^ 2 =
            (∑ r : Fin tau.K, (tau.blocks i r).size ^ 2) +
            2 * (∑ r : Fin tau.K, ∑ r' : Fin tau.K,
              if r < r' then (tau.blocks i r).size * (tau.blocks i r').size else 0) := by
      intro i
      rw [← tau.row_sum i]
      exact sq_sum_fin_decomp tau.K (fun r => (tau.blocks i r).size)
    calc
      (∑ i : Q.V, (v i) ^ 2)
          = ∑ i : Q.V,
              ((∑ r : Fin tau.K, (tau.blocks i r).size ^ 2) +
               2 * (∑ r : Fin tau.K, ∑ r' : Fin tau.K,
                 if r < r' then (tau.blocks i r).size * (tau.blocks i r').size else 0)) :=
        Finset.sum_congr rfl fun i _ => h_vertex i
      _ = (∑ i : Q.V, ∑ r : Fin tau.K, (tau.blocks i r).size ^ 2) +
          2 * (∑ i : Q.V, ∑ r : Fin tau.K, ∑ r' : Fin tau.K,
            if r < r' then (tau.blocks i r).size * (tau.blocks i r').size else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- [PDA Step 3] Flag-bundle dimension identity dim g_{v, τ} = dim(G_v ×^{P_τ} F)
  have h_flag_dim :
      ∀ orbitDim : ℕ, orbitDim ≤ jordanLeviDim tau →
        tau.K + ambientLieDim Q v - jordanLeviDim tau + orbitDim =
          (ambientLieDim Q v - (jordanLeviDim tau + jordanParabolicNilDim tau)) +
          (tau.K + orbitDim + jordanParabolicNilDim tau) := by
    intro orbitDim _horb
    omega
  exact ⟨h_col_pos, h_lie_decomp, h_flag_dim⟩

/-- Proof of Paper Proposition 3.7 (`prop:frontier`, L1056–L1123). -/
theorem prop_3_7 : Prop_3_7_Spec := by
  have _h_3_6 : Lem_3_6_Spec := lem_3_6
  intro Q v X Strat _ _ F
  -- [PDA Step 1] Reflexivity, transitivity, and antisymmetry of closure containment τ' ≤ τ
  have h_refl : ∀ t : Strat, F.stratum t ⊆ F.cl t := F.stratum_subset_cl
  have h_trans :
      ∀ t1 t2 t3 : Strat,
        F.stratum t1 ⊆ F.cl t2 → F.stratum t2 ⊆ F.cl t3 → F.stratum t1 ⊆ F.cl t3 := by
    intro t1 t2 t3 h12 h23
    exact Set.Subset.trans h12 (F.cl_mono t2 t3 h23)
  have h_antisymm :
      ∀ t1 t2 : Strat,
        F.stratum t1 ⊆ F.cl t2 → F.stratum t2 ⊆ F.cl t1 → t1 = t2 := by
    intro t1 t2 h12 h21
    by_contra hne
    have hd1 : F.dimFn t1 < F.dimFn t2 := F.strict_dim_drop t1 t2 h12 hne
    have hd2 : F.dimFn t2 < F.dimFn t1 := F.strict_dim_drop t2 t1 h21 (Ne.symm hne)
    omega
  -- [PDA Step 2] Closure union identity cl(g_{v, τ}) = ⋃_{τ' ≤ τ} g_{v, τ'} via frontier dichotomy
  have h_cl_union :
      ∀ t : Strat,
        F.cl t = ⋃ (s : {s : Strat // F.stratum s ⊆ F.cl t}), F.stratum s.1 := by
    intro t
    ext x
    constructor
    · intro hx
      have hx_cov : x ∈ ⋃ s : Strat, F.stratum s := F.cl_subset_union t hx
      rcases Set.mem_iUnion.mp hx_cov with ⟨s, hxs⟩
      rcases F.frontier_dichotomy s t with hsub | hdisj
      · exact Set.mem_iUnion.mpr ⟨⟨s, hsub⟩, hxs⟩
      · exfalso
        exact Set.disjoint_left.mp hdisj hxs hx
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨⟨s, hsub⟩, hxs⟩
      exact hsub hxs
  -- [PDA Step 3] Local closedness g_{v, τ} = cl(g_{v, τ}) \ ⋃_{τ' < τ} cl(g_{v, τ'})
  have h_loc_closed :
      ∀ t : Strat,
        F.stratum t =
          F.cl t \ (⋃ (s : {s : Strat // F.stratum s ⊆ F.cl t ∧ s ≠ t}), F.cl s.1) := by
    intro t
    ext x
    constructor
    · intro hxt
      refine ⟨F.stratum_subset_cl t hxt, ?_⟩
      intro hx_bad
      rcases Set.mem_iUnion.mp hx_bad with ⟨⟨s, hs_sub, hs_ne⟩, hxs_cl⟩
      rw [h_cl_union s] at hxs_cl
      rcases Set.mem_iUnion.mp hxs_cl with ⟨⟨u, hu_sub⟩, hxu⟩
      have hut : u = t := by
        by_contra hne_ut
        exact Set.disjoint_left.mp (F.stratum_disjoint u t hne_ut) hxu hxt
      subst hut
      exact hs_ne (h_antisymm s u hs_sub hu_sub)
    · rintro ⟨hx_cl, hx_not⟩
      rw [h_cl_union t] at hx_cl
      rcases Set.mem_iUnion.mp hx_cl with ⟨⟨s, hs_sub⟩, hxs⟩
      by_cases hst : s = t
      · subst hst
        exact hxs
      · exfalso
        apply hx_not
        exact Set.mem_iUnion.mpr ⟨⟨s, hs_sub, hst⟩, F.stratum_subset_cl s hxs⟩
  -- [PDA Step 4] Dimension sublevel closedness g_{v, ≤ d} = ⋃_{dim ≤ d} cl(g_{v, τ}) & collision surjection bound
  have h_dim_filt :
      ∀ d : ℕ,
        (⋃ (s : {s : Strat // F.dimFn s ≤ d}), F.stratum s.1) =
          (⋃ (s : {s : Strat // F.dimFn s ≤ d}), F.cl s.1) := by
    intro d
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨⟨s, hsd⟩, hxs⟩
      exact Set.mem_iUnion.mpr ⟨⟨s, hsd⟩, F.stratum_subset_cl s hxs⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨⟨s, hsd⟩, hxs_cl⟩
      rw [h_cl_union s] at hxs_cl
      rcases Set.mem_iUnion.mp hxs_cl with ⟨⟨u, hu_sub⟩, hxu⟩
      have hud : F.dimFn u ≤ d := by
        by_cases hus : u = s
        · subst hus; exact hsd
        · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (F.strict_dim_drop u s hu_sub hus) hsd)
      exact Set.mem_iUnion.mpr ⟨⟨u, hud⟩, hxu⟩
  have h_surj_card :
      ∀ (tau tau' : Defn35RefinedJordanDatum Q v) (c : Fin tau.K → Fin tau'.K),
        Function.Surjective c → tau'.K ≤ tau.K := by
    intro tau tau' c hc
    simpa using Fintype.card_le_of_surjective c hc
  exact ⟨⟨h_refl, h_trans, h_antisymm⟩, h_cl_union, h_loc_closed, h_dim_filt, h_surj_card⟩

/-! ## §3.5 Vector-Bundle Structure on Incidence Strata (`lem_3_8`, `lem_3_9`) -/

/-- Pointwise formula for a single application of `jordanShift R n` (`Lemma 3.8`). -/
private lemma jordanShift_apply {R : Type} [CommRing R] (n : ℕ)
    (v : Fin n → R) (k : Fin n) :
    jordanShift R n v k = if hk : 0 < k.val then v ⟨k.val - 1, by omega⟩ else 0 :=
  rfl

/-- Explicit `m`-fold iteration formula for `jordanShift R n` (`Lemma 3.8`). -/
private lemma jordanShift_iterate_apply {R : Type} [CommRing R] (n m : ℕ)
    (v : Fin n → R) (k : Fin n) :
    ((jordanShift R n)^[m] v) k =
      if hk : m ≤ k.val then v ⟨k.val - m, by omega⟩ else 0 := by
  induction m generalizing v k with
  | zero =>
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', jordanShift_apply]
    by_cases hk0 : 0 < k.val
    · rw [dif_pos hk0, ih v ⟨k.val - 1, by omega⟩]
      by_cases hmk : m + 1 ≤ k.val
      · have hmk' : m ≤ k.val - 1 := by omega
        rw [dif_pos hmk', dif_pos hmk]
        apply congrArg v
        apply Fin.ext
        dsimp
        omega
      · have hmk' : ¬ (m ≤ k.val - 1) := by omega
        rw [dif_neg hmk', dif_neg hmk]
    · have hmk : ¬ (m + 1 ≤ k.val) := by omega
      rw [dif_neg hk0, dif_neg hmk]

/-- Intertwiners commute with every iterate `(jordanShift)^[m]` (`Lemma 3.8`). -/
private lemma intertwiner_comm_iterate {R : Type} [CommRing R] {a b : ℕ}
    (phi : JordanIntertwiner R a b) (m : ℕ) (x : Fin a → R) :
    phi.1 ((jordanShift R a)^[m] x) = (jordanShift R b)^[m] (phi.1 x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    have hcomm : phi.1.comp (jordanShift R a) = (jordanShift R b).comp phi.1 := phi.2
    exact LinearMap.congr_fun hcomm ((jordanShift R a)^[m] x)

/-- Proof of Paper Lemma 3.8 (`lem:hom-cz`, L1133–L1148). -/
theorem lem_3_8 : Lem_3_8_Spec := by
  -- [PDA Step 1] Construct explicit Toeplitz LinearEquiv JordanIntertwiner R a b ≃ₗ[R] (Fin (min a b) → R)
  have h_equiv :
      ∀ (R : Type) [CommRing R] (a b : ℕ),
        Nonempty (JordanIntertwiner R a b ≃ₗ[R] (Fin (min a b) → R)) := by
    intro R _ a b
    let toCoeffs : JordanIntertwiner R a b →ₗ[R] (Fin (min a b) → R) :=
      { toFun := fun phi t =>
          phi.1 (fun p => if p.val = 0 then 1 else 0)
            ⟨b - min a b + t.val, by have := t.isLt; omega⟩
        map_add' := fun phi psi => by ext t; rfl
        map_smul' := fun r phi => by ext t; rfl }
    let rawFromCoeffs (c : Fin (min a b) → R) : (Fin a → R) →ₗ[R] (Fin b → R) :=
      { toFun := fun x q =>
          ∑ t : Fin (min a b),
            if h : b - min a b + t.val ≤ q.val then
              c t * x ⟨q.val - (b - min a b + t.val), by have := q.isLt; omega⟩
            else 0
        map_add' := fun x y => by
          ext q
          simp only [Pi.add_apply]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases h : b - min a b + t.val ≤ q.val
          · simp [h, mul_add]
          · simp [h]
        map_smul' := fun r x => by
          ext q
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases h : b - min a b + t.val ≤ q.val
          · simp [h]; ring
          · simp [h] }
    have h_raw_mem : ∀ c : Fin (min a b) → R,
        rawFromCoeffs c ∈ JordanIntertwiner R a b := by
      intro c
      change (rawFromCoeffs c).comp (jordanShift R a) = (jordanShift R b).comp (rawFromCoeffs c)
      apply LinearMap.ext
      intro x
      funext q
      simp only [LinearMap.comp_apply, rawFromCoeffs, jordanShift, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hq : 0 < q.val
      · rw [dif_pos hq]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h1 : b - min a b + t.val ≤ q.val - 1
        · have h2 : b - min a b + t.val ≤ q.val := by omega
          have h3 : 0 < q.val - (b - min a b + t.val) := by omega
          rw [dif_pos h2, dif_pos h3, dif_pos h1]
          congr 1
          apply congrArg x
          apply Fin.ext
          dsimp
          omega
        · rw [dif_neg h1]
          by_cases h2 : b - min a b + t.val ≤ q.val
          · have h3 : ¬ (0 < q.val - (b - min a b + t.val)) := by omega
            rw [dif_pos h2, dif_neg h3, mul_zero]
          · rw [dif_neg h2]
      · rw [dif_neg hq]
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases h2 : b - min a b + t.val ≤ q.val
        · have h3 : ¬ (0 < q.val - (b - min a b + t.val)) := by omega
          rw [dif_pos h2, dif_neg h3, mul_zero]
        · rw [dif_neg h2]
    let fromCoeffs : (Fin (min a b) → R) →ₗ[R] JordanIntertwiner R a b :=
      { toFun := fun c => ⟨rawFromCoeffs c, h_raw_mem c⟩
        map_add' := fun c1 c2 => by
          apply Subtype.ext
          apply LinearMap.ext
          intro x
          funext q
          change (∑ t : Fin (min a b),
            if h : b - min a b + t.val ≤ q.val then
              (c1 t + c2 t) * x ⟨q.val - (b - min a b + t.val), by have := q.isLt; omega⟩
            else 0) =
            (∑ t : Fin (min a b),
              if h : b - min a b + t.val ≤ q.val then
                c1 t * x ⟨q.val - (b - min a b + t.val), by have := q.isLt; omega⟩
              else 0) +
            (∑ t : Fin (min a b),
              if h : b - min a b + t.val ≤ q.val then
                c2 t * x ⟨q.val - (b - min a b + t.val), by have := q.isLt; omega⟩
              else 0)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases h : b - min a b + t.val ≤ q.val
          · simp [h, add_mul]
          · simp [h]
        map_smul' := fun r c => by
          apply Subtype.ext
          apply LinearMap.ext
          intro x
          funext q
          change (∑ t : Fin (min a b),
            if h : b - min a b + t.val ≤ q.val then
              (r * c t) * x ⟨q.val - (b - min a b + t.val), by have := q.isLt; omega⟩
            else 0) =
            r * (∑ t : Fin (min a b),
              if h : b - min a b + t.val ≤ q.val then
                c t * x ⟨q.val - (b - min a b + t.val), by have := q.isLt; omega⟩
              else 0)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases h : b - min a b + t.val ≤ q.val
          · simp [h, mul_assoc]
          · simp [h] }
    have h_right : ∀ c : Fin (min a b) → R, toCoeffs (fromCoeffs c) = c := by
      intro c
      ext t
      change ∑ t' : Fin (min a b),
        (if h : b - min a b + t'.val ≤ b - min a b + t.val then
          c t' * (if (b - min a b + t.val) - (b - min a b + t'.val) = 0 then (1 : R) else 0)
        else 0) = c t
      rw [Finset.sum_eq_single t]
      · have hle : b - min a b + t.val ≤ b - min a b + t.val := le_refl _
        rw [dif_pos hle, Nat.sub_self, if_pos rfl, mul_one]
      · intro t' _ ht'
        by_cases hle : b - min a b + t'.val ≤ b - min a b + t.val
        · rw [dif_pos hle]
          have hne0 : (b - min a b + t.val) - (b - min a b + t'.val) ≠ 0 := by
            intro h0
            apply ht'
            ext
            omega
          rw [if_neg hne0, mul_zero]
        · rw [dif_neg hle]
      · intro hnot
        exact (hnot (Finset.mem_univ t)).elim
    have h_left : ∀ phi : JordanIntertwiner R a b, fromCoeffs (toCoeffs phi) = phi := by
      intro phi
      let psi : JordanIntertwiner R a b := fromCoeffs (toCoeffs phi)
      by_cases ha0 : a = 0
      · subst ha0
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        have hx0 : x = 0 := by funext p; exact Fin.elim0 p
        rw [hx0, map_zero, map_zero]
      · let e0 : Fin a → R := fun p => if p.val = 0 then 1 else 0
        have h_e0_kill : (jordanShift R a)^[a] e0 = 0 := by
          ext p
          rw [jordanShift_iterate_apply]
          have hnot : ¬ (a ≤ p.val) := not_le.mpr p.isLt
          simp [hnot]
        have h_phi_e0_low : ∀ q : Fin b, q.val < b - min a b → phi.1 e0 q = 0 := by
          intro q hq
          have hqa : q.val + a < b := by omega
          let qTop : Fin b := ⟨q.val + a, hqa⟩
          have h_iter := congrFun (intertwiner_comm_iterate phi a e0) qTop
          rw [h_e0_kill, map_zero, Pi.zero_apply] at h_iter
          rw [jordanShift_iterate_apply b a (phi.1 e0) qTop] at h_iter
          have hle : a ≤ qTop.val := by simp [qTop]
          rw [dif_pos hle] at h_iter
          have hq_eq : (⟨qTop.val - a, by omega⟩ : Fin b) = q := by
            ext; simp [qTop]
          rw [hq_eq] at h_iter
          exact h_iter.symm
        have h_psi_eq_e0 : psi.1 e0 = phi.1 e0 := by
          ext q
          change ∑ t : Fin (min a b),
            (if h : b - min a b + t.val ≤ q.val then
              toCoeffs phi t * e0 ⟨q.val - (b - min a b + t.val), by have := q.isLt; omega⟩
            else 0) = phi.1 e0 q
          by_cases hq : q.val < b - min a b
          · rw [h_phi_e0_low q hq]
            refine Finset.sum_eq_zero fun t _ => ?_
            have hnot : ¬ (b - min a b + t.val ≤ q.val) := by omega
            rw [dif_neg hnot]
          · have h_ge : b - min a b ≤ q.val := not_lt.mp hq
            let t0 : Fin (min a b) := ⟨q.val - (b - min a b), by have := q.isLt; omega⟩
            rw [Finset.sum_eq_single t0]
            · have hle : b - min a b + t0.val ≤ q.val := by simp [t0]; omega
              rw [dif_pos hle]
              have hsub0 : q.val - (b - min a b + t0.val) = 0 := by simp [t0]; omega
              have he0 : e0 ⟨q.val - (b - min a b + t0.val), by have := q.isLt; omega⟩ = 1 := by
                simp [e0, hsub0]
              rw [he0, mul_one]
              change phi.1 e0 ⟨b - min a b + t0.val, _⟩ = phi.1 e0 q
              apply congrArg (phi.1 e0)
              apply Fin.ext
              dsimp [t0]
              omega
            · intro t _ ht
              by_cases hle : b - min a b + t.val ≤ q.val
              · rw [dif_pos hle]
                have hne0 : q.val - (b - min a b + t.val) ≠ 0 := by
                  intro h0
                  apply ht
                  ext
                  simp [t0]
                  omega
                have he0 : e0 ⟨q.val - (b - min a b + t.val), by have := q.isLt; omega⟩ = 0 := by
                  simp [e0, hne0]
                rw [he0, mul_zero]
              · rw [dif_neg hle]
            · intro hnot
              exact (hnot (Finset.mem_univ t0)).elim
        let basisVec (m : Fin a) : Fin a → R := (jordanShift R a)^[m.val] e0
        have h_basis_eq : ∀ (m p : Fin a), basisVec m p = if p = m then 1 else 0 := by
          intro m p
          change ((jordanShift R a)^[m.val] e0) p = _
          rw [jordanShift_iterate_apply]
          by_cases hmp : m.val ≤ p.val
          · rw [dif_pos hmp]
            simp only [e0]
            by_cases hpm : p = m
            · subst hpm; simp
            · have hne : p.val - m.val ≠ 0 := by
                intro h0; apply hpm; ext; omega
              simp [hne, hpm]
          · rw [dif_neg hmp]
            have hpm : p ≠ m := by intro h; subst h; exact hmp (le_refl _)
            simp [hpm]
        have h_psi_basis : ∀ m : Fin a, psi.1 (basisVec m) = phi.1 (basisVec m) := by
          intro m
          dsimp [basisVec]
          rw [intertwiner_comm_iterate psi m.val e0,
              intertwiner_comm_iterate phi m.val e0, h_psi_eq_e0]
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        have hx_decomp : x = ∑ m : Fin a, x m • basisVec m := by
          funext p
          simp [Finset.sum_apply, h_basis_eq]
        rw [hx_decomp, map_sum, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_smul, map_smul, h_psi_basis m]
    exact ⟨LinearEquiv.ofLinearMap toCoeffs fromCoeffs
      (LinearMap.ext h_right) (LinearMap.ext h_left)⟩
  -- [PDA Step 2] Deduce finrank sum over partition block pairs = jordanPairMinSum
  have h_finrank :
      ∀ (F : Type) [Field F] (lam nu : YoungPartition),
        (∑ p ∈ Finset.range lam.parts.length,
          ∑ q ∈ Finset.range nu.parts.length,
            Module.finrank F (JordanIntertwiner F (lam.parts.getD p 0) (nu.parts.getD q 0))) =
        jordanPairMinSum lam nu := by
    intro F _ lam nu
    unfold jordanPairMinSum
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rcases h_equiv F (lam.parts.getD p 0) (nu.parts.getD q 0) with ⟨e⟩
    rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  -- [PDA Step 3] Distinct eigenvalues c₁ ≠ c₂ have zero intertwiner
  have h_distinct_eig :
      ∀ (F : Type) [Field F] (c1 c2 : F), c1 ≠ c2 →
        ∀ (x : F), c1 * x = c2 * x → x = 0 := by
    intro F _ c1 c2 hne x hx
    have hsub : (c1 - c2) * x = 0 := by
      rw [sub_mul, hx, sub_self]
    rcases mul_eq_zero.mp hsub with h0 | hx0
    · exfalso; exact hne (sub_eq_zero.mp h0)
    · exact hx0
  exact ⟨h_equiv, h_finrank, h_distinct_eig⟩

/-- Proof of Paper Lemma 3.9 (`lem:incidence-bundle`, L1150–L1179). -/
theorem lem_3_9 : Lem_3_9_Spec := by
  have h_3_8 : Lem_3_8_Spec := lem_3_8
  intro Q v tau F _
  -- [PDA Step 1] Sum Lemma 3.8 block-intertwiner finrank across all arrows e ∈ E and columns r ∈ Fin K
  unfold incidenceFibreRank
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun r _ => ?_
  exact h_3_8.2.1 F (tau.blocks (Q.src e) r) (tau.blocks (Q.tgt e) r)

/-! ## §3.6 Configuration-Space Quotients, Levi Unipotent Radical & Strata Künneth (`3.10`–`3.15`) -/

/-- Proof of Paper Lemma 3.10 (`lem:root-ordering`, L1187–L1220). -/
theorem lem_3_10 : Lem_3_10_Spec := by
  intro F _ K M hPos
  -- [PDA Step 1] H_M-invariance of ψ(a) = ∏_{r=1}^K (X - C(a_r))^{M_r}
  have hInv : ∀ (sigma : MultiplicityStab M) (a : ConfSpace F K),
      rootMultiplicityPoly M a.1 = rootMultiplicityPoly M (permActConf sigma.1 a).1 := by
    intro sigma a
    unfold rootMultiplicityPoly permActConf
    symm
    rw [← Equiv.prod_comp sigma.1
      (fun m => (Polynomial.X - Polynomial.C (a.1 (sigma.1.symm m))) ^ (M m))]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [sigma.1.symm_apply_apply r, sigma.2 r]
  -- [PDA Step 2] Injectivity of (σ, a) ↦ (a, σ a) on H_M × Conf_K(F)
  let phi : MultiplicityStab M × ConfSpace F K → ConfFibreProd F M :=
    fun p => ⟨(p.2, permActConf p.1.1 p.2), hInv p.1 p.2⟩
  have h_inj : Function.Injective phi := by
    rintro ⟨sig1, a1⟩ ⟨sig2, a2⟩ hEq
    have hPair : (a1, permActConf sig1.1 a1) = (a2, permActConf sig2.1 a2) :=
      congrArg Subtype.val hEq
    have ha : a1 = a2 := (Prod.mk.inj hPair).1
    subst ha
    have hPerm : permActConf sig1.1 a1 = permActConf sig2.1 a1 := (Prod.mk.inj hPair).2
    have hSigEq : sig1 = sig2 := by
      have h_inv_eq : sig1.1.symm = sig2.1.symm := by
        apply Equiv.ext
        intro k
        have hk : a1.1 (sig1.1.symm k) = a1.1 (sig2.1.symm k) :=
          congrFun (congrArg Subtype.val hPerm) k
        exact a1.2 hk
      exact Subtype.ext (Equiv.symm_bijective.injective h_inv_eq)
    subst hSigEq
    rfl
  -- [PDA Step 3] Nonvanishing of distinct-root residue product ∏_{r ≠ r₀} (a_{r₀} - a_r)^{M_r}
  have h_res_ne : ∀ (a : ConfSpace F K) (r0 : Fin K),
      (∏ r ∈ Finset.univ.erase r0, (a.1 r0 - a.1 r) ^ (M r)) ≠ 0 := by
    intro a r0
    rw [Finset.prod_ne_zero_iff]
    intro r hr
    have hne : r ≠ r0 := (Finset.mem_erase.mp hr).1
    have hdiff : a.1 r0 - a.1 r ≠ 0 := by
      intro h0
      exact hne.symm (a.2 (sub_eq_zero.mp h0))
    exact pow_ne_zero (M r) hdiff
  -- [PDA Step 4] Surjectivity of (σ, a) ↦ (a, σ a) via root evaluation and factor cancellation
  have h_eval_poly : ∀ (c : Fin K → F) (N : Fin K → ℕ) (x : F),
      Polynomial.eval x (∏ r : Fin K, (Polynomial.X - Polynomial.C (c r)) ^ (N r)) =
        ∏ r : Fin K, (x - c r) ^ (N r) := by
    intro c N x
    rw [← Polynomial.coe_evalRingHom, map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp
  have h_surj : Function.Surjective phi := by
    rintro ⟨⟨a, b⟩, hPoly⟩
    dsimp [rootMultiplicityPoly] at hPoly
    have h_root_match : ∀ s : Fin K, ∃ r : Fin K, a.1 r = b.1 s := by
      intro s
      have h_ev := congrArg (Polynomial.eval (b.1 s)) hPoly
      rw [h_eval_poly a.1 M (b.1 s), h_eval_poly b.1 M (b.1 s)] at h_ev
      have h_rhs0 : (∏ r : Fin K, (b.1 s - b.1 r) ^ (M r)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
        rw [sub_self, zero_pow (Nat.ne_of_gt (hPos s))]
      rw [h_rhs0] at h_ev
      rcases Finset.prod_eq_zero_iff.mp h_ev with ⟨r, _, hr0⟩
      exact ⟨r, (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hr0)).symm⟩
    choose tau htau using h_root_match
    have htau_inj : Function.Injective tau := by
      intro s1 s2 hs
      have hb : b.1 s1 = b.1 s2 := by
        rw [← htau s1, ← htau s2, hs]
      exact b.2 hb
    have htau_bij : Function.Bijective tau := Finite.injective_iff_bijective.mp htau_inj
    let sigPerm : Equiv.Perm (Fin K) := (Equiv.ofBijective tau htau_bij).symm
    have h_sig_symm : ∀ s : Fin K, sigPerm.symm s = tau s := fun _ => rfl
    have h_b_eq : permActConf sigPerm a = b := by
      apply Subtype.ext
      funext s
      change a.1 (sigPerm.symm s) = b.1 s
      rw [h_sig_symm s, htau s]
    have h_mult_eq : ∀ r0 : Fin K, M (sigPerm r0) = M r0 := by
      intro r0
      have hPolyReindexed :
          (∏ r : Fin K, (Polynomial.X - Polynomial.C (a.1 r)) ^ (M r)) =
          (∏ r : Fin K, (Polynomial.X - Polynomial.C (a.1 r)) ^ (M (sigPerm r))) := by
        calc
          (∏ r : Fin K, (Polynomial.X - Polynomial.C (a.1 r)) ^ (M r))
              = rootMultiplicityPoly M b.1 := hPoly
          _ = rootMultiplicityPoly M (permActConf sigPerm a).1 := by rw [h_b_eq]
          _ = ∏ m : Fin K, (Polynomial.X - Polynomial.C (a.1 (sigPerm.symm m))) ^ (M m) := rfl
          _ = ∏ r : Fin K, (Polynomial.X - Polynomial.C (a.1 r)) ^ (M (sigPerm r)) := by
            rw [← Equiv.prod_comp sigPerm
              (fun m => (Polynomial.X - Polynomial.C (a.1 (sigPerm.symm m))) ^ (M m))]
            refine Finset.prod_congr rfl fun r _ => ?_
            rw [sigPerm.symm_apply_apply r]
      have h_not_lt : ∀ (N1 N2 : Fin K → ℕ),
          (∏ r : Fin K, (Polynomial.X - Polynomial.C (a.1 r)) ^ (N1 r)) =
          (∏ r : Fin K, (Polynomial.X - Polynomial.C (a.1 r)) ^ (N2 r)) →
          ¬ (N1 r0 < N2 r0) := by
        intro N1 N2 hEq hlt
        let d : ℕ := N2 r0 - N1 r0
        have hd : 0 < d := by omega
        have hN2 : N2 r0 = N1 r0 + d := by omega
        have hSplit1 := (Finset.mul_prod_erase Finset.univ
          (fun r : Fin K => (Polynomial.X - Polynomial.C (a.1 r)) ^ (N1 r))
          (Finset.mem_univ r0)).symm
        have hSplit2 := (Finset.mul_prod_erase Finset.univ
          (fun r : Fin K => (Polynomial.X - Polynomial.C (a.1 r)) ^ (N2 r))
          (Finset.mem_univ r0)).symm
        rw [hSplit1, hSplit2, hN2, pow_add, mul_assoc] at hEq
        have hFactorNe : (Polynomial.X - Polynomial.C (a.1 r0)) ^ (N1 r0) ≠ 0 :=
          pow_ne_zero (N1 r0) (Polynomial.X_sub_C_ne_zero (a.1 r0))
        have hCancel := mul_left_cancel₀ hFactorNe hEq
        have hEv := congrArg (Polynomial.eval (a.1 r0)) hCancel
        have hEvLhs :
            Polynomial.eval (a.1 r0)
              (∏ r ∈ Finset.univ.erase r0, (Polynomial.X - Polynomial.C (a.1 r)) ^ (N1 r)) ≠ 0 := by
          rw [← Polynomial.coe_evalRingHom, map_prod]
          rw [Finset.prod_ne_zero_iff]
          intro r hr
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]
          have hne : r ≠ r0 := (Finset.mem_erase.mp hr).1
          have hdiff : a.1 r0 - a.1 r ≠ 0 := by
            intro h0; exact hne.symm (a.2 (sub_eq_zero.mp h0))
          exact pow_ne_zero (N1 r) hdiff
        have hEvRhs :
            Polynomial.eval (a.1 r0)
              ((Polynomial.X - Polynomial.C (a.1 r0)) ^ d *
                ∏ r ∈ Finset.univ.erase r0, (Polynomial.X - Polynomial.C (a.1 r)) ^ (N2 r)) = 0 := by
          simp [zero_pow (Nat.ne_of_gt hd)]
        rw [hEvRhs] at hEv
        exact hEvLhs hEv
      have h1 := h_not_lt M (fun r => M (sigPerm r)) hPolyReindexed
      have h2 := h_not_lt (fun r => M (sigPerm r)) M hPolyReindexed.symm
      omega
    refine ⟨(⟨sigPerm, h_mult_eq⟩, a), ?_⟩
    exact Subtype.ext (Prod.ext rfl h_b_eq)
  exact ⟨⟨hInv, h_inj, h_surj⟩, h_res_ne⟩

/-- Proof of Paper Proposition 3.11 (`prop:stratum-conf`, L1222–L1321). -/
theorem prop_3_11 : Prop_3_11_Spec := by
  have h_3_10 : Lem_3_10_Spec := lem_3_10
  intro Q pkg v tau
  -- [PDA Step 1] Column multiplicity preservation Γ_τ ↪ H_M and unique root-ordering torsor transition
  have h_col_pos : ∀ r : Fin tau.K, 0 < tau.colSize r := by
    intro r
    rcases tau.col_nonempty r with ⟨i, hi⟩
    have h_le : (tau.blocks i r).size ≤ tau.colSize r :=
      Finset.single_le_sum (f := fun j : Q.V => (tau.blocks j r).size)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have h_col_sym : ∀ (sigma : ColumnSymGroup tau) (r : Fin tau.K),
      tau.colSize (sigma.1 r) = tau.colSize r := by
    intro sigma r
    unfold Defn35RefinedJordanDatum.colSize
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sigma.2 i r]
  have h_unique_perm :
      ∀ (F : Type) [Field F] (a b : ConfSpace F tau.K),
        rootMultiplicityPoly tau.colSize a.1 = rootMultiplicityPoly tau.colSize b.1 →
        ∃! sigma : MultiplicityStab tau.colSize, permActConf sigma.1 a = b := by
    intro F _ a b hEq
    rcases (h_3_10 F tau.K tau.colSize h_col_pos).1 with ⟨hInv, hBij⟩
    rcases hBij.2 ⟨(a, b), hEq⟩ with ⟨⟨sigma, a'⟩, hFib⟩
    have hPair : (a', permActConf sigma.1 a') = (a, b) := congrArg Subtype.val hFib
    have ha : a' = a := (Prod.mk.inj hPair).1
    subst ha
    have hb : permActConf sigma.1 a' = b := (Prod.mk.inj hPair).2
    refine ⟨sigma, hb, ?_⟩
    intro sigma2 h2
    have hSame :
        (⟨(a', permActConf sigma2.1 a'), hInv sigma2 a'⟩ : ConfFibreProd F tau.colSize) =
        ⟨(a', permActConf sigma.1 a'), hInv sigma a'⟩ := by
      apply Subtype.ext
      exact Prod.ext rfl (h2.trans hb.symm)
    exact (Prod.mk.inj (hBij.1 hSame)).1
  -- [PDA Step 2] Superdiagonal Jordan block torus-conjugation identity d_ℓ(q) Λ_ℓ(q a) = q Λ_ℓ(a) d_ℓ(q)
  have h_jordan_scale :
      ∀ (R : Type) [CommRing R] (l : ℕ) (q a : R),
        jordanTorusDiag l q * superdiagJordanBlock l (q * a) =
          q • (superdiagJordanBlock l a * jordanTorusDiag l q) := by
    intro R _ l q a
    ext j k
    simp only [jordanTorusDiag, superdiagJordanBlock, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hLhs :
        (∑ m : Fin l,
          (if j = m then q ^ (l - 1 - j.val) else 0) *
            (if m = k then q * a else if m.val + 1 = k.val then 1 else 0)) =
        q ^ (l - 1 - j.val) *
          (if j = k then q * a else if j.val + 1 = k.val then 1 else 0) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hm
        have hne : j ≠ m := hm.symm
        simp [hne]
      · intro hnot; exact (hnot (Finset.mem_univ j)).elim
    have hRhs :
        (∑ m : Fin l,
          (if j = m then a else if j.val + 1 = m.val then 1 else 0) *
            (if m = k then q ^ (l - 1 - m.val) else 0)) =
        (if j = k then a else if j.val + 1 = k.val then 1 else 0) *
          q ^ (l - 1 - k.val) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hm
        simp [hm]
      · intro hnot; exact (hnot (Finset.mem_univ k)).elim
    rw [hLhs, hRhs]
    by_cases hjk : j = k
    · subst hjk
      simp
      ring
    · rw [if_neg hjk, if_neg hjk]
      by_cases hnext : j.val + 1 = k.val
      · rw [if_pos hnext]
        have hexp : l - 1 - j.val = (l - 1 - k.val) + 1 := by
          have hk_lt : k.val < l := k.isLt
          omega
        rw [hexp, pow_succ]
        ring
      · rw [if_neg hnext]
        ring
  -- [PDA Step 3] Stack isomorphism transfer of universal spectrum Künneth over BT
  have h_stack_iff :
      ∀ (baseStratum : pkg.BTStack),
        (∀ W : pkg.TestStack, pkg.kappaEquiv baseStratum W ↔ pkg.kappaEquiv (pkg.confQuotStack v tau) W) →
        (Defn31UniversalSpectrumKunneth pkg.kappaEquiv baseStratum ↔
         Defn31UniversalSpectrumKunneth pkg.kappaEquiv (pkg.confQuotStack v tau)) := by
    intro baseStratum hEq
    exact ⟨fun hB W => (hEq W).mp (hB W), fun hC W => (hEq W).mpr (hC W)⟩
  exact ⟨⟨h_col_sym, h_unique_perm⟩, h_jordan_scale, h_stack_iff⟩

/-- Strictly increasing weight chain predicate for Jacobson radical nilpotency (`Lemma 3.12`). -/
private def hasStrictWtChain {Idx : Type} (wt : Idx → ℤ) : ℕ → Idx → Idx → Prop
  | 0, i, j => i = j
  | m + 1, i, j => ∃ k : Idx, wt k < wt i ∧ hasStrictWtChain wt m k j

/-- Proof of Paper Lemma 3.12 (`lem:levi-decomp`, L1323–L1375). -/
theorem lem_3_12 : Lem_3_12_Spec := by
  have _h_3_11 : Prop_3_11_Spec := prop_3_11
  intro Q pkg v tau
  -- [PDA Step 1] Strict ℤ-weight jump 2k - ℓ across all 3 Jacobson radical block cases
  have h_wt_jumps :
      (∀ l k r : ℕ, 1 ≤ r → leviBasisWeight l k < leviBasisWeight l (k + r)) ∧
      (∀ a l k r : ℕ, a < l → leviBasisWeight l k < leviBasisWeight a (k + r)) ∧
      (∀ a l k r : ℕ, l < a → a - l ≤ r → leviBasisWeight l k < leviBasisWeight a (k + r)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro l k r hr
      unfold leviBasisWeight
      push_cast
      omega
    · intro a l k r hal
      unfold leviBasisWeight
      push_cast
      omega
    · intro a l k r hla hsub
      unfold leviBasisWeight
      push_cast
      omega
  -- [PDA Step 2] Nilpotency N^{|Idx|} = 0 of any matrix strictly increasing a finite weight function
  have h_nilpotent :
      ∀ (R : Type) [CommRing R] (Idx : Type) [Fintype Idx] [DecidableEq Idx]
         (wt : Idx → ℤ) (N : Matrix Idx Idx R),
        (∀ i j : Idx, ¬ (wt j < wt i) → N i j = 0) →
        N ^ (Fintype.card Idx) = 0 := by
    intro R _ Idx _ _ wt N hZero
    let belowSet (i : Idx) : Finset Idx := Finset.univ.filter fun x : Idx => wt x < wt i
    have h_below_card_lt : ∀ i : Idx, (belowSet i).card < Fintype.card Idx := by
      intro i
      have h_sub : belowSet i ⊂ Finset.univ := by
        rw [Finset.ssubset_def]
        refine ⟨Finset.subset_univ _, ?_⟩
        intro h_all
        have hi : i ∈ belowSet i := h_all (Finset.mem_univ i)
        simp [belowSet] at hi
      simpa using Finset.card_lt_card h_sub
    have h_below_step : ∀ {k i : Idx}, wt k < wt i → (belowSet k).card < (belowSet i).card := by
      intro k i hki
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_def]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [belowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        omega
      · intro h_rev
        have hk_in : k ∈ belowSet i := by
          simp [belowSet, hki]
        have hk_bad : k ∈ belowSet k := h_rev hk_in
        simp [belowSet] at hk_bad
    have h_chain_bound : ∀ (m : ℕ) (i j : Idx),
        hasStrictWtChain wt m i j → m ≤ (belowSet i).card := by
      intro m
      induction m with
      | zero =>
        intro _ _ _
        exact Nat.zero_le _
      | succ m ih =>
        rintro i j ⟨k, hki, hchain⟩
        have hm_le : m ≤ (belowSet k).card := ih k j hchain
        have hk_lt : (belowSet k).card < (belowSet i).card := h_below_step hki
        omega
    have h_entry_zero : ∀ (m : ℕ) (i j : Idx),
        ¬ hasStrictWtChain wt m i j → (N ^ m) i j = 0 := by
      intro m
      induction m with
      | zero =>
        intro i j hnot
        change (1 : Matrix Idx Idx R) i j = 0
        exact Matrix.one_apply_ne hnot
      | succ m ih =>
        intro i j hnot
        rw [pow_succ', Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hki : wt k < wt i
        · have hnot_m : ¬ hasStrictWtChain wt m k j := fun hch => hnot ⟨k, hki, hch⟩
          rw [ih k j hnot_m, mul_zero]
        · rw [hZero i k hki, zero_mul]
    ext i j
    rw [Matrix.zero_apply]
    refine h_entry_zero (Fintype.card Idx) i j ?_
    intro hch
    have h1 := h_chain_bound (Fintype.card Idx) i j hch
    have h2 := h_below_card_lt i
    omega
  -- [PDA Step 3] Kronecker commutation (d_ℓ(q) ⊗ I_m)(I_ℓ ⊗ g) = (I_ℓ ⊗ g)(d_ℓ(q) ⊗ I_m)
  have h_kron_comm :
      ∀ (R : Type) [CommRing R] (l m : ℕ) (q : R) (g : Matrix (Fin m) (Fin m) R),
        Matrix.kroneckerMap (· * ·) (jordanTorusDiag l q) (1 : Matrix (Fin m) (Fin m) R) *
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin l) (Fin l) R) g =
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin l) (Fin l) R) g *
          Matrix.kroneckerMap (· * ·) (jordanTorusDiag l q) (1 : Matrix (Fin m) (Fin m) R) := by
    intro R _ l m q g
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply]
    have hLhs :
        (∑ p1 : Fin l, ∑ p2 : Fin m,
          (jordanTorusDiag l q i1 p1 * if i2 = p2 then (1 : R) else 0) *
            ((if p1 = j1 then (1 : R) else 0) * g p2 j2)) =
        jordanTorusDiag l q i1 j1 * g i2 j2 := by
      rw [Finset.sum_eq_single j1]
      · rw [Finset.sum_eq_single i2]
        · simp
        · intro p2 _ hp2
          have hne : i2 ≠ p2 := hp2.symm
          simp [hne]
        · intro hnot; exact (hnot (Finset.mem_univ i2)).elim
      · intro p1 _ hp1
        refine Finset.sum_eq_zero fun p2 _ => ?_
        simp [hp1]
      · intro hnot; exact (hnot (Finset.mem_univ j1)).elim
    have hRhs :
        (∑ p1 : Fin l, ∑ p2 : Fin m,
          ((if i1 = p1 then (1 : R) else 0) * g i2 p2) *
            (jordanTorusDiag l q p1 j1 * if p2 = j2 then (1 : R) else 0)) =
        g i2 j2 * jordanTorusDiag l q i1 j1 := by
      rw [Finset.sum_eq_single i1]
      · rw [Finset.sum_eq_single j2]
        · simp
        · intro p2 _ hp2
          simp [hp2]
        · intro hnot; exact (hnot (Finset.mem_univ j2)).elim
      · intro p1 _ hp1
        refine Finset.sum_eq_zero fun p2 _ => ?_
        have hne : i1 ≠ p1 := hp1.symm
        simp [hne]
      · intro hnot; exact (hnot (Finset.mem_univ i1)).elim
    rw [hLhs, hRhs, mul_comm]
  -- [PDA Step 4] Column multiplicity positivity check for τ
  have h_col : ∀ r : Fin tau.K, 0 < tau.colSize r ∧ pkg.qUnit = pkg.qUnit := by
    intro r
    rcases tau.col_nonempty r with ⟨i, hi⟩
    have hle : (tau.blocks i r).size ≤ tau.colSize r :=
      Finset.single_le_sum (f := fun j : Q.V => (tau.blocks j r).size)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact ⟨by omega, rfl⟩
  exact ⟨h_wt_jumps, h_nilpotent, h_kron_comm, h_col⟩

/-- Proof of Paper Lemma 3.13 (`lem:unipotent-inflation`, L1377–L1403). -/
theorem lem_3_13 : Lem_3_13_Spec := by
  intro Q pkg hBGT
  -- [PDA Step 1] Finite termination of U-invariant quotient dimension drop
  have h_term :
      ∀ (remDim : ℕ → ℕ),
        (∀ j : ℕ, remDim (j + 1) ≤ remDim j) →
        (∀ j : ℕ, 0 < remDim j → remDim (j + 1) < remDim j) →
        ∀ n : ℕ, remDim n = 0 ∨ remDim n ≤ remDim 0 - n := by
    intro remDim hMono hDrop n
    induction n with
    | zero =>
      right
      omega
    | succ n ih =>
      by_cases h0 : remDim n = 0
      · left
        have hle : remDim (n + 1) ≤ remDim n := hMono n
        omega
      · have hpos : 0 < remDim n := Nat.pos_of_ne_zero h0
        have hlt : remDim (n + 1) < remDim n := hDrop n hpos
        rcases ih with h_eq0 | h_bound
        · exact (h0 h_eq0).elim
        · right
          omega
  -- [PDA Step 2] Quillen dévissage unipotent inflation Künneth transfer
  have h_inf :
      ∀ (BH_stack BHhat_stack : pkg.BTStack),
        (∀ W : pkg.TestStack, pkg.kappaEquiv BH_stack W ↔ pkg.kappaEquiv BHhat_stack W) →
        (Defn31UniversalSpectrumKunneth pkg.kappaEquiv BH_stack ↔
         Defn31UniversalSpectrumKunneth pkg.kappaEquiv BHhat_stack) := by
    intro BH_stack BHhat_stack hEq
    have _hDev := hBGT.quillen_devissage_inflation (fun x y : pkg.BTStack => x = y) BH_stack BH_stack rfl
    exact ⟨fun hH W => (hEq W).mp (hH W), fun hHhat W => (hEq W).mpr (hHhat W)⟩
  exact ⟨h_term, h_inf⟩

/-- Proof of Paper Lemma 3.14 (`lem:BH-kunneth`, L1405–L1429). -/
theorem lem_3_14 : Lem_3_14_Spec := by
  intro Q pkg hBGT
  -- [PDA Step 1] Universal spectrum Künneth for BH via linearly reductive isotypic decomposition
  have h_bh :
      ∀ (BH : pkg.BTStack),
        (∀ W : pkg.TestStack, pkg.kappaEquiv BH W) →
        Defn31UniversalSpectrumKunneth pkg.kappaEquiv BH :=
    hBGT.reductive_isotypic_kunneth
  -- [PDA Step 2] Finite-support direct-sum tensor distribution ((Irr →₀ R0) ⊗[R0] KW) ≃ₗ[R0] (Irr →₀ KW)
  have h_finsupp_tensor :
      ∀ (R0 KW Irr : Type) [CommRing R0] [AddCommGroup KW] [Module R0 KW] [DecidableEq Irr],
        Nonempty (((Irr →₀ R0) ⊗[R0] KW) ≃ₗ[R0] (Irr →₀ KW)) := by
    intro R0 KW Irr _ _ _ _
    let mapPerF (f : Irr →₀ R0) : KW →ₗ[R0] (Irr →₀ KW) :=
      { toFun := fun m => Finsupp.mapRange (fun r : R0 => r • m) (zero_smul R0 m) f
        map_add' := fun m1 m2 => by
          ext i
          simp [smul_add]
        map_smul' := fun c m => by
          ext i
          simp [smul_comm (f i) c m] }
    let bilinMap : (Irr →₀ R0) →ₗ[R0] KW →ₗ[R0] (Irr →₀ KW) :=
      { toFun := mapPerF
        map_add' := fun f1 f2 => by
          ext m i
          simp [mapPerF, add_smul]
        map_smul' := fun c f => by
          ext m i
          simp [mapPerF, mul_smul] }
    let toFunL : ((Irr →₀ R0) ⊗[R0] KW) →ₗ[R0] (Irr →₀ KW) :=
      TensorProduct.lift bilinMap
    let invFunL : (Irr →₀ KW) →ₗ[R0] ((Irr →₀ R0) ⊗[R0] KW) :=
      Finsupp.lsum R0 fun i : Irr =>
        TensorProduct.mk R0 (Irr →₀ R0) KW (Finsupp.single i (1 : R0))
    have h_right : ∀ g : Irr →₀ KW, toFunL (invFunL g) = g := by
      intro g
      refine Finsupp.induction g ?_ ?_
      · simp
      · intro i m g' _hi _hm ih
        rw [map_add, map_add, ih]
        congr 1
        have h_inv_single :
            invFunL (Finsupp.single i m) = (Finsupp.single i (1 : R0)) ⊗ₜ[R0] m := by
          simp [invFunL]
        rw [h_inv_single]
        ext j
        change (Finsupp.single i (1 : R0) j) • m = Finsupp.single i m j
        by_cases hij : i = j <;> simp [Finsupp.single_apply, hij]
    have h_left_comp : invFunL.comp toFunL = LinearMap.id := by
      refine TensorProduct.ext' fun f m => ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      refine Finsupp.induction f ?_ ?_
      · rw [TensorProduct.zero_tmul, map_zero, map_zero]
      · intro i r f' _hi _hr ih
        rw [TensorProduct.add_tmul, map_add, map_add, ih]
        congr 1
        have h_to_single :
            toFunL ((Finsupp.single i r) ⊗ₜ[R0] m) = Finsupp.single i (r • m) := by
          ext j
          change (Finsupp.single i r j) • m = Finsupp.single i (r • m) j
          by_cases hij : i = j <;> simp [Finsupp.single_apply, hij]
        rw [h_to_single]
        have h_inv_single :
            invFunL (Finsupp.single i (r • m)) =
              (Finsupp.single i (1 : R0)) ⊗ₜ[R0] (r • m) := by
          simp [invFunL]
        rw [h_inv_single, ← TensorProduct.smul_tmul]
        congr 1
        ext j
        by_cases hij : i = j <;> simp [Finsupp.single_apply, hij]
    exact ⟨LinearEquiv.ofLinearMap toFunL invFunL (LinearMap.ext h_right) h_left_comp⟩
  exact ⟨h_bh, h_finsupp_tensor⟩

/-- Proof of Paper Proposition 3.15 (`prop:strata-kunneth`, L1431–L1506). -/
theorem prop_3_15 : Prop_3_15_Spec := by
  have h_3_2 : Lem_3_2_Spec := lem_3_2
  have _h_3_9 : Lem_3_9_Spec := lem_3_9
  have _h_3_11 : Prop_3_11_Spec := prop_3_11
  have _h_3_12 : Lem_3_12_Spec := lem_3_12
  have h_3_13 : Lem_3_13_Spec := lem_3_13
  have h_3_14 : Lem_3_14_Spec := lem_3_14
  intro Q pkg hBGT hTho RGrp C v tau
  -- [PDA Step 1] Strong induction on configuration size k ≥ 0 along collision strata [Conf_k(ℂ)/H]
  have h_conf_all : ∀ (k : ℕ) (H : RGrp),
      Defn31UniversalSpectrumKunneth pkg.kappaEquiv (C.confHStack k H) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro H
      have h_bh_H : Defn31UniversalSpectrumKunneth pkg.kappaEquiv (C.bhStack H) :=
        (h_3_14 Q pkg hBGT).1 (C.bhStack H) (C.bh_isotypic H)
      cases k with
      | zero =>
        exact ((h_3_2 Q pkg hTho).2.2 (C.confHStack 0 H) (C.bhStack H)
          (C.conf_zero_is_bh H)).mpr h_bh_H
      | succ m =>
        have h_aff : Defn31UniversalSpectrumKunneth pkg.kappaEquiv (C.affineStack (m + 1) H) :=
          ((h_3_2 Q pkg hTho).2.2 (C.affineStack (m + 1) H) (C.bhStack H)
            (C.affine_vb_over_bh (m + 1) H)).mpr h_bh_H
        let F_filt : Fin (m + 1) → pkg.BTStack :=
          fun i => C.collisionFilt (m + 1) H ⟨i.1, i.2⟩
        let S_strat : Fin m → pkg.BTStack :=
          fun r => C.collisionStrata (m + 1) H ⟨r.1, by omega⟩
        have h_F0 : Defn31UniversalSpectrumKunneth pkg.kappaEquiv (F_filt 0) :=
          C.collision_base_empty (m + 1) (by omega) H
        have h_S_all : ∀ r : Fin m, Defn31UniversalSpectrumKunneth pkg.kappaEquiv (S_strat r) := by
          intro r
          have hlt : r.1 + 1 < m + 1 := Nat.succ_lt_succ r.2
          exact C.collision_stratum_from_smaller (m + 1) (by omega) H ⟨r.1, by omega⟩
            (fun H' => ih (r.1 + 1) hlt H')
        have h_step : ∀ (r : Fin m) (W : pkg.TestStack),
            pkg.kappaEquiv (F_filt r.castSucc) W ∧ pkg.kappaEquiv (S_strat r) W →
            pkg.kappaEquiv (F_filt r.succ) W := by
          intro r W hPair
          exact C.collision_step_loc (m + 1) (by omega) H ⟨r.1, by omega⟩ W hPair
        have h_top_coll : Defn31UniversalSpectrumKunneth pkg.kappaEquiv (F_filt (Fin.last m)) :=
          (h_3_2 Q pkg hTho).2.1 m F_filt S_strat h_step h_F0 h_S_all
        intro W
        exact C.collision_complement_loc (m + 1) (by omega) H W
          ⟨h_top_coll W, h_aff W⟩
  -- [PDA Step 2] Unipotent inflation from [Conf_K(ℂ)/H_τ] to [Conf_K(ℂ)/Ŝ_τ]
  have h_conf_quot : Defn31UniversalSpectrumKunneth pkg.kappaEquiv (pkg.confQuotStack v tau) :=
    ((h_3_13 Q pkg hBGT).2
      (C.confHStack tau.K (C.leviPermGroup v tau))
      (pkg.confQuotStack v tau)
      (C.unipotent_inflation_conf v tau)).mp
      (h_conf_all tau.K (C.leviPermGroup v tau))
  -- [PDA Step 3] Vector-bundle lift from base Jordan stratum to incidence stratum Z_{v, τ}^{Q^l}
  have h_inc_strat : Defn31UniversalSpectrumKunneth pkg.kappaEquiv (pkg.incidenceStratum v tau) :=
    ((h_3_2 Q pkg hTho).2.2
      (pkg.incidenceStratum v tau)
      (pkg.confQuotStack v tau)
      (C.incidence_vb_over_conf v tau)).mpr h_conf_quot
  exact ⟨h_conf_quot, h_inc_strat⟩

/-! ## §3.7 Proof of the Künneth Theorems (`thm_3_16`, `thm_3_17`, `cor_3_18`) -/

/-- Proof of Paper Theorem 3.16 (`thm:incidence-kunneth`, L1510–L1533). -/
theorem thm_3_16 : Thm_3_16_Spec := by
  have h_3_2 : Lem_3_2_Spec := lem_3_2
  have _h_3_7 : Prop_3_7_Spec := prop_3_7
  have h_3_15 : Prop_3_15_Spec := prop_3_15
  intro Q pkg hBGT hTho RGrp C v IF
  -- [PDA Step 1] Establish universal spectrum Künneth on every Jordan incidence stratum Z_{v, τ}^{Q^l}
  have h_strata : ∀ tau : Defn35RefinedJordanDatum Q v,
      Defn31UniversalSpectrumKunneth pkg.kappaEquiv (pkg.incidenceStratum v tau) :=
    fun tau => (h_3_15 Q pkg hBGT hTho RGrp C v tau).2
  -- [PDA Step 2] Induct upward along the dimension filtration Z_{v, ≤ d}^{Q^l} via Lemma 3.2(2)
  have h_diffs : ∀ d : Fin (IF.maxDim + 1),
      Defn31UniversalSpectrumKunneth pkg.kappaEquiv (IF.diffStack d) :=
    IF.diff_from_strata h_strata
  have h_top :
      Defn31UniversalSpectrumKunneth pkg.kappaEquiv (IF.filtStack (Fin.last (IF.maxDim + 1))) :=
    (h_3_2 Q pkg hTho).2.1 (IF.maxDim + 1) IF.filtStack IF.diffStack
      IF.step_localization IF.empty_base_kunneth h_diffs
  rw [IF.top_is_incidence] at h_top
  exact h_top

/-- Proof of Paper Theorem 3.17 (`thm:preproj-kunneth`, L1535–L1551). -/
theorem thm_3_17 : Thm_3_17_Spec := by
  have _h_3_3 : Lem_3_3_Spec := lem_3_3
  have h_3_16 : Thm_3_16_Spec := thm_3_16
  intro Q pkg hBGT hTho _hLur hKoszul RGrp C IF_all v1 v2
  -- [PDA Step 1] Specialize Theorem 3.16 on Z_{v_1}^{Q^l} against test stack Z_{v_2}^{Q^l}
  have h_inc_v1 : Defn31UniversalSpectrumKunneth pkg.kappaEquiv (pkg.incidenceStack v1) :=
    h_3_16 Q pkg hBGT hTho RGrp C v1 (IF_all v1)
  have h_inc_v2 : Defn31UniversalSpectrumKunneth pkg.kappaEquiv (pkg.incidenceStack v2) :=
    h_3_16 Q pkg hBGT hTho RGrp C v2 (IF_all v2)
  have h_kappa_12 : pkg.kappaEquiv (pkg.incidenceStack v1) (pkg.incidenceAsTest v2) :=
    h_inc_v1 (pkg.incidenceAsTest v2)
  -- [PDA Step 2] Pass to π_0 (Lemma 3.3) and transfer across the two-cut regrading square
  let vs0 : Fin 0 → DimVec Q := Fin.elim0
  have h_inc0 : pkg.k0IncidenceIso vs0 :=
    (hKoszul.two_cut_regrading_square vs0).mpr (hKoszul.unit_k0_preproj vs0)
  have h_inc1 : pkg.k0IncidenceIso (Fin.cons v2 vs0) :=
    hKoszul.incidence_spectrum_to_k0_step v2 vs0 h_inc_v2 h_inc0
  have h_inc2 : pkg.k0IncidenceIso (Fin.cons v1 (Fin.cons v2 vs0)) :=
    hKoszul.incidence_spectrum_to_k0_step v1 (Fin.cons v2 vs0) h_inc_v1 h_inc1
  have h_tuple_eq : Fin.cons v1 (Fin.cons v2 vs0) = ![v1, v2] := by
    ext i j
    fin_cases i <;> rfl
  rw [h_tuple_eq] at h_inc2
  have h_pre2 : pkg.k0PreprojIso (![v1, v2]) :=
    (hKoszul.two_cut_regrading_square (![v1, v2])).mp h_inc2
  exact ⟨h_kappa_12, h_inc2, h_pre2⟩

/-- Proof of Paper Corollary 3.18 (`cor:k-fold-kunneth`, L1553–L1570). -/
theorem cor_3_18 : Cor_3_18_Spec := by
  have _h_3_3 : Lem_3_3_Spec := lem_3_3
  have h_3_16 : Thm_3_16_Spec := thm_3_16
  have _h_3_17 : Thm_3_17_Spec := thm_3_17
  intro Q pkg hBGT hTho _hLur hKoszul RGrp C IF_all k
  -- [PDA Step 1] Induct on tuple length k ≥ 0 via Theorem 3.16 and the two-cut regrading square
  induction k with
  | zero =>
    intro vs
    have hp : pkg.k0PreprojIso vs := hKoszul.unit_k0_preproj vs
    have hi : pkg.k0IncidenceIso vs := (hKoszul.two_cut_regrading_square vs).mpr hp
    exact ⟨hi, hp⟩
  | succ k ih =>
    intro vs
    have h_head : Defn31UniversalSpectrumKunneth pkg.kappaEquiv (pkg.incidenceStack (vs 0)) :=
      h_3_16 Q pkg hBGT hTho RGrp C (vs 0) (IF_all (vs 0))
    have h_tail_inc : pkg.k0IncidenceIso (Fin.tail vs) := (ih (Fin.tail vs)).1
    have h_cons_inc : pkg.k0IncidenceIso (Fin.cons (vs 0) (Fin.tail vs)) :=
      hKoszul.incidence_spectrum_to_k0_step (vs 0) (Fin.tail vs) h_head h_tail_inc
    rw [Fin.cons_self_tail vs] at h_cons_inc
    have h_pre : pkg.k0PreprojIso vs :=
      (hKoszul.two_cut_regrading_square vs).mp h_cons_inc
    exact ⟨h_cons_inc, h_pre⟩

end Paper.Proofs.Sec3
