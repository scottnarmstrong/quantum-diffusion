module

public import QD.Statements.M5.M5Clipping
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Sequences

/-!
# Lemma 9.12: positive clipping

`Φ + ε Id` is written as `Cᴴ C` with `Ψ = Cᴴ diag(λ) C`; the clipped matrix is `Cᴴ diag(min λ 1) C`. For singular `Φ` a
subsequence converges in the compact order interval `[0, Ψ]`.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Filter Topology

namespace QD.M5Clipping

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The clipping for a positive definite `Φ`. -/
lemma exists_clip_of_posDef {Φ Ψ Υ : Matrix n n ℂ} {k : ℕ} (hΦ : Φ.PosDef) (hΨ : Ψ.PosSemidef)
    (hsum : (Φ + Υ - Ψ).PosSemidef) (hrank : Υ.rank ≤ k) :
    ∃ Ψ' : Matrix n n ℂ, Ψ'.PosSemidef ∧ (Φ - Ψ').PosSemidef ∧ (Ψ - Ψ').PosSemidef ∧ (Ψ - Ψ').rank ≤ k := by
  obtain ⟨B, hBu, hB⟩ : ∃ B : Matrix n n ℂ, IsUnit B ∧ Φ = Bᴴ * B :=
    open scoped Matrix.Norms.L2Operator in CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hΦ.isStrictlyPositive
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hBu
  have h1 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hdet
  have h2 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hdet
  have h3 : Bᴴ * (B⁻¹)ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
  have hA : ((B⁻¹)ᴴ * Ψ * B⁻¹).PosSemidef := hΨ.conjTranspose_mul_mul_same _
  set ev : n → ℝ := hA.1.eigenvalues with hev
  set U : Matrix n n ℂ := (hA.1.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
  have hUU' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  have hspec : (B⁻¹)ᴴ * Ψ * B⁻¹ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    conv_lhs => rw [hA.1.spectral_theorem]
    rfl
  set C : Matrix n n ℂ := Uᴴ * B with hC
  have hCstar : Cᴴ = Bᴴ * U := by rw [hC, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hCinv : C * (B⁻¹ * U) = 1 := by
    rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc B, h2, Matrix.one_mul, hUU']
  have hΨC : Ψ = Cᴴ * Matrix.diagonal (fun i => (ev i : ℂ)) * C := by
    have : Bᴴ * ((B⁻¹)ᴴ * Ψ * B⁻¹) * B = Ψ := by
      simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
      rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
    conv_lhs => rw [← this, hspec]
    rw [hCstar, hC]
    simp only [Matrix.mul_assoc]
  have hΦC : Φ = Cᴴ * Matrix.diagonal (fun _ => (1 : ℂ)) * C := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hCstar, hC, Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU,
      Matrix.one_mul, hB]
  have hconj : ∀ d : n → ℝ, (∀ i, 0 ≤ d i) → (Cᴴ * Matrix.diagonal (fun i => (d i : ℂ)) * C).PosSemidef :=
    fun d hd => (Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (hd i)).conjTranspose_mul_mul_same _
  have hsub : ∀ d e : n → ℂ, Cᴴ * Matrix.diagonal d * C - Cᴴ * Matrix.diagonal e * C
      = Cᴴ * Matrix.diagonal (fun i => d i - e i) * C := fun d e => by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  set m : n → ℝ := fun i => min (ev i) 1 with hm
  have hm0 : ∀ i, 0 ≤ m i := fun i => le_min (hA.eigenvalues_nonneg i) zero_le_one
  have hdiff : Ψ - Cᴴ * Matrix.diagonal (fun i => (m i : ℂ)) * C
      = Cᴴ * Matrix.diagonal (fun i => ((ev i - m i : ℝ) : ℂ)) * C := by
    conv_lhs => rw [hΨC]
    rw [hsub]
    simp only [Complex.ofReal_sub]
  refine ⟨Cᴴ * Matrix.diagonal (fun i => (m i : ℂ)) * C, hconj m hm0, ?_, ?_, ?_⟩
  · have : Φ - Cᴴ * Matrix.diagonal (fun i => (m i : ℂ)) * C
        = Cᴴ * Matrix.diagonal (fun i => ((1 - m i : ℝ) : ℂ)) * C := by
      conv_lhs => rw [hΦC]
      rw [hsub]
      simp only [Complex.ofReal_sub, Complex.ofReal_one]
    rw [this]
    exact hconj _ fun i => sub_nonneg.mpr (min_le_right _ _)
  · rw [hdiff]
    exact hconj _ fun i => sub_nonneg.mpr (min_le_left _ _)
  · rw [hdiff]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
    rw [Matrix.rank_diagonal]
    let ext : ({i // 1 < ev i} → ℂ) →ₗ[ℂ] (n → ℂ) :=
      Function.ExtendByZero.linearMap ℂ (Subtype.val : {i // 1 < ev i} → n)
    let f : ({i // 1 < ev i} → ℂ) →ₗ[ℂ] (n → ℂ) := Υ.mulVecLin ∘ₗ (B⁻¹ * U).mulVecLin ∘ₗ ext
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro y hy
      set y' : n → ℂ := ext y with hy'
      have hext : ∀ i : {i // 1 < ev i}, y' i = y i := fun i => Subtype.val_injective.extend_apply _ _ _
      have hout : ∀ i, ¬ 1 < ev i → y' i = 0 := fun i hi =>
        Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hi (ha ▸ a.2)
      set x : n → ℂ := (B⁻¹ * U) *ᵥ y' with hx
      have hΥ : Υ *ᵥ x = 0 := hy
      have hCx : C *ᵥ x = y' := by rw [hx, Matrix.mulVec_mulVec, hCinv, Matrix.one_mulVec]
      have hquad : star x ⬝ᵥ ((Φ + Υ - Ψ) *ᵥ x)
          = ∑ i, ((1 - ev i : ℝ) : ℂ) * (Complex.normSq (y' i) : ℂ) := by
        have hΦΨ : Φ - Ψ = Cᴴ * Matrix.diagonal (fun i => ((1 - ev i : ℝ) : ℂ)) * C := by
          conv_lhs => rw [hΦC, hΨC]
          rw [hsub]
          simp only [Complex.ofReal_sub, Complex.ofReal_one]
        rw [add_sub_right_comm, Matrix.add_mulVec, hΥ, add_zero, hΦΨ, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, hCx, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hCx]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_diagonal, Complex.normSq_eq_conj_mul_self, Pi.star_apply, Complex.star_def]
        ring
      have hpos : (0 : ℝ) ≤ ∑ i, (1 - ev i) * Complex.normSq (y' i) := by
        have := hsum.dotProduct_mulVec_nonneg x
        rw [hquad] at this
        exact_mod_cast this
      have hterm : ∀ i ∈ Finset.univ, (1 - ev i) * Complex.normSq (y' i) ≤ 0 := fun i _ => by
        by_cases hi : 1 < ev i
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)
        · simp [hout i hi]
      have hzero := (Finset.sum_eq_zero_iff_of_nonpos hterm).mp (le_antisymm (Finset.sum_nonpos hterm) hpos)
      funext i
      have h := hzero i.1 (Finset.mem_univ _)
      have hne : (1 : ℝ) - ev i.1 ≠ 0 := by have := i.2; intro h0; linarith
      rw [mul_eq_zero, or_iff_right hne, Complex.normSq_eq_zero, hext] at h
      exact h
    have hcard : Fintype.card {i // ((ev i - m i : ℝ) : ℂ) ≠ 0} = Fintype.card {i // 1 < ev i} := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
      rw [Ne, Complex.ofReal_eq_zero, sub_eq_zero, hm, eq_comm]
      simp
    rw [hcard, ← Module.finrank_fintype_fun_eq_card ℂ, ← LinearMap.finrank_range_of_inj hf]
    refine le_trans (Submodule.finrank_mono ?_) hrank
    exact LinearMap.range_comp_le_range _ _

omit [DecidableEq n] in
/-- Matrices of rank at most `k` form a closed set. -/
lemma isClosed_rank_le (k : ℕ) : IsClosed {A : Matrix n n ℂ | A.rank ≤ k} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro A hA
  replace hA : k < A.rank := not_le.mp hA
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℂ A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : A.rank = Fintype.card κ := by
    rw [A.rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  have hcont : Continuous fun (M : Matrix n n ℂ) (i : κ) => M.col (a i) :=
    continuous_pi fun i => continuous_pi fun j => continuous_id.matrix_elem j (a i)
  have hopen := (isOpen_setOfPred_linearIndependent (𝕜 := ℂ) (E := n → ℂ) (ι := κ)).preimage hcont
  refine mem_of_superset (hopen.mem_nhds hli) fun M hM => ?_
  have hle : Submodule.span ℂ (Set.range fun i => M.col (a i)) ≤ Submodule.span ℂ (Set.range M.col) :=
    Submodule.span_mono (Set.range_comp_subset_range a M.col)
  have := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hM, ← M.rank_eq_finrank_span_cols] at this
  change ¬M.rank ≤ k
  omega

omit [DecidableEq n] in
/-- Positive semidefinite matrices form a closed set. -/
lemma isClosed_posSemidef : IsClosed {A : Matrix n n ℂ | A.PosSemidef} := by
  have h : {A : Matrix n n ℂ | A.PosSemidef}
      = {A | Aᴴ = A} ∩ ⋂ x : n → ℂ, {A | 0 ≤ star x ⬝ᵥ (A *ᵥ x)} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Matrix.posSemidef_iff_dotProduct_mulVec,
      Matrix.IsHermitian]
  rw [h]
  refine (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter (isClosed_iInter fun x => ?_)
  exact isClosed_le continuous_const
    (Continuous.dotProduct continuous_const (continuous_id.matrix_mulVec continuous_const))

omit [DecidableEq n] in
/-- The order interval `[0, Ψ]` is compact. -/
lemma isCompact_interval (Ψ : Matrix n n ℂ) : IsCompact {X : Matrix n n ℂ | X.PosSemidef ∧ (Ψ - X).PosSemidef} := by
  have hbox : IsCompact (Set.univ.pi fun i => Set.univ.pi fun j =>
      Metric.closedBall (0 : ℂ) (Real.sqrt ((Ψ i i).re * (Ψ j j).re))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hbox.of_isClosed_subset ?_ ?_
  · exact isClosed_posSemidef.inter (isClosed_posSemidef.preimage (continuous_const.sub continuous_id))
  · suffices h : ∀ X : Matrix n n ℂ, X.PosSemidef → (Ψ - X).PosSemidef →
        ∀ i j, ‖X i j‖ ≤ Real.sqrt ((Ψ i i).re * (Ψ j j).re) from
      fun X hX i _ j _ => mem_closedBall_zero_iff.mpr (h X hX.1 hX.2 i j)
    intro X hX hle i j
    refine Real.le_sqrt_of_sq_le ?_
    have hdiag : ∀ l, 0 ≤ (X l l).re ∧ (X l l).re ≤ (Ψ l l).re ∧ (X l l).im = 0 := fun l => by
      have h1 := Complex.nonneg_iff.mp (hX.diag_nonneg (i := l))
      have h2 := Complex.nonneg_iff.mp (hle.diag_nonneg (i := l))
      rw [Matrix.sub_apply, Complex.sub_re] at h2
      exact ⟨h1.1, by linarith [h2.1], h1.2.symm⟩
    have hdet := (Complex.nonneg_iff.mp (hX.submatrix ![i, j]).det_nonneg).1
    have hji : X j i = star (X i j) := (hX.1.apply j i).symm
    have he : (X.submatrix ![i, j] ![i, j]).det = X i i * X j j - X i j * X j i := by
      rw [Matrix.det_fin_two]
      rfl
    rw [he, hji, Complex.star_def, Complex.mul_conj, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      (hdiag i).2.2, zero_mul, sub_zero] at hdet
    rw [Complex.sq_norm]
    refine (sub_nonneg.mp hdet).trans ?_
    exact mul_le_mul (hdiag i).2.1 (hdiag j).2.1 (hdiag j).1 ((hdiag i).1.trans (hdiag i).2.1)

/-- The trace of a product of two positive semidefinite matrices is nonnegative. -/
lemma trace_mul_re_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  obtain ⟨L, hL⟩ : ∃ L : Matrix n n ℂ, A = Lᴴ * L :=
    open scoped Matrix.Norms.L2Operator in CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hL, Matrix.mul_assoc, Matrix.trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hB.mul_mul_conjTranspose_same L).trace_nonneg).1

/-- Cauchy–Schwarz on the nonzero eigenvalues. -/
lemma sq_trace_le_rank_mul {D : Matrix n n ℂ} (hD : D.IsHermitian) :
    D.trace.re ^ 2 ≤ D.rank * (D * D).trace.re := by
  classical
  have htr : D.trace.re = ∑ i, hD.eigenvalues i := by
    rw [hD.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  have htr2 : (D * D).trace.re = ∑ i, hD.eigenvalues i ^ 2 := by
    have h : D * D = Unitary.conjStarAlgAut ℂ _ hD.eigenvectorUnitary
        (Matrix.diagonal (RCLike.ofReal ∘ hD.eigenvalues) * Matrix.diagonal (RCLike.ofReal ∘ hD.eigenvalues)) := by
      rw [map_mul, ← hD.spectral_theorem]
    rw [h, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  set s : Finset n := Finset.univ.filter fun i => hD.eigenvalues i ≠ 0 with hs
  have hcard : D.rank = s.card := by
    rw [hD.rank_eq_card_non_zero_eigs, hs, Fintype.card_subtype]
  have hsum : ∑ i, hD.eigenvalues i = ∑ i ∈ s, hD.eigenvalues i := (Finset.sum_filter_ne_zero _).symm
  have hsum2 : ∑ i ∈ s, hD.eigenvalues i ^ 2 ≤ ∑ i, hD.eigenvalues i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _
  rw [htr, htr2, hcard, hsum]
  exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left hsum2 (Nat.cast_nonneg _))

/-- **Lemma 9.12**, positive clipping. -/
theorem proof : QD.M5Clipping.Stmt := by
  intro n _ _ Φ Ψ Υ k _ hΨh _ hΦ hΨ hsum hrank
  have hε : ∀ m : ℕ, ((1 / (m + 1 : ℝ) : ℝ) : ℂ) • (1 : Matrix n n ℂ) |>.PosDef := fun m =>
    Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr Nat.one_div_pos_of_nat)
  set Φs : ℕ → Matrix n n ℂ := fun m => Φ + ((1 / (m + 1 : ℝ) : ℝ) : ℂ) • 1 with hΦs
  have hex : ∀ m, ∃ Ψ' : Matrix n n ℂ, Ψ'.PosSemidef ∧ (Φs m - Ψ').PosSemidef ∧ (Ψ - Ψ').PosSemidef
      ∧ (Ψ - Ψ').rank ≤ k := fun m => by
    refine exists_clip_of_posDef (Υ := Υ) (Matrix.PosDef.posSemidef_add hΦ (hε m)) hΨ ?_ hrank
    have : Φs m + Υ - Ψ = (Φ + Υ - Ψ) + ((1 / (m + 1 : ℝ) : ℝ) : ℂ) • 1 := by
      simp only [hΦs]
      abel
    rw [this]
    exact hsum.add (hε m).posSemidef
  choose X hX hXΦ hXΨ hXr using hex
  have hfc : FirstCountableTopology (Matrix n n ℂ) := inferInstanceAs (FirstCountableTopology (n → n → ℂ))
  obtain ⟨Y, hY, φ, hφ, hlim⟩ := (isCompact_interval Ψ).tendsto_subseq (x := X) fun m => ⟨hX m, hXΨ m⟩
  have hΦlim : Tendsto (fun m => Φs (φ m)) atTop (𝓝 Φ) := by
    have h0 : Tendsto (fun m => ((1 / (φ m + 1 : ℝ) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    have := (tendsto_const_nhds (x := Φ)).add (h0.smul_const (1 : Matrix n n ℂ))
    simpa only [Complex.ofReal_zero, zero_smul, add_zero] using this
  have hYΦ : (Φ - Y).PosSemidef :=
    isClosed_posSemidef.mem_of_tendsto (hΦlim.sub hlim) (Eventually.of_forall fun m => hXΦ (φ m))
  have hYr : (Ψ - Y).rank ≤ k :=
    (isClosed_rank_le k).mem_of_tendsto (tendsto_const_nhds.sub hlim) (Eventually.of_forall fun m => hXr (φ m))
  refine ⟨Y, hY.1, hYΦ, hY.2, hYr, Real.le_sqrt_of_sq_le ?_⟩
  have hmono : ((Ψ - Y) * (Ψ - Y)).trace.re ≤ (Ψ * Ψ).trace.re := by
    have h : Ψ * Ψ = (Ψ - Y) * (Ψ - Y) + (Ψ * Y + Y * (Ψ - Y)) := by noncomm_ring
    rw [h, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re]
    linarith [trace_mul_re_nonneg hΨ hY.1, trace_mul_re_nonneg hY.1 hY.2]
  have h0 : 0 ≤ ((Ψ - Y) * (Ψ - Y)).trace.re := trace_mul_re_nonneg hY.2 hY.2
  exact (sq_trace_le_rank_mul (hΨh.sub hY.1.1)).trans
    (mul_le_mul (Nat.cast_le.mpr hYr) hmono h0 (Nat.cast_nonneg _))

end QD.M5Clipping
