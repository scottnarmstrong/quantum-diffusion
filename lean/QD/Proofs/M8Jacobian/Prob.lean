module

public import QD.Statements.M8.M8InterpClaim
public import QD.Proofs.M8Jacobian.Area
public import QD.Proofs.M8Jacobian.Gauss
public import QD.Proofs.M8Jacobian.Rep
public import QD.Proofs.M8Jacobian.Setup
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Lemma 13.12: the probability of one choice

Condition on all variables except the diagonal entries at the coordinates `𝓔`, and change
variables with the multiplicity bound.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix ENNReal

namespace QD.M8Jacobian

variable {N p : ℕ} {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma measure_badSet_le (hI : QD.M8InterpClaim.Stmt) (S : Matrix Λ Λ ℝ) (E : ℝ) {η : ℝ} (hη : 0 < η)
    (A : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ) (𝓔 : Fin p → Λ × Fin M) (e e' : Fin N → Λ × Fin M) (σ : Fin N → Bool)
    {lam : ℝ} (hlam : 0 < lam) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) :
    Measure.pi (fun _ : CubeDirection Λ M => gaussianReal 0 1)
        (badSet S ((E : ℂ) + Complex.I * (η : ℂ)) η A 𝓔 e e' σ lam d) ≤
      ENNReal.ofReal ((2 * ((p : ℝ) + 1) * N + 1) ^ N * (∏ i, 4 * d i) / lam) := by
  classical
  set z : ℂ := (E : ℂ) + Complex.I * (η : ℂ) with hz
  have hzim : 0 < z.im := by simpa [hz] using hη
  by_cases hinj : Function.Injective e
  swap
  · have : badSet S z η A 𝓔 e e' σ lam d = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hinj hx.1
    rw [this, measure_empty]
    exact zero_le
  set κ : Fin N → CubeDirection Λ M := fun k => .inl (e k) with hκ
  have hκi : Function.Injective κ := Sum.inl_injective.comp hinj
  refine pi_gauss_le_of_sections κ hκi _ (measurableSet_badSet S hzim η A 𝓔 e e' σ lam d) _ fun x0 => ?_
  set K₀ := inputOf S (Function.extend κ 0 x0) - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) with hK₀
  set s : Fin N → ℝ := fun k => scOf S (e k) with hs
  have hline : ∀ t, inputOf S (Function.extend κ t x0) - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =
      lineMat K₀ e s t := by
    intro t
    have hsplit : ∀ ι, Function.extend κ t x0 ι = Function.extend κ 0 x0 ι + Function.extend κ t 0 ι := by
      intro ι
      by_cases h : ∃ k, κ k = ι
      · obtain ⟨k, rfl⟩ := h
        simp [hκi.extend_apply]
      · simp [Function.extend_apply' _ _ _ h]
    have hsum : ∑ ι, ((Function.extend κ t 0 ι : ℝ) : ℂ) • direction S ι = ∑ k, (t k : ℂ) • direction S (κ k) := by
      symm
      refine Fintype.sum_of_injective κ hκi _ _ (fun ι hι => ?_) fun k => ?_
      · rw [Function.extend_apply' _ _ _ (by simpa using hι), Pi.zero_apply, Complex.ofReal_zero, zero_smul]
      · rw [hκi.extend_apply]
    have hdir : ∀ k, direction S (κ k) = fun r q => if r = e k ∧ q = e k then (s k : ℂ) else 0 := fun k => rfl
    have hdiag : ∑ k, (t k : ℂ) • direction S (κ k) =
        Matrix.diagonal fun q => ∑ k, if e k = q then ((s k * t k : ℝ) : ℂ) else 0 := by
      ext r q
      rw [Matrix.sum_apply]
      rcases eq_or_ne r q with rfl | h
      · rw [Matrix.diagonal_apply_eq]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.smul_apply, hdir]
        by_cases hk : e k = r
        · simp [hk, mul_comm]
        · simp [hk, Ne.symm hk]
      · rw [Matrix.diagonal_apply_ne _ h]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Matrix.smul_apply, hdir]
        have : ¬ (r = e k ∧ q = e k) := fun hh => h (hh.1.trans hh.2.symm)
        simp [this]
    have : inputOf S (Function.extend κ t x0) = inputOf S (Function.extend κ 0 x0) +
        ∑ ι, ((Function.extend κ t 0 ι : ℝ) : ℂ) • direction S ι := by
      simp only [inputOf, ← Finset.sum_add_distrib, ← add_smul, ← Complex.ofReal_add, ← hsplit]
    rw [this, hsum, hdiag, lineMat, hK₀]
    abel
  have hGext : ∀ t, resOf S z (Function.extend κ t x0) = (lineMat K₀ e s t)⁻¹ := fun t => by
    rw [← hline]
    rfl
  have hdet : ∀ t, (lineMat K₀ e s t).det ≠ 0 := fun t => hline t ▸ det_inputOf_ne_zero S hzim _
  set D₀ : Set (Fin N → ℝ) := {t | evalR (pivotPoly K₀ e s η A 𝓔) t ≠ 0} with hD₀
  have hD₀o : IsOpen D₀ := isOpen_ne.preimage (contDiff_evalR _).continuous
  have hpivD : ∀ t, (pivOf S z η A 𝓔 (Function.extend κ t x0)).det ≠ 0 ↔ t ∈ D₀ := by
    intro t
    have h1 : (pivOf S z η A 𝓔 (Function.extend κ t x0)).det =
        (lineMat K₀ e s t).det⁻¹ ^ p * evalR (pivotPoly K₀ e s η A 𝓔) t := by
      rw [pivOf, hGext, det_pivot]
    rw [h1, mul_ne_zero_iff]
    exact ⟨fun h => h.2, fun h => ⟨pow_ne_zero _ (inv_ne_zero (hdet t)), h⟩⟩
  set nm : Fin N → MvPolynomial (Fin N) ℂ := fun i => numer K₀ e s η A 𝓔 (e' i) with hnm
  set q := denom K₀ e s η A 𝓔 with hq
  have hq0 : ∀ t ∈ D₀, evalR q t ≠ 0 := by
    intro t ht
    have : evalR q t = (lineMat K₀ e s t).det * evalR (pivotPoly K₀ e s η A 𝓔) t := by
      rw [← evalR_det_polyMat K₀ e s t]
      simp only [hq, denom, evalR, map_mul]
    rw [this]
    exact mul_ne_zero (hdet t) ht
  have hIt : ∀ t ∈ D₀, IsUnit (((A * (((Real.sqrt η : ℝ) : ℂ) •
      matResolvent (inputOf S (Function.extend κ t x0)) z)).submatrix Fin.castSucc id).submatrix id 𝓔) := by
    intro t ht
    exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 ((hpivD t).2 ht))
  have hInt := fun t (ht : t ∈ D₀) =>
    hI Λ M (inputOf S (Function.extend κ t x0)) E η (isHermitian_inputOf S _) hη p A 𝓔 (hIt t ht)
  have hres : ∀ t, matResolvent (inputOf S (Function.extend κ t x0)) z = (lineMat K₀ e s t)⁻¹ := fun t => by
    rw [← hline]
    rfl
  have h0 : ∀ t ∈ D₀, ∀ l, M8.interpRow η (lineMat K₀ e s t)⁻¹ A 𝓔 (𝓔 l) = 0 := by
    intro t ht l
    rw [← hres]
    exact (hInt t ht).1 l
  set F := ratMap σ nm q with hF
  have hFw : ∀ t ∈ D₀, ∀ i, F t i = part (σ i) (M8.interpRow η (lineMat K₀ e s t)⁻¹ A 𝓔 (e' i)) := by
    intro t ht i
    rw [interpRow_eq_ratio K₀ e s η A 𝓔 t (hdet t) ht (h0 t ht)]
    rfl
  have hFd : ∀ t ∈ D₀, HasStrictFDerivAt F (fderiv ℝ F t) t := fun t ht =>
    hasStrictFDerivAt_ratMap σ nm q t (hq0 t ht)
  have hFdet : ∀ t ∈ D₀, (fderiv ℝ F t).det = (jacOf S z η A 𝓔 e e' σ (Function.extend κ t x0)).det := by
    intro t ht
    have hentry : ∀ i k, fderiv ℝ F t (Pi.single k 1) i = jacOf S z η A 𝓔 e e' σ (Function.extend κ t x0) i k := by
      intro i k
      set line : ℝ → Fin N → ℝ := fun h => t + h • Pi.single k 1 with hln
      have hline0 : line 0 = t := by simp [hln]
      have hlined : HasDerivAt line (Pi.single k 1) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ) : Fin N → ℝ)).const_add t
        rwa [one_smul] at this
      have h1 : HasDerivAt (fun h => F (line h) i) (fderiv ℝ F t (Pi.single k 1) i) 0 := by
        have h := (hFd t ht).hasFDerivAt
        rw [← hline0] at h
        have := h.comp_hasDerivAt (0 : ℝ) hlined
        rw [hline0] at this
        exact hasDerivAt_pi.1 this i
      have hstep : ∀ h, lineMat K₀ e s (line h) = lineMat K₀ e s t +
          Matrix.diagonal fun q => if q = e k then ((s k * h : ℝ) : ℂ) else 0 := by
        intro h
        simp only [lineMat]
        rw [add_assoc, Matrix.diagonal_add]
        congr 2
        funext q
        have : (if q = e k then ((s k * h : ℝ) : ℂ) else 0) =
            ∑ l, if l = k then (if e l = q then ((s l * h : ℝ) : ℂ) else 0) else 0 := by
          rw [Finset.sum_ite_eq' Finset.univ k fun l => if e l = q then ((s l * h : ℝ) : ℂ) else 0]
          simp only [Finset.mem_univ, ite_true, eq_comm]
        rw [this, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l = k
        · subst hl
          simp only [hln, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ite_true]
          split_ifs
          · push_cast
            ring
          · rw [add_zero]
        · simp [hln, hl]
      have hres' : ∀ h, matResolvent (inputOf S (Function.extend κ t x0) +
            Matrix.diagonal fun q => if q = e k then ((s k * h : ℝ) : ℂ) else 0) z =
          (lineMat K₀ e s (line h))⁻¹ := by
        intro h
        rw [hstep, ← hline t, matResolvent, add_sub_right_comm]
      have hd := (hInt t ht).2 (e k) (e' i)
      have h2 : HasDerivAt (fun h : ℝ => M8.interpRow η (matResolvent (inputOf S (Function.extend κ t x0) +
            Matrix.diagonal fun q => if q = e k then ((s k * h : ℝ) : ℂ) else 0) z) A 𝓔 (e' i))
          ((s k * 1) • -(M8.interpRow η (matResolvent (inputOf S (Function.extend κ t x0)) z) A 𝓔 (e k) *
            M8.interpResolvent η (matResolvent (inputOf S (Function.extend κ t x0)) z) A 𝓔 (e k) (e' i))) 0 := by
        have hmul : HasDerivAt (fun h : ℝ => s k * h) (s k * 1) 0 := (hasDerivAt_id (0 : ℝ)).const_mul (s k)
        rw [← mul_zero (s k)] at hd
        exact HasDerivAt.scomp (0 : ℝ) hd hmul
      have h3 := (part (σ i)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
      have hev : (fun h => F (line h) i) =ᶠ[𝓝 0] fun h => part (σ i) (M8.interpRow η (matResolvent
          (inputOf S (Function.extend κ t x0) + Matrix.diagonal fun q => if q = e k then ((s k * h : ℝ) : ℂ) else 0) z)
          A 𝓔 (e' i)) := by
        have hmem : ∀ᶠ h in 𝓝 (0 : ℝ), line h ∈ D₀ :=
          hlined.continuousAt.eventually_mem (hD₀o.mem_nhds (by rwa [hline0]))
        filter_upwards [hmem] with h hh
        rw [hres', hFw _ hh]
      rw [h1.unique (h3.congr_of_eventuallyEq hev), hres, ← hGext]
      change part (σ i) ((s k * 1) • -(M8.interpRow η (resOf S z (Function.extend κ t x0)) A 𝓔 (e k) *
        M8.interpResolvent η (resOf S z (Function.extend κ t x0)) A 𝓔 (e k) (e' i))) =
        part (σ i) (-((s k : ℝ) : ℂ) * M8.interpRow η (resOf S z (Function.extend κ t x0)) A 𝓔 (e k) *
          M8.interpResolvent η (resOf S z (Function.extend κ t x0)) A 𝓔 (e k) (e' i))
      rw [mul_one, Complex.real_smul, neg_mul, neg_mul, mul_neg, mul_assoc]
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
    congr 1
    ext i k
    rw [LinearMap.toMatrix'_apply, ← hentry]
    congr 2
  -- area formula
  set S₀ : Set (Fin N → ℝ) := {t | Function.extend κ t x0 ∈ badSet S z η A 𝓔 e e' σ lam d} with hS₀
  set B : Set (Fin N → ℝ) := Set.Icc (fun i => -(2 * d i)) (fun i => 2 * d i) with hB
  have hS₀m : MeasurableSet S₀ := by
    refine (measurableSet_badSet S hzim η A 𝓔 e e' σ lam d).preimage (Measurable.of_eval fun ι => ?_)
    by_cases h : ∃ k, κ k = ι
    · obtain ⟨k, rfl⟩ := h
      simp only [hκi.extend_apply]
      exact measurable_pi_apply k
    · simp only [Function.extend_apply' _ _ _ h]
      exact measurable_const
  have hS₀D : S₀ ⊆ D₀ := fun t ht => (hpivD t).1 ht.2.1
  have hmaps : Set.MapsTo F S₀ B := by
    intro t ht
    have h : ∀ i, |F t i| ≤ 2 * d i := by
      intro i
      rw [hFw t (hS₀D ht), ← hGext]
      exact ht.2.2.2 i
    exact ⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩
  have harea := mul_volume_le_of_multiplicity (K := (2 * ((p + 1) * N) + 1) ^ N) F D₀ hD₀o (fderiv ℝ F) hFd
    (fun y Z hZ => card_le_ratMap σ nm q (fun i => totalDegree_numer_le K₀ e s η A 𝓔 (e' i))
      (totalDegree_denom_le K₀ e s η A 𝓔) y Z fun t ht =>
        ⟨hq0 t (hZ t ht).1, (hZ t ht).2.1, (hZ t ht).2.2⟩)
    S₀ B hS₀m measurableSet_Icc hS₀D hlam (fun t ht => by
      rw [hFdet t (hS₀D ht)]
      exact ht.2.2.1) hmaps
  have hvol : volume B = ENNReal.ofReal (∏ i, 4 * d i) := by
    rw [hB, Real.volume_Icc_pi, ENNReal.ofReal_prod_of_nonneg fun i _ => (mul_pos four_pos (hd i)).le]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    ring
  have hkey : (((2 * ((p + 1) * N) + 1) ^ N : ℕ) : ℝ≥0∞) * volume B = ENNReal.ofReal lam *
      ENNReal.ofReal ((2 * ((p : ℝ) + 1) * N + 1) ^ N * (∏ i, 4 * d i) / lam) := by
    rw [hvol, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hlam.le,
      mul_div_cancel₀ _ hlam.ne']
    push_cast
    rw [mul_assoc (2 : ℝ) ((p : ℝ) + 1)]
  rw [hkey] at harea
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hlam).ne' ENNReal.ofReal_ne_top).1 harea

end QD.M8Jacobian
