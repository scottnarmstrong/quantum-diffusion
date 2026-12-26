module

public import QD.Proofs.Tails.Calc
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Proposition 20.1, Step 2: the mass of a filtered input from the imaginary part of the resolvent

proof of Proposition 20.1: on the event where `Im ⟨ψ, G(λ+iη)ψ⟩` is bounded by `K` at the points of a bulk interval
and small heights, `‖F(H)ψ‖² ≤ C K δ`. The spectral measure `μ` of `ψ` given by the calculus gives `‖F(H)ψ‖² = ∫ |F|² dμ`; the
indicator of the support of `F` is dominated by a sum of Poisson kernels `2η P_η(· - jη)` over the grid `ηℤ`, whose integrals
against `μ` are the values `Im ⟨ψ, G(jη+iη)ψ⟩`.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QD.Tails

/-- The number of integers in `[a, b]`. -/
lemma card_Icc_ceil_floor_le (a b : ℝ) : ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ max (b - a + 1) 0 := by
  rw [Int.card_Icc]
  have h : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) : ℝ) = max ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) 0 := by
    rw [Int.toNat_eq_max]
    push_cast
    rfl
  have h' : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) = (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) : ℝ) := rfl
  rw [h', h]
  refine max_le_max ?_ le_rfl
  push_cast
  linarith [Int.floor_le b, Int.le_ceil a]

/-- The Poisson kernel `η / ((s - E)² + η²)`. -/
noncomputable def pk (E η s : ℝ) : ℝ :=
  η / ((s - E) ^ 2 + η ^ 2)

lemma im_res (E η s : ℝ) : (((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹).im = pk E η s := by
  rw [Complex.inv_im, pk, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring_nf

lemma pk_nonneg (E : ℝ) {η : ℝ} (hη : 0 < η) (s : ℝ) : 0 ≤ pk E η s :=
  div_nonneg hη.le (by positivity)

lemma pk_le (E : ℝ) {η : ℝ} (hη : 0 < η) (s : ℝ) : pk E η s ≤ η⁻¹ := by
  rw [pk, div_le_iff₀ (by positivity)]
  rw [inv_mul_eq_div, le_div_iff₀ hη]
  nlinarith [sq_nonneg (s - E)]

lemma continuous_pk (E : ℝ) {η : ℝ} (hη : 0 < η) : Continuous (pk E η) := by
  unfold pk
  exact continuous_const.div (by fun_prop) fun s => by positivity

lemma norm_res_le (E : ℝ) {η : ℝ} (hη : 0 < η) (s : ℝ) :
    ‖((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹‖ ≤ η⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ hη ?_
  have k := Complex.abs_im_le_norm ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re, mul_one, mul_zero, zero_add, zero_sub, abs_neg, add_zero] at k
  rwa [abs_of_pos hη] at k

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E}

/-- The spectral measure of `ψ` computes `‖F(H)ψ‖²` and the diagonal matrix elements. -/
lemma exists_measure (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : UnboundedSpectral.IsBorelCalculus A Φ)
    (ψ : E) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      (∀ f : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) → ⟪ψ, Φ f ψ⟫_ℂ = ∫ s, f s ∂μ) ∧
      ∀ F : ℝ → ℂ, Measurable F → (∃ C : ℝ, ∀ s, ‖F s‖ ≤ C) → ‖Φ F ψ‖ ^ 2 = ∫ s, ‖F s‖ ^ 2 ∂μ := by
  obtain ⟨μ, hμ, hint⟩ := hΦ.2 ψ
  refine ⟨μ, hμ.1, hint, fun F hF hFb => ?_⟩
  obtain ⟨C, hC⟩ := hFb
  have hcb : ∃ C : ℝ, ∀ s, ‖conj (F s)‖ ≤ C := ⟨C, fun s => (Complex.norm_conj _).trans_le (hC s)⟩
  have hcm : Measurable fun s => conj (F s) := Complex.continuous_conj.measurable.comp hF
  have hmul := ((hAlg E A Φ hΦ).2 (fun s => conj (F s)) F hcm hcb hF ⟨C, hC⟩).2.2.1
  have hprod : ∃ C' : ℝ, ∀ s, ‖((fun s => conj (F s)) * F) s‖ ≤ C' :=
    ⟨C * C, fun s => by
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul ((Complex.norm_conj _).trans_le (hC s)) (hC s) (norm_nonneg _)
        ((norm_nonneg _).trans (hC s))⟩
  have e1 : ⟪Φ F ψ, Φ F ψ⟫_ℂ = ⟪ψ, Φ ((fun s => conj (F s)) * F) ψ⟫_ℂ := by
    rw [hmul, ← adjoint_calc hAlg hΦ hF ⟨C, hC⟩, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
  rw [hint _ (hcm.mul hF) hprod, inner_self_eq_norm_sq_to_K] at e1
  have e2 : (fun s => ((fun s => conj (F s)) * F) s) = fun s => ((‖F s‖ ^ 2 : ℝ) : ℂ) := by
    funext s
    rw [Pi.mul_apply, Complex.conj_mul']
    push_cast
    rfl
  rw [e2, integral_complex_ofReal] at e1
  exact Complex.ofReal_injective (by push_cast; exact e1)

/-- **Step 2** (proof of Proposition 20.1): a bound `K` of `Im ⟨ψ, G(λ+iη)ψ⟩` on a bulk interval and at small
heights bounds the mass of a filtered vector by `C K δ`. -/
lemma mass_le (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : UnboundedSpectral.IsBorelCalculus A Φ)
    (ψ : E) {χ : ℝ → ℝ} (hχ : Continuous χ) {Lb Kχ margin E₀ δ h K : ℝ} (hLb : 0 ≤ Lb)
    (hsupp : tsupport χ ⊆ Set.Icc (-Lb) Lb) (hKχ : ∀ θ, |χ θ| ≤ Kχ) (hm : 0 < margin)
    (hadm : IsAdmissibleCenter margin χ E₀ δ) (hδ : 0 < δ) (hh : 0 < h) (hK0 : 0 ≤ K)
    (hK : ∀ E ∈ Set.Icc (-2 + min margin 1 / 2) (2 - min margin 1 / 2), ∀ η, 0 < η → η ≤ h →
      (⟪ψ, Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹) ψ⟫_ℂ).im ≤ K) :
    ‖Φ (filterFn χ E₀ δ) ψ‖ ^ 2 ≤ Kχ ^ 2 * (4 * Lb + 6) * K * δ := by
  obtain ⟨μ, hμf, hint, hnorm⟩ := exists_measure hAlg hΦ ψ
  set m' : ℝ := min margin 1 / 2 with hm'
  have hm'0 : 0 < m' := by positivity
  have hm'le : 2 * m' ≤ margin := by
    rw [hm']
    linarith [min_le_left margin 1]
  set η : ℝ := min h (min m' δ) with hηdef
  have hη0 : 0 < η := lt_min hh (lt_min hm'0 hδ)
  have hηh : η ≤ h := min_le_left _ _
  have hηm : η ≤ m' := (min_le_right _ _).trans (min_le_left _ _)
  have hηδ : η ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hKχ0 : 0 ≤ Kχ := (abs_nonneg _).trans (hKχ 0)
  set J : Finset ℤ := (Finset.Icc ⌈(E₀ - δ * Lb - η) / η⌉ ⌊(E₀ + δ * Lb + η) / η⌋).filter
    (fun j => (j : ℝ) * η ∈ Set.Icc (-2 + m') (2 - m')) with hJ
  set F : ℝ → ℂ := filterFn χ E₀ δ with hF
  have hFm : Measurable F := by
    rw [hF]
    unfold filterFn
    exact Complex.continuous_ofReal.measurable.comp (hχ.measurable.comp (by fun_prop))
  have hFb : ∀ s, ‖F s‖ ≤ Kχ := fun s => by
    rw [hF, filterFn, Complex.norm_real, Real.norm_eq_abs]
    exact hKχ _
  -- the pointwise domination by Poisson kernels
  have hpt : ∀ s, ‖F s‖ ^ 2 ≤ Kχ ^ 2 * (2 * η) * ∑ j ∈ J, pk ((j : ℝ) * η) η s := by
    intro s
    have hsum0 : 0 ≤ ∑ j ∈ J, pk ((j : ℝ) * η) η s := Finset.sum_nonneg fun j _ => pk_nonneg _ hη0 s
    by_cases hs : χ ((s - E₀) / δ) = 0
    · have : ‖F s‖ = 0 := by rw [hF, filterFn, hs, Complex.ofReal_zero, norm_zero]
      rw [this, zero_pow two_ne_zero]
      positivity
    set θ := (s - E₀) / δ with hθ
    have hθs : θ ∈ tsupport χ := subset_tsupport _ hs
    have hθL := hsupp hθs
    have hsθ : s = E₀ + δ * θ := by
      rw [hθ]
      field_simp
      ring
    have hup := hadm θ hθs margin (by rw [abs_of_pos hm])
    have hlo := hadm θ hθs (-margin) (by rw [abs_neg, abs_of_pos hm])
    have hs1 : s < 2 - margin := by rw [hsθ]; linarith [hup.2]
    have hs2 : -2 + margin < s := by rw [hsθ]; linarith [hlo.1]
    have hθ1 : -Lb ≤ θ := hθL.1
    have hθ2 : θ ≤ Lb := hθL.2
    have hδθ1 : -(δ * Lb) ≤ δ * θ := by nlinarith
    have hδθ2 : δ * θ ≤ δ * Lb := by nlinarith
    set j : ℤ := ⌊s / η⌋ with hj
    have hj1 : (j : ℝ) * η ≤ s := by
      have := Int.floor_le (s / η)
      rw [← hj] at this
      calc (j : ℝ) * η ≤ s / η * η := mul_le_mul_of_nonneg_right this hη0.le
        _ = s := by field_simp
    have hj2 : s < (j : ℝ) * η + η := by
      have := Int.lt_floor_add_one (s / η)
      rw [← hj] at this
      calc s = s / η * η := by field_simp
        _ < ((j : ℝ) + 1) * η := mul_lt_mul_of_pos_right this hη0
        _ = (j : ℝ) * η + η := by ring
    have hjJ : j ∈ J := by
      rw [hJ, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, ?_, ?_⟩
      · rw [div_le_iff₀ hη0]
        linarith
      · rw [le_div_iff₀ hη0]
        linarith
      · linarith
      · linarith
    have hpkj : 1 ≤ 2 * η * pk ((j : ℝ) * η) η s := by
      rw [pk, mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith
    have hsingle : pk ((j : ℝ) * η) η s ≤ ∑ j ∈ J, pk ((j : ℝ) * η) η s :=
      Finset.single_le_sum (f := fun j : ℤ => pk ((j : ℝ) * η) η s) (fun j _ => pk_nonneg _ hη0 s) hjJ
    have hFs : ‖F s‖ ^ 2 ≤ Kχ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hFb s) 2
    calc ‖F s‖ ^ 2 ≤ Kχ ^ 2 * 1 := by rw [mul_one]; exact hFs
      _ ≤ Kχ ^ 2 * (2 * η * pk ((j : ℝ) * η) η s) := mul_le_mul_of_nonneg_left hpkj (by positivity)
      _ = Kχ ^ 2 * (2 * η) * pk ((j : ℝ) * η) η s := by ring
      _ ≤ Kχ ^ 2 * (2 * η) * ∑ j ∈ J, pk ((j : ℝ) * η) η s := mul_le_mul_of_nonneg_left hsingle (by positivity)
  -- the integrals of the kernels
  have hpkint : ∀ j ∈ J, Integrable (pk ((j : ℝ) * η) η) μ := fun j _ =>
    Integrable.of_bound (continuous_pk _ hη0).aestronglyMeasurable η⁻¹ (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pk_nonneg _ hη0 s)]
      exact pk_le _ hη0 s)
  have hpkK : ∀ j ∈ J, ∫ s, pk ((j : ℝ) * η) η s ∂μ ≤ K := by
    intro j hjJ
    have hjI : (j : ℝ) * η ∈ Set.Icc (-2 + m') (2 - m') := (Finset.mem_filter.1 hjJ).2
    set g : ℝ → ℂ := fun s => ((s : ℂ) - (((j : ℝ) * η : ℝ) + (η : ℂ) * Complex.I))⁻¹ with hg
    have hgm : Measurable g := by
      rw [hg]
      exact (Complex.continuous_ofReal.measurable.sub_const _).inv
    have hgb : ∀ s, ‖g s‖ ≤ η⁻¹ := fun s => norm_res_le _ hη0 s
    have hgi : Integrable g μ := Integrable.of_bound hgm.aestronglyMeasurable η⁻¹ (Filter.Eventually.of_forall hgb)
    have e : ∫ s, pk ((j : ℝ) * η) η s ∂μ = (⟪ψ, Φ g ψ⟫_ℂ).im := by
      rw [hint g hgm ⟨_, hgb⟩, ← RCLike.im_to_complex, ← integral_im hgi]
      exact integral_congr_ae (Filter.Eventually.of_forall fun s => (im_res _ η s).symm)
    rw [e]
    exact hK _ hjI η hη0 hηh
  have hFsq_int : Integrable (fun s => ‖F s‖ ^ 2) μ :=
    Integrable.of_bound (hFm.norm.pow_const 2).aestronglyMeasurable (Kχ ^ 2) (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hFb s) 2)
  have hsumint : Integrable (fun s => Kχ ^ 2 * (2 * η) * ∑ j ∈ J, pk ((j : ℝ) * η) η s) μ :=
    (integrable_finsetSum J hpkint).const_mul _
  have hcard : (J.card : ℝ) ≤ (2 * δ * Lb + 2 * η) / η + 1 := by
    have h1 : (J.card : ℝ) ≤ ((Finset.Icc ⌈(E₀ - δ * Lb - η) / η⌉ ⌊(E₀ + δ * Lb + η) / η⌋).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    refine h1.trans ((card_Icc_ceil_floor_le _ _).trans (le_of_eq ?_))
    rw [max_eq_left]
    · field_simp
      ring
    · have : 0 ≤ (2 * δ * Lb + 2 * η) / η := by positivity
      have e : (E₀ + δ * Lb + η) / η - (E₀ - δ * Lb - η) / η + 1 = (2 * δ * Lb + 2 * η) / η + 1 := by
        field_simp
        ring
      rw [e]
      linarith
  calc ‖Φ F ψ‖ ^ 2 = ∫ s, ‖F s‖ ^ 2 ∂μ := hnorm F hFm ⟨Kχ, hFb⟩
    _ ≤ ∫ s, Kχ ^ 2 * (2 * η) * ∑ j ∈ J, pk ((j : ℝ) * η) η s ∂μ := integral_mono hFsq_int hsumint hpt
    _ = Kχ ^ 2 * (2 * η) * ∑ j ∈ J, ∫ s, pk ((j : ℝ) * η) η s ∂μ := by
      rw [integral_const_mul, integral_finsetSum J hpkint]
    _ ≤ Kχ ^ 2 * (2 * η) * ∑ _j ∈ J, K := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpkK) (by positivity)
    _ = Kχ ^ 2 * K * (2 * η * J.card) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ Kχ ^ 2 * K * (2 * η * ((2 * δ * Lb + 2 * η) / η + 1)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard (by positivity)) (by positivity)
    _ = Kχ ^ 2 * K * (4 * δ * Lb + 6 * η) := by field_simp; ring
    _ ≤ Kχ ^ 2 * K * (4 * δ * Lb + 6 * δ) := by
      refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = Kχ ^ 2 * (4 * Lb + 6) * K * δ := by ring

end QD.Tails
