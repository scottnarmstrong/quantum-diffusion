module

public import QD.Defs.M1.Shifted
public import QD.Lib.ModDirection
public import QD.Lib.Walk
public import QD.Lib.Semicircle
public import QD.Lib.MatrixBasics
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: the times, parameters and inverses of the continuation (proof of Proposition 7.1)

The times of the interval, the walk kernel at a real conjugate pair, `Δ` and `v_*` at an opposite pair, the site traces of
`G` or `G^*`, and the inverses of Step 1 of the proof of proposition 7.1. (Moved from the proof of Proposition 7.1.)
-/

public section

open scoped Matrix Matrix.Norms.L2Operator NNReal ComplexConjugate

namespace QD.Lib.ContinuationInverses

section Setting

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The times of the interval: `h² = (1 - t + η)⁻¹`, `(s' - t) h² ≤ 3/4` and `h₀² (s' - s_in) ≤ 1`. -/
lemma time_facts {sIn s' : ℝ≥0} {h₀ η : ℝ} (hs : sIn ≤ s') (h1 : (s' : ℝ) ≤ 1) (hη : 0 ≤ η)
    (h0 : η = 0 → (s' : ℝ) < 1)
    (hh : ∀ t : ℝ≥0, sIn ≤ t → t ≤ s' → h₀ ≤ heightLength (1 - t) η ∧ heightLength (1 - t) η ≤ 2 * h₀) :
    0 < h₀ ∧ h₀ ^ 2 * ((s' : ℝ) - sIn) ≤ 1 ∧
      ∀ t : ℝ≥0, sIn ≤ t → t ≤ s' → 0 < 1 - (t : ℝ) + η ∧ ((s' : ℝ) - t) * (1 - t + η)⁻¹ ≤ 3 / 4 ∧
        heightLength (1 - t) η ^ 2 = (1 - t + η)⁻¹ ∧ 0 < heightLength (1 - t) η := by
  have hpos : ∀ t : ℝ≥0, t ≤ s' → 0 < 1 - (t : ℝ) + η := by
    intro t ht
    have ht' : (t : ℝ) ≤ s' := NNReal.coe_le_coe.2 ht
    rcases hη.eq_or_lt with h | h
    · have := h0 h.symm
      linarith
    · linarith
  have hsq : ∀ t : ℝ≥0, t ≤ s' → heightLength (1 - t) η ^ 2 = (1 - t + η)⁻¹ := by
    intro t ht
    unfold heightLength
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos t ht).le]
    norm_num
    exact Real.rpow_neg_one _
  have hh0 : ∀ t : ℝ≥0, t ≤ s' → 0 < heightLength (1 - t) η := fun t ht => Real.rpow_pos_of_pos (hpos t ht) _
  obtain ⟨ha, hb⟩ := hh sIn le_rfl hs
  have h₀0 : 0 < h₀ := by
    have := hh0 sIn hs
    linarith
  refine ⟨h₀0, ?_, fun t ht ht' => ⟨hpos t ht', ?_, hsq t ht', hh0 t ht'⟩⟩
  · have h2 := pow_le_pow_left₀ h₀0.le ha 2
    rw [hsq sIn hs] at h2
    have h3 := hpos sIn hs
    have h4 := mul_le_mul_of_nonneg_left h2 h3.le
    rw [mul_inv_cancel₀ h3.ne'] at h4
    have h5 : (s' : ℝ) - sIn ≤ 1 - sIn + η := by linarith
    refine (mul_le_mul_of_nonneg_left h5 (sq_nonneg _)).trans ?_
    linear_combination h4
  · have h2 := pow_le_pow_left₀ (hh0 s' le_rfl).le (hh s' hs le_rfl).2 2
    have h3 := pow_le_pow_left₀ h₀0.le (hh t ht ht').1 2
    have h4 : heightLength (1 - s') η ^ 2 ≤ 4 * heightLength (1 - t) η ^ 2 := by
      linear_combination h2 + 4 * h3
    rw [hsq s' le_rfl, hsq t ht'] at h4
    have h5 := hpos t ht'
    have h6 := hpos s' le_rfl
    have h7 : (1 - t + η : ℝ) ≤ 4 * (1 - s' + η) := by
      have h8 := mul_le_mul_of_nonneg_left h4 (mul_nonneg h5.le h6.le)
      have e1 : (1 - t + η : ℝ) * (1 - s' + η) * (1 - s' + η)⁻¹ = 1 - t + η := by
        rw [mul_assoc, mul_inv_cancel₀ h6.ne', mul_one]
      have e2 : (1 - t + η : ℝ) * (1 - s' + η) * (4 * (1 - t + η)⁻¹) = 4 * (1 - s' + η) := by
        field_simp
      rwa [e1, e2] at h8
    rw [mul_inv_le_iff₀ h5]
    linarith

/-- At a real conjugate pair `K_s = (1 - sS)⁻¹`. -/
lemma walkKernel_conj_pair {S : Matrix Λ Λ ℝ} {s : ℝ} {m : ℂ} (hm : ‖m‖ = 1) :
    walkKernel S s m (starRingEnd ℂ m) = walkKernel S s 1 1 := by
  have h : m * starRingEnd ℂ m = 1 := by
    rw [Complex.mul_conj', hm]
    simp
  unfold walkKernel walkLambda
  rw [h, mul_one]

/-- `Δ` and `v_*` at an opposite pair. -/
lemma opposite_facts {E₁ E₂ η c : ℝ} (hη : 0 ≤ η) {a₁ a₂ : ℂ} (h1 : c ≤ a₁.im) (h2 : c ≤ a₂.im) (n1 : ‖a₁‖ ≤ 1)
    (n2 : ‖a₂‖ ≤ 1) :
    0 ≤ (specGap ⟨E₁, η⟩ (starRingEnd ℂ ⟨E₂, η⟩)).re ∧ η ≤ ‖specGap ⟨E₁, η⟩ (starRingEnd ℂ ⟨E₂, η⟩)‖ ∧
      c ≤ (vStarPair a₁ (starRingEnd ℂ a₂)).re ∧ ‖vStarPair a₁ (starRingEnd ℂ a₂)‖ ≤ 1 := by
  have key : ∀ z : ℂ, (z / (2 * Complex.I)).re = z.im / 2 := by
    intro z
    have e : z / (2 * Complex.I) = ⟨z.im / 2, -(z.re / 2)⟩ := by
      rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
      apply Complex.ext
      · simp [Complex.mul_re, Complex.mul_im]
      · simp [Complex.mul_re, Complex.mul_im]
    rw [e]
  have hΔ : (specGap ⟨E₁, η⟩ (starRingEnd ℂ ⟨E₂, η⟩)).re = η := by
    unfold specGap
    rw [key, Complex.sub_im, Complex.conj_im]
    change (η - -η) / 2 = η
    ring
  refine ⟨by rw [hΔ]; exact hη, ?_, ?_, ?_⟩
  · refine le_trans hΔ.ge (Complex.re_le_norm _)
  · unfold vStarPair
    rw [key, Complex.sub_im, Complex.conj_im]
    linarith
  · unfold vStarPair
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    have h3 := norm_sub_le a₁ (starRingEnd ℂ a₂)
    rw [Complex.norm_conj] at h3
    linarith

/-- The site traces of `G` or `G^*` from the trace field of `G`. -/
lemma siteTraces_pair {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (h : ∀ x, g x = siteTrace G x)
    (up : Bool) :
    siteTraces (if up then G else Gᴴ) = fun x => if up then g x else starRingEnd ℂ (g x) := by
  have h1 : siteTraces G = g := funext fun x => (h x).symm
  cases up
  · simp only [Bool.false_eq_true, ite_false, Lib.siteTraces_conjTranspose, h1]
    rfl
  · simp only [ite_true, h1]

end Setting

section Inverses

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The semicircle value at an upper parameter with `E ∈ [-A, A]`, `A < 2`. -/
lemma msc_facts {A E η : ℝ} (hA : A < 2) (hE : |E| ≤ A) (hη : 0 ≤ η) (hη1 : η ≤ 1) {m : ℂ}
    (hm : m = if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) :
    ‖m‖ ≤ 1 ∧ ‖m‖ ^ 2 * (1 + η) ≤ 1 ∧ √((4 - A ^ 2) / 64) ≤ m.im := by
  obtain ⟨hroot, hsign, hm0, hpos⟩ := Lib.Semicircle.param_root (hE.trans_lt hA) hη true ⟨E, η⟩ m
    (by simp) (by simpa using hm)
  have habs : |(⟨E, η⟩ : ℂ).im| ≤ 1 := by
    change |η| ≤ 1
    rw [abs_of_nonneg hη]
    exact hη1
  obtain ⟨h1, h2, h3⟩ := Lib.Semicircle.root_bounds (A := A) hroot hE hA habs hsign hm0
  have him : 0 < m.im := by simpa using hpos
  have hnorm : 0 < ‖m‖ := norm_pos_iff.2 fun h => by simp [h] at him
  refine ⟨h1, ?_, ?_⟩
  · have him1 : m.im ≤ 1 := (le_abs_self _).trans ((Complex.abs_im_le_norm m).trans h1)
    have h4 : η ≤ η / m.im := by
      rw [le_div_iff₀ him]
      exact mul_le_of_le_one_right hη him1
    have h5 : 1 + η ≤ (‖m‖ ^ 2)⁻¹ := by
      rw [h2]
      change 1 + η ≤ 1 + |η| / |m.im|
      rw [abs_of_nonneg hη, abs_of_pos him]
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg ‖m‖)
    rwa [mul_inv_cancel₀ (pow_ne_zero 2 hnorm.ne')] at h6
  · rw [Real.sqrt_le_left him.le]
    exact h3

/-- The walk kernel at parameters whose semicircle values have `|m|² (1 + η) ≤ 1`. -/
lemma norm_walkKernel_le {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1) {t η : ℝ} (ht : 0 ≤ t) (hpos : 0 < 1 - t + η)
    (hη : 0 ≤ η) {m₁ m₂ : ℂ} (h1 : ‖m₁‖ ^ 2 * (1 + η) ≤ 1) (h2 : ‖m₂‖ ^ 2 * (1 + η) ≤ 1) (h10 : m₁ ≠ 0)
    (h20 : m₂ ≠ 0) : ‖walkKernel S t m₁ m₂‖ ≤ (1 - t + η)⁻¹ := by
  have hprod : ‖m₁‖ * ‖m₂‖ * (1 + η) ≤ 1 := by
    have h := mul_le_mul h1 h2 (by positivity) zero_le_one
    rw [mul_one] at h
    refine (sq_le_one_iff₀ (by positivity)).1 (le_trans (le_of_eq ?_) h)
    ring
  have hlam : 1 + η ≤ ‖walkLambda m₁ m₂‖ := by
    have h0 : 0 < ‖m₁‖ * ‖m₂‖ := mul_pos (norm_pos_iff.2 h10) (norm_pos_iff.2 h20)
    rw [walkLambda, norm_inv, norm_mul, le_inv_comm₀ (by positivity) h0, ← one_div,
      le_div_iff₀ (by positivity)]
    exact hprod
  have hA : ‖(t : ℂ) • cplx S‖ ≤ t := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
    exact mul_le_of_le_one_right ht hS
  have hq : t < ‖walkLambda m₁ m₂‖ := by linarith
  refine (Lib.Walk.isUnit_and_norm_inv_le hA hq).2.trans ?_
  exact inv_anti₀ hpos (by linarith)

/-- `1 - A` for `‖A‖ ≤ q < 1`. -/
lemma isUnit_one_sub_and_norm_le {A : Matrix n n ℂ} {q : ℝ} (hA : ‖A‖ ≤ q) (hq : q < 1) :
    IsUnit (1 - A) ∧ ‖(1 - A)⁻¹‖ ≤ (1 - q)⁻¹ := by
  have h := Lib.Walk.isUnit_and_norm_inv_le (a := 1) hA (by rwa [norm_one])
  rwa [one_smul, norm_one] at h

/-- The two inverses of the continuation and the size of `𝒴`, from a reference `K` of size `H = h²`. -/
lemma continuation_bounds {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1) {δ H ε : ℝ} (hδ : 0 ≤ δ) (hH : 0 ≤ H)
    (hδH : δ * H ≤ 3 / 4) {X K : Matrix n n ℂ} (hK : ‖K‖ ≤ H) (hX : ‖X - K‖ ≤ ε * H) (hε : ε ≤ 1 / 8) :
    IsUnit (1 - (δ : ℂ) • (X * cplx S)) ∧ ‖contFactorLeft S δ X‖ ≤ 8 ∧ ‖contFactorRight S δ X‖ ≤ 8 ∧
      ‖continuation S δ X‖ ≤ 9 * H := by
  have hX' : ‖X‖ ≤ 9 / 8 * H := by
    have h := norm_add_le (X - K) K
    rw [sub_add_cancel] at h
    have h' : ε * H ≤ 1 / 8 * H := mul_le_mul_of_nonneg_right hε hH
    linarith
  have hδX : δ * ‖X‖ ≤ 7 / 8 := by
    have h := mul_le_mul_of_nonneg_left hX' hδ
    linarith
  have key : ∀ Z : Matrix n n ℂ, ‖Z‖ ≤ ‖X‖ → IsUnit (1 - (δ : ℂ) • Z) ∧ ‖(1 - (δ : ℂ) • Z)⁻¹‖ ≤ 8 := by
    intro Z hZ
    have h : ‖(δ : ℂ) • Z‖ ≤ 7 / 8 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ]
      exact (mul_le_mul_of_nonneg_left hZ hδ).trans hδX
    have := isUnit_one_sub_and_norm_le h (by norm_num)
    norm_num at this
    exact this
  have h1 : ‖X * cplx S‖ ≤ ‖X‖ := (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hS)
  have h2 : ‖cplx S * X‖ ≤ ‖X‖ := (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hS)
  refine ⟨(key _ h1).1, (key _ h1).2, (key _ h2).2, ?_⟩
  refine (norm_mul_le (contFactorLeft S δ X) X).trans ?_
  have h3 := mul_le_mul (key _ h1).2 hX' (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 8)
  refine h3.trans (le_of_eq ?_)
  ring

/-- `(1 + τ' 𝒴 (1 - S))⁻¹` for a real conjugate pair: at the reference `𝒴 = (1 - s'S)⁻¹` it has norm at most one. -/
lemma transfer_inverse_bounds {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1) {t s' ε : ℝ} (ht : 0 ≤ t) (hts : t ≤ s')
    (hs1 : s' < 1) (hδH : (s' - t) * (1 - t)⁻¹ ≤ 3 / 4) {X : Matrix n n ℂ}
    (hX : ‖X - walkKernel S t 1 1‖ ≤ ε * (1 - t)⁻¹) (hK : ‖walkKernel S t 1 1‖ ≤ (1 - t)⁻¹) (hε : ε ≤ 1 / 256)
    (hε0 : 0 ≤ ε) :
    IsUnit (1 + ((1 - s' : ℝ) : ℂ) • (continuation S (s' - t) X * (1 - cplx S))) ∧
      ‖(1 + ((1 - s' : ℝ) : ℂ) • (continuation S (s' - t) X * (1 - cplx S)))⁻¹‖ ≤ 2 := by
  set τ := 1 - s' with hτ
  set δ := s' - t with hδ
  set K := walkKernel S t 1 1 with hKdef
  have hτ0 : 0 < τ := by linarith
  have ht1 : 0 < 1 - t := by linarith
  have hδ0 : 0 ≤ δ := by linarith
  have hH : 0 ≤ (1 - t)⁻¹ := (inv_pos.2 ht1).le
  have hb := continuation_bounds hS hδ0 hH hδH hK hX (hε.trans (by norm_num))
  have hbK := continuation_bounds (ε := 0) hS hδ0 hH hδH hK (by rw [sub_self, norm_zero, zero_mul]) (by norm_num)
  have hinv : ∀ u : ℝ, 0 ≤ u → u < 1 → IsUnit (1 - (u : ℂ) • cplx S) := by
    intro u hu hu1
    have h : ‖(u : ℂ) • cplx S‖ ≤ u := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hu]
      exact mul_le_of_le_one_right hu hS
    exact (isUnit_one_sub_and_norm_le h hu1).1
  have hKt : K = (1 - (t : ℂ) • cplx S)⁻¹ := by
    rw [hKdef, walkKernel, walkLambda, mul_one, inv_one, one_smul]
  have ht' := (hinv t ht (by linarith))
  have hs' := (hinv s' (ht.trans hts) hs1)
  have hKK : (1 - (t : ℂ) • cplx S) * K = 1 := by
    rw [hKt]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 ht')
  have hKK' : K * (1 - (t : ℂ) • cplx S) = 1 := by
    rw [hKt]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 ht')
  set K' := (1 - (s' : ℂ) • cplx S)⁻¹ with hK'
  have hK'F : K' * (1 - (s' : ℂ) • cplx S) = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hs')
  have hFK' : (1 - (s' : ℂ) • cplx S) * K' = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hs')
  have hsδ : (s' : ℂ) = (t : ℂ) + (δ : ℂ) := by
    rw [hδ]
    push_cast
    ring
  -- the difference of the two continuations
  set Y1 := contFactorLeft S δ X with hY1
  set Y1' := (1 - (δ : ℂ) • (cplx S * K))⁻¹ with hY1'
  have hbK' : ‖Y1'‖ ≤ 8 := hbK.2.2.1
  have hU' : IsUnit (1 - (δ : ℂ) • (cplx S * K)) := by
    have h : ‖(δ : ℂ) • (cplx S * K)‖ ≤ 3 / 4 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ0]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hδ0) hδH
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hS).trans hK)
    exact (isUnit_one_sub_and_norm_le h (by norm_num)).1
  have hY1l : Y1 * (1 - (δ : ℂ) • (X * cplx S)) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hb.1)
  have hY1r : (1 - (δ : ℂ) • (cplx S * K)) * Y1' = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hU')
  have hKY : K' = K * Y1' := by
    have h1 : (1 - (s' : ℂ) • cplx S) * (K * Y1') = 1 := by
      have h2 : (1 - (s' : ℂ) • cplx S) * K = 1 - (δ : ℂ) • (cplx S * K) := by
        have h3 : 1 - (s' : ℂ) • cplx S = (1 - (t : ℂ) • cplx S) - (δ : ℂ) • cplx S := by
          rw [hsδ, add_smul, sub_add_eq_sub_sub]
        rw [h3, Matrix.sub_mul, hKK, Matrix.smul_mul]
      rw [← Matrix.mul_assoc, h2, hY1r]
    exact Matrix.inv_eq_right_inv h1
  have hdiff : continuation S δ X - K' = Y1 * (X - K) * Y1' := by
    have h1 : X * (1 - (δ : ℂ) • (cplx S * K)) - (1 - (δ : ℂ) • (X * cplx S)) * K = X - K := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc]
      abel
    rw [← h1, hKY, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · rw [Matrix.mul_assoc Y1, Matrix.mul_assoc X, hY1r, Matrix.mul_one]
      rfl
    · rw [← Matrix.mul_assoc Y1, hY1l, Matrix.one_mul]
  have hdn : ‖continuation S δ X - K'‖ ≤ 64 * (ε * (1 - t)⁻¹) := by
    rw [hdiff]
    have h := mul_le_mul (mul_le_mul hb.2.1 hX (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 8)) hbK' (norm_nonneg _)
      (mul_nonneg (by norm_num) (mul_nonneg hε0 hH))
    refine (norm_mul_le _ _).trans (le_trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) ?_)
    refine h.trans (le_of_eq ?_)
    ring
  -- the inverse at the reference
  set D := ((1 + τ : ℝ) : ℂ) • (1 : Matrix n n ℂ) - cplx S with hD
  have hDb := Lib.Walk.isUnit_and_norm_inv_le (a := ((1 + τ : ℝ) : ℂ)) hS
    (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + τ), add_sub_cancel_left] at hDb
  have hDD : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hDb.1)
  set A := 1 + (τ : ℂ) • (K' * (1 - cplx S)) with hA
  have hAD : A = K' * D := by
    have h1 : D = (1 - (s' : ℂ) • cplx S) + (τ : ℂ) • (1 - cplx S) := by
      rw [hD, hτ]
      push_cast
      module
    rw [h1, Matrix.mul_add, hK'F, Matrix.mul_smul]
  set Ai := (s' : ℂ) • (1 : Matrix n n ℂ) + ((τ : ℂ) ^ 2) • D⁻¹ with hAi
  have hAAi : A * Ai = 1 := by
    have h1 : D * Ai = 1 - (s' : ℂ) • cplx S := by
      rw [hAi, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hDD, hD, hτ]
      push_cast
      module
    rw [hAD, Matrix.mul_assoc, h1, hK'F]
  have hAin : ‖Ai‖ ≤ 1 := by
    have h1 : ‖(s' : ℂ) • (1 : Matrix n n ℂ)‖ ≤ s' := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ht.trans hts)]
      refine mul_le_of_le_one_right (ht.trans hts) ?_
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => norm_one.le
    have h2 : ‖((τ : ℂ) ^ 2) • D⁻¹‖ ≤ τ := by
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
      refine le_trans (mul_le_mul_of_nonneg_left hDb.2 (sq_nonneg _)) (le_of_eq ?_)
      rw [sq, mul_inv_cancel_right₀ hτ0.ne']
    exact (norm_add_le _ _).trans (le_trans (add_le_add h1 h2) (by linarith))
  -- the perturbation
  set E := (τ : ℂ) • ((continuation S δ X - K') * (1 - cplx S)) with hE
  have h1S : ‖1 - cplx S‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => norm_one.le
    linarith
  have hτH : τ * (1 - t)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one ht1]
    linarith
  have hEn : ‖Ai * E‖ ≤ 1 / 2 := by
    have h2 : ‖E‖ ≤ τ * (64 * (ε * (1 - t)⁻¹) * 2) := by
      rw [hE, norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
      refine mul_le_mul_of_nonneg_left ?_ hτ0.le
      exact (norm_mul_le _ _).trans (mul_le_mul hdn h1S (norm_nonneg _)
        (mul_nonneg (by norm_num) (mul_nonneg hε0 hH)))
    have h3 : τ * (64 * (ε * (1 - t)⁻¹) * 2) ≤ 1 / 2 := by
      have h4 := mul_le_mul_of_nonneg_left hτH hε0
      linear_combination 128 * h4 + 128 * hε
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hAin).trans (h2.trans h3))
  have hZ := isUnit_one_sub_and_norm_le (A := -(Ai * E)) (q := 1 / 2) (by rwa [norm_neg]) (by norm_num)
  rw [sub_neg_eq_add] at hZ
  norm_num only at hZ
  have hAE : 1 + (τ : ℂ) • (continuation S δ X * (1 - cplx S)) = A * (1 + Ai * E) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hAAi, Matrix.one_mul, hA, hE, Matrix.sub_mul,
      smul_sub]
    abel
  have hAiA : Ai * A = 1 := mul_eq_one_comm.1 hAAi
  have hAunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hAAi)
  rw [hAE]
  refine ⟨hAunit.mul hZ.1, ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hAAi]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hAin).trans hZ.2)

end Inverses

end QD.Lib.ContinuationInverses
