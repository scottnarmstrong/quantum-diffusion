module

public import QD.Lib.PairTransform
public import QD.Lib.PairBounds
public import QD.Lib.GridTerm
public import QD.Lib.Semicircle
public import QD.Lib.RefInverse

/-!
# The bounded factors at the parameters of the datum

§14.15 ("the bounded factors (14.11) for each pair … The inverse bounds follow by
perturbing (14.35) and the repeated inverse"). The repeated factors at a parameter and the transfer factors at
an opposite pair are perturbations of those at `E` by the `J^{-5}` comparisons of Proposition 12.1; the pair transform is
bounded because the trace field of the pair is within `J^{-7}` of `Im g` and the cell root mean square of `Im g - v_*` is small.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M9EventClaim

open QD.Lib.RefInverse

section Factors

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The repeated factors under a perturbation of `X⁺⁺`.** -/
lemma repeated_near {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1) {τ CR δ : ℝ} (hτ : 0 ≤ τ) {X X' : Matrix n n ℂ}
    (hR : RepeatedFactorBounds S τ CR X) (hd : ‖X' - X‖ ≤ δ) (hsmall : CR * (τ * δ) ≤ 1 / 2) :
    RepeatedFactorBounds S τ (2 * CR + τ * δ) X' := by
  obtain ⟨h1, hu, h2⟩ := hR
  change ‖(τ : ℂ) • X‖ ≤ CR at h1
  change ‖(1 - (τ : ℂ) • (X * cplx S))⁻¹‖ ≤ CR at h2
  have hCR : 0 ≤ CR := (norm_nonneg _).trans h1
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ]
  have hτd : ‖(τ : ℂ) • (X' - X)‖ ≤ τ * δ := by
    rw [norm_smul, hτn]
    exact mul_le_mul_of_nonneg_left hd hτ
  have he : ‖(1 - (τ : ℂ) • (X * cplx S)) - (1 - (τ : ℂ) • (X' * cplx S))‖ ≤ τ * δ := by
    have e : (1 - (τ : ℂ) • (X * cplx S)) - (1 - (τ : ℂ) • (X' * cplx S)) = ((τ : ℂ) • (X' - X)) * cplx S := by
      rw [Matrix.smul_mul, Matrix.sub_mul, smul_sub]
      abel
    rw [e]
    exact (norm_mul_le _ _).trans ((mul_le_mul hτd hS (norm_nonneg _) ((norm_nonneg _).trans hτd)).trans_eq (mul_one _))
  have hBi : (1 - (τ : ℂ) • (X * cplx S))⁻¹ * (1 - (τ : ℂ) • (X * cplx S)) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  obtain ⟨hu', hn'⟩ := isUnit_and_norm_inv_le_of_near hBi h2 he hsmall
  have h0 : 0 ≤ τ * δ := hτd.trans' (norm_nonneg _)
  refine ⟨?_, hu', ?_⟩
  · change ‖(τ : ℂ) • X'‖ ≤ _
    have e : (τ : ℂ) • X' = (τ : ℂ) • X + (τ : ℂ) • (X' - X) := by rw [smul_sub]; abel
    rw [e]
    have := norm_add_le ((τ : ℂ) • X) ((τ : ℂ) • (X' - X))
    linarith
  · change ‖(1 - (τ : ℂ) • (X' * cplx S))⁻¹‖ ≤ _
    linarith

/-- **The transfer factors under a perturbation of `X⁺` and a bounded new transform.** -/
lemma transfer_near {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1) {τ CT CT' δ : ℝ} (hτ : 0 ≤ τ) {T T' X X' : Matrix n n ℂ}
    (hF : TransferFactorBounds S τ CT T X) (hT' : ‖T'‖ ≤ CT') (hd : ‖X' - X‖ ≤ δ)
    (hsmall : CT * (2 * (τ * δ)) ≤ 1 / 2) : TransferFactorBounds S τ (CT' + 2 * CT + τ * δ) T' X' := by
  obtain ⟨-, h1, hu, h2⟩ := hF
  change ‖(τ : ℂ) • X‖ ≤ CT at h1
  change ‖(1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹‖ ≤ CT at h2
  have hCT : 0 ≤ CT := (norm_nonneg _).trans h1
  have hCT' : 0 ≤ CT' := (norm_nonneg _).trans hT'
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ]
  have hτd : ‖(τ : ℂ) • (X' - X)‖ ≤ τ * δ := by
    rw [norm_smul, hτn]
    exact mul_le_mul_of_nonneg_left hd hτ
  have h0 : 0 ≤ τ * δ := hτd.trans' (norm_nonneg _)
  have h1S : ‖1 - cplx S‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have := QD.Lib.Approx.norm_one_le (n := n)
    linarith
  have he : ‖(1 + (τ : ℂ) • (X * (1 - cplx S))) - (1 + (τ : ℂ) • (X' * (1 - cplx S)))‖ ≤ 2 * (τ * δ) := by
    have e : (1 + (τ : ℂ) • (X * (1 - cplx S))) - (1 + (τ : ℂ) • (X' * (1 - cplx S))) =
        -(((τ : ℂ) • (X' - X)) * (1 - cplx S)) := by
      rw [Matrix.smul_mul, Matrix.sub_mul, smul_sub]
      abel
    rw [e, norm_neg]
    refine (norm_mul_le _ _).trans ?_
    rw [mul_comm 2]
    exact mul_le_mul hτd h1S (norm_nonneg _) h0
  have hBi : (1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹ * (1 + (τ : ℂ) • (X * (1 - cplx S))) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  obtain ⟨hu', hn'⟩ := isUnit_and_norm_inv_le_of_near hBi h2 he hsmall
  refine ⟨?_, ?_, hu', ?_⟩
  · change ‖T'‖ ≤ _
    linarith
  · change ‖(τ : ℂ) • X'‖ ≤ _
    have e : (τ : ℂ) • X' = (τ : ℂ) • X + (τ : ℂ) • (X' - X) := by rw [smul_sub]; abel
    rw [e]
    have := norm_add_le ((τ : ℂ) • X) ((τ : ℂ) • (X' - X))
    linarith
  · change ‖(1 + (τ : ℂ) • (X' * (1 - cplx S)))⁻¹‖ ≤ _
    linarith

end Factors

variable {Λ : Finset (Fin 3 → ℤ)}

/-- **The transform of an opposite pair is bounded** when the trace fields are near the branch at `E` and the cell root mean
square of `Im g - v_*(E)` is at most `r`. -/
lemma norm_pairT_le (𝒢 : Finpartition Λ) {A E r s : ℝ} (hA : A < 2) (hE : |E| ≤ A) (hs : s < 1) {z₁ z₂ : ℂ}
    (hz₁ : |z₁.re| ≤ A) (hz₂ : |z₂.re| ≤ A) (him : 0 < z₁.im) (heq : z₁.im = z₂.im) (him1 : z₁.im ≤ 1)
    {g g₁ g₂ : Λ → ℂ} (hg : ∀ x, ‖g₁ x - g x‖ ≤ 1 ∧ ‖g₂ x - g x‖ ≤ 1) (hr : 0 ≤ r)
    (hrms : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ r) :
    ‖pairT (cellAverage 𝒢) s z₁ (conj z₂) (scStieltjes z₁) (scStieltjes (conj z₂)) g₁ (fun x => conj (g₂ x))‖ ≤
      1 + (r + 3) / √((4 - A ^ 2) / 64) := by
  set κ : ℝ := √((4 - A ^ 2) / 64) with hκdef
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hE
  have h4A : 0 < 4 - A ^ 2 := by nlinarith
  have hκ : 0 < κ := Real.sqrt_pos.2 (by positivity)
  set τ : ℝ := 1 - s with hτdef
  have hτ : 0 < τ := by rw [hτdef]; linarith
  set η : ℝ := z₁.im with hηdef
  have hz1eq : (⟨z₁.re, η⟩ : ℂ) = z₁ := rfl
  have hz2eq : (⟨z₂.re, η⟩ : ℂ) = z₂ := Complex.ext rfl heq
  set m₁ : ℂ := scStieltjes z₁ with hm1
  set m₂ : ℂ := scStieltjes z₂ with hm2
  obtain ⟨k1, n1⟩ := QD.Lib.PairBounds.msc_bounds hz₁ hA him.le him1 m₁ (by rw [ite_eq_left him, hz1eq])
  obtain ⟨k2, n2⟩ := QD.Lib.PairBounds.msc_bounds hz₂ hA him.le him1 m₂ (by rw [ite_eq_left him, hz2eq])
  obtain ⟨-, n0⟩ := QD.Lib.PairBounds.msc_bounds (η := 0) hE hA le_rfl zero_le_one (mscBoundary E)
    (by rw [ite_eq_right (lt_irrefl _)])
  rw [← hκdef] at k1 k2
  have hspec := QD.Lib.PairBounds.spec_bounds (E₁ := z₁.re) (E₂ := z₂.re) (η := η) (c₀ := κ) k1 k2 n1 n2 him.le
  rw [hz1eq, hz2eq] at hspec
  obtain ⟨hΔre, hvsre, hvsn⟩ := hspec
  set Δ : ℂ := specGap z₁ (conj z₂) with hΔdef
  set vs : ℂ := vStarPair m₁ (conj m₂) with hvsdef
  have ha1 := (QD.Lib.PairTransform.coefficient_bounds hτ hκ hΔre hvsre hvsre le_rfl le_rfl).1
  set v : Λ → ℂ := traceGap g₁ (fun x => conj (g₂ x)) with hvdef
  set w₀ : Λ → ℂ := fun x => (((g x).im : ℝ) : ℂ) - ((vStarReal E : ℝ) : ℂ) with hw0
  set w : Λ → ℂ := fun x => v x - vs with hw
  have hT' : pairT (cellAverage 𝒢) s z₁ (conj z₂) m₁ (scStieltjes (conj z₂)) g₁ (fun x => conj (g₂ x)) =
      1 + ((τ : ℂ) / (Δ + τ * vs)) • (Matrix.diagonal w * cellAverage 𝒢) := by
    rw [pairT, QD.Lib.Semicircle.scStieltjes_conj, ← hm2, transformT]
  have h𝒬 : ‖cellAverage 𝒢‖ ≤ 1 := QD.Lib.PairBounds.norm_cellAverage_le 𝒢
  have hN : ‖Matrix.diagonal w₀ * cellAverage 𝒢‖ ≤ r :=
    QD.Lib.GridTerm.norm_diagonal_mul_cellAverage_le 𝒢 w₀ hr fun Q hQ =>
      QD.Lib.InputchangeShared.boxMean_sub_im_le (hrms Q hQ)
  have hww : ∀ x, ‖w x - w₀ x‖ ≤ 3 := by
    intro x
    have e : w x - w₀ x = (v x - (((g x).im : ℝ) : ℂ)) - vs + ((vStarReal E : ℝ) : ℂ) := by
      simp only [hw, hw0]
      ring
    have h1 : ‖v x - (((g x).im : ℝ) : ℂ)‖ ≤ 1 :=
      QD.Lib.PairTransform.norm_traceGap_sub_im_le (hg x).1 (hg x).2
    have h3 : ‖((vStarReal E : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, vStarReal]
      exact (Complex.abs_im_le_norm _).trans n0
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le (v x - (((g x).im : ℝ) : ℂ)) vs
    linarith
  have hD : ‖Matrix.diagonal w * cellAverage 𝒢‖ ≤ r + 3 := by
    have e : Matrix.diagonal w * cellAverage 𝒢 =
        Matrix.diagonal w₀ * cellAverage 𝒢 + Matrix.diagonal (fun x => w x - w₀ x) * cellAverage 𝒢 := by
      rw [← Matrix.add_mul, Matrix.diagonal_add]
      congr 2
      funext x
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add hN ?_)
    exact (norm_mul_le _ _).trans ((mul_le_mul (QD.Lib.norm_diagonal_le (by norm_num) hww) h𝒬 (norm_nonneg _)
      (by norm_num)).trans_eq (mul_one _))
  rw [hT']
  refine (norm_add_le _ _).trans ?_
  have h1 := QD.Lib.Approx.norm_one_le (n := Λ)
  rw [norm_smul]
  have h2 : ‖(τ : ℂ) / (Δ + τ * vs)‖ * ‖Matrix.diagonal w * cellAverage 𝒢‖ ≤ 1 / κ * (r + 3) :=
    mul_le_mul ha1 hD (norm_nonneg _) (by positivity)
  have e : 1 / κ * (r + 3) = (r + 3) / κ := by ring
  linarith

end QD.M9EventClaim
