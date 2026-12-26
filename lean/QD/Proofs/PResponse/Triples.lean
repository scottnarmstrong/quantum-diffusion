module

public import QD.Proofs.PResponse.PairLines
public import QD.Proofs.PResponse.PairParams

/-!
# Proposition 17.1: triples `(E₁, E₂, η)`, their pairs, and the predicate `RespAt` (Steps 1 and 4)

§17, proof of Proposition 17.1. A triple `t = (E₁, E₂, η)` has the upper parameters `up₁ t = E₁ + iη`,
`up₂ t = E₂ + iη`; `IsM12Pair J r ν E z₁ z₂` holds exactly for `z₁ = up₁ t`, `z₂ = conj (up₂ t)` with `t` in the range
(`isM12Pair_iff`). Each of the four forms of a pair in (17.2) (either order, either sign type) is built from one triple.

`RespAt … Err υ Y z₁ z₂` is the predicate `Resp υ Y z₁ z₂` of `QD.PResponse.Stmt` with the error `Err = CJ^{-c}`.
`respAt_of_mixed`, `respAt_of_equal`: it follows from `Lines` (the other sign type is excluded by the signs of `Im`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.PResponse

variable {Λ : Finset Site}

/-- The first upper parameter `E₁ + iη` of a triple `(E₁, E₂, η)`. -/
def up₁ (t : ℝ × ℝ × ℝ) : ℂ := (t.1 : ℂ) + (t.2.2 : ℂ) * Complex.I

/-- The second upper parameter `E₂ + iη` of a triple `(E₁, E₂, η)`. -/
def up₂ (t : ℝ × ℝ × ℝ) : ℂ := (t.2.1 : ℂ) + (t.2.2 : ℂ) * Complex.I

example : up₁ (0, 0, 1) = Complex.I ∧ up₂ (0, 0, 1) = Complex.I := by simp [up₁, up₂]

@[simp] lemma up₁_re (t : ℝ × ℝ × ℝ) : (up₁ t).re = t.1 := by simp [up₁]
@[simp] lemma up₁_im (t : ℝ × ℝ × ℝ) : (up₁ t).im = t.2.2 := by simp [up₁]
@[simp] lemma up₂_re (t : ℝ × ℝ × ℝ) : (up₂ t).re = t.2.1 := by simp [up₂]
@[simp] lemma up₂_im (t : ℝ × ℝ × ℝ) : (up₂ t).im = t.2.2 := by simp [up₂]

lemma conj_up₂ (t : ℝ × ℝ × ℝ) : conj (up₂ t) = (t.2.1 : ℂ) - (t.2.2 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [up₂]

/-- The triple form of a pair (17.2). -/
lemma isM12Pair_iff {J r ν E : ℝ} {z₁ z₂ : ℂ} :
    IsM12Pair J r ν E z₁ z₂ ↔ ∃ t : ℝ × ℝ × ℝ, IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) ∧ z₁ = up₁ t ∧
      z₂ = conj (up₂ t) := by
  constructor
  · rintro h
    obtain ⟨E₁, E₂, η, rfl, rfl, -⟩ := id h
    refine ⟨(E₁, E₂, η), ?_, rfl, (conj_up₂ (E₁, E₂, η)).symm⟩
    simpa [up₁, conj_up₂] using h
  · rintro ⟨t, h, rfl, rfl⟩
    exact h

/-- The range conditions of a triple. -/
lemma triple_bounds {J r ν E : ℝ} {t : ℝ × ℝ × ℝ} (h : IsM12Pair J r ν E (up₁ t) (conj (up₂ t))) :
    |t.1 - E| + |t.2.1 - E| ≤ J ^ ν * r ^ (-2 : ℝ) ∧ J ^ (-ν) ≤ r ^ 2 * t.2.2 ∧ r ^ 2 * t.2.2 ≤ J ^ ν := by
  obtain ⟨E₁, E₂, η, h1, h2, h3, h4, h5⟩ := h
  have e1 := congrArg Complex.re h1
  have e2 := congrArg Complex.re h2
  have e3 := congrArg Complex.im h1
  simp [up₁, conj_up₂] at e1 e2 e3
  subst e1 e2 e3
  exact ⟨h3, h4, h5⟩

/-- `η > 0` for a pair (17.2). -/
lemma im_pos_of_pair {J r ν E : ℝ} (hJ : 0 < J) {z₁ z₂ : ℂ} (h : IsM12Pair J r ν E z₁ z₂) :
    0 < z₁.im ∧ z₂.im = -z₁.im := by
  obtain ⟨E₁, E₂, η, rfl, rfl, -, h4, -⟩ := h
  have ha : 0 < J ^ (-ν) := Real.rpow_pos_of_pos hJ _
  have hη : 0 < η := by
    by_contra hn
    push Not at hn
    have : r ^ 2 * η ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hn
    linarith
  simp [hη]

/-- `Resp υ Y z₁ z₂` of `QD.PResponse.Stmt`, with the error `Err`. -/
def RespAt (J r ν E : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (ρJ Err : ℝ) (υ : Λ → ℝ) (Y : Matrix Λ Λ ℂ) (z₁ z₂ : ℂ) :
    Prop :=
  ∀ f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ, IsTestFunctionWithin (J ^ ν) f₁ → IsTestFunctionWithin (J ^ ν) f₂ →
    let f₁r : Λ → ℂ := fun x => sampleScaled r f₁ x.1
    ((IsM12Pair J r ν E z₁ z₂ ∨ IsM12Pair J r ν E z₂ z₁) →
      let Δ : ℂ := if 0 < z₁.im then (z₁ - z₂) / (2 * Complex.I) else (z₂ - z₁) / (2 * Complex.I)
      ∀ ubar, IsDecayingSolution A ρJ ((r ^ 2 : ℝ) * Δ / vStarReal E) f₁ ubar →
        let υu : Λ → ℂ := fun x => (υ x : ℂ) * sampleScaled r ubar x.1
        ‖testPairing r f₂ Y f₁ - (ρJ : ℂ) * ∫ x, f₂ x * ubar x‖ ≤ Err ∧
        scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ f₁r) - υu) +
          scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Yᵀ *ᵥ f₁r) - υu) ≤ Err) ∧
    ((IsM12Pair J r ν E z₁ (conj z₂) ∨ IsM12Pair J r ν E (conj z₁) z₂) →
      ‖testPairing r f₂ Y f₁‖ ≤ Err ∧
      scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ f₁r)) +
        scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Yᵀ *ᵥ f₁r)) ≤ Err)

example : RespAt (Λ := ∅) 1 1 1 0 0 0 0 0 0 0 0 := by
  intro f₁ f₂ _ _
  refine ⟨fun _ _ _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> simp [testPairing, scaledNorm]

/-- Mixed and equal pairs are disjoint. -/
lemma not_equal_of_mixed {J r ν E : ℝ} (hJ : 0 < J) {z₁ z₂ : ℂ}
    (h : IsM12Pair J r ν E z₁ z₂ ∨ IsM12Pair J r ν E z₂ z₁) :
    ¬ (IsM12Pair J r ν E z₁ (conj z₂) ∨ IsM12Pair J r ν E (conj z₁) z₂) := by
  intro h'
  rcases h with h | h <;> rcases h' with h' | h'
  · have a := im_pos_of_pair hJ h; have b := im_pos_of_pair hJ h'
    simp only [Complex.conj_im] at b; linarith
  · have a := im_pos_of_pair hJ h; have b := im_pos_of_pair hJ h'
    simp only [Complex.conj_im] at b; linarith
  · have a := im_pos_of_pair hJ h; have b := im_pos_of_pair hJ h'
    simp only [Complex.conj_im] at b; linarith
  · have a := im_pos_of_pair hJ h; have b := im_pos_of_pair hJ h'
    simp only [Complex.conj_im] at b; linarith

/-- **`Resp` at a mixed pair** from `Lines` for every decaying solution. -/
lemma respAt_of_mixed {J r ν E : ℝ} (hJ : 0 < J) {A : Matrix (Fin 3) (Fin 3) ℝ} {ρJ Err : ℝ} {υ : Λ → ℝ}
    {Y : Matrix Λ Λ ℂ} {z₁ z₂ : ℂ} (hm : IsM12Pair J r ν E z₁ z₂ ∨ IsM12Pair J r ν E z₂ z₁)
    (h : ∀ f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ, IsTestFunctionWithin (J ^ ν) f₁ → IsTestFunctionWithin (J ^ ν) f₂ →
      ∀ ubar, IsDecayingSolution A ρJ ((r ^ 2 : ℝ) *
        (if 0 < z₁.im then (z₁ - z₂) / (2 * Complex.I) else (z₂ - z₁) / (2 * Complex.I)) / vStarReal E) f₁ ubar →
        Lines r f₁ f₂ Y ((ρJ : ℂ) * ∫ x, f₂ x * ubar x) (fun x => (υ x : ℂ) * sampleScaled r ubar x.1) Err Err) :
    RespAt J r ν E A ρJ Err υ Y z₁ z₂ := by
  intro f₁ f₂ h₁ h₂
  exact ⟨fun _ ubar hu => h f₁ f₂ h₁ h₂ ubar hu, fun he => absurd he (not_equal_of_mixed hJ hm)⟩

/-- **`Resp` at an equal pair** from `Lines` with zero targets. -/
lemma respAt_of_equal {J r ν E : ℝ} (hJ : 0 < J) {A : Matrix (Fin 3) (Fin 3) ℝ} {ρJ Err : ℝ} {υ : Λ → ℝ}
    {Y : Matrix Λ Λ ℂ} {z₁ z₂ : ℂ} (he : IsM12Pair J r ν E z₁ (conj z₂) ∨ IsM12Pair J r ν E (conj z₁) z₂)
    (h : ∀ f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ, IsTestFunctionWithin (J ^ ν) f₁ → IsTestFunctionWithin (J ^ ν) f₂ →
      Lines r f₁ f₂ Y 0 0 Err Err) :
    RespAt J r ν E A ρJ Err υ Y z₁ z₂ := by
  intro f₁ f₂ h₁ h₂
  refine ⟨fun hm => absurd he (not_equal_of_mixed hJ hm), fun _ => ?_⟩
  have := h f₁ f₂ h₁ h₂
  simp only [Lines, sub_zero] at this
  exact this

/-- Parameters of nearby triples are near. -/
lemma norm_up₁_sub_le {t t' : ℝ × ℝ × ℝ} {h : ℝ} (h1 : |t.1 - t'.1| ≤ h) (h3 : |t.2.2 - t'.2.2| ≤ h) :
    ‖up₁ t - up₁ t'‖ ≤ 2 * h := by
  have e : up₁ t - up₁ t' = ((t.1 - t'.1 : ℝ) : ℂ) + ((t.2.2 - t'.2.2 : ℝ) : ℂ) * Complex.I := by
    simp only [up₁]; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

lemma norm_up₂_sub_le {t t' : ℝ × ℝ × ℝ} {h : ℝ} (h2 : |t.2.1 - t'.2.1| ≤ h) (h3 : |t.2.2 - t'.2.2| ≤ h) :
    ‖up₂ t - up₂ t'‖ ≤ 2 * h := by
  have e : up₂ t - up₂ t' = ((t.2.1 - t'.2.1 : ℝ) : ℂ) + ((t.2.2 - t'.2.2 : ℝ) : ℂ) * Complex.I := by
    simp only [up₂]; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

lemma norm_conj_sub (z w : ℂ) : ‖conj z - conj w‖ = ‖z - w‖ := by
  rw [← map_sub, Complex.norm_conj]

/-- `Δ` of nearby triples are near. -/
lemma norm_gap_sub_le {t t' : ℝ × ℝ × ℝ} {h : ℝ} (h1 : |t.1 - t'.1| ≤ h) (h2 : |t.2.1 - t'.2.1| ≤ h)
    (h3 : |t.2.2 - t'.2.2| ≤ h) :
    ‖(up₁ t - conj (up₂ t)) / (2 * Complex.I) - (up₁ t' - conj (up₂ t')) / (2 * Complex.I)‖ ≤ 2 * h := by
  have e : (up₁ t - conj (up₂ t)) / (2 * Complex.I) - (up₁ t' - conj (up₂ t')) / (2 * Complex.I) =
      ((up₁ t - up₁ t') - (conj (up₂ t) - conj (up₂ t'))) / (2 * Complex.I) := by ring
  rw [e, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have := norm_sub_le (up₁ t - up₁ t') (conj (up₂ t) - conj (up₂ t'))
  rw [norm_conj_sub] at this
  have a := norm_up₁_sub_le h1 h3
  have b := norm_up₂_sub_le h2 h3
  rw [div_le_iff₀ (by norm_num)]
  linarith

end QD.PResponse
