module

public import QD.Proofs.M6Relative.CentredAt
public import QD.Lib.Walk
public import QD.Lib.GridSingleton

/-!
# Lemma 10.7, Step 1 (generic): the bounds of (10.20) in the scale `h/M` (proof of Lemma 10.7)

`ent_scaled`: the four bounds of `realCond` at the length `h` (`h² = (1 - t + η)⁻¹`, `K₀ ≥ 1`) in the forms read by the box
bounds of `C°_{τ'}` and `𝒞_{τ'}` (`circ_box_scaled`, `comparison_box_bounds`): trace noise `≤ (2K₀(h/M))²` per site, trace
drift `≤ 2K₀(h/M)²` per site, and for every set `ℬ` of roots the pair noise `≤ 2K₀(1 - t + η)⁻¹(h/M)`, the pair drift
`≤ 2K₀(1 - t + η)⁻¹(h/M)²`.

`runBound`: the bound of `horizon_run` as a function of its
parameters (`C`, `τ`, `n`, `|β|`, `|Λ|`, `m₁`, `m₂`, `n₁`, `n₂`, `h₀`, `N₂` and the three increments `e₀`, `e₁`, `e₂`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Relative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The bounds of (10.20) in the scale `h/M`.** -/
lemma ent_scaled {S : Matrix Λ Λ ℝ} {t η K₀ h : ℝ} (hK₀ : 1 ≤ K₀) (hh : h ^ 2 = (1 - t + η)⁻¹)
    (hh0 : 0 ≤ h) (hh1 : 1 / 2 ≤ h) (hM : 1 ≤ M) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (htr : ∀ x : Λ, ∑ ι : CubeDirection Λ M, ‖traceCoeff S t G (direction S ι) x‖ ^ 2 ≤ K₀ * h / (M : ℝ) ^ 2)
    (hvd : ∀ x : Λ, ∑ r : Root Λ, ‖rootTraceDrift S t G r x‖ ≤ K₀ * h ^ (3 / 2 : ℝ) / (M : ℝ) ^ 2)
    (hN : ∀ ℬ : Finset (Root Λ), √(familyVariance fun ι : CubeDirection Λ M =>
      if ι.root ∈ ℬ then pairNoise S t G Gᴴ ι else 0) ≤ K₀ * h ^ 3 / M)
    (hD : ∀ ℬ : Finset (Root Λ), ‖∑ r ∈ ℬ, pairRootDrift S t G Gᴴ r‖ ≤ K₀ * h ^ 4 / (M : ℝ) ^ 2) :
    (∀ x, ∑ ι : CubeDirection Λ M, ‖traceCoeff S t G (direction S ι) x‖ ^ 2 ≤ (2 * K₀ * (h / M)) ^ 2) ∧
    (∀ x, ∑ r : Root Λ, ‖rootTraceDrift S t G r x‖ ≤ 2 * K₀ * (h / M) ^ 2) ∧
    (∀ ℬ : Finset (Root Λ), √(familyVariance fun ι : CubeDirection Λ M =>
      if ι.root ∈ ℬ then pairNoise S t G Gᴴ ι else 0) ≤ 2 * K₀ * (1 - t + η)⁻¹ * (h / M)) ∧
    ∀ ℬ : Finset (Root Λ), ‖∑ r ∈ ℬ, pairRootDrift S t G Gᴴ r‖ ≤ 2 * K₀ * (1 - t + η)⁻¹ * (h / M) ^ 2 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hK0 : 0 ≤ K₀ := by linarith
  have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  refine ⟨fun x => ?_, fun x => ?_, fun ℬ => ?_, fun ℬ => ?_⟩
  · have k : K₀ * h ≤ (2 * K₀ * h) ^ 2 := by nlinarith [mul_le_mul hK₀ hh1 (by norm_num) hK0]
    calc _ ≤ K₀ * h / (M : ℝ) ^ 2 := htr x
      _ ≤ (2 * K₀ * h) ^ 2 / (M : ℝ) ^ 2 := div_le_div_of_nonneg_right k hM2.le
      _ = (2 * K₀ * (h / M)) ^ 2 := by field_simp
  · have k : K₀ * h ^ (3 / 2 : ℝ) ≤ 2 * K₀ * h ^ 2 := by
      have := mul_le_mul_of_nonneg_left (rpow_three_halves_le hh1) hK0
      linarith
    calc _ ≤ K₀ * h ^ (3 / 2 : ℝ) / (M : ℝ) ^ 2 := hvd x
      _ ≤ 2 * K₀ * h ^ 2 / (M : ℝ) ^ 2 := div_le_div_of_nonneg_right k hM2.le
      _ = 2 * K₀ * (h / M) ^ 2 := by field_simp
  · rw [← hh]
    have k : K₀ * h ^ 3 ≤ 2 * K₀ * h ^ 3 := by nlinarith [pow_nonneg hh0 3]
    calc _ ≤ K₀ * h ^ 3 / (M : ℝ) := hN _
      _ ≤ 2 * K₀ * h ^ 3 / (M : ℝ) := div_le_div_of_nonneg_right k hMr.le
      _ = 2 * K₀ * h ^ 2 * (h / M) := by ring
  · rw [← hh]
    have k : K₀ * h ^ 4 ≤ 2 * K₀ * h ^ 4 := by nlinarith [pow_nonneg hh0 4]
    calc _ ≤ K₀ * h ^ 4 / (M : ℝ) ^ 2 := hD _
      _ ≤ 2 * K₀ * h ^ 4 / (M : ℝ) ^ 2 := div_le_div_of_nonneg_right k hM2.le
      _ = 2 * K₀ * h ^ 2 * (h / M) ^ 2 := by ring

/-- The bound of `horizon_run`. -/
noncomputable def runBound (C τ n cβ cΛ m₁ m₂ n₁ n₂ h₀ N₂ e₀ e₁ e₂ : ℝ) : ℝ :=
  C * m₁ * (n₁ / h₀) ^ 2 * (e₀ + N₂ ^ 2 * e₁ + cβ * cΛ ^ 2 * e₂) + C * m₂ * (n₂ / h₀) ^ 2 * (N₂ ^ 2 * e₁) +
    C * (1 + τ * n ^ 2) * (cβ * cΛ ^ 2 * e₂)

end QD.M6Relative
