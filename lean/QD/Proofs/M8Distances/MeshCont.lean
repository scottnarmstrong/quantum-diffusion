module

public import QD.Proofs.M8Distances.MeshStep

/-!
# Lemma 13.8: the last piece of a chain at a mesh horizon

The chain error of the last piece `[c, t]` of `distOpp_chain_le` is `dist_{1-t}(cont_{t-c}X_c, X_t)` (data `v_c`, `v_t`) at the
random time `t`; Step 3 bounds it only at the deterministic mesh horizons `s' ≥ t`, as `dist_{1-s'}(cont_{s'-c}X_c, cont_{s'-t}X_t)`.
`mesh_last_step` passes from `s'` to `t` when `s' - t ≤ δ`: `distOpp_mesh_step` with the changes of the continued matrices from
`norm_continuation_sub_le` (`cont_0 X = X`) and the change of the trace transform in the horizon (`norm_transformT_sub_tau_le`,
`≤ (τ₂ - τ₁)/η · ‖diag(v - v_*)𝒬‖` at a real pair `Δ = η > 0`, `v_* > 0`).
-/

@[expose] public section

open scoped Matrix ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace QD.M8Distances

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `cont_0 X = X`. -/
lemma continuation_zero (S : Matrix n n ℝ) (X : Matrix n n ℂ) : continuation S 0 X = X := by
  simp [continuation]

/-- **The trace transform at two horizons**, at a real pair `Δ = η > 0`, `v_* > 0`. -/
lemma norm_transformT_sub_tau_le (𝒬 : Matrix n n ℂ) {τ₁ τ₂ η w : ℝ} (h0 : 0 ≤ τ₁) (h₁₂ : τ₁ ≤ τ₂) (hη : 0 < η)
    (hw : 0 < w) (v : n → ℂ) :
    ‖transformT 𝒬 τ₂ (η : ℂ) (w : ℂ) v - transformT 𝒬 τ₁ (η : ℂ) (w : ℂ) v‖ ≤
      (τ₂ - τ₁) / η * ‖Matrix.diagonal (fun x => v x - (w : ℂ)) * 𝒬‖ := by
  have h1 : 0 < η + τ₁ * w := by positivity
  have h2 : 0 < η + τ₂ * w := by nlinarith
  have e : transformT 𝒬 τ₂ (η : ℂ) (w : ℂ) v - transformT 𝒬 τ₁ (η : ℂ) (w : ℂ) v =
      (((τ₂ / (η + τ₂ * w) - τ₁ / (η + τ₁ * w) : ℝ)) : ℂ) • (Matrix.diagonal (fun x => v x - (w : ℂ)) * 𝒬) := by
    simp only [transformT, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, sub_smul]
    abel
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have e2 : τ₂ / (η + τ₂ * w) - τ₁ / (η + τ₁ * w) = η * (τ₂ - τ₁) / ((η + τ₂ * w) * (η + τ₁ * w)) := by
    field_simp; ring
  rw [e2, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hη]
  have : η * η ≤ (η + τ₂ * w) * (η + τ₁ * w) := by
    nlinarith [mul_nonneg hη.le (mul_nonneg (h0.trans h₁₂) hw.le), mul_nonneg hη.le (mul_nonneg h0 hw.le),
      mul_nonneg (mul_nonneg h0 hw.le) (mul_nonneg (h0.trans h₁₂) hw.le)]
  nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ τ₂ - τ₁)]

/-- **The last piece of a chain at a mesh horizon**: C's bound `ε` at `s'` gives the chain error at `t ≤ s' ≤ t + δ`. -/
theorem mesh_last_step {S : Matrix n n ℝ} (hL : (1 - cplx S).PosSemidef) (hS : ‖cplx S‖ ≤ 1) (𝒬 : Matrix n n ℂ)
    {η w : ℝ} (hη : 0 < η) (hw : 0 < w) {c t s' : ℝ} (ht0 : 0 ≤ t) (hts : t ≤ s') (hs1 : s' ≤ 1) (v v' : n → ℂ)
    (Xc Xt : Matrix n n ℂ) {b δ ε : ℝ} (hb : 1 ≤ b) (hδ : s' - t ≤ δ)
    (hu : IsUnit (1 - ((t - c : ℝ) : ℂ) • (Xc * cplx S)) ∧ IsUnit (1 - ((s' - c : ℝ) : ℂ) • (Xc * cplx S)) ∧
      IsUnit (1 - ((s' - t : ℝ) : ℂ) • (Xt * cplx S)))
    (hX : ‖continuation S (s' - c) Xc‖ ≤ b ∧ ‖continuation S (t - c) Xc‖ ≤ b ∧ ‖continuation S (s' - t) Xt‖ ≤ b ∧
      ‖Xt‖ ≤ b)
    (hT : ‖transformT 𝒬 (1 - s') (η : ℂ) (w : ℂ) v‖ ≤ b ∧ ‖transformT 𝒬 (1 - t) (η : ℂ) (w : ℂ) v‖ ≤ b ∧
      ‖transformT 𝒬 (1 - s') (η : ℂ) (w : ℂ) v'‖ ≤ b ∧ ‖transformT 𝒬 (1 - t) (η : ℂ) (w : ℂ) v'‖ ≤ b)
    (hQ : ‖Matrix.diagonal (fun x => v x - (w : ℂ)) * 𝒬‖ ≤ b * η ∧ ‖Matrix.diagonal (fun x => v' x - (w : ℂ)) * 𝒬‖ ≤ b * η)
    (hε0 : 0 ≤ ε)
    (hε : distOpp S 𝒬 (1 - s') (η : ℂ) (w : ℂ) v (continuation S (s' - c) Xc) v' (continuation S (s' - t) Xt) ≤
      ENNReal.ofReal ε) :
    distOpp S 𝒬 (1 - t) (η : ℂ) (w : ℂ) v (continuation S (t - c) Xc) v' Xt ≤
      ENNReal.ofReal ((‖(η : ℂ)‖ + (1 - t)) / (‖(η : ℂ)‖ + (1 - s')) * ε + 2 * ((1 - t) + ‖(η : ℂ)‖) * b * (b ^ 2 * δ) +
        28 * b ^ 3 * (b ^ 2 * δ) * ((‖(η : ℂ)‖ + (1 - t)) / ‖(η : ℂ)‖)) := by
  obtain ⟨hu₁, hu₂, hu₃⟩ := hu
  obtain ⟨hX₁, hX₂, hX₁', hX₂'⟩ := hX
  have hb0 : 0 ≤ b := by linarith
  have hδ0 : 0 ≤ s' - t := by linarith
  have hηn : 0 < ‖(η : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]; exact hη
  have key : ∀ {A : Matrix n n ℂ} {d₁ d₂ : ℝ}, IsUnit (1 - (d₁ : ℂ) • (A * cplx S)) →
      IsUnit (1 - (d₂ : ℂ) • (A * cplx S)) → |d₂ - d₁| ≤ s' - t → ‖continuation S d₂ A‖ ≤ b →
      ‖continuation S d₁ A‖ ≤ b → ‖continuation S d₂ A - continuation S d₁ A‖ ≤ b * (b ^ 2 * δ) := by
    intro A d₁ d₂ h₁ h₂ hd hb₂ hb₁
    refine (norm_continuation_sub_le S A h₁ h₂).trans ?_
    have k1 : ‖continuation S d₂ A‖ * ‖cplx S‖ * ‖continuation S d₁ A‖ ≤ b * 1 * b :=
      mul_le_mul (mul_le_mul hb₂ hS (norm_nonneg _) hb0) hb₁ (norm_nonneg _) (by positivity)
    have k2 := mul_le_mul hd k1 (by positivity) hδ0
    have k3 : (s' - t) * (b * 1 * b) ≤ δ * b ^ 2 := by nlinarith [sq_nonneg b]
    have k4 : δ * b ^ 2 ≤ b * (b ^ 2 * δ) := by
      have : 0 ≤ δ * b ^ 2 := by nlinarith [sq_nonneg b]
      nlinarith
    linarith
  have hdX : ‖continuation S (t - c) Xc - continuation S (s' - c) Xc‖ ≤ b * (b ^ 2 * δ) :=
    key hu₂ hu₁ (by rw [abs_le]; constructor <;> linarith) hX₂ hX₁
  have hu₀ : IsUnit (1 - ((0 : ℝ) : ℂ) • (Xt * cplx S)) := by simp
  have hdX' : ‖Xt - continuation S (s' - t) Xt‖ ≤ b * (b ^ 2 * δ) := by
    have h := key hu₃ hu₀ (by rw [abs_le]; constructor <;> linarith) (by rwa [continuation_zero]) hX₁'
    rwa [continuation_zero] at h
  have hτ0 : 0 ≤ 1 - s' := by linarith
  have hdT : ∀ u : n → ℂ, ‖Matrix.diagonal (fun x => u x - (w : ℂ)) * 𝒬‖ ≤ b * η →
      ‖transformT 𝒬 (1 - t) (η : ℂ) (w : ℂ) u - transformT 𝒬 (1 - s') (η : ℂ) (w : ℂ) u‖ ≤ b * (b ^ 2 * δ) := by
    intro u hu
    refine (norm_transformT_sub_tau_le 𝒬 hτ0 (by linarith) hη hw u).trans ?_
    have e : (1 - t - (1 - s')) / η * (b * η) = (s' - t) * b := by field_simp; ring
    have k1 := mul_le_mul_of_nonneg_left hu (div_nonneg (by linarith : (0 : ℝ) ≤ 1 - t - (1 - s')) hη.le)
    rw [e] at k1
    have k2 : (s' - t) * b ≤ b * (b ^ 2 * δ) := by
      have : (s' - t) * b ≤ δ * b := mul_le_mul_of_nonneg_right hδ hb0
      have : δ * b ≤ b * (b ^ 2 * δ) := by
        have hδ' : 0 ≤ δ := hδ0.trans hδ
        nlinarith [mul_nonneg hδ' hb0, sq_nonneg b, mul_le_mul_of_nonneg_left (one_le_pow₀ hb : (1 : ℝ) ≤ b ^ 2)
          (mul_nonneg hδ' hb0)]
      linarith
    linarith
  have hδ' : 0 ≤ δ := hδ0.trans hδ
  have hbδ : s' - t ≤ b ^ 2 * δ := hδ.trans (le_mul_of_one_le_left hδ' (one_le_pow₀ hb))
  exact distOpp_mesh_step hL hS hτ0 hηn (by linarith) (by linarith) 𝒬 v v' (continuation S (s' - c) Xc)
    (continuation S (t - c) Xc) (continuation S (s' - t) Xt) Xt hb (by positivity) (by linarith)
    ⟨hX₁, hX₂, hX₁', hX₂'⟩ hT ⟨hdX, hdX'⟩ ⟨hdT v hQ.1, hdT v' hQ.2⟩ hε0 hε

end QD.M8Distances
