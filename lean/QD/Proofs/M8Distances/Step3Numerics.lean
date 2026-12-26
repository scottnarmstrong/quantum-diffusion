module

public import QD.Proofs.M8Distances.Step3Budget
public import QD.Proofs.M8Distances.Step3Count
public import QD.Proofs.M8Distances.Step3Shares

/-!
# Lemma 13.8, Step 3: the numerical facts of one interval for `ℓ_in` large

`radius_facts`: eventually in `ℓ_in`, the radius facts `hRb`, `hRi` of `exists_stopSet`, `C_vol log ℓ_in ≤ R` (for
`log_le_radius`) and `R ≥ 2` (`QD.Lib.M8Shared.large_length`).

`interval_large`: one threshold `L₀ ≥ 28` (after the constants of the tails, `C_vol`, `C_m`, `ε` and `A'`)
beyond which all the numerical conditions of the per-interval bound hold: the radius facts, `1024/(4 - A'²) ≤ ℓ_in`, the block
threshold (`blockIncrement_le` at `w = Mℓ_in^{0.001}`), the continued-pair and whole-cube thresholds (`incrementBound_le` at
`w = ℓ_in^{0.001}`), the distance budget (`dist_budget`), the polynomial denominator (`denom_le`) and the shares
(`block_share`, `tail_share`).
-/

@[expose] public section

namespace QD.M8Distances

/-- **The radius facts for `ℓ_in` large.** See the module docstring. -/
lemma radius_facts (Cvol : ℝ) : ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    M8.radius L + L ^ (-0.01 : ℝ) ≤ M8.radius L ^ 2 ∧ (M8.radius L ^ 2)⁻¹ ≤ (M8.radius L)⁻¹ - L ^ (-0.01 : ℝ) ∧
      Cvol * Real.log L ≤ M8.radius L ∧ 2 ≤ M8.radius L := by
  obtain ⟨L₁, h⟩ := Filter.eventually_atTop.1 (QD.Lib.M8Shared.large_length Cvol)
  refine ⟨max L₁ 2, le_max_right _ _, fun L hL => ?_⟩
  obtain ⟨-, hR2, hlog, hsm⟩ := h L ((le_max_left _ _).trans hL)
  change 2 ≤ M8.radius L at hR2
  change Cvol * Real.log L ≤ M8.radius L at hlog
  change L ^ (-0.01 : ℝ) ≤ (M8.radius L ^ 2)⁻¹ / 10 at hsm
  set R := M8.radius L
  have hR0 : 0 < R := by linarith
  have hi : (R ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have hi0 : 0 ≤ (R ^ 2)⁻¹ := by positivity
  have e : R⁻¹ = R * (R ^ 2)⁻¹ := by field_simp
  refine ⟨by nlinarith, ?_, hlog, hR2⟩
  rw [e]
  nlinarith

/-- `√(M x / M) = x^{1/2}` at `x = ℓ^{0.001}`. -/
lemma sqrt_mul_div_rpow {M ℓ : ℝ} (hM : 0 < M) (hℓ : 0 ≤ ℓ) :
    √(M * ℓ ^ (0.001 : ℝ) / M) = ℓ ^ (0.0005 : ℝ) := by
  rw [mul_div_cancel_left₀ _ hM.ne', Real.sqrt_eq_rpow, ← Real.rpow_mul hℓ]
  norm_num

lemma neg_four_div_hundred : (-(4 / 100 : ℝ)) = -0.04 := by norm_num

/-- **The numerical facts of one interval for `ℓ_in` large.** See the module docstring. -/
lemma interval_large {CB cB CT cT CO cO C Cf Cvol ε A' : ℝ} (hCB : 0 ≤ CB) (hcB : 0 < cB) (hCT : 0 ≤ CT)
    (hcT : 0 < cT) (hCO : 0 ≤ CO) (hcO : 0 < cO) (hC : 0 ≤ C) (hCf : 1 ≤ Cf) (hCvol : 0 ≤ Cvol) (hε : 0 < ε)
    (Cm : ℕ) :
    ∃ L₀ : ℝ, 28 ≤ L₀ ∧ ∀ ℓin ℓ : ℝ, L₀ ≤ ℓin → 1 ≤ ℓ → ℓ ^ 2 ≤ ℓin ^ Cvol →
      (M8.radius ℓin + ℓin ^ (-0.01 : ℝ) ≤ M8.radius ℓin ^ 2 ∧
        (M8.radius ℓin ^ 2)⁻¹ ≤ (M8.radius ℓin)⁻¹ - ℓin ^ (-0.01 : ℝ) ∧
        Cvol * Real.log ℓin ≤ M8.radius ℓin) ∧
      1024 / (4 - A' ^ 2) ≤ ℓin ∧
      (∀ Mr : ℝ, 0 < Mr → CB * M8.radius ℓin ^ 200 * ℓin ^ (-(4 / 100 : ℝ)) * (1 + √(Mr * ℓin ^ (0.001 : ℝ) / Mr)) ≤
        ℓin ^ (-0.02 : ℝ) / (2 * kCorr ℓ ℓin)) ∧
      M3.incrementBound CT (M8.radius ℓin) (ℓin ^ (0.001 : ℝ)) (ℓin ^ (-(4 / 100 : ℝ))) ≤ ℓin ^ (-0.018 : ℝ) ∧
      M3.incrementBound CO (M8.radius ℓin) (ℓin ^ (0.001 : ℝ)) (ℓin ^ (-(4 / 100 : ℝ))) ≤ ℓin ^ (-0.018 : ℝ) ∧
      ((1 + C) * (ℓin ^ (-0.02 : ℝ) / (2 * kCorr ℓ ℓin)) + ℓin ^ (-0.018 : ℝ) +
          ℓin ^ (-0.014 : ℝ) / (3 * Cf * kCorr ℓ ℓin) ≤ ℓin ^ (-0.014 : ℝ) / (Cf * kCorr ℓ ℓin) ∧
        4 / 3 * ℓin ^ (-0.018 : ℝ) ≤ ℓin ^ (-0.014 : ℝ) / (3 * Cf * kCorr ℓ ℓin) ∧
        ℓin ^ (-0.018 : ℝ) ≤ ℓin ^ (-0.014 : ℝ) / (Cf * kCorr ℓ ℓin)) ∧
      5 * (kCorr ℓ ℓin : ℝ) * ((M8.jFin ℓ ℓin : ℝ) + 1) * ((meshHorizons ℓ ℓin Cm).ncard : ℝ) ≤
        15 * ℓin ^ ((Cm : ℝ) + 3) ∧
      (∀ Mr : ℝ, 1 ≤ Mr → ∀ D : ℝ, 0 < D → D ≤ 15 * ℓin ^ ((Cm : ℝ) + 3) → ∀ nL : ℝ, 0 ≤ nL → nL ≤ ℓin ^ Cvol →
        nL ^ 2 * (CB * Real.exp (CB * Mr - cB * (Mr * ℓin ^ (0.001 : ℝ)))) ≤ ε / (4 * D)) ∧
      (∀ D : ℝ, 0 < D → D ≤ 15 * ℓin ^ ((Cm : ℝ) + 3) → ∀ n3 : ℝ, 0 ≤ n3 → n3 ≤ ℓin ^ Cvol →
        CT * n3 * Real.exp (-(cT * ℓin ^ (0.001 : ℝ))) ≤ ε / (4 * D) ∧
        CO * n3 * Real.exp (-(cO * ℓin ^ (0.001 : ℝ))) ≤ ε / (4 * D)) := by
  obtain ⟨L₁, -, h₁⟩ := radius_facts Cvol
  obtain ⟨L₂, -, h₂⟩ := blockIncrement_le hCB hCvol
  obtain ⟨L₃, -, h₃⟩ := incrementBound_le hCT
  obtain ⟨L₄, -, h₄⟩ := incrementBound_le hCO
  obtain ⟨L₅, -, h₅⟩ := dist_budget hC hCf hCvol
  obtain ⟨L₆, -, h₆⟩ := denom_le hCvol Cm
  obtain ⟨L₇, -, h₇⟩ := block_share hCB hCB hcB hε Cm (Cvol := Cvol)
  obtain ⟨L₈, -, h₈⟩ := tail_share hCT hcT hCvol hε Cm
  obtain ⟨L₉, -, h₉⟩ := tail_share hCO hcO hCvol hε Cm
  refine ⟨max (max 28 (1024 / (4 - A' ^ 2))) (max (max L₁ (max L₂ L₃)) (max (max L₄ L₅) (max L₆ (max L₇
    (max L₈ L₉))))), (le_max_left _ _).trans (le_max_left _ _), fun ℓin ℓ hL hℓ hsq => ?_⟩
  have le : ∀ x, x ≤ max (max 28 (1024 / (4 - A' ^ 2))) (max (max L₁ (max L₂ L₃)) (max (max L₄ L₅) (max L₆ (max L₇
      (max L₈ L₉))))) → x ≤ ℓin := fun x hx => hx.trans hL
  have h28 : 28 ≤ ℓin := le _ (by simp)
  have hl0 : 0 ≤ ℓin := by linarith
  obtain ⟨r1, r2, r3, -⟩ := h₁ ℓin (le _ (by simp))
  refine ⟨⟨r1, r2, r3⟩, le _ (by simp), fun Mr hMr => ?_, ?_, ?_, h₅ ℓin ℓ (le _ (by simp)) hℓ hsq,
    h₆ ℓin ℓ (le _ (by simp)) hℓ hsq, fun Mr hMr D hD hDl nL h0 h1 => h₇ ℓin (le _ (by simp)) Mr hMr D hD hDl nL h0 h1,
    fun D hD hDl n3 h0 h1 => ⟨(h₈ ℓin (le _ (by simp)) D hD hDl 0 0 n3 le_rfl (by positivity) le_rfl (by positivity)
      h0 h1).1, (h₉ ℓin (le _ (by simp)) D hD hDl 0 0 n3 le_rfl (by positivity) le_rfl (by positivity) h0 h1).1⟩⟩
  · rw [sqrt_mul_div_rpow hMr hl0, neg_four_div_hundred]
    exact h₂ ℓin ℓ (le _ (by simp)) hℓ hsq
  · rw [neg_four_div_hundred]; exact h₃ ℓin (le _ (by simp))
  · rw [neg_four_div_hundred]; exact h₄ ℓin (le _ (by simp))

end QD.M8Distances
