module

public import QD.Proofs.M8Distances.Step3ProbBudget

/-!
# Lemma 13.8, Step 3 (the sum of the shares): each of the four failure probabilities below `ε/(4D)`

With `D = 5K_corr(j_fin + 1)|mesh| ≤ 15ℓ_in^{C_m + 3}` (`denom_le`), `|Λ|, n³, N ≤ ℓ_in^{C_vol}` (`card_cube_le`, `M8.Orders`; `N`
groups `≤ |Λ|`):
* `block_share`: the blocks, `|Λ|² · C e^{C'M - c'Mℓ_in^{0.001}} ≤ ε/(4D)` uniformly in `M ≥ 1` (`increments_of_live`, block
  clause at `w = Mℓ_in^{0.001}`);
* `tail_share`: a whole-cube tail `C n³ e^{-c'ℓ_in^{0.001}} ≤ ε/(4D)` (`cont_tail` for `l = true` and `l = false`, `circ_tail`)
  and the localized tail `N(C n³ e^{-c'w} + 2 · 2|Λ|² e^{-w}) ≤ ε/(4D)` at `w = ℓ_in^{0.001}` (`circLoc_tail`,
  `|Λ × Λ × Bool| = 2|Λ|²`).
The four shares (blocks, two continued pairs, `C°`) then sum to `ε/D`.
-/

@[expose] public section

namespace QD.M8Distances

/-- `15ℓ^{C_m + 3} ≤ ℓ^{C_m + 4}` for `ℓ ≥ 15`. -/
lemma denom_pow_le {ℓ : ℝ} (hℓ : 15 ≤ ℓ) (Cm : ℕ) : 15 * ℓ ^ ((Cm : ℝ) + 3) ≤ ℓ ^ ((Cm : ℝ) + 4) := by
  have hℓ0 : 0 < ℓ := by linarith
  have e : ℓ ^ ((Cm : ℝ) + 4) = ℓ ^ ((Cm : ℝ) + 3) * ℓ := by
    rw [← Real.rpow_add_one hℓ0.ne']
    ring_nf
  rw [e, mul_comm]
  exact mul_le_mul_of_nonneg_left hℓ (Real.rpow_nonneg hℓ0.le _)

/-- `(ℓ^a)² = ℓ^{2a}`. -/
lemma rpow_sq_eq {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (a : ℝ) : (ℓ ^ a) ^ 2 = ℓ ^ (2 * a) := by
  rw [mul_comm 2 a, Real.rpow_mul hℓ, Real.rpow_two]

/-- **The share of the blocks**. See the module docstring. -/
lemma block_share {C C' c' Cvol ε : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') (hc' : 0 < c') (hε : 0 < ε) (Cm : ℕ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ ℓ : ℝ, L₀ ≤ ℓ → ∀ M : ℝ, 1 ≤ M → ∀ D : ℝ, 0 < D → D ≤ 15 * ℓ ^ ((Cm : ℝ) + 3) →
      ∀ nL : ℝ, 0 ≤ nL → nL ≤ ℓ ^ Cvol →
      nL ^ 2 * (C * Real.exp (C' * M - c' * (M * ℓ ^ (0.001 : ℝ)))) ≤ ε / (4 * D) := by
  obtain ⟨L₁, hL₁, h⟩ := poly_exp_block_div_le hC (2 * Cvol) ((Cm : ℝ) + 4) hC' hc' (by positivity : 0 < ε / 4)
  refine ⟨max L₁ 15, hL₁.trans (le_max_left _ _), fun ℓ hℓ M hM D hD hDℓ nL hnL0 hnL => ?_⟩
  have hℓ15 : 15 ≤ ℓ := (le_max_right _ _).trans hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hsq : nL ^ 2 ≤ ℓ ^ (2 * Cvol) := (pow_le_pow_left₀ hnL0 hnL 2).trans_eq (rpow_sq_eq hℓ0.le Cvol)
  have hb := h ℓ ((le_max_left _ _).trans hℓ) M hM D hD (hDℓ.trans (denom_pow_le hℓ15 Cm))
  rw [div_div] at hb
  calc nL ^ 2 * (C * Real.exp (C' * M - c' * (M * ℓ ^ (0.001 : ℝ)))) ≤
        ℓ ^ (2 * Cvol) * (C * Real.exp (C' * M - c' * (M * ℓ ^ (0.001 : ℝ)))) :=
        mul_le_mul_of_nonneg_right hsq (mul_nonneg hC (Real.exp_pos _).le)
    _ = C * ℓ ^ (2 * Cvol) * Real.exp (C' * M - c' * (M * ℓ ^ (0.001 : ℝ))) := by ring
    _ ≤ ε / (4 * D) := hb

/-- **The share of a whole-cube or localized tail**. See the module docstring. -/
lemma tail_share {C c' Cvol ε : ℝ} (hC : 0 ≤ C) (hc' : 0 < c') (hCvol : 0 ≤ Cvol) (hε : 0 < ε) (Cm : ℕ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ ℓ : ℝ, L₀ ≤ ℓ → ∀ D : ℝ, 0 < D → D ≤ 15 * ℓ ^ ((Cm : ℝ) + 3) →
      ∀ N nL n3 : ℝ, 0 ≤ N → N ≤ ℓ ^ Cvol → 0 ≤ nL → nL ≤ ℓ ^ Cvol → 0 ≤ n3 → n3 ≤ ℓ ^ Cvol →
      C * n3 * Real.exp (-(c' * ℓ ^ (0.001 : ℝ))) ≤ ε / (4 * D) ∧
      N * (C * n3 * Real.exp (-(c' * ℓ ^ (0.001 : ℝ))) + 2 * (2 * nL ^ 2) * Real.exp (-ℓ ^ (0.001 : ℝ))) ≤
        ε / (4 * D) := by
  obtain ⟨L₁, hL₁, h⟩ := poly_exp_div_le (C + 4) (Cvol * 3) ((Cm : ℝ) + 4) (by linarith) (lt_min hc' one_pos)
    (by positivity : 0 < ε / 4)
  refine ⟨max L₁ 15, hL₁.trans (le_max_left _ _), fun ℓ hℓ D hD hDℓ N nL n3 hN0 hN hnL0 hnL hn0 hn => ?_⟩
  have hℓ15 : 15 ≤ ℓ := (le_max_right _ _).trans hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hb := h ℓ ((le_max_left _ _).trans hℓ) D hD (hDℓ.trans (denom_pow_le hℓ15 Cm))
  rw [div_div] at hb
  set p := ℓ ^ Cvol with hp
  set w := ℓ ^ (0.001 : ℝ) with hw
  set e := Real.exp (-min c' 1 * w) with he
  have hp1 : 1 ≤ p := Real.one_le_rpow (by linarith) hCvol
  have hw0 : 0 ≤ w := Real.rpow_nonneg hℓ0.le _
  have hp3 : ℓ ^ (Cvol * 3) = p ^ 3 := by
    rw [Real.rpow_mul hℓ0.le]
    exact_mod_cast Real.rpow_natCast p 3
  rw [hp3] at hb
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have he' : Real.exp (-(c' * w)) ≤ e := Real.exp_le_exp.2 (by nlinarith [min_le_left c' 1])
  have he'' : Real.exp (-w) ≤ e := Real.exp_le_exp.2 (by nlinarith [min_le_right c' 1])
  have hpp : p ≤ p ^ 3 := le_self_pow₀ hp1 (by norm_num)
  have hp23 : p ^ 2 ≤ p ^ 3 := pow_le_pow_right₀ hp1 (by norm_num)
  have hnp : n3 ≤ p ^ 3 := hn.trans hpp
  have hp0 : 0 ≤ p := by linarith
  refine ⟨?_, ?_⟩
  · calc C * n3 * Real.exp (-(c' * w)) ≤ C * p ^ 3 * e := by gcongr
      _ ≤ (C + 4) * p ^ 3 * e := by gcongr; linarith
      _ ≤ ε / (4 * D) := hb
  · have h1 : C * n3 * Real.exp (-(c' * w)) + 2 * (2 * nL ^ 2) * Real.exp (-w) ≤ C * p * e + 2 * (2 * p ^ 2) * e := by
      gcongr
    have h2 : N * (C * n3 * Real.exp (-(c' * w)) + 2 * (2 * nL ^ 2) * Real.exp (-w)) ≤
        p * (C * p * e + 2 * (2 * p ^ 2) * e) :=
      mul_le_mul hN h1 (add_nonneg (mul_nonneg (mul_nonneg hC hn0) (Real.exp_pos _).le)
        (mul_nonneg (by positivity) (Real.exp_pos _).le)) hp0
    have h3 : C * p ^ 2 * e ≤ C * p ^ 3 * e := by gcongr
    calc N * (C * n3 * Real.exp (-(c' * w)) + 2 * (2 * nL ^ 2) * Real.exp (-w)) ≤
          p * (C * p * e + 2 * (2 * p ^ 2) * e) := h2
      _ = C * p ^ 2 * e + 4 * p ^ 3 * e := by ring
      _ ≤ (C + 4) * p ^ 3 * e := by linarith
      _ ≤ ε / (4 * D) := hb

end QD.M8Distances
