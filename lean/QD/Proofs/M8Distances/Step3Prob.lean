module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma 13.8, Step 3: the probability numerics of Step 3

"All unions here are polynomial in `ℓ_in`, so their failure probability tends to zero". The tails of Step 3 are
`Cn³e^{-c'w}` per group at `w = ℓ_in^{0.001}` and `Ce^{CM - c'w}` per block at `w = Mℓ_in^{0.001}`; the union over polynomially
many groups, blocks, intervals, parameters and horizons is below any `ε` for `ℓ_in` large.
* `poly_exp_le`: `Cℓ^A e^{-c'ℓ^{0.001}} ≤ ε` for `ℓ ≥ L₀(C, A, c', ε)`;
* `poly_exp_block_le`: `Cℓ^A e^{C'M - c'Mℓ^{0.001}} ≤ ε` for `ℓ ≥ L₀(C, A, C', c', ε)` and every `M ≥ 1`.
-/

@[expose] public section

open Filter Topology

namespace QD.M8Distances

/-- **Polynomial times stretched exponential**: `Cℓ^A e^{-c'ℓ^{0.001}} ≤ ε` for `ℓ` large. -/
lemma poly_exp_le (C A : ℝ) {c' ε : ℝ} (hc' : 0 < c') (hε : 0 < ε) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → C * L ^ A * Real.exp (-c' * L ^ (0.001 : ℝ)) ≤ ε := by
  have hx : Tendsto (fun L : ℝ => L ^ (0.001 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have h0 : Tendsto (fun L : ℝ => C * ((L ^ (0.001 : ℝ)) ^ (1000 * A) * Real.exp (-c' * L ^ (0.001 : ℝ)))) atTop
      (𝓝 (C * 0)) :=
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1000 * A) c' hc').comp hx).const_mul C
  rw [mul_zero] at h0
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (h0.eventually (gt_mem_nhds hε))
  refine ⟨max 1 L₁, le_max_left _ _, fun L hL => ?_⟩
  have hL0 : 0 ≤ L := zero_le_one.trans ((le_max_left _ _).trans hL)
  have e : (L ^ (0.001 : ℝ)) ^ (1000 * A) = L ^ A := by
    rw [← Real.rpow_mul hL0]
    ring_nf
  have h := hL₁ L ((le_max_right _ _).trans hL)
  rw [e, ← mul_assoc] at h
  exact h.le

/-- **The block tails**: `Cℓ^A e^{C'M - c'Mℓ^{0.001}} ≤ ε` for `ℓ` large, uniformly in `M ≥ 1` (`C' ≥ 0`, `C ≥ 0`). -/
lemma poly_exp_block_le {C : ℝ} (hC : 0 ≤ C) (A : ℝ) {C' c' ε : ℝ} (hC' : 0 ≤ C') (hc' : 0 < c') (hε : 0 < ε) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ M : ℝ, 1 ≤ M →
      C * L ^ A * Real.exp (C' * M - c' * (M * L ^ (0.001 : ℝ))) ≤ ε := by
  obtain ⟨L₁, hL₁, h⟩ := poly_exp_le C A (c' := c' / 2) (by positivity) hε
  have hx : Tendsto (fun L : ℝ => L ^ (0.001 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1 (hx.eventually_ge_atTop (2 * C' / c'))
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), fun L hL M hM => ?_⟩
  have hL1 : 1 ≤ L := hL₁.trans ((le_max_left _ _).trans hL)
  have hx2 : 2 * C' / c' ≤ L ^ (0.001 : ℝ) := hL₂ L ((le_max_right _ _).trans hL)
  have hxC : 2 * C' ≤ c' * L ^ (0.001 : ℝ) := by
    rw [div_le_iff₀ hc'] at hx2
    linarith
  have hx0 : 0 ≤ L ^ (0.001 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hexp : C' * M - c' * (M * L ^ (0.001 : ℝ)) ≤ -(c' / 2) * L ^ (0.001 : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hxC (by linarith : (0 : ℝ) ≤ M)]
  calc C * L ^ A * Real.exp (C' * M - c' * (M * L ^ (0.001 : ℝ)))
      ≤ C * L ^ A * Real.exp (-(c' / 2) * L ^ (0.001 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (mul_nonneg hC (Real.rpow_nonneg (by linarith) _))
    _ ≤ ε := h L ((le_max_left _ _).trans hL)

end QD.M8Distances
