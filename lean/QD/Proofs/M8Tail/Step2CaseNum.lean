module

public import QD.Proofs.M8Tail.Step2Par
public import QD.Proofs.M8Tail.Step2Large
public import QD.Defs.M8.Setup

/-!
# The numerics of Step 2 of Lemma 13.9 in the setting of `DetTail`

"Let `r' = h̃(s')ℓ_in^{10^{-8}}`, `𝒫 = (s' - s₁)X_{s₁}S` and `m = ⌈C log ℓ_in⌉`, with `C` sufficiently large."

* `step2_num_case`: `step2_num_at` at `R = ℓ_in^{10^{-16}}`, `m = stepM C_vol ℓ_in`, `ρ = ⌊h̃(s')L⌋`, `b = ⌊ρ/(2m)⌋ - 1`, with
  the inequalities `h1 h2 h3` from `step2_large_conds` and `μ^m h(s')² ≤ 1` from `h(s')² ≤ ℓ_in^{C_vol}`;
* the small facts on heights used by `step2_case`: `ell_le_heightTilde` (`h̃(s') ≥ ℓ_in` for `s' ≥ s₀`), `height_le_ell`
  (`h ≤ ℓ` for `η ≥ ℓ^{-2}`), `tilde_le_two` (`h̃ ≤ 2h` for `η ≤ 3τ`), `bb_facts` (the block bound `b = ℓ_in^{-0.01}` against
  `R`), `eta_pos`, `param_im`.
-/

@[expose] public section

namespace QD.M8Tail

lemma param_im (E ℓ : ℝ) (j : ℕ) : (M8.param E ℓ j).im = M8.eta ℓ j := by
  simp [M8.param]

lemma eta_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) : 0 < M8.eta ℓ j := by
  unfold M8.eta
  have := Real.rpow_pos_of_pos hℓ (-2 : ℝ)
  positivity

lemma inv_sq_le_eta {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) : ℓ ^ (-2 : ℝ) ≤ M8.eta ℓ j := by
  unfold M8.eta
  have := Real.rpow_pos_of_pos hℓ (-2 : ℝ)
  have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  nlinarith

/-- `h̃(s') ≥ ℓ_in` for `s' ≥ s₀ = 1 - ℓ_in^{-2}`. -/
lemma ell_le_heightTilde {ℓin s : ℝ} (hℓ : 0 < ℓin) (hs : 1 - ℓin ^ (-2 : ℝ) ≤ s) (hs1 : s < 1) :
    ℓin ≤ heightLength (1 - s) 0 := by
  unfold heightLength
  rw [add_zero]
  have h := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < 1 - s) (by linarith : 1 - s ≤ ℓin ^ (-2 : ℝ))
    (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  rw [← Real.rpow_mul hℓ.le] at h
  norm_num at h
  exact h

/-- `h ≤ ℓ` for `η ≥ ℓ^{-2}`. -/
lemma height_le_ell {ℓ τ η : ℝ} (hℓ : 0 < ℓ) (hτ : 0 ≤ τ) (hη : ℓ ^ (-2 : ℝ) ≤ η) : heightLength τ η ≤ ℓ := by
  unfold heightLength
  have h0 := Real.rpow_pos_of_pos hℓ (-2 : ℝ)
  have h := Real.rpow_le_rpow_of_nonpos h0 (by linarith : ℓ ^ (-2 : ℝ) ≤ τ + η) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  rw [← Real.rpow_mul hℓ.le] at h
  norm_num at h
  exact h

/-- `h̃ ≤ 2h` for `η ≤ 3τ`. -/
lemma tilde_le_two {τ η : ℝ} (hτ : 0 < τ) (hη : 0 ≤ η) (h : η ≤ 3 * τ) : heightLength τ 0 ≤ 2 * heightLength τ η := by
  rw [mul_comm]
  exact (range_iff hτ hη (by norm_num : (0 : ℝ) ≤ 2)).2 (by nlinarith)

/-- The block bound `b ≤ R^{-2}/10` against `R ≥ 2`: `R + b ≤ R²` and `b ≤ R⁻¹ - R⁻²`. -/
lemma bb_facts {R bb : ℝ} (hR : 2 ≤ R) (hb : bb ≤ (R ^ 2)⁻¹ / 10) : R + bb ≤ R ^ 2 ∧ bb ≤ R⁻¹ - (R ^ 2)⁻¹ := by
  have hR0 : 0 < R := by linarith
  have h1 : (R ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have e : R⁻¹ - (R ^ 2)⁻¹ = (R - 1) * (R ^ 2)⁻¹ := by field_simp
  have h2 : 0 ≤ (R ^ 2)⁻¹ := by positivity
  refine ⟨by nlinarith, ?_⟩
  rw [e]
  nlinarith

/-- **The numerics of Step 2 in the setting of `DetTail`**: with `R = ℓ^{10^{-16}}`, `L = ℓ^{10^{-8}}`, `m = stepM C_vol ℓ`,
`ρ = ⌊h̃(s')L⌋`, `b = ⌊ρ/(2m)⌋ - 1`, in the case `1 - s₁ + η = ℓ^{8·10^{-8}}(1 - s' + η)`: the conditions on `b`, `ρ` of
`step2_set` and the bound of `step2_set` `≤ ℓ^{-3·10^{-8}}h(s')²`. -/
theorem step2_num_case {ℓ η s₁ s' μ Cs Cw Cvol : ℝ} {q m ρ b : ℕ} (hℓ : 1 ≤ ℓ) (hR : 2304 ≤ M8.radius ℓ)
    (hlog : 2 * Cvol * Real.log ℓ + 2 ≤ M8.radius ℓ)
    (hK : 1728 * Cs * 4 ^ 198 * (1 + 2 * Cw) + 1 ≤ ℓ ^ ((10 : ℝ) ^ (-8 : ℤ))) (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw)
    (hCvol : 0 ≤ Cvol) (hss : s₁ ≤ s') (hs' : s' < 1) (hη : 0 < η)
    (hrel : 1 - s₁ + η = ℓ ^ (8 * (10 : ℝ) ^ (-8 : ℤ)) * (1 - s' + η)) (hh₁ : 1 ≤ heightLength (1 - s₁) η)
    (hq : 1 ≤ q) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 2) (hhC : heightLength (1 - s') η ^ 2 ≤ ℓ ^ Cvol)
    (hRt : M8.radius ℓ ≤ heightLength (1 - s') 0) (hm : m = stepM Cvol ℓ)
    (hρ : ρ = ⌊heightLength (1 - s') 0 * ℓ ^ ((10 : ℝ) ^ (-8 : ℤ))⌋₊) (hb : b = ρ / (2 * m) - 1) :
    (0 < b ∧ 2 * (m * (b + 1)) ≤ ρ ∧ 1 ≤ ρ) ∧
    m * (M8.radius ℓ ^ 4 * (M8.radius ℓ ^ 4 / ((1 - s₁) + η))) +
        M8.radius ℓ ^ 4 / ((1 - s₁) - (s' - s₁) + η) *
          (m * (3 * M8.radius ℓ ^ 3 * M8.radius ℓ ^ 3 * (s' - s₁) *
            QD.M3.jumpDenominators ℓ (heightLength (1 - s₁) 0) q q ^ 2 * heightLength (1 - s₁) η ^ 2 /
              (b : ℝ) ^ (2 * q)) * M8.radius ℓ ^ 4) +
        Cs * heightLength (1 - s') η ^ 2 *
          (μ ^ m + (s' - s₁) * (M8.radius ℓ ^ 4 * (Cw * √(heightLength (1 - s₁) η))) / (1 - μ)) *
          (12 * (Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * heightLength (1 - s') η / ρ) ^ 200)) ≤
      ℓ ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) * heightLength (1 - s') η ^ 2 := by
  have hℓ0 : 0 < ℓ := by linarith
  have hLR : ℓ ^ ((10 : ℝ) ^ (-8 : ℤ)) = M8.radius ℓ ^ (10 ^ 8 : ℕ) := rpow_L_eq hℓ0.le
  have hmR : (m : ℝ) ≤ M8.radius ℓ := by rw [hm]; exact (stepM_le hCvol hℓ).trans hlog
  obtain ⟨h1, h2, h3, hL3, h32⟩ := step2_large_conds hR hLR hmR hCs hCw hK
  have hm1 : 1 ≤ m := by rw [hm]; unfold stepM; omega
  have hbig : 32 * (m : ℝ) ≤ heightLength (1 - s') 0 * ℓ ^ ((10 : ℝ) ^ (-8 : ℤ)) :=
    h32.trans (mul_le_mul_of_nonneg_right hRt (by positivity))
  obtain ⟨hb0, hab, hρ1, -, -⟩ := rho_b_facts hm1 hbig hρ hb
  refine ⟨⟨hb0, hab, hρ1⟩, ?_⟩
  have hL8 : ℓ ^ (8 * (10 : ℝ) ^ (-8 : ℤ)) = (ℓ ^ ((10 : ℝ) ^ (-8 : ℤ))) ^ 8 := by
    rw [← Real.rpow_mul_natCast hℓ0.le]
    ring_nf
  have hμm : μ ^ m * heightLength (1 - s') η ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hhC (pow_nonneg hμ0 _)).trans (hm ▸ pow_mul_rpow_le_one hℓ hμ0 hμ)
  exact step2_num_at hℓ0 rfl hL3 hss hs' hη (by rw [hrel, hL8]) hm1 hbig hρ hb hh₁ hq hμ0 hμ hμm (by linarith) hCs
    hCw h1 h2 h3

end QD.M8Tail
