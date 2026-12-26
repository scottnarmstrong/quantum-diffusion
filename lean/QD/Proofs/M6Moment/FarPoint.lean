module

public import QD.Proofs.M6Moment.FarDrift
public import QD.Proofs.M6Moment.FarBounds
public import QD.Proofs.M6Moment.Normal
public import QD.Statements.M2.M2Schatten
public import QD.Lib.SchattenZero
public import QD.Lib.Profile

/-!
# Lemma 10.9: the far drift and bracket of `ψ(R)` at one time

At a far time `s`, with `F = ‖·‖₁₆²` (Lemma 6.7 (i), (ii) with `q = 8`), `c = (M^{-1/8}/C_mom)/f` and the bounds up to the
stopping time written as real inequalities, the Itô drift of `ψ(R)` is at most `½ K · 4 W h²/C_mom` (`far_point_drift`) and the
square sum of its martingale integrand at most `K₁² · 4 W h²/C_mom` (`far_point_noise`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Moment

open QD.Lib.BlockRun

variable {M : ℕ}

/-- `F = ‖·‖₁₆²` vanishes at zero. -/
lemma sqSchatten_zero : QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8 0 = 0 := by
  simp only [QD.M2Schatten.sqSchatten]
  change schattenNorm _ (0 : Matrix (Fin M) (Fin M) ℂ) ^ 2 = 0
  rw [QD.Lib.SchattenZero.schattenNorm_zero' (by norm_num)]
  norm_num

/-- `F = ‖·‖₁₆²` is continuous, being differentiable everywhere. -/
lemma continuous_sqSchatten (hF1 : ∀ Z : Fin M → Fin M → ℂ, ∃ L : (Fin M → Fin M → ℂ) →L[ℝ] ℝ,
    HasFDerivAt (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) L Z) :
    Continuous (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) :=
  continuous_iff_continuousAt.2 fun Z => (hF1 Z).choose_spec.continuousAt

/-- `M^{-1/8} M^{-1/8} = M^{-1/4}`. -/
lemma rpow_eighth_mul (hM : 0 < M) : (M : ℝ) ^ (-(1 / 8 : ℝ)) * (M : ℝ) ^ (-(1 / 8 : ℝ)) = (M : ℝ) ^ (-(1 / 4 : ℝ)) := by
  rw [← Real.rpow_add (Nat.cast_pos.2 hM)]
  norm_num

section Point

variable {κ : Type*} [Fintype κ] {CS CB Cm A W Cpr q η K s : ℝ} {x y : Fin 3 → ℤ}
  {Z : Fin M → Fin M → ℂ} {DZ : Matrix (Fin M) (Fin M) ℂ} {B : κ → Matrix (Fin M) (Fin M) ℂ} {V' : ℝ}

/-- The square sum of the derivatives of the ratio in the noise directions: `∑ (c DF(Z) B_ι)² ≤ 4 W h²/C_mom`. -/
lemma far_point_sum (hM : 0 < M)
    (hF1 : ∀ Z : Fin M → Fin M → ℂ, ∃ (L : (Fin M → Fin M → ℂ) →L[ℝ] ℝ) (Γ : Matrix (Fin M) (Fin M) ℂ),
      HasFDerivAt (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) L Z ∧
      (∀ Z', L Z' = (Γᴴ * Matrix.of Z').trace.re) ∧
      schattenNorm 1 Γ ≤ 2 * ((Matrix.of Z).rank : ℝ) ^ (1 / (2 * ((8 : ℕ) : ℝ))) *
        schattenNorm (2 * ((8 : ℕ) : ℝ)) (Matrix.of Z))
    (hCm : 0 < Cm) (hCq : 0 < Cpr * q) (hbase : 0 < 1 - s + η) (hmom : normMoment Z ≤ Cm * profAt Cpr q η x y s)
    (hV0 : 0 ≤ V') (hscalar : ∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (B ι *ᵥ ψ')‖ ^ 2 ≤ V')
    (hVW : V' ≤ W * heightLength (1 - s) η ^ 2 * profAt Cpr q η x y s) :
    ∑ i, (coef ((M : ℝ) ^ (-(1 / 8 : ℝ)) / Cm) Cpr q η x y s *
      fderiv ℝ (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) Z (B i)) ^ 2 ≤
      4 * W * heightLength (1 - s) η ^ 2 / Cm := by
  obtain ⟨L, Γ, hL, hLΓ, hΓ⟩ := hF1 Z
  have hf := profAt_pos x y hCq hbase
  have h1 := normalized_sum_sq_grad_le hM Z L Γ hLΓ hΓ B hV0 hscalar
  rw [← rpow_eighth_mul hM] at h1
  have e : coef ((M : ℝ) ^ (-(1 / 8 : ℝ)) / Cm) Cpr q η x y s =
      (M : ℝ) ^ (-(1 / 8 : ℝ)) / (Cm * profAt Cpr q η x y s) := by
    rw [coef, div_div]
  rw [e, hL.fderiv]
  exact noise_sum_le hCm hf hV0 hmom hVW h1

/-- **The far drift at one time**: the Itô drift of `ψ(R)` is at most `½ K · 4 W h²/C_mom`. -/
theorem far_point_drift (hM : 0 < M)
    (hF1 : ∀ Z : Fin M → Fin M → ℂ, ∃ (L : (Fin M → Fin M → ℂ) →L[ℝ] ℝ) (Γ : Matrix (Fin M) (Fin M) ℂ),
      HasFDerivAt (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) L Z ∧
      (∀ Z', L Z' = (Γᴴ * Matrix.of Z').trace.re) ∧
      schattenNorm 1 Γ ≤ 2 * ((Matrix.of Z).rank : ℝ) ^ (1 / (2 * ((8 : ℕ) : ℝ))) *
        schattenNorm (2 * ((8 : ℕ) : ℝ)) (Matrix.of Z))
    (hF2 : ∀ Z : Fin M → Fin M → ℂ, Z ≠ 0 →
      ContDiffAt ℝ 2 (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) Z ∧
      (1 / 2 : ℝ) * ∑ i, fderiv ℝ (fderiv ℝ (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8)) Z
          (B i : Fin M → Fin M → ℂ) (B i : Fin M → Fin M → ℂ) ≤
        CS * ((8 : ℕ) : ℝ) * max (schattenNorm ((8 : ℕ) : ℝ) (∑ i, (B i)ᴴ * B i))
          (schattenNorm ((8 : ℕ) : ℝ) (∑ i, B i * (B i)ᴴ)))
    (hK : ∀ r, |deriv (deriv trans) r| ≤ K) (hCS : 0 ≤ CS) (hCm : 0 < Cm) (hCpr : 0 < Cpr)
    (hq : 40 ≤ q) (hbase : 0 < 1 - s + η)
    (hd : ∃ d, HasDerivAt (fun s => Real.log (profAt Cpr q η x y s)) d s ∧ q * heightLength (1 - s) η ^ 2 / 4 ≤ d)
    (hmom : normMoment Z ≤ Cm * profAt Cpr q η x y s)
    (hdrift : ‖DZ‖ ≤ A * (heightLength (1 - s) η ^ 2 * profile Cpr q (heightLength (1 - s) η) x y))
    (hx : (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm ((8 : ℕ) : ℝ) (∑ i, (B i)ᴴ * B i) ≤
      CB * Cm * heightLength (1 - s) η ^ 2 * profAt Cpr q η x y s)
    (hy : (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm ((8 : ℕ) : ℝ) (∑ i, B i * (B i)ᴴ) ≤
      CB * Cm * heightLength (1 - s) η ^ 2 * profAt Cpr q η x y s)
    (hq128 : 2 * A / √Cm + 8 * CS * CB ≤ q / 128)
    (hV0 : 0 ≤ V') (hscalar : ∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (B ι *ᵥ ψ')‖ ^ 2 ≤ V')
    (hVW : V' ≤ W * heightLength (1 - s) η ^ 2 * profAt Cpr q η x y s) :
    fderiv ℝ (Lib.BlockRun.trans ∘ ratio (coef ((M : ℝ) ^ (-(1 / 8 : ℝ)) / Cm) Cpr q η x y)
        (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8)) (s, Z) ((1 : ℝ), (DZ : Fin M → Fin M → ℂ)) +
      (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ (Lib.BlockRun.trans ∘ ratio (coef ((M : ℝ) ^ (-(1 / 8 : ℝ)) / Cm) Cpr q η x y)
        (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8))) (s, Z) ((0 : ℝ), (B i : Fin M → Fin M → ℂ))
          ((0 : ℝ), (B i : Fin M → Fin M → ℂ)) ≤
      (1 / 2) * K * (4 * W * heightLength (1 - s) η ^ 2 / Cm) := by
  set F := QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8 with hFdef
  set k : ℝ := (M : ℝ) ^ (-(1 / 8 : ℝ)) with hk
  set hh := heightLength (1 - s) η with hhh
  set f := profAt Cpr q η x y s with hfdef
  have hk0 : 0 ≤ k := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have hCq : 0 < Cpr * q := mul_pos hCpr (by linarith)
  have hf : 0 < f := profAt_pos x y hCq hbase
  have hFc : Continuous F := continuous_sqSchatten fun Z => by
    obtain ⟨L, -, hL, -⟩ := hF1 Z
    exact ⟨L, hL⟩
  have hF0 : F 0 = 0 := sqSchatten_zero
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have ec : coef (k / Cm) Cpr q η x y s = k / (Cm * f) := by
    rw [coef, div_div]
  have hc0 : 0 ≤ k / (Cm * f) := div_nonneg hk0 (mul_pos hCm hf).le
  obtain ⟨d, hd, hdq⟩ := hd
  have hp0 : 0 ≤ profile Cpr q hh x y := by
    unfold profile
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (add_nonneg zero_le_one
      (div_nonneg (Nat.cast_nonneg _) (mul_pos hCq (heightLength_pos' hbase)).le)) _)
  have hpf : profile Cpr q hh x y * profile Cpr q hh x y = f :=
    QD.Lib.Profile.profile_mul_self hCpr hq (heightLength_pos' hbase) x y
  have hFZ : 0 ≤ F Z := sq_nonneg _
  have hgrad : Z ≠ 0 → coef (k / Cm) Cpr q η x y s * fderiv ℝ F Z (DZ : Fin M → Fin M → ℂ) ≤ 2 * A / √Cm * hh ^ 2 := by
    intro _
    obtain ⟨L, Γ, hL, hLΓ, hΓ⟩ := hF1 Z
    rw [ec, hL.fderiv]
    refine (grad_drift_le hk0 hCm hf hp0 hpf hmom (norm_nonneg _) (normalized_grad_le hM Z L Γ hLΓ hΓ DZ)
      hdrift).trans_eq ?_
    ring
  have hsec : Z ≠ 0 → coef (k / Cm) Cpr q η x y s * ((1 / 2) * ∑ i, fderiv ℝ (fderiv ℝ F) Z
      (B i : Fin M → Fin M → ℂ) (B i : Fin M → Fin M → ℂ)) ≤ 8 * CS * CB * hh ^ 2 := by
    intro hZ
    rw [ec]
    refine (mul_le_mul_of_nonneg_left (hF2 Z hZ).2 hc0).trans ?_
    have e8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
    rw [e8]
    exact second_le hk0 hCm hf hCS (e8 ▸ hx) (e8 ▸ hy)
  have h := drift_trans_ratio_le (V := Fin M → Fin M → ℂ) (B := fun i => (B i : Fin M → Fin M → ℂ)) (q := q) (h := hh)
    (contDiffAt_coef x y hCq hbase) hFc hF0 (fun hZ => (hF2 Z hZ).1) hK (by linarith)
    (fun _ => decay_le x y hCq hbase (div_nonneg hk0 hCm.le) hd hdq hFZ) hgrad hsec hq128
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hK0))
  exact far_point_sum (B := B) hM hF1 hCm hCq hbase hmom hV0 hscalar hVW

/-- **The far bracket at one time**: `∑ (Dψ(R)(0, B_ι))² ≤ K₁² · 4 W h²/C_mom`. -/
theorem far_point_noise (hM : 0 < M)
    (hF1 : ∀ Z : Fin M → Fin M → ℂ, ∃ (L : (Fin M → Fin M → ℂ) →L[ℝ] ℝ) (Γ : Matrix (Fin M) (Fin M) ℂ),
      HasFDerivAt (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) L Z ∧
      (∀ Z', L Z' = (Γᴴ * Matrix.of Z').trace.re) ∧
      schattenNorm 1 Γ ≤ 2 * ((Matrix.of Z).rank : ℝ) ^ (1 / (2 * ((8 : ℕ) : ℝ))) *
        schattenNorm (2 * ((8 : ℕ) : ℝ)) (Matrix.of Z))
    {K₁ : ℝ} (hK₁ : ∀ r, |deriv trans r| ≤ K₁) (hCm : 0 < Cm) (hCq : 0 < Cpr * q) (hbase : 0 < 1 - s + η)
    (hmom : normMoment Z ≤ Cm * profAt Cpr q η x y s)
    (hV0 : 0 ≤ V') (hscalar : ∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (B ι *ᵥ ψ')‖ ^ 2 ≤ V')
    (hVW : V' ≤ W * heightLength (1 - s) η ^ 2 * profAt Cpr q η x y s) :
    ∑ i, fderiv ℝ (Lib.BlockRun.trans ∘ ratio (coef ((M : ℝ) ^ (-(1 / 8 : ℝ)) / Cm) Cpr q η x y)
        (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8)) (s, Z) ((0 : ℝ), (B i : Fin M → Fin M → ℂ)) ^ 2 ≤
      K₁ ^ 2 * (4 * W * heightLength (1 - s) η ^ 2 / Cm) := by
  have hFc : Continuous (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) := continuous_sqSchatten fun Z => by
    obtain ⟨L, -, hL, -⟩ := hF1 Z
    exact ⟨L, hL⟩
  have h1 : ∀ i, fderiv ℝ (Lib.BlockRun.trans ∘ ratio (coef ((M : ℝ) ^ (-(1 / 8 : ℝ)) / Cm) Cpr q η x y)
      (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8)) (s, Z) ((0 : ℝ), (B i : Fin M → Fin M → ℂ)) ^ 2 ≤
      K₁ ^ 2 * (coef ((M : ℝ) ^ (-(1 / 8 : ℝ)) / Cm) Cpr q η x y s *
        fderiv ℝ (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) Z (B i)) ^ 2 := fun i =>
    sq_fderiv_trans_ratio_le _ (contDiffAt_coef x y hCq hbase) hFc sqSchatten_zero
      (fun _ => (hF1 Z).choose_spec.choose_spec.1.differentiableAt) hK₁
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (far_point_sum hM hF1 hCm hCq hbase hmom hV0 hscalar hVW) (sq_nonneg _)

end Point

end QD.M6Moment
