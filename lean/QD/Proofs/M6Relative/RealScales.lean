module

public import QD.Proofs.M6Relative.RealHyps
public import QD.Proofs.M6Relative.GenericAsym
public import QD.Proofs.M6Relative.GenericCond
public import QD.Lib.SiteFacts

/-!
# Lemma 10.7 at `η = 0`, Step 3: `LocHyps` at both scales `W = M` and `W = n + M` at one time (proof of Lemma 10.7)

"We apply Lemma 7.10 … with `W = M` … and with `W = n + M`.".

`RealAt cd Λ E t C ε CH Cpos Cpr q H' g`: what the closed good set gives at a time `t` of the stopped path at `E + i0`, with
`G = shiftedResolvent H' S t E g`, `h = heightLength (1 - t) 0`: the solution, `H'` range one, the inverse `J` of the Jacobian with
`‖J‖ ≤ C` and `‖G‖ ≤ Ch²` (`Setup.Base`), the distance `(1 - t)‖X⁺ - K_t‖ ≤ ε` (`matrixCond`), `|g - m| ≤ ε`
(`Setup.Base.close`), `‖H'‖ ≤ C_H` and `Re X⁺ ≤ C_pos p²` at `h` (`locCond`).

`real_twoScales hE7 : ∃ c_F > 0, …`: on a doubling interval (`h ≤ 2h₀`, `1/2 ≤ h₀ ≤ M^b`), for `q ≥ 2000(q_L + 4b + 2)` and
`M` above explicit thresholds, `RealAt` gives `LocHyps` at `Wt₁ = M`, band width `w₁ = h₀M^{0.001}`, and at `Wt₂ = n + M`,
`w₂ = M^{2b+2}`, both with `K = 2b + 1`, `A = 20 + C` and band error `Wt^{-q_L}` (`band_near` + `near_small`,
`band_far` + `far_ratio` + `far_small`, `real_locHyps`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Relative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- What the closed good set gives at a time `t` of the stopped path at the real parameter `E`. -/
structure RealAt (cd : Cond) (Λ : Finset (Fin 3 → ℤ)) (E t C ε CH Cpos Cpr q : ℝ)
    (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Prop where
  sol : SolvesShifted H' (walkMatrix cd Λ) t ⟨E, 0⟩ g
  range : IsRangeOne H'
  inv : ∃ J : Matrix Λ Λ ℂ, (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H' (walkMatrix cd Λ) t ⟨E, 0⟩ g)
    (shiftedResolvent H' (walkMatrix cd Λ) t ⟨E, 0⟩ g) * cplx (walkMatrix cd Λ))) * J = 1 ∧ ‖J‖ ≤ C
  normG : ‖shiftedResolvent H' (walkMatrix cd Λ) t ⟨E, 0⟩ g‖ ≤ C * heightLength (1 - t) 0 ^ 2
  dist : (1 - t) * ‖twoRes (shiftedResolvent H' (walkMatrix cd Λ) t ⟨E, 0⟩ g)
    (shiftedResolvent H' (walkMatrix cd Λ) t ⟨E, 0⟩ g)ᴴ -
      walkKernel (walkMatrix cd Λ) t (mscBoundary E) (conj (mscBoundary E))‖ ≤ ε
  close : ∀ x, ‖g x - mscOf ⟨E, 0⟩‖ ≤ ε
  normH : ‖H'‖ ≤ CH
  pos : ∀ x y : Λ, (twoRes (shiftedResolvent H' (walkMatrix cd Λ) t ⟨E, 0⟩ g)
    (shiftedResolvent H' (walkMatrix cd Λ) t ⟨E, 0⟩ g)ᴴ x y).re ≤
      Cpos * M6.sqProfile Cpr q (heightLength (1 - t) 0) x.1 y.1

/-- `‖G‖ ≤ Ch²` with `h ≤ 2h₀ ≤ 2M^b` gives `‖G‖ ≤ (4C + 1)M^{2b}`. -/
lemma norm_le_pow {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {C h h₀ b x : ℝ} (hC : 0 ≤ C) (hx : 0 < x) (hh : 0 < h)
    (hhh : h ≤ 2 * h₀) (hh₀b : h₀ ≤ x ^ b) (hG : ‖G‖ ≤ C * h ^ 2) : ‖G‖ ≤ (4 * C + 1) * x ^ (2 * b) := by
  have h2 : h₀ ^ 2 ≤ x ^ (2 * b) := by
    rw [mul_comm, Real.rpow_mul hx.le, Real.rpow_two]
    exact pow_le_pow_left₀ (by linarith) hh₀b 2
  have h1 : h ^ 2 ≤ 4 * x ^ (2 * b) := by nlinarith
  have hb2 : 0 < x ^ (2 * b) := Real.rpow_pos_of_pos hx _
  calc ‖G‖ ≤ C * h ^ 2 := hG
    _ ≤ C * (4 * x ^ (2 * b)) := mul_le_mul_of_nonneg_left h1 hC
    _ ≤ (4 * C + 1) * x ^ (2 * b) := by nlinarith

/-- The conclusion of `real_twoScales` for the constant `c_F`. -/
def TwoScalesProp (cF : ℝ) : Prop :=
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → ∀ cd : Cond,
    ‖cplx (walkMatrix cd Λ)‖ ≤ 1 → ∀ (M : ℕ) (E t s' ε C c CH Cpos Cpr q qL b h₀ : ℝ)
    (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ),
    RealAt cd Λ E t C ε CH Cpos Cpr q H' g → E ^ 2 ≤ 4 → 0 ≤ t → t ≤ s' → s' < 1 → (s' - t) * (1 - t)⁻¹ ≤ 3 / 4 →
    ε ≤ 1 / 256 → 0 ≤ ε → 0 < c → ε ≤ c → c ≤ (pairStar ⟨E, 0⟩).re → ‖pairStar ⟨E, 0⟩‖ ≤ 1 →
    0 ≤ CH → 0 ≤ Cpos → 0 < Cpr → 40 ≤ q → 0 < b → 0 ≤ qL → 2000 * (qL + 4 * b + 2) ≤ q →
    heightLength (1 - t) 0 ≤ 2 * h₀ → 1 / 2 ≤ h₀ → h₀ ≤ (M : ℝ) ^ b →
    1 ≤ (M : ℝ) → 20 + 4 * C + 1 ≤ (M : ℝ) → 54 * √Cpos * (2 + 2 * Cpr * q) ^ (q / 2) ≤ (M : ℝ) →
    2 * (qL + 3 + b) + Real.log (2 * (4 * C + 1)) ≤ cF / (1 + 2 * CH * (4 * C + 1)) * M →
    Real.log ((n : ℝ) + 1) ≤ M →
    LocHyps cd Λ M (2 * b + 1) (20 + C) qL (h₀ * (M : ℝ) ^ (0.001 : ℝ)) E t s' H' g ∧
    LocHyps cd Λ ((n : ℝ) + M) (2 * b + 1) (20 + C) qL ((M : ℝ) ^ (2 * b + 2)) E t s' H' g

/-- **`LocHyps` at both scales** at one time of a doubling interval, for `M` above explicit thresholds. -/
theorem real_twoScales (hE7 : QD.M7aExpConjClaim.Stmt) :
    ∃ cF : ℝ, 0 < cF ∧ TwoScalesProp cF := by
  obtain ⟨cF, hcF, hfar⟩ := band_far hE7
  refine ⟨cF, hcF, fun n Λ hΛ cd hS M E t s' ε C c CH Cpos Cpr q qL b h₀ H' g hD hE ht hts hs1 hδH hε hε0 hc hεc hv
    hv1 hCH hCpos hCpr hq40 hb hqL hq hhh hh₀ hh₀b hM1 hMC hMn hMf hn => ?_⟩
  obtain ⟨hsolv, hR, ⟨J, hJ, hJn⟩, hGn, hd, hcl, hHn, hpos⟩ := hD
  have hC : 0 ≤ C := (norm_nonneg _).trans hJn
  have hMr : (0 : ℝ) < M := by linarith
  have hh0 : 0 < heightLength (1 - t) 0 := Real.rpow_pos_of_pos (by linarith) _
  have hG2 := norm_le_pow hC hMr hh0 hhh hh₀b hGn
  have hb2 : 0 < (M : ℝ) ^ (2 * b) := Real.rpow_pos_of_pos hMr _
  have hMK : (M : ℝ) ^ (2 * b) * M = (M : ℝ) ^ (2 * b + 1) := by rw [Real.rpow_add hMr, Real.rpow_one]
  have hGM : ‖shiftedResolvent H' (walkMatrix cd Λ) t ⟨E, 0⟩ g‖ ≤ (M : ℝ) ^ (2 * b + 1) := by
    rw [← hMK]
    nlinarith
  have hMpow : (M : ℝ) ≤ (M : ℝ) ^ (2 * b + 1) := by
    have := Real.rpow_le_rpow_of_exponent_le hM1 (show (1 : ℝ) ≤ 2 * b + 1 by linarith)
    rwa [Real.rpow_one] at this
  have hAM : 20 + C ≤ (M : ℝ) ^ (2 * b + 1) := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnpow : (M : ℝ) ^ (2 * b + 1) ≤ ((n : ℝ) + M) ^ (2 * b + 1) :=
    Real.rpow_le_rpow hMr.le (by linarith) (by linarith)
  -- the band at `W = M`
  have hnear : M3.HasBlockSumBandApprox (h₀ * (M : ℝ) ^ (0.001 : ℝ)) ((M : ℝ) ^ (-qL))
      (shiftedResolvent H' (walkMatrix cd Λ) t ⟨E, 0⟩ g) :=
    band_near hCpr hq40 hh0 hCpos (mul_nonneg (by linarith) (Real.rpow_nonneg hMr.le _)) hpos
      (near_small hb hCpr hq (by linarith) hM1 hMn hh0 hhh hh₀ hh₀b)
  -- the band at `W = n + M`
  have hκ : 0 < cF / (1 + 2 * CH * (4 * C + 1)) := div_pos hcF (by positivity)
  have hcard : (Fintype.card Λ : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by
    rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ, Nat.cast_pow]
    exact pow_le_pow_left₀ hn0 (by linarith) 3
  have herr : (Fintype.card Λ : ℝ) * (2 * ((4 * C + 1) * (M : ℝ) ^ (2 * b)) *
      Real.exp (-(cF * (M : ℝ) ^ (2 * b + 2)) / (1 + 2 * CH * ((4 * C + 1) * (M : ℝ) ^ (2 * b))))) ≤
      ((n : ℝ) + M) ^ (-qL) := by
    refine le_trans ?_ (far_small (C' := 4 * C + 1) (by linarith) hb.le hqL hM1 hn hMf)
    refine mul_le_mul hcard (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (far_ratio hcF hCH (by linarith) hb.le hM1))
      (by positivity)) (by positivity) (by positivity)
  have hfarB := hfar Λ M H' hR (walkMatrix cd Λ) t ⟨E, 0⟩ g hsolv.1 CH ((4 * C + 1) * (M : ℝ) ^ (2 * b))
    ((M : ℝ) ^ (2 * b + 2)) _ hCH (by positivity) (Real.rpow_nonneg hMr.le _) hHn hG2 herr
  exact ⟨real_locHyps rfl hS hE ht hts hs1 hδH rfl hsolv.2 hJ hJn hd hcl hε hε0 hc hεc hv hv1 hGM le_rfl hAM hnear,
    real_locHyps rfl hS hE ht hts hs1 hδH rfl hsolv.2 hJ hJn hd hcl hε hε0 hc hεc hv hv1 (hGM.trans hnpow) le_rfl
      (hAM.trans hnpow) hfarB⟩

end QD.M6Relative
