module

public import QD.Proofs.M6Relative.GenericScale
public import QD.Proofs.M6Relative.RealCoeff
public import QD.Proofs.M6Relative.RealStep5

/-!
# Lemma 10.7 at `η = 0`, Step 1 over a box: the uncut coefficient bounds of `𝒞_{τ'}` (proof of Lemma 10.7)

"For every collection `ℬ`, `𝒱(B)^{1/2} ≤ C_q h₀/M`, `‖∑_{𝒜∈ℬ} D_𝒜‖ ≤ C_q h₀²/M²`" ((10.29)) for `𝒞_{τ'}`.

`realVar c K₀ h M`, `realDrift c K₀ h M`: the bounds at the length `h` (monotone in `h`: `realVar_mono`, `realDrift_mono`).
`real_uncut`: at a time `t ≤ s' < 1` with `(s' - t)(1 - t)⁻¹ ≤ 3/4`, the distance `(1 - t)‖X⁺ - K_t‖ ≤ ε`, the closeness
`|g - m| ≤ ε ≤ c = Im m`, and the four bounds of `realCond` at `h = h(t)`, the box noise of `𝒞_{τ'}` over the roots of any box
has variance `≤ realVar c K₀ h M` and the box drift norm `≤ realDrift c K₀ h M` (`comparison_box_bounds` + `ent_scaled`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.Coeff QD.Lib.TimeBounds

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The uncut variance bound of `𝒞_{τ'}` at the length `h`. -/
noncomputable def realVar (c K₀ h : ℝ) (M : ℕ) : ℝ :=
  (3 * 37 ^ 4 * ((c⁻¹ + 64) * (2 * K₀)) * (h / M)) ^ 2

/-- The uncut drift bound of `𝒞_{τ'}` at the length `h`. -/
noncomputable def realDrift (c K₀ h : ℝ) (M : ℕ) : ℝ :=
  (3 * 37 ^ 4 * (c⁻¹ * (2 * K₀) + 64 * (2 * K₀ + 8 * (2 * K₀) ^ 2)) + 4 * 37 ^ 5 * ((c⁻¹ + 64) * (2 * K₀)) ^ 2) *
    (h / M) ^ 2

lemma realVar_mono {c K₀ h h' : ℝ} (hc : 0 < c) (hK : 0 ≤ K₀) (hh : 0 ≤ h) (hhh : h ≤ h') :
    realVar c K₀ h M ≤ realVar c K₀ h' M := by
  unfold realVar
  have hc' : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) 2
  exact div_le_div_of_nonneg_right hhh (Nat.cast_nonneg M)

lemma realDrift_mono {c K₀ h h' : ℝ} (hc : 0 < c) (hK : 0 ≤ K₀) (hh : 0 ≤ h) (hhh : h ≤ h') :
    realDrift c K₀ h M ≤ realDrift c K₀ h' M := by
  unfold realDrift
  have hc' : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)
  exact div_le_div_of_nonneg_right hhh (Nat.cast_nonneg M)

/-- The arithmetic of the uncut bounds: the noise factor. -/
lemma real_noise_arith {ci K u H τ : ℝ} (hK : 0 ≤ K) (hu : 0 ≤ u) (hτH : τ * H ≤ 1) : ci * √((2 * K * u) ^ 2) + τ * (64 * (2 * K * H * u)) ≤ (ci + 64) * (2 * K) * u := by
  rw [Real.sqrt_sq (by positivity)]
  have h1 : τ * (64 * (2 * K * H * u)) ≤ 64 * (2 * K * u) := by
    have : τ * (64 * (2 * K * H * u)) = (τ * H) * (64 * (2 * K * u)) := by ring
    rw [this]
    exact mul_le_of_le_one_left (by positivity) hτH
  nlinarith

/-- The arithmetic of the uncut bounds: the drift factor. -/
lemma real_drift_arith {ci K u H τ δ : ℝ} (hci : 0 ≤ ci) (hK : 0 ≤ K) (hu : 0 ≤ u) (hH : 0 ≤ H) (hτ : 0 ≤ τ)
    (hδ : 0 ≤ δ) (hτH : τ * H ≤ 1) (hδH : δ * H ≤ 1) :
    3 * 37 ^ 4 * (ci * (2 * K * u ^ 2) + τ * (64 * (2 * K * H * u ^ 2 + δ * (8 * (2 * K * H * u) ^ 2)))) +
      4 * 37 ^ 5 * (ci * √((2 * K * u) ^ 2) + τ * (64 * (2 * K * H * u))) ^ 2 ≤
    (3 * 37 ^ 4 * (ci * (2 * K) + 64 * (2 * K + 8 * (2 * K) ^ 2)) + 4 * 37 ^ 5 * ((ci + 64) * (2 * K)) ^ 2) * u ^ 2 := by
  have hn := real_noise_arith (ci := ci) hK hu hτH
  have hn0 : 0 ≤ ci * √((2 * K * u) ^ 2) + τ * (64 * (2 * K * H * u)) := by positivity
  have hsq : (ci * √((2 * K * u) ^ 2) + τ * (64 * (2 * K * H * u))) ^ 2 ≤ ((ci + 64) * (2 * K)) ^ 2 * u ^ 2 := by
    have := pow_le_pow_left₀ hn0 hn 2
    linarith [show ((ci + 64) * (2 * K) * u) ^ 2 = ((ci + 64) * (2 * K)) ^ 2 * u ^ 2 by ring]
  have h1 : τ * (2 * K * H * u ^ 2) ≤ 2 * K * u ^ 2 := by
    have : τ * (2 * K * H * u ^ 2) = (τ * H) * (2 * K * u ^ 2) := by ring
    rw [this]
    exact mul_le_of_le_one_left (by positivity) hτH
  have h2 : τ * (δ * (2 * K * H * u) ^ 2) ≤ (2 * K) ^ 2 * u ^ 2 := by
    have : τ * (δ * (2 * K * H * u) ^ 2) = (τ * H) * ((δ * H) * ((2 * K) ^ 2 * u ^ 2)) := by ring
    rw [this]
    have h3 : (δ * H) * ((2 * K) ^ 2 * u ^ 2) ≤ (2 * K) ^ 2 * u ^ 2 := mul_le_of_le_one_left (by positivity) hδH
    exact (mul_le_of_le_one_left (by positivity) hτH).trans h3
  nlinarith

/-- **The uncut coefficient bounds of `𝒞_{τ'}` at one time** for every box, from the `realCond` bounds at `h = h(t)`. -/
theorem real_uncut {cd : Cond} {cstar : ℝ} (hcs : 0 < cstar) (hcd : ∀ x j, cstar ≤ cd x j)
    (hdeg : ∀ x, cd.degree x ≤ 1 / 2) {E : ℝ} (hE : |E| < 2) {t s' ε K₀ : ℝ} (ht : 0 ≤ t) (hts : t ≤ s') (hs1 : s' < 1)
    (hδH : (s' - t) * (1 - t)⁻¹ ≤ 3 / 4) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 256) (hεc : ε ≤ (mscOf ⟨E, 0⟩).im)
    (hK₀ : 1 ≤ K₀) (hM : 1 ≤ M) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (hsol : ∀ x, g x = siteTrace G x) (hclose : ∀ x, ‖g x - mscOf ⟨E, 0⟩‖ ≤ ε)
    (hdist : (1 - t) * ‖twoRes G Gᴴ - walkKernel (walkMatrix cd Λ) t (mscBoundary E) (conj (mscBoundary E))‖ ≤ ε)
    (htr : ∀ x : Λ, ∑ ι : CubeDirection Λ M, ‖traceCoeff (walkMatrix cd Λ) t G (direction (walkMatrix cd Λ) ι) x‖ ^ 2 ≤
      K₀ * heightLength (1 - t) 0 / (M : ℝ) ^ 2)
    (hvd : ∀ x : Λ, ∑ r : Root Λ, ‖rootTraceDrift (walkMatrix cd Λ) t G r x‖ ≤
      K₀ * heightLength (1 - t) 0 ^ (3 / 2 : ℝ) / (M : ℝ) ^ 2)
    (hN : ∀ ℬ : Finset (Root Λ), √(familyVariance fun ι : CubeDirection Λ M =>
      if ι.root ∈ ℬ then pairNoise (walkMatrix cd Λ) t G Gᴴ ι else 0) ≤ K₀ * heightLength (1 - t) 0 ^ 3 / M)
    (hD : ∀ ℬ : Finset (Root Λ), ‖∑ r ∈ ℬ, pairRootDrift (walkMatrix cd Λ) t G Gᴴ r‖ ≤
      K₀ * heightLength (1 - t) 0 ^ 4 / (M : ℝ) ^ 2)
    {β : Type*} [DecidableEq β] (box : Root Λ → β) (b : β) :
    let N := M7.comparisonNoise (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) 0 (pairStar ⟨E, 0⟩) t s' G Gᴴ
    let R := M7.comparisonRootDrift (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) 0 (pairStar ⟨E, 0⟩) t s' G Gᴴ
    familyVariance (fun ι => (Matrix.of (if box ι.root = b then Matrix.of.symm (N ι) else 0) : Matrix Λ Λ ℂ)) ≤
      realVar (mscOf ⟨E, 0⟩).im K₀ (heightLength (1 - t) 0) M ∧
    ‖(Matrix.of (∑ r ∈ Finset.univ.filter (fun r => box r = b), Matrix.of.symm (R r)) : Matrix Λ Λ ℂ)‖ ≤
      realDrift (mscOf ⟨E, 0⟩).im K₀ (heightLength (1 - t) 0) M := by
  intro N R
  set S := walkMatrix cd Λ with hSdef
  set h := heightLength (1 - t) 0 with hhdef
  set c := (mscOf (⟨E, 0⟩ : ℂ)).im with hcdef
  have hcnn : ∀ x j, 0 ≤ cd x j := fun x j => hcs.le.trans (hcd x j)
  have hS0 : ∀ x y, 0 ≤ S x y := Lib.Walk.walkMatrix_nonneg hcnn hdeg
  have hSn : ‖cplx S‖ ≤ 1 :=
    Lib.Walk.norm_cplx_le_one_of_symm_stochastic S Lib.Walk.walkMatrix_symm hS0 Lib.Walk.walkMatrix_row_sum
  have hz : |(⟨E, 0⟩ : ℂ).re| < 2 := hE
  obtain ⟨hm1, hc⟩ := mscOf_facts hz le_rfl zero_le_one
  have ht1 : t < 1 := lt_of_le_of_lt hts hs1
  have hE2 : E ^ 2 ≤ 4 := by nlinarith [abs_nonneg E, sq_abs E]
  obtain ⟨hX, hK⟩ := real_kernel hSn hE2 ht ht1 hdist
  have hQ1 : cellAverage (M6.singletonGrid Λ) = cplx (1 : Matrix Λ Λ ℝ) := by
    rw [cellAverage_singletonGrid, Lib.Cplx.cplx_one]
  have hQ : ‖cplx (1 : Matrix Λ Λ ℝ)‖ ≤ 1 := by rw [Lib.Cplx.cplx_one]; exact norm_one_le
  have hd := circ_diag_dist hsol hε0 hclose hQ
  have hv : c ≤ (pairStar ⟨E, 0⟩).re := by rw [pairStar_eq, Complex.ofReal_re]
  have hv1 : ‖pairStar ⟨E, 0⟩‖ ≤ 1 := by
    rw [pairStar_eq, Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans hm1
  have hκ := (kappa_alpha_bounds (τ := 1 - s') (by linarith) hc (Δ := 0) (by simp) hv hv1).1
  have hT := (norm_transformT_le hc hεc hκ hd).1
  -- the scales
  have hpos : 0 < 1 - t + 0 := by linarith
  have hh : h ^ 2 = (1 - t + 0)⁻¹ := QD.Lib.HeightLength.heightLength_sq hpos
  have hh0 : 0 ≤ h := (Real.rpow_pos_of_pos (by linarith) _).le
  have hh1 : 1 / 2 ≤ h := by
    have : 1 ≤ h ^ 2 := by
      rw [hh]
      exact one_le_inv₀ hpos |>.2 (by linarith)
    nlinarith
  obtain ⟨htr', hvd', hN', hD'⟩ := ent_scaled (η := 0) hK₀ hh hh0 hh1 hM htr hvd hN hD
  have hK0 : 0 ≤ K₀ := by linarith
  have hb := comparison_box_bounds hQ hSn hS0 Lib.Walk.walkMatrix_symm ht hts hs1 hδH hX hK hε hε0
    (hT.trans (by norm_num)) hκ (by positivity) htr' hvd' (by positivity)
    (hN' (Finset.univ.filter fun r => box r = b)) (hD' (Finset.univ.filter fun r => box r = b))
  rw [← hQ1] at hb
  have hci : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  have hu : 0 ≤ h / M := div_nonneg hh0 (Nat.cast_nonneg M)
  have hH : 0 ≤ (1 - t + 0)⁻¹ := (inv_pos.2 hpos).le
  have hτH : (1 - s') * (1 - t + 0)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hpos]
    linarith
  have hδH' : (s' - t) * (1 - t + 0)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hpos]
    linarith
  refine ⟨box_var_le box b (hb.1.trans ?_), ?_⟩
  · have := real_noise_arith (ci := c⁻¹) hK0 hu hτH
    have h3 : 0 ≤ (3 : ℝ) * 37 ^ 4 := by norm_num
    have := mul_le_mul_of_nonneg_left this h3
    refine this.trans (le_of_eq ?_)
    ring
  · rw [box_drift_eq]
    refine hb.2.trans ((real_drift_arith hci hK0 hu hH (by linarith) (by linarith) hτH hδH').trans (le_of_eq ?_))
    unfold realDrift
    ring

end QD.M6Relative
