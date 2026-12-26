module

public import QD.Statements.M12.DX1Claim
public import QD.Proofs.PLimit.Packet
public import QD.Lib.HermitianResolvent

/-!
# Proposition 17.2: the observation (17.25)

proof of Proposition 17.2: the observation of the frequency `ξ` for the cube input `H` at the energy `E`, its distance
to the prediction `Φ_{R,v}(ρ, a)_ξ` from the first line of (17.4), and its Lipschitz dependence on the energy from
(17.18) (`DX1Claim`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix ContDiff ComplexConjugate

namespace QD.PLimit

variable {M : ℕ} {Λ : Finset Site}

/-- The resolvent `(H - z)⁻¹` of a finite orbital matrix. -/
noncomputable def cubeRes (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z : ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  (H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹

/-- The upper parameter `E + i r^{-2}` of the observation. -/
noncomputable def zUp (r E : ℝ) : ℂ := (E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I

/-- The lower parameter `E - i r^{-2}` of the observation. -/
noncomputable def zDn (r E : ℝ) : ℂ := (E : ℂ) - (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I

/-- The observation of the frequency `ξ` (17.25). -/
noncomputable def obs (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (r : ℝ) (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (R E : ℝ)
    (k : Fin 7) : ℂ :=
  packetObservation r f₀ (packetFrequency k) R (twoRes (cubeRes H (zUp r E)) (cubeRes H (zDn r E)))

lemma zUp_im (r E : ℝ) : (zUp r E).im = (r ^ 2)⁻¹ := by
  rw [zUp, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

lemma zDn_im (r E : ℝ) : (zDn r E).im = -(r ^ 2)⁻¹ := by
  rw [zDn, Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_sub]

/-- The pair of the observation is a pair of (17.2). -/
lemma isM12Pair_obs {J r ν : ℝ} (E : ℝ) (hJ : 1 ≤ J) (hr : 0 < r) (hν : 0 ≤ ν) :
    IsM12Pair J r ν E (zUp r E) (zDn r E) := by
  have h1 : (1 : ℝ) ≤ J ^ ν := Real.one_le_rpow hJ hν
  have h2 : J ^ (-ν) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (neg_nonpos.2 hν)
  have h3 : r ^ 2 * (r ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hr.ne')
  refine ⟨E, E, (r ^ 2)⁻¹, rfl, rfl, ?_, h3 ▸ h2, h3 ▸ h1⟩
  rw [sub_self, abs_zero, add_zero]
  exact mul_nonneg (zero_le_one.trans h1) (Real.rpow_nonneg hr.le _)

/-- **The first line of (17.4) at the packets**: the observations are within `ε` of the predictions. -/
lemma norm_obs_sub_packetAverage_le {J r ν E ε : ℝ} (hJ : 1 ≤ J) (hr : 0 < r) (hν : 0 ≤ ν)
    {f₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f₀) (hs : tsupport f₀ ⊆ Metric.closedBall 0 1) {R : ℝ}
    (hR : 0 < R) {a : Matrix (Fin 3) (Fin 3) ℝ} (ha : ∀ w, 0 ≤ quadForm a w) {ρ v : ℝ} (hρ : 0 < ρ) (hv : 0 < v)
    (htest : ∀ k : Fin 7, IsTestFunctionWithin (J ^ ν) (wavePacket f₀ (packetFrequency k) R) ∧
      IsTestFunctionWithin (J ^ ν) (fun x => star (wavePacket f₀ (packetFrequency k) R x)))
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hfirst : ∀ z₁ z₂ : ℂ, IsM12Pair J r ν E z₁ z₂ → 0 < z₁.im →
      ∀ f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ, IsTestFunctionWithin (J ^ ν) f₁ → IsTestFunctionWithin (J ^ ν) f₂ →
      ∀ u, IsDecayingSolution a ρ ((r ^ 2 : ℝ) * ((z₁ - z₂) / (2 * Complex.I)) / (v : ℂ)) f₁ u →
        ‖testPairing r f₂ (twoRes (cubeRes H z₁) (cubeRes H z₂)) f₁ - (ρ : ℂ) * ∫ x, f₂ x * u x‖ ≤ ε)
    (k : Fin 7) : ‖obs H r f₀ R E k - (packetAverage v f₀ R ρ a (packetFrequency k) : ℂ)‖ ≤ ε := by
  obtain ⟨u, hu, hpair⟩ := exists_prediction hf hs hR ha hρ hv (packetFrequency k)
  have hζ : ((r ^ 2 : ℝ) : ℂ) * ((zUp r E - zDn r E) / (2 * Complex.I)) / (v : ℂ) = (v : ℂ)⁻¹ := by
    have e : (zUp r E - zDn r E) / (2 * Complex.I) = (((r ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero), zUp, zDn]
      ring
    rw [e, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), Complex.ofReal_one, one_div]
  have h := hfirst (zUp r E) (zDn r E) (isM12Pair_obs E hJ hr hν)
    (by rw [zUp_im]; exact inv_pos.2 (pow_pos hr 2)) _ _ (htest k).1 (htest k).2 u (hζ ▸ hu)
  rwa [hpair] at h

/-- The pairing `∑ conj(F_x) T_{xy} F_y` is at most `‖T‖ ‖F‖²`. -/
lemma norm_sum_form_le {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) (F : ι → ℂ) :
    ‖∑ x, ∑ y, star (F x) * T x y * F y‖ ≤ matOpNorm T * ∑ x, ‖F x‖ ^ 2 := by
  set G : EuclideanSpace ℂ ι := WithLp.toLp 2 F with hG
  have e : ∑ x, ∑ y, star (F x) * T x y * F y = inner ℂ G (Matrix.toEuclideanCLM (𝕜 := ℂ) T G) := by
    rw [hG, Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mulVec, dotProduct, Pi.star_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  have e2 : ∑ x, ‖F x‖ ^ 2 = ‖G‖ * ‖G‖ := by
    rw [← sq, EuclideanSpace.norm_sq_eq]
  rw [e, e2]
  refine (norm_inner_le_norm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℂ) T).le_opNorm G) (norm_nonneg _)).trans
    (le_of_eq ?_)
  unfold matOpNorm
  ring

/-- The entries of `X(z₁, z₂)` along a common shift of the real parts of the two parameters. -/
lemma hasDerivAt_twoRes_shift {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {r : ℝ} (hr : 0 < r) (E : ℝ)
    (x y : Λ) :
    HasDerivAt (fun t : ℝ => twoRes (cubeRes H (zUp r t)) (cubeRes H (zDn r t)) x y)
      (deriv (fun z => twoRes (cubeRes H z) (cubeRes H (zDn r E)) x y) (zUp r E) +
        deriv (fun z => twoRes (cubeRes H (zUp r E)) (cubeRes H z) x y) (zDn r E)) E := by
  have h1 : (zUp r E).im ≠ 0 := by
    rw [zUp_im]
    exact (inv_pos.2 (pow_pos hr 2)).ne'
  have h2 : (zDn r E).im ≠ 0 := by
    rw [zDn_im]
    exact neg_ne_zero.2 (inv_pos.2 (pow_pos hr 2)).ne'
  have hd : ∀ (z : ℂ), z.im ≠ 0 → ∀ p q, HasDerivAt (fun w => cubeRes H w p q) ((cubeRes H z * cubeRes H z) p q) z :=
    fun z hz p q => QD.Lib.HermitianResolvent.hasDerivAt_inv_sub_smul_one_apply hH hz p q
  -- the derivative in each parameter
  have hA : ∀ (z : ℂ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), z.im ≠ 0 →
      HasDerivAt (fun w => twoRes (cubeRes H w) Z x y) (twoRes (cubeRes H z * cubeRes H z) Z x y) z :=
    fun z Z hz => (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
      (hd z hz (x, a) (y, b)).mul_const (Z (y, b) (x, a))).const_mul _
  have hB : ∀ (z : ℂ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), z.im ≠ 0 →
      HasDerivAt (fun w => twoRes Z (cubeRes H w) x y) (twoRes Z (cubeRes H z * cubeRes H z) x y) z :=
    fun z Z hz => (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
      (hd z hz (y, b) (x, a)).const_mul (Z (x, a) (y, b))).const_mul _
  rw [(hA _ _ h1).deriv, (hB _ _ h2).deriv]
  have hu : ∀ p q, HasDerivAt (fun t : ℝ => cubeRes H (zUp r t) p q)
      ((cubeRes H (zUp r E) * cubeRes H (zUp r E)) p q) E := fun p q =>
    (HasDerivAt.comp_add_const (E : ℂ) ((((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I) (hd _ h1 p q)).comp_ofReal
  have hl : ∀ p q, HasDerivAt (fun t : ℝ => cubeRes H (zDn r t) p q)
      ((cubeRes H (zDn r E) * cubeRes H (zDn r E)) p q) E := fun p q =>
    (HasDerivAt.comp_sub_const (E : ℂ) ((((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I) (hd _ h2 p q)).comp_ofReal
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun a (_ : a ∈ Finset.univ) =>
    HasDerivAt.fun_sum (u := Finset.univ) fun b (_ : b ∈ Finset.univ) =>
      (hu (x, a) (y, b)).mul (hl (y, b) (x, a))).const_mul ((M : ℂ)⁻¹)
  refine h.congr_deriv ?_
  simp only [twoRes, Finset.sum_add_distrib, mul_add]

/-- **The change of the observation with the energy** (proof of Proposition 17.2): at most `2 K r⁴ |E - E'|`, by (17.18). -/
lemma norm_obs_sub_obs_le (hDX : QD.DX1Claim.Stmt) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian)
    {f₀ : EuclideanSpace ℝ (Fin 3) → ℝ} {R r K : ℝ} (hr : 0 < r) (k : Fin 7)
    (hK : ∑ x : Λ, ‖sampleScaled r (wavePacket f₀ (packetFrequency k) R) x.1‖ ^ 2 ≤ K * r ^ 3) (E E' : ℝ) :
    ‖obs H r f₀ R E k - obs H r f₀ R E' k‖ ≤ 2 * K * r ^ 4 * |E - E'| := by
  set F : Λ → ℂ := fun x => sampleScaled r (wavePacket f₀ (packetFrequency k) R) x.1 with hF
  set X : ℝ → Matrix Λ Λ ℂ := fun t => twoRes (cubeRes H (zUp r t)) (cubeRes H (zDn r t)) with hX
  set φ : ℝ → ℂ := fun t => ∑ x, ∑ y, star (F x) * X t x y * F y with hφ
  have hobs : ∀ t, obs H r f₀ R t k = ((r ^ (-5 : ℤ) : ℝ) : ℂ) * φ t := fun t => rfl
  set D₁ : ℝ → Matrix Λ Λ ℂ := fun t x y =>
    deriv (fun z => twoRes (cubeRes H z) (cubeRes H (zDn r t)) x y) (zUp r t) with hD₁
  set D₂ : ℝ → Matrix Λ Λ ℂ := fun t x y =>
    deriv (fun z => twoRes (cubeRes H (zUp r t)) (cubeRes H z) x y) (zDn r t) with hD₂
  have hder : ∀ t, HasDerivAt φ (∑ x, ∑ y, star (F x) * (D₁ t + D₂ t) x y * F y) t := fun t =>
    HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ =>
      ((hasDerivAt_twoRes_shift hH hr t x y).const_mul (star (F x))).mul_const (F y)
  have hη : (0 : ℝ) < (r ^ 2)⁻¹ := inv_pos.2 (pow_pos hr 2)
  have h6 : (r ^ 2)⁻¹ ^ (-3 : ℤ) = r ^ 6 := by
    rw [zpow_neg, inv_zpow, inv_inv, ← zpow_natCast r 2, ← zpow_mul]
    rfl
  have hn : ∀ t, matOpNorm (D₁ t + D₂ t) ≤ 2 * r ^ 6 := by
    intro t
    have h := (hDX M Λ H hH (zUp r t) (zDn r t) (r ^ 2)⁻¹ hη (by rw [zUp_im, abs_of_pos hη])
      (by rw [zDn_im, abs_neg, abs_of_pos hη])).1
    rw [h6] at h
    have h1 : matOpNorm (D₁ t) ≤ r ^ 6 := (le_max_left _ _).trans h
    have h2 : matOpNorm (D₂ t) ≤ r ^ 6 := (le_max_right _ _).trans h
    have h3 : matOpNorm (D₁ t + D₂ t) ≤ matOpNorm (D₁ t) + matOpNorm (D₂ t) := by
      unfold matOpNorm
      rw [map_add]
      exact norm_add_le _ _
    linarith only [h1, h2, h3]
  have hbound : ∀ t, ‖∑ x, ∑ y, star (F x) * (D₁ t + D₂ t) x y * F y‖ ≤ 2 * r ^ 6 * (K * r ^ 3) := fun t =>
    (norm_sum_form_le _ F).trans (mul_le_mul (hn t) hK (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ)
    (fun t _ => (hder t).hasDerivWithinAt) (fun t _ => hbound t) (Set.mem_univ E') (Set.mem_univ E)
  rw [hobs, hobs, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg hr.le _)]
  refine (mul_le_mul_of_nonneg_left hmv (zpow_nonneg hr.le _)).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, zpow_neg]
  have h5 : r ^ (5 : ℤ) = r ^ 5 := zpow_natCast r 5
  rw [h5]
  field_simp

end QD.PLimit
