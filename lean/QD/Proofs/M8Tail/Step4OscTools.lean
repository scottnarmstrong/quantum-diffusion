module

public import QD.Proofs.M8Tail.RowDual
public import QD.Proofs.M8Tail.StretchDelta
public import QD.Proofs.M8Tail.RowNum
public import QD.Proofs.M8Tail.LiveSet

/-!
# Tools for the oscillation of Step 4 of Lemma 13.9

"Between consecutive points on a continuous stretch the row bracket bound in Step 1 and the drift bound `CR⁸h⁴` including
`XSX` show that the stopped oscillation of every `Xf` is below `ℓ_in^{-100}` in maximum norm outside probability `o(1)`, by the
same scalar martingale inequality and (13.10)."

* `liveSet_mono_right`: the live set on `[t₀, t]` lies in the live set on `[t₀, t₁]` for `t ≤ t₁` (the frozen length is the
  length `h(p.1)` in both). So the liveness of a reached sample up to a random `t` gives membership in one fixed live set.
* `ward_mulVec_le`: from the Ward identity `X⁺(η + τS Im g) = Im g` with `R^{-2} ≤ Im g ≤ R²`, `‖op X⁺ v‖_∞ ≤ K R⁴/(1 - t)`.
* `drift_le`: the pair drift `op(XSX + Z)f` is at most `(R⁴/(1 - t))² + ‖op Z f‖_∞` in maximum norm.
* `timeIntegral_apply_le`: a pointwise bound of the integrand on `(c, t]` bounds the time integral.
* `osc_num`: the numerics (rate times spacing below `u²/(2ℓ_in^{0.001})`, drift times spacing below half the threshold).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ComplexOrder

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The live set grows with the right end of its window. -/
lemma liveSet_mono_right {S : Matrix Λ Λ ℝ} {z m : ℂ} {tr R ε₂ υ b B t₀ t t₁ : ℝ} (h : t ≤ t₁) :
    liveSet (M := M) S z m tr R ε₂ υ b B t₀ t ⊆ liveSet S z m tr R ε₂ υ b B t₀ t₁ := by
  rintro p ⟨hp, g, G, J, K, gr, Gr, hl⟩
  refine ⟨⟨hp.1, hp.2.trans h⟩, g, G, J, K, gr, Gr, ?_⟩
  rwa [frozenLen_eq (hp.2.trans h), ← frozenLen_eq hp.2]

/-- **The maximum norm of `op X⁺ v`** from the Ward identity. -/
lemma ward_mulVec_le (hM : 0 < M) {cd : Cond} (hcf : ∀ x j, 0 ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {z : ℂ}
    (hz : 0 < z.im) {g : Λ → ℂ} (hg : IsUpperSolution H (walkMatrix cd Λ) t z g) {R : ℝ} (hR : 0 < R)
    (hlo : ∀ x, (R ^ 2)⁻¹ ≤ (g x).im) (hhi : ∀ x, (g x).im ≤ R ^ 2) (tr : Bool) {v : Λ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hv : ∀ y, ‖v y‖ ≤ K) (x : Λ) :
    ‖(opM tr (twoRes (shiftedResolvent H (walkMatrix cd Λ) t z g)
      (shiftedResolvent H (walkMatrix cd Λ) t z g)ᴴ) *ᵥ v) x‖ ≤ K * (R ^ 4 / (1 - t)) := by
  set S := walkMatrix cd Λ with hSd
  set X := opM tr (twoRes (shiftedResolvent H S t z g) (shiftedResolvent H S t z g)ᴴ) with hXd
  have hS := QD.Lib.Walk.walkMatrix_nonneg hcf hdeg (Λ := Λ)
  have hrow := QD.Lib.Walk.walkMatrix_row_sum (cf := cd) (Λ := Λ)
  have hX : IsNonneg X := isNonneg_opM (isNonneg_twoRes _) tr
  have hW := opM_ward hM hH hS ht0 ht1.le hg tr
  have h1t : 0 < 1 - t := by linarith
  have hd : 0 < (1 - t) * (R ^ 2)⁻¹ := by positivity
  have hw : ∀ y, (((1 - t) * (R ^ 2)⁻¹ : ℝ) : ℂ) ≤ (((fun _ => (z.im : ℂ)) +
      ((1 - t : ℝ) : ℂ) • (cplx S *ᵥ fun y => ((g y).im : ℂ)) : Λ → ℂ) y) := by
    intro y
    have e : (((fun _ => (z.im : ℂ)) + ((1 - t : ℝ) : ℂ) • (cplx S *ᵥ fun y => ((g y).im : ℂ)) : Λ → ℂ) y) =
        ((z.im + (1 - t) * ∑ x, S y x * (g x).im : ℝ) : ℂ) := by
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, cplx, Matrix.map_apply, smul_eq_mul]
      push_cast
      rfl
    rw [e, Complex.real_le_real]
    have h1 : (R ^ 2)⁻¹ ≤ ∑ x, S y x * (g x).im := by
      calc (R ^ 2)⁻¹ = ∑ x, S y x * (R ^ 2)⁻¹ := by rw [← Finset.sum_mul, hrow y, one_mul]
        _ ≤ ∑ x, S y x * (g x).im := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hlo x) (hS y x)
    nlinarith
  have hrs := rowSum_le hX hW hd hw x
  have hq : R ^ 2 / ((1 - t) * (R ^ 2)⁻¹) = R ^ 4 / (1 - t) := by
    field_simp
  have hsum : (∑ y, X x y).re ≤ R ^ 4 / (1 - t) := by
    rw [← hq]
    exact hrs.trans (div_le_div_of_nonneg_right (by simpa using hhi x) hd.le)
  calc ‖(X *ᵥ v) x‖ ≤ ∑ y, ‖X x y‖ * ‖v y‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun y _ => norm_mul _ _
    _ ≤ ∑ y, ‖X x y‖ * K := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hv y) (norm_nonneg _)
    _ = K * (∑ y, X x y).re := by
        rw [← Finset.sum_mul, mul_comm, Complex.re_sum]
        congr 1
        exact Finset.sum_congr rfl fun y _ => norm_eq_re_of_nonneg (hX x y)
    _ ≤ K * (R ^ 4 / (1 - t)) := mul_le_mul_of_nonneg_left hsum hK

/-- The walk matrix does not increase the maximum norm. -/
lemma walk_mulVec_le {cd : Cond} (hcf : ∀ x j, 0 ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) {v : Λ → ℂ} {K : ℝ}
    (hv : ∀ y, ‖v y‖ ≤ K) (x : Λ) : ‖(cplx (walkMatrix cd Λ) *ᵥ v) x‖ ≤ K := by
  have hS := QD.Lib.Walk.walkMatrix_nonneg hcf hdeg (Λ := Λ)
  have hrow := QD.Lib.Walk.walkMatrix_row_sum (cf := cd) (Λ := Λ)
  calc ‖(cplx (walkMatrix cd Λ) *ᵥ v) x‖ ≤ ∑ y, walkMatrix cd Λ x y * ‖v y‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [norm_mul]
        simp only [cplx, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hS x y)]
    _ ≤ ∑ y, walkMatrix cd Λ x y * K := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hv y) (hS x y)
    _ = K := by rw [← Finset.sum_mul, hrow, one_mul]

/-- **The pair drift in maximum norm**: `‖op(XSX + Z)f‖_∞ ≤ (R⁴/(1 - t))² + ‖op Z f‖_∞`. -/
lemma drift_le (hM : 0 < M) {cd : Cond} (hcf : ∀ x j, 0 ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {z : ℂ}
    (hz : 0 < z.im) {g : Λ → ℂ} (hg : IsUpperSolution H (walkMatrix cd Λ) t z g) {R : ℝ} (hR : 0 < R)
    (hlo : ∀ x, (R ^ 2)⁻¹ ≤ (g x).im) (hhi : ∀ x, (g x).im ≤ R ^ 2) (tr : Bool) {f : Λ → ℂ}
    (hf : ∀ y, ‖f y‖ ≤ 1) (x : Λ) {Zb : ℝ}
    (hZ : ‖(opM tr (M3.residualDrift (walkMatrix cd Λ) t (shiftedResolvent H (walkMatrix cd Λ) t z g)
      (shiftedResolvent H (walkMatrix cd Λ) t z g)ᴴ Finset.univ) *ᵥ f) x‖ ≤ Zb) :
    ‖(opM tr (M3.pairDriftOn (walkMatrix cd Λ) t (shiftedResolvent H (walkMatrix cd Λ) t z g)
      (shiftedResolvent H (walkMatrix cd Λ) t z g)ᴴ Finset.univ) *ᵥ f) x‖ ≤ (R ^ 4 / (1 - t)) ^ 2 + Zb := by
  have h1t : 0 < 1 - t := by linarith
  have hA : 0 ≤ R ^ 4 / (1 - t) := by positivity
  have hXf := ward_mulVec_le hM hcf hdeg hH ht0 ht1 hz hg hR hlo hhi tr zero_le_one hf
  have hSXf := walk_mulVec_le hcf hdeg (fun y => (hXf y).trans_eq (one_mul _))
  have hXSXf := ward_mulVec_le hM hcf hdeg hH ht0 ht1 hz hg hR hlo hhi tr hA hSXf x
  rw [opM_pairDriftOn, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine (norm_add_le _ _).trans (add_le_add ?_ hZ)
  rw [sq]
  exact hXSXf

/-- **A pointwise bound of the integrand bounds the time integral.** -/
lemma timeIntegral_apply_le {F : ℝ≥0 → Λ → ℂ} {c t : ℝ≥0} (hct : c ≤ t) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ r : ℝ, (c : ℝ) < r → r ≤ t → ∀ y, ‖F r.toNNReal y‖ ≤ D) (x : Λ) :
    ‖timeIntegral F c t x‖ ≤ D * ((t : ℝ) - c) := by
  have hct' : (c : ℝ) ≤ t := NNReal.coe_le_coe.2 hct
  refine (norm_le_pi_norm (timeIntegral F c t) x).trans ?_
  unfold timeIntegral
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (c : ℝ)) (b := (t : ℝ))
    (f := fun s : ℝ => F s.toNNReal) (C := D) (fun r hr => by
      rw [Set.uIoc_of_le hct'] at hr
      exact (pi_norm_le_iff_of_nonneg hD0).2 (hD r hr.1 hr.2))
  rwa [abs_of_nonneg (by linarith)] at h

/-- `δ·P^{10} = ℓ^{-300}` for `δ = L^{-(10C_vol+300)}`, `P = L^{C_vol}`. -/
lemma spacing_mul {L Cvol : ℝ} (hL : 0 < L) :
    L ^ (-(10 * Cvol + 300)) * (L ^ Cvol) ^ (10 : ℕ) = (L ^ (300 : ℕ))⁻¹ := by
  rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_add hL]
  have e : -(10 * Cvol + 300) + Cvol * ((10 : ℕ) : ℝ) = -((300 : ℕ) : ℝ) := by push_cast; ring
  rw [e, Real.rpow_neg hL.le, Real.rpow_natCast]

/-- The powers of `L ≥ 2` used by `osc_num`. -/
lemma pow_facts {L : ℝ} (hL : 2 ≤ L) : 8 * L ^ (8 : ℕ) ≤ L ^ (300 : ℕ) ∧ 4 * L ^ 5 ≤ 8 * L ^ 8 ∧
    2 * L ^ 2 ≤ L ^ 3 := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have h4 : 4 ≤ L ^ 2 := by nlinarith
  have hLp : ∀ k : ℕ, 4 * L ^ k ≤ L ^ (k + 2) := fun k => by
    rw [pow_add]
    have : 0 ≤ L ^ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 this]
  have h1 := hLp 8
  have h1' := hLp 10
  norm_num at h1 h1'
  have h2 : L ^ (12 : ℕ) ≤ L ^ (300 : ℕ) := pow_le_pow_right₀ hL1 (by norm_num)
  have h58 : L ^ 5 ≤ L ^ (8 : ℕ) := pow_le_pow_right₀ hL1 (by norm_num)
  refine ⟨by nlinarith [pow_pos hL0 8], by nlinarith [pow_pos hL0 5], ?_⟩
  have : L ^ 3 = L * L ^ 2 := by ring
  nlinarith [pow_pos hL0 2]

/-- The common bounds of `osc_num`. -/
lemma osc_basic {L Cvol hT Q δ : ℝ} (hL : 2 ≤ L) (hCvol : 0 < Cvol) (hT2 : hT ^ 2 ≤ L ^ Cvol) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ L ^ Cvol) (hδ : δ = L ^ (-(10 * Cvol + 300))) :
    0 ≤ δ ∧ δ * (L ^ Cvol) ^ 10 = (L ^ (300 : ℕ))⁻¹ ∧ (∀ m ≤ 1000, M8.radius L ^ m ≤ L) ∧
      L ^ (-(4 / 100 : ℝ)) ≤ 1 ∧ hT ^ 6 ≤ (L ^ Cvol) ^ 10 ∧ hT ^ 4 ≤ (L ^ Cvol) ^ 10 ∧
      Q ^ 2 ≤ (L ^ Cvol) ^ 10 ∧ L⁻¹ ≤ L ^ (-0.015 : ℝ) ∧ L ^ (1 / 1000 : ℝ) ≤ L ∧ L ^ (9 / 10000 : ℝ) ≤ L := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hP1 : 1 ≤ L ^ Cvol := Real.one_le_rpow hL1 hCvol.le
  have hle : ∀ e : ℝ, e ≤ 1 → L ^ e ≤ L := fun e he =>
    (Real.rpow_le_rpow_of_exponent_le hL1 he).trans (Real.rpow_one L).le
  refine ⟨by rw [hδ]; positivity, by rw [hδ]; exact spacing_mul hL0,
    fun m hm => (radius_pow_le hL1 hm).trans (hle _ (by norm_num)),
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num), ?_, ?_,
    (pow_le_pow_left₀ hQ0 hQ 2).trans (pow_le_pow_right₀ hP1 (by norm_num)), ?_, hle _ (by norm_num),
    hle _ (by norm_num)⟩
  · calc hT ^ 6 = (hT ^ 2) ^ 3 := by ring
      _ ≤ (L ^ Cvol) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) hT2 3
      _ ≤ (L ^ Cvol) ^ 10 := pow_le_pow_right₀ hP1 (by norm_num)
  · calc hT ^ 4 = (hT ^ 2) ^ 2 := by ring
      _ ≤ (L ^ Cvol) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hT2 2
      _ ≤ (L ^ Cvol) ^ 10 := pow_le_pow_right₀ hP1 (by norm_num)
  · rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)

/-- **The rate of the oscillation**: rate times spacing is below `u²/(2ℓ_in^{0.001})`, `u = ℓ_in^{-0.015}h_k²/4`. -/
theorem osc_num_rate {L C Cvol hk hT Q δ : ℝ} (hL : 2 ≤ L) (hC : 0 < C) (h8C : 8 * C ≤ L ^ (9 / 10000 : ℝ))
    (hCvol : 0 < Cvol) (hk1 : 1 ≤ hk) (hT2 : hT ^ 2 ≤ L ^ Cvol) (hQ0 : 0 ≤ Q) (hQ : Q ≤ L ^ Cvol)
    (hδ : δ = L ^ (-(10 * Cvol + 300))) :
    C * M8.radius L ^ 12 * L ^ (-(4 / 100 : ℝ)) * hT ^ 6 * 1 ^ 2 * δ ≤
      (L ^ (-0.015 : ℝ) * hk ^ 2 / 4) ^ 2 / (2 * L ^ (1 / 1000 : ℝ)) := by
  obtain ⟨hδ0, hδP, hRL, hυ1, hT6, -, -, hthr, hw, hC8⟩ := osc_basic hL hCvol hT2 hQ0 hQ hδ
  obtain ⟨hbig, h5, -⟩ := pow_facts hL
  have hL0 : 0 < L := by linarith
  have hR0 : 0 < M8.radius L := Real.rpow_pos_of_pos hL0 _
  have hυ0 : 0 < L ^ (-(4 / 100 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hthr0 : 0 < L ^ (-0.015 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hk2 : 1 ≤ hk ^ 2 := one_le_pow₀ hk1
  have hL300 : 0 < L ^ (300 : ℕ) := by positivity
  have hl : C * M8.radius L ^ 12 * L ^ (-(4 / 100 : ℝ)) * hT ^ 6 * 1 ^ 2 * δ ≤ C * L / L ^ (300 : ℕ) := by
    rw [div_eq_mul_inv (C * L), ← hδP]
    have h1 : M8.radius L ^ 12 * L ^ (-(4 / 100 : ℝ)) ≤ L := by
      nlinarith [hRL 12 (by norm_num), pow_pos hR0 12]
    calc C * M8.radius L ^ 12 * L ^ (-(4 / 100 : ℝ)) * hT ^ 6 * 1 ^ 2 * δ
        = C * (M8.radius L ^ 12 * L ^ (-(4 / 100 : ℝ))) * hT ^ 6 * δ := by ring
      _ ≤ C * L * (L ^ Cvol) ^ 10 * δ := by gcongr
      _ = C * L * (δ * (L ^ Cvol) ^ 10) := by ring
  have hr : 1 / (32 * L ^ 3) ≤ (L ^ (-0.015 : ℝ) * hk ^ 2 / 4) ^ 2 / (2 * L ^ (1 / 1000 : ℝ)) := by
    have h1 : L⁻¹ ≤ L ^ (-0.015 : ℝ) * hk ^ 2 := hthr.trans (le_mul_of_one_le_right hthr0.le hk2)
    calc 1 / (32 * L ^ 3) = (L⁻¹ / 4) ^ 2 / (2 * L) := by field_simp; ring
      _ ≤ (L ^ (-0.015 : ℝ) * hk ^ 2 / 4) ^ 2 / (2 * L) := by gcongr
      _ ≤ _ := by gcongr
  refine hl.trans (le_trans ?_ hr)
  rw [div_le_div_iff₀ hL300 (by positivity)]
  have hC4 : 4 * C ≤ L := by linarith
  nlinarith [pow_pos hL0 4]

/-- **The drift of the oscillation**: drift times spacing is below half the threshold. -/
theorem osc_num_drift {L C Cvol hk hT Q δ : ℝ} (hL : 2 ≤ L) (hC : 0 < C) (h8C : 8 * C ≤ L ^ (9 / 10000 : ℝ))
    (hCvol : 0 < Cvol) (hk1 : 1 ≤ hk) (hT2 : hT ^ 2 ≤ L ^ Cvol) (hQ0 : 0 ≤ Q) (hQ : Q ≤ L ^ Cvol)
    (hδ : δ = L ^ (-(10 * Cvol + 300))) :
    δ * ((M8.radius L ^ 4 * Q) ^ 2 + C * M8.radius L ^ 1000 * L ^ (-(4 / 100 : ℝ)) * hT ^ 4 * 1) ≤
      L ^ (-0.015 : ℝ) * hk ^ 2 / 2 := by
  obtain ⟨hδ0, hδP, hRL, hυ1, -, hT4, hQ2, hthr, -, hC8⟩ := osc_basic hL hCvol hT2 hQ0 hQ hδ
  obtain ⟨hbig, -, h23⟩ := pow_facts hL
  have hL0 : 0 < L := by linarith
  have hR0 : 0 < M8.radius L := Real.rpow_pos_of_pos hL0 _
  have hυ0 : 0 < L ^ (-(4 / 100 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hthr0 : 0 < L ^ (-0.015 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hk2 : 1 ≤ hk ^ 2 := one_le_pow₀ hk1
  have hL300 : 0 < L ^ (300 : ℕ) := by positivity
  have hl : δ * ((M8.radius L ^ 4 * Q) ^ 2 + C * M8.radius L ^ 1000 * L ^ (-(4 / 100 : ℝ)) * hT ^ 4 * 1) ≤
      (1 + C) * L / L ^ (300 : ℕ) := by
    rw [div_eq_mul_inv ((1 + C) * L), ← hδP]
    have h1 : M8.radius L ^ 1000 * L ^ (-(4 / 100 : ℝ)) ≤ L := by
      nlinarith [hRL 1000 (by norm_num), pow_pos hR0 1000]
    have h2 : (M8.radius L ^ 4 * Q) ^ 2 ≤ L * (L ^ Cvol) ^ 10 := by
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul (hRL 8 (by norm_num)) hQ2 (sq_nonneg _) hL0.le
    have h3 : C * M8.radius L ^ 1000 * L ^ (-(4 / 100 : ℝ)) * hT ^ 4 * 1 ≤ C * L * (L ^ Cvol) ^ 10 := by
      calc C * M8.radius L ^ 1000 * L ^ (-(4 / 100 : ℝ)) * hT ^ 4 * 1 =
            C * (M8.radius L ^ 1000 * L ^ (-(4 / 100 : ℝ))) * hT ^ 4 := by ring
        _ ≤ C * L * (L ^ Cvol) ^ 10 := by gcongr
    calc δ * ((M8.radius L ^ 4 * Q) ^ 2 + C * M8.radius L ^ 1000 * L ^ (-(4 / 100 : ℝ)) * hT ^ 4 * 1)
        ≤ δ * (L * (L ^ Cvol) ^ 10 + C * L * (L ^ Cvol) ^ 10) := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hδ0
      _ = (1 + C) * L * (δ * (L ^ Cvol) ^ 10) := by ring
  have hr : 1 / (2 * L) ≤ L ^ (-0.015 : ℝ) * hk ^ 2 / 2 := by
    have h1 : L⁻¹ ≤ L ^ (-0.015 : ℝ) * hk ^ 2 := hthr.trans (le_mul_of_one_le_right hthr0.le hk2)
    rw [show 1 / (2 * L) = L⁻¹ / 2 by ring]
    exact div_le_div_of_nonneg_right h1 (by norm_num)
  refine hl.trans (le_trans ?_ hr)
  rw [div_le_div_iff₀ hL300 (by positivity)]
  have h38 : L ^ 3 ≤ L ^ (8 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hC4 : 4 * C ≤ L := by linarith
  nlinarith [pow_pos hL0 2, pow_pos hL0 3]

end QD.M8Tail
