module

public import QD.Proofs.M9Locality.Step

/-!
# Lemma 14.10: one step of the path, the four quantities

"Differentiating the remaining products and inverses preserves this property, also for the two
separate resolvents in the mixed comparison. The averaging cells add range `CJ_-`." In difference form, for `T`, `𝒫`, `𝒞` and
`α_τ diag(Tᵗ𝟙)`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M9Locality

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Q : Finset (Fin 3 → ℤ)} {B δ R e Cf β₀ c' C ε₀ s q : ℝ} {m : ℕ}
  {S : Matrix Λ Λ ℝ} {G₁ G₁' G₂ G₂' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- The radius of the changes of the four quantities. -/
def quantRange (R q : ℝ) (m : ℕ) : ℝ := 3 + 5 * R + 3 * invRange R m + 2 * q

/-- The transform `T` with the coefficient `κ = τ/(Δ + τv_*)`. -/
noncomputable def Tm (𝒬 : Matrix Λ Λ ℂ) (κ vs : ℂ) (g₁ g₂ : Λ → ℂ) : Matrix Λ Λ ℂ :=
  1 + κ • (Matrix.diagonal (fun x => traceGap g₁ (fun x => conj (g₂ x)) x - vs) * 𝒬)

variable {𝒬 : Matrix Λ Λ ℂ} {κ vs α : ℂ} {g₁ g₁' g₂ g₂' : Λ → ℂ}

lemma Tm_sub : Tm 𝒬 κ vs g₁' g₂' - Tm 𝒬 κ vs g₁ g₂ =
    κ • (Matrix.diagonal (fun x => traceGap g₁' (fun x => conj (g₂' x)) x -
      traceGap g₁ (fun x => conj (g₂ x)) x) * 𝒬) := by
  rw [Tm, Tm, add_sub_add_left_eq_sub, ← smul_sub, ← Matrix.sub_mul, Matrix.diagonal_sub]
  congr 3
  funext x
  ring

/-- The change of the transform. -/
lemma near_T (h𝒬 : Band Subtype.val q 0 𝒬) (h𝒬1 : Bd 1 𝒬) (hq : 0 ≤ q) {ρ η : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hκ : ‖κ‖ ≤ B) (h1 : VNear Q ρ η (g₁' - g₁)) (h2 : VNear Q ρ η (g₂' - g₂)) :
    Near Subtype.val Q (ρ + q) (B * η) (Tm 𝒬 κ vs g₁' g₂' - Tm 𝒬 κ vs g₁ g₂) := by
  rw [Tm_sub]
  refine Near.smul ?_ hκ hB
  set d : Λ → ℂ := fun x => traceGap g₁' (fun x => conj (g₂' x)) x - traceGap g₁ (fun x => conj (g₂ x)) x with hd
  have hdn : VNear Q ρ η d := by
    intro x hx
    have e : d x = ((g₁' - g₁) x - conj ((g₂' - g₂) x)) / (2 * Complex.I) := by
      simp only [hd, traceGap, Pi.sub_apply, map_sub]
      ring
    rw [e, norm_div]
    have h3 : ‖(2 * Complex.I : ℂ)‖ = 2 := by simp
    rw [h3, div_le_iff₀ two_pos]
    refine (norm_sub_le _ _).trans ?_
    rw [RCLike.norm_conj]
    linarith [h1 x hx, h2 x hx]
  intro x y hxy
  rw [Matrix.diagonal_mul, norm_mul]
  by_cases h0 : 𝒬 x y = 0
  · rw [h0, norm_zero, mul_zero]
    exact hη
  have hx : Far Subtype.val Q ρ x := by
    rcases hxy with hx | hy
    · exact hx.mono (by linarith)
    refine far_of_far_add (pos := Subtype.val) hy ?_
    by_contra h
    exact h0 (norm_le_zero_iff.1 (h𝒬 x y (not_le.1 h)))
  exact (mul_le_mul (hdn x hx) (h𝒬1 x y) (norm_nonneg _) hη).trans_eq (mul_one _)

/-- The data of the four quantities at a step. -/
structure QData (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (B δ R e Cf β₀ c' C ε₀ s q : ℝ) (m : ℕ) (S : Matrix Λ Λ ℝ)
    (𝒬 : Matrix Λ Λ ℂ) (κ α : ℂ) : Prop where
  num : Num Λ M B δ R e Cf β₀ c' C ε₀ m
  walk : IsWalk S
  tau0 : 0 ≤ 1 - s
  tau1 : 1 - s ≤ 1
  cells : Band Subtype.val q 0 𝒬
  cellsBd : Bd 1 𝒬
  q0 : 0 ≤ q
  kappa : ‖κ‖ ≤ B
  alpha : ‖α‖ ≤ B

variable (hd : QData Λ M B δ R e Cf β₀ c' C ε₀ s q m S 𝒬 κ α)

include hd in
lemma QData.unit_nonneg : 0 ≤ e + δ ^ 2 := add_nonneg hd.num.err (sq_nonneg _)

include hd in
lemma QData.weaken {k : ℕ} (hk : k ≤ 42) : B ^ k * (e + δ ^ 2) ≤ B ^ 42 * (e + δ ^ 2) :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd.num.one_le hk) hd.unit_nonneg

/-- The changes of `T`, `𝒫` and `α diag(Tᵗ𝟙)`. -/
lemma near_simple (hd : QData Λ M B δ R e Cf β₀ c' C ε₀ s q m S 𝒬 κ α)
    (h1 : Moved Q B δ R e m G₁ G₁' g₁ g₁') (h2 : Moved Q B δ R e m G₂ G₂' g₂ g₂')
    (hT : ‖Tm 𝒬 κ vs g₁ g₂‖ ≤ Cf) (hT' : ‖Tm 𝒬 κ vs g₁' g₂'‖ ≤ Cf) :
    Near Subtype.val Q (quantRange R q m) (B ^ 42 * (e + δ ^ 2)) (Tm 𝒬 κ vs g₁' g₂' - Tm 𝒬 κ vs g₁ g₂) ∧
    Near Subtype.val Q (quantRange R q m) (B ^ 42 * (e + δ ^ 2))
      (formP (Tm 𝒬 κ vs g₁' g₂') - formP (Tm 𝒬 κ vs g₁ g₂)) ∧
    Near Subtype.val Q (quantRange R q m) (B ^ 42 * (e + δ ^ 2))
      (α • Matrix.diagonal ((Tm 𝒬 κ vs g₁' g₂')ᵀ *ᵥ fun _ => 1) -
        α • Matrix.diagonal ((Tm 𝒬 κ vs g₁ g₂)ᵀ *ᵥ fun _ => 1)) := by
  have hB := hd.num.one_le
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have hu := hd.unit_nonneg
  have hR := hd.num.range
  have hq := hd.q0
  have hsite := hd.num.sizes.site
  have hW : (0 : ℝ) ≤ invRange R m := by
    unfold invRange
    exact mul_nonneg (by positivity) (by linarith)
  set T := Tm 𝒬 κ vs g₁ g₂ with hTd
  set T' := Tm 𝒬 κ vs g₁' g₂' with hTd'
  set ρ := 1 + 2 * R + invRange R m with hρ
  have hρ0 : 0 ≤ ρ := by linarith
  have hΔ : Near Subtype.val Q (ρ + q) (B ^ 18 * (e + δ ^ 2)) (T' - T) := by
    refine (near_T (vs := vs) hd.cells hd.cellsBd hd.q0 (mul_nonneg (pow_nonneg hB0 17) hu) hB0 hd.kappa
      h1.trace h2.trace).mono le_rfl (le_of_eq (by ring))
  have hrad : ρ + q ≤ quantRange R q m := by rw [quantRange, hρ]; linarith
  have hrad2 : ρ + q + q ≤ quantRange R q m := by rw [quantRange, hρ]; linarith
  have hTq : Band Subtype.val q 0 T' := by
    intro x y hxy
    have hne : x ≠ y := by
      rintro rfl
      rw [QD.Lib.Walk.supDist_self, Nat.cast_zero] at hxy
      linarith
    rw [hTd', Tm, Matrix.add_apply, Matrix.one_apply_ne hne, zero_add, Matrix.smul_apply, Matrix.diagonal_mul,
      norm_smul, norm_mul, norm_le_zero_iff.1 (hd.cells x y hxy), norm_zero, mul_zero, mul_zero]
  have hTq0 : Band Subtype.val q 0 T := by
    intro x y hxy
    have hne : x ≠ y := by
      rintro rfl
      rw [QD.Lib.Walk.supDist_self, Nat.cast_zero] at hxy
      linarith
    rw [hTd, Tm, Matrix.add_apply, Matrix.one_apply_ne hne, zero_add, Matrix.smul_apply, Matrix.diagonal_mul,
      norm_smul, norm_mul, norm_le_zero_iff.1 (hd.cells x y hxy), norm_zero, mul_zero, mul_zero]
  have hTB : Bd B T := Bd.of_norm (hT.trans hd.num.cfB)
  have hTB' : Bd B T' := Bd.of_norm (hT'.trans hd.num.cfB)
  have hΔbd : Bd (B + B) (T' - T) := hTB'.sub hTB
  refine ⟨hΔ.mono hrad (hd.weaken (by norm_num)), ?_, ?_⟩
  · have a1 := Near.mul_band (Q := Q) hΔ.transpose hTq hΔbd.transpose hTB' (mul_nonneg (pow_nonneg hB0 18) hu)
      le_rfl (by positivity) hB0 hq hsite
    have a2 := Near.band_mul (Q := Q) hΔ hTq0.transpose hΔbd hTB.transpose (mul_nonneg (pow_nonneg hB0 18) hu)
      le_rfl (by positivity) hB0 hq hsite
    have e1 : formP T' - formP T = (T' - T)ᵀ * T' + Tᵀ * (T' - T) := by
      rw [formP, formP, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]
    rw [e1]
    refine (a1.add a2).mono hrad2 ?_
    have h3 : 2 * (B ^ 20 * (e + δ ^ 2)) ≤ B ^ 21 * (e + δ ^ 2) := by
      have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ B by linarith [hd.num.sizes.big])
        (mul_nonneg (pow_nonneg hB0 20) hu)
      linear_combination this
    refine le_trans (le_of_eq (by ring)) (h3.trans (hd.weaken (by norm_num)))
  · rw [← smul_sub, Matrix.diagonal_sub]
    have hv : (fun x => (T'ᵀ *ᵥ fun _ => (1 : ℂ)) x - (Tᵀ *ᵥ fun _ => (1 : ℂ)) x) =
        (T' - T)ᵀ *ᵥ fun _ => (1 : ℂ) := by
      rw [Matrix.transpose_sub, Matrix.sub_mulVec]
      rfl
    rw [hv]
    have hcol : VNear Q (ρ + q) (B * (B ^ 18 * (e + δ ^ 2))) ((T' - T)ᵀ *ᵥ fun _ => (1 : ℂ)) := by
      intro x hx
      refine norm_sum_le_card (fun y => ?_) (mul_nonneg (pow_nonneg hB0 18) hu) hsite
      rw [mul_one]
      exact hΔ y x (Or.inr hx)
    have hdiag : Near Subtype.val Q (ρ + q) (B * (B ^ 18 * (e + δ ^ 2)))
        (Matrix.diagonal ((T' - T)ᵀ *ᵥ fun _ => (1 : ℂ))) := by
      intro x y hxy
      rcases eq_or_ne x y with rfl | hne
      · rw [Matrix.diagonal_apply_eq]
        exact hcol x (hxy.elim id id)
      · rw [Matrix.diagonal_apply_ne _ hne, norm_zero]
        exact mul_nonneg hB0 (mul_nonneg (pow_nonneg hB0 18) hu)
    refine (hdiag.smul hd.alpha hB0).mono hrad ?_
    exact le_trans (le_of_eq (by ring)) (hd.weaken (k := 20) (by norm_num))

/-- The change of `Y⁻¹ τX`, the part of the transfer matrix. -/
lemma near_transfer (hd : QData Λ M B δ R e Cf β₀ c' C ε₀ s q m S 𝒬 κ α)
    {X X' Y Y' : Matrix Λ Λ ℂ} {ρ : ℝ}
    (hY : Y = 1 + ((1 - s : ℝ) : ℂ) • (X * (1 - cplx S))) (hY' : Y' = 1 + ((1 - s : ℝ) : ℂ) • (X' * (1 - cplx S)))
    (hu : IsUnit Y) (hu' : IsUnit Y') (hYi : ‖Y⁻¹‖ ≤ B) (hYi' : ‖Y'⁻¹‖ ≤ B)
    (hX : ‖((1 - s : ℝ) : ℂ) • X‖ ≤ B) (hXb : Band Subtype.val R (B ^ 2 * e) X)
    (hW : Band Subtype.val (invRange R m) (B ^ 5 * e) Y⁻¹) (hW' : Band Subtype.val (invRange R m) (B ^ 5 * e) Y'⁻¹)
    (hΔ : Near Subtype.val Q ρ (B ^ 25 * (e + δ ^ 2)) (X' - X)) (hΔb : Bd (2 * B ^ 3) (X' - X)) :
    Near Subtype.val Q (ρ + 2 * invRange R m + 1 + R) (B ^ 37 * (e + δ ^ 2))
      (Y⁻¹ * (((1 - s : ℝ) : ℂ) • X) - Y'⁻¹ * (((1 - s : ℝ) : ℂ) • X')) := by
  have hB := hd.num.one_le
  have hB100 := hd.num.sizes.big
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have hu0 := hd.unit_nonneg
  have he := hd.num.err
  have hR : (0 : ℝ) ≤ R := by linarith [hd.num.range]
  have hsite := hd.num.sizes.site
  have hW0 : (0 : ℝ) ≤ invRange R m := by
    unfold invRange
    exact mul_nonneg (by positivity) (by linarith)
  set τ : ℂ := ((1 - s : ℝ) : ℂ) with hτ
  have hτn : ‖τ‖ ≤ 1 := by rw [hτ, Complex.norm_real, Real.norm_of_nonneg hd.tau0]; exact hd.tau1
  have heu : e ≤ e + δ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have absorb : ∀ (j k : ℕ) (a : ℝ), j + 1 ≤ k → 0 ≤ a → a ≤ B → a * (B ^ j * e) ≤ B ^ k * (e + δ ^ 2) := by
    intro j k a hjk ha haB
    have h1 : a * (B ^ j * e) ≤ B * (B ^ j * e) :=
      mul_le_mul_of_nonneg_right haB (mul_nonneg (pow_nonneg hB0 _) he)
    have h2 : B * (B ^ j * e) = B ^ (j + 1) * e := by ring
    refine h1.trans (h2.le.trans ?_)
    exact mul_le_mul (pow_le_pow_right₀ hB hjk) heu he (pow_nonneg hB0 _)
  have two : ∀ (j : ℕ), 2 * (B ^ j * (e + δ ^ 2)) ≤ B ^ (j + 1) * (e + δ ^ 2) := by
    intro j
    have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ B by linarith) (mul_nonneg (pow_nonneg hB0 j) hu0)
    linear_combination this
  set P := τ • (X' - X) with hPd
  have hP : Near Subtype.val Q ρ (B ^ 25 * (e + δ ^ 2)) P := (one_mul (B ^ 25 * (e + δ ^ 2))) ▸
    hΔ.smul hτn zero_le_one
  have hPb : Bd (2 * B ^ 3) P := by
    intro x y
    rw [hPd, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul hτn (hΔb x y) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have a1 := Near.band_mul (Q := Q) hP hW' hPb (Bd.of_norm hYi') (mul_nonneg (pow_nonneg hB0 _) hu0)
    (mul_nonneg (pow_nonneg hB0 _) he) (by positivity) hB0 hW0 hsite
  have a1b := Bd.mul (Bd.of_norm hYi') hPb hB0 (by positivity) hsite
  have n1 : Near Subtype.val Q (ρ + invRange R m) (B ^ 28 * (e + δ ^ 2)) (Y'⁻¹ * P) := by
    refine a1.mono le_rfl ?_
    have e1 : B * (B ^ 25 * (e + δ ^ 2) * B + 2 * B ^ 3 * (B ^ 5 * e)) =
        B ^ 27 * (e + δ ^ 2) + 2 * (B ^ 9 * e) := by ring
    rw [e1]
    have h1 := absorb 9 27 2 (by norm_num) zero_le_two (by linarith)
    have h2 : 2 * (B ^ 27 * (e + δ ^ 2)) ≤ B ^ 28 * (e + δ ^ 2) := two 27
    linarith
  have a2 := Near.mul_band (Q := Q) n1 hd.walk.band_one_sub a1b hd.walk.bd_one_sub
    (mul_nonneg (pow_nonneg hB0 _) hu0) le_rfl (by positivity) zero_le_two zero_le_one hsite
  have a2b := Bd.mul a1b hd.walk.bd_one_sub (by positivity) zero_le_two hsite
  have n2 : Near Subtype.val Q (ρ + invRange R m + 1) (B ^ 30 * (e + δ ^ 2)) (Y'⁻¹ * P * (1 - cplx S)) := by
    refine a2.mono le_rfl ?_
    have e1 : B * (B ^ 28 * (e + δ ^ 2) * 2 + B * (B * (2 * B ^ 3)) * 0) = 2 * (B ^ 29 * (e + δ ^ 2)) := by ring
    rw [e1]
    exact two 29
  have a3 := Near.mul_band (Q := Q) n2 hW a2b (Bd.of_norm hYi) (mul_nonneg (pow_nonneg hB0 _) hu0)
    (mul_nonneg (pow_nonneg hB0 _) he) (by positivity) hB0 hW0 hsite
  have a3b := Bd.mul a2b (Bd.of_norm hYi) (by positivity) hB0 hsite
  have n3 : Near Subtype.val Q (ρ + invRange R m + 1 + invRange R m) (B ^ 33 * (e + δ ^ 2))
      (Y'⁻¹ * P * (1 - cplx S) * Y⁻¹) := by
    refine a3.mono le_rfl ?_
    have e1 : B * (B ^ 30 * (e + δ ^ 2) * B + B * (B * (B * (2 * B ^ 3)) * 2) * (B ^ 5 * e)) =
        B ^ 32 * (e + δ ^ 2) + 4 * (B ^ 12 * e) := by ring
    rw [e1]
    have h1 := absorb 12 32 4 (by norm_num) (by norm_num) (by linarith)
    have h2 : 2 * (B ^ 32 * (e + δ ^ 2)) ≤ B ^ 33 * (e + δ ^ 2) := two 32
    linarith
  have hτX : Band Subtype.val R (B ^ 2 * e) (τ • X) := by
    intro x y hxy
    rw [Matrix.smul_apply, norm_smul]
    exact (mul_le_mul hτn (hXb x y hxy) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have a4 := Near.mul_band (Q := Q) n3 hτX a3b (Bd.of_norm hX) (mul_nonneg (pow_nonneg hB0 _) hu0)
    (mul_nonneg (pow_nonneg hB0 _) he) (by positivity) hB0 hR hsite
  have n4 : Near Subtype.val Q (ρ + 2 * invRange R m + 1 + R) (B ^ 36 * (e + δ ^ 2))
      (Y'⁻¹ * P * (1 - cplx S) * Y⁻¹ * (τ • X)) := by
    refine a4.mono (le_of_eq (by ring)) ?_
    have e1 : B * (B ^ 33 * (e + δ ^ 2) * B + B * (B * (B * (B * (2 * B ^ 3)) * 2) * B) * (B ^ 2 * e)) =
        B ^ 35 * (e + δ ^ 2) + 4 * (B ^ 11 * e) := by ring
    rw [e1]
    have h1 := absorb 11 35 4 (by norm_num) (by norm_num) (by linarith)
    have h2 : 2 * (B ^ 35 * (e + δ ^ 2)) ≤ B ^ 36 * (e + δ ^ 2) := two 35
    linarith
  have hid : Y⁻¹ * (τ • X) - Y'⁻¹ * (τ • X') =
      Y'⁻¹ * P * (1 - cplx S) * Y⁻¹ * (τ • X) + -(Y'⁻¹ * P) := by
    have h1 := inv_sub_inv_eq hu' hu
    have h2 : Y - Y' = -(P * (1 - cplx S)) := by
      rw [hY, hY', hPd, add_sub_add_left_eq_sub, ← smul_sub, ← Matrix.sub_mul, Matrix.smul_mul,
        ← neg_sub X' X, Matrix.neg_mul, smul_neg]
    rw [h2, Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc] at h1
    rw [← h1, Matrix.sub_mul, hPd, smul_sub, Matrix.mul_sub]
    abel
  rw [hid]
  have n5 : Near Subtype.val Q (ρ + 2 * invRange R m + 1 + R) (B ^ 36 * (e + δ ^ 2)) (-(Y'⁻¹ * P)) :=
    n1.neg.mono (by linarith) (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by norm_num)) hu0)
  refine (n4.add n5).mono le_rfl ?_
  have : 2 * (B ^ 36 * (e + δ ^ 2)) ≤ B ^ 37 * (e + δ ^ 2) := two 36
  linarith

/-- The change of the comparison matrix `𝒞 = Tᵗ 𝓕 T`. -/
lemma near_C (hd : QData Λ M B δ R e Cf β₀ c' C ε₀ s q m S 𝒬 κ α) {z₁ z₂ : ℂ}
    {H H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hg₁ : Good S s B Cf R e H z₁ g₁) (hg₂ : Good S s B Cf R e H z₂ g₂)
    (hg₁' : Good S s B Cf R e H' z₁ g₁') (hg₂' : Good S s B Cf R e H' z₂ g₂')
    (h1 : Moved Q B δ R e m (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H' S s z₁ g₁') g₁ g₁')
    (h2 : Moved Q B δ R e m (shiftedResolvent H S s z₂ g₂) (shiftedResolvent H' S s z₂ g₂') g₂ g₂')
    (hF : TransferFactorBounds S (1 - s) Cf (Tm 𝒬 κ vs g₁ g₂)
      (twoRes (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)ᴴ))
    (hF' : TransferFactorBounds S (1 - s) Cf (Tm 𝒬 κ vs g₁' g₂')
      (twoRes (shiftedResolvent H' S s z₁ g₁') (shiftedResolvent H' S s z₂ g₂')ᴴ)) :
    Near Subtype.val Q (quantRange R q m) (B ^ 42 * (e + δ ^ 2))
      (comparisonC (Tm 𝒬 κ vs g₁' g₂') (transfer S (1 - s)
          (twoRes (shiftedResolvent H' S s z₁ g₁') (shiftedResolvent H' S s z₂ g₂')ᴴ)) -
        comparisonC (Tm 𝒬 κ vs g₁ g₂) (transfer S (1 - s)
          (twoRes (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)ᴴ))) := by
  have hB := hd.num.one_le
  have hB100 := hd.num.sizes.big
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have hu0 := hd.unit_nonneg
  have he := hd.num.err
  have hR : (0 : ℝ) ≤ R := by linarith [hd.num.range]
  have hq := hd.q0
  have hsite := hd.num.sizes.site
  have hM := hd.num.sizes.orbitals
  have hW0 : (0 : ℝ) ≤ invRange R m := by
    unfold invRange
    exact mul_nonneg (by positivity) (by linarith)
  set G₁ := shiftedResolvent H S s z₁ g₁ with hG₁
  set G₂ := shiftedResolvent H S s z₂ g₂ with hG₂
  set G₁' := shiftedResolvent H' S s z₁ g₁' with hG₁'
  set G₂' := shiftedResolvent H' S s z₂ g₂' with hG₂'
  set X := twoRes G₁ G₂ᴴ with hX
  set X' := twoRes G₁' G₂'ᴴ with hX'
  set T := Tm 𝒬 κ vs g₁ g₂ with hTd
  set T' := Tm 𝒬 κ vs g₁' g₂' with hTd'
  set τ : ℂ := ((1 - s : ℝ) : ℂ) with hτ
  have hτn : ‖τ‖ ≤ 1 := by rw [hτ, Complex.norm_real, Real.norm_of_nonneg hd.tau0]; exact hd.tau1
  set Y := 1 + τ • (X * (1 - cplx S)) with hY
  set Y' := 1 + τ • (X' * (1 - cplx S)) with hY'
  obtain ⟨hTn, hXn, hYu, hYi⟩ := hF
  obtain ⟨hTn', hXn', hYu', hYi'⟩ := hF'
  rw [matOpNorm_eq] at hTn hXn hYi hTn' hXn' hYi'
  rw [← hτ] at hXn hXn' hYu hYu' hYi hYi'
  rw [← hY] at hYu hYi
  rw [← hY'] at hYu' hYi'
  have hCB := hd.num.cfB
  have hC1 : ‖Y‖ + ‖Y⁻¹‖ ≤ 1 + 3 * Cf := by
    have h1 : ‖Y‖ ≤ 1 + 2 * Cf := by
      refine (norm_add_le _ _).trans (add_le_add norm_one_mat_le ?_)
      rw [← Matrix.smul_mul]
      refine (norm_mul_le _ _).trans ?_
      have h2 : ‖1 - cplx S‖ ≤ 2 :=
        (norm_sub_le _ _).trans ((add_le_add norm_one_mat_le hd.walk.norm_le_one).trans_eq one_add_one_eq_two)
      exact (mul_le_mul hXn h2 (norm_nonneg _) (by linarith [hd.num.cf])).trans_eq (mul_comm _ _)
    linarith
  have hC1' : ‖Y'‖ + ‖Y'⁻¹‖ ≤ 1 + 3 * Cf := by
    have h1 : ‖Y'‖ ≤ 1 + 2 * Cf := by
      refine (norm_add_le _ _).trans (add_le_add norm_one_mat_le ?_)
      rw [← Matrix.smul_mul]
      refine (norm_mul_le _ _).trans ?_
      have h2 : ‖1 - cplx S‖ ≤ 2 :=
        (norm_sub_le _ _).trans ((add_le_add norm_one_mat_le hd.walk.norm_le_one).trans_eq one_add_one_eq_two)
      exact (mul_le_mul hXn' h2 (norm_nonneg _) (by linarith [hd.num.cf])).trans_eq (mul_comm _ _)
    linarith
  have hGbd : Bd B G₁ := Bd.of_norm hg₁.res
  have hGbd' : Bd B G₁' := Bd.of_norm hg₁'.res
  have hG2bd : Bd B G₂ᴴ := Bd.of_norm ((Matrix.l2_opNorm_conjTranspose _).le.trans hg₂.res)
  have hG2bd' : Bd B G₂'ᴴ := Bd.of_norm ((Matrix.l2_opNorm_conjTranspose _).le.trans hg₂'.res)
  have hXb : ∀ (G G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), Band (opos Λ M) R e G → Bd B G₀ᴴ →
      Band Subtype.val R (B ^ 2 * e) (twoRes G G₀ᴴ) := by
    intro G G₀ h h'
    exact (band_twoRes h h' he hB0 hM).mono le_rfl (le_of_eq (by ring))
  have hXbd : ∀ (G G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), Bd B G → Bd B G₀ → Bd (B ^ 3) (twoRes G G₀) := by
    intro G G₀ h h'
    exact (bd_twoRes h h' hB0 hB0 hM).mono (le_of_eq (by ring))
  have hXband := hXb G₁ G₂ hg₁.band hG2bd
  have hXband' := hXb G₁' G₂' hg₁'.band hG2bd'
  -- the change of `X`
  set ρG := 2 + 4 * R + invRange R m with hρG
  have hρ0 : 0 ≤ ρG := by linarith
  have hX1 : X' - X = twoRes (G₁' - G₁) G₂'ᴴ + twoRes G₁ (G₂'ᴴ - G₂ᴴ) := twoRes_sub_sub _ _ _ _
  have hΔX : Near Subtype.val Q ρG (B ^ 25 * (e + δ ^ 2)) (X' - X) := by
    have a1 := near_twoRes_left h1.res hG2bd' (mul_nonneg (pow_nonneg hB0 _) hu0) hB0 hM
    have h2res : Near (opos Λ M) Q ρG (B ^ 22 * (e + δ ^ 2)) (G₂'ᴴ - G₂ᴴ) := by
      intro i j hij
      rw [← Matrix.conjTranspose_sub, Matrix.conjTranspose_apply, norm_star]
      exact h2.res j i hij.symm
    have a2 := near_twoRes_right hGbd h2res hB0 (mul_nonneg (pow_nonneg hB0 _) hu0) hM
    rw [hX1]
    refine (a1.add a2).mono le_rfl ?_
    have e1 : B * (B ^ 22 * (e + δ ^ 2) * B) + B * (B * (B ^ 22 * (e + δ ^ 2))) = 2 * (B ^ 24 * (e + δ ^ 2)) := by
      ring
    rw [e1]
    have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ B by linarith) (mul_nonneg (pow_nonneg hB0 24) hu0)
    linear_combination this
  have hΔXb : Bd (2 * B ^ 3) (X' - X) :=
    ((hXbd G₁' _ hGbd' hG2bd').sub (hXbd G₁ _ hGbd hG2bd)).mono (le_of_eq (by ring))
  -- the change of the transfer
  have hYband : ∀ (Z : Matrix Λ Λ ℂ), Band Subtype.val R (B ^ 2 * e) Z → Bd (B ^ 3) Z →
      IsUnit (1 + τ • (Z * (1 - cplx S))) → ‖1 + τ • (Z * (1 - cplx S))‖ + ‖(1 + τ • (Z * (1 - cplx S)))⁻¹‖ ≤
        1 + 3 * Cf → Band Subtype.val (invRange R m) (B ^ 5 * e) (1 + τ • (Z * (1 - cplx S)))⁻¹ := by
    intro Z hZ hZb hZu hZn
    have hZS := Band.mul hZ hd.walk.band_one_sub hZb hd.walk.bd_one_sub (mul_nonneg (pow_nonneg hB0 _) he) le_rfl
      (pow_nonneg hB0 _) zero_le_two hsite
    have hZY : Band Subtype.val (R + 1) (2 * B ^ 3 * e) (1 + τ • (Z * (1 - cplx S))) := by
      intro x y hxy
      have hne : x ≠ y := by
        rintro rfl
        rw [QD.Lib.Walk.supDist_self, Nat.cast_zero] at hxy
        linarith
      rw [Matrix.add_apply, Matrix.one_apply_ne hne, zero_add, Matrix.smul_apply, norm_smul]
      refine (mul_le_mul hτn (hZS x y hxy) (norm_nonneg _) zero_le_one).trans (le_of_eq (by ring))
    have hsm : B * (2 * B ^ 3 * e) ≤ ε₀ := (le_of_eq (by ring)).trans hd.num.small
    have h := band_inverse hd.num.poly hd.num.cpos hd.num.deg hZu hZn (by linarith) (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hB0 _)) he)
      hsite hsm hd.num.exp hZY
    refine h.mono le_rfl ?_
    have h3 : B * (2 * B ^ 3 * e) + e ≤ 3 * (B ^ 4 * e) := by
      have : e ≤ B ^ 4 * e := le_mul_of_one_le_left he (one_le_pow₀ hB)
      linear_combination this
    refine (mul_le_mul_of_nonneg_left h3 hd.num.cpos).trans ?_
    have h5 := mul_le_mul_of_nonneg_right hd.num.cB (mul_nonneg (pow_nonneg hB0 4) he)
    linear_combination h5
  have hXbd1 := hXbd G₁ _ hGbd hG2bd
  have hXbd1' := hXbd G₁' _ hGbd' hG2bd'
  have hYW := hYband X hXband hXbd1 hYu hC1
  have hYW' := hYband X' hXband' hXbd1' hYu' hC1'
  have hYiB : ‖Y⁻¹‖ ≤ B := hYi.trans hCB
  have hΔF := near_transfer (Q := Q) hd hY hY' hYu hYu' hYiB (hYi'.trans hCB) (hXn.trans hCB) hXband hYW hYW'
    hΔX hΔXb
  set F := transfer S (1 - s) X with hFd
  set F' := transfer S (1 - s) X' with hFd'
  have hFY : F = 1 - Y⁻¹ * (τ • X) := rfl
  have hFY' : F' = 1 - Y'⁻¹ * (τ • X') := rfl
  set ρF := ρG + 2 * invRange R m + 1 + R with hρF
  have hFF : Near Subtype.val Q ρF (B ^ 37 * (e + δ ^ 2)) (F' - F) := by
    rw [hFY, hFY', sub_sub_sub_cancel_left]
    exact hΔF
  have hτXb : ∀ (Z : Matrix Λ Λ ℂ), Band Subtype.val R (B ^ 2 * e) Z → Band Subtype.val R (B ^ 2 * e) (τ • Z) := by
    intro Z hZ x y hxy
    rw [Matrix.smul_apply, norm_smul]
    exact (mul_le_mul hτn (hZ x y hxy) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hFnorm : ∀ (Zi Z : Matrix Λ Λ ℂ), ‖Zi‖ ≤ B → ‖τ • Z‖ ≤ B → Bd (2 * B ^ 2) (1 - Zi * (τ • Z)) := by
    intro Zi Z h h'
    refine Bd.of_norm ((norm_sub_le _ _).trans ((add_le_add norm_one_mat_le
      ((norm_mul_le _ _).trans (mul_le_mul h h' (norm_nonneg _) hB0))).trans ?_))
    have : 1 ≤ B ^ 2 := one_le_pow₀ hB
    linear_combination this
  have hFbd : Bd (2 * B ^ 2) F := hFY ▸ hFnorm _ _ hYiB (hXn.trans hCB)
  have hFbd' : Bd (2 * B ^ 2) F' := hFY' ▸ hFnorm _ _ (hYi'.trans hCB) (hXn'.trans hCB)
  have hFband : ∀ (Zi Z : Matrix Λ Λ ℂ), Band Subtype.val (invRange R m) (B ^ 5 * e) Zi →
      Band Subtype.val R (B ^ 2 * e) Z → ‖Zi‖ ≤ B → ‖τ • Z‖ ≤ B →
      Band Subtype.val (invRange R m + R) (B ^ 8 * e) (1 - Zi * (τ • Z)) := by
    intro Zi Z h h' hn hn' x y hxy
    have hne : x ≠ y := by
      rintro rfl
      rw [QD.Lib.Walk.supDist_self, Nat.cast_zero] at hxy
      linarith
    have a := Band.mul h (hτXb Z h') (Bd.of_norm hn) (Bd.of_norm hn') (mul_nonneg (pow_nonneg hB0 _) he)
      (mul_nonneg (pow_nonneg hB0 _) he) hB0 hB0 hsite x y hxy
    rw [Matrix.sub_apply, Matrix.one_apply_ne hne, zero_sub, norm_neg]
    refine a.trans ?_
    have h1 : B ^ 4 * e ≤ B ^ 7 * e := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by norm_num)) he
    have h2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ B by linarith) (mul_nonneg (pow_nonneg hB0 7) he)
    linear_combination h1 + h2
  have hFR : Band Subtype.val (invRange R m + R) (B ^ 8 * e) F :=
    hFY ▸ hFband _ _ hYW hXband hYiB (hXn.trans hCB)
  have hFR' : Band Subtype.val (invRange R m + R) (B ^ 8 * e) F' :=
    hFY' ▸ hFband _ _ hYW' hXband' (hYi'.trans hCB) (hXn'.trans hCB)
  -- the change of the transform
  set ρg := 1 + 2 * R + invRange R m with hρg
  have hΔT : Near Subtype.val Q (ρg + q) (B ^ 18 * (e + δ ^ 2)) (T' - T) :=
    (near_T (vs := vs) hd.cells hd.cellsBd hd.q0 (mul_nonneg (pow_nonneg hB0 17) hu0) hB0 hd.kappa
      h1.trace h2.trace).mono le_rfl (le_of_eq (by ring))
  have hTband : ∀ (f g : Λ → ℂ), Band Subtype.val q 0 (Tm 𝒬 κ vs f g) := by
    intro f g x y hxy
    have hne : x ≠ y := by
      rintro rfl
      rw [QD.Lib.Walk.supDist_self, Nat.cast_zero] at hxy
      linarith
    rw [Tm, Matrix.add_apply, Matrix.one_apply_ne hne, zero_add, Matrix.smul_apply, Matrix.diagonal_mul,
      norm_smul, norm_mul, norm_le_zero_iff.1 (hd.cells x y hxy), norm_zero, mul_zero, mul_zero]
  have hTB : Bd B T := Bd.of_norm (hTn.trans hCB)
  have hTB' : Bd B T' := Bd.of_norm (hTn'.trans hCB)
  have hΔTb : Bd (2 * B) (T' - T) := (two_mul B).symm ▸ hTB'.sub hTB
  have hu18 : 0 ≤ B ^ 18 * (e + δ ^ 2) := mul_nonneg (pow_nonneg hB0 _) hu0
  have hu37 : 0 ≤ B ^ 37 * (e + δ ^ 2) := mul_nonneg (pow_nonneg hB0 _) hu0
  have hrg : 0 ≤ ρg + q := by linarith
  have habs : 2 * (B ^ 3 * (B ^ 18 * (e + δ ^ 2))) + 2 * (B ^ 10 * e) ≤ B ^ 22 * (e + δ ^ 2) := by
    have h1 : B ^ 10 * e ≤ B ^ 21 * (e + δ ^ 2) :=
      mul_le_mul (pow_le_pow_right₀ hB (by norm_num)) (le_add_of_nonneg_right (sq_nonneg _)) he (pow_nonneg hB0 _)
    have h2 := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ B by linarith) (mul_nonneg (pow_nonneg hB0 21) hu0)
    linear_combination 2 * h1 + h2
  -- first term: `ΔTᵗ 𝓕' T'`
  have a1 := Near.mul_band (Q := Q) hΔT.transpose hFR' hΔTb.transpose hFbd' hu18
    (mul_nonneg (pow_nonneg hB0 8) he) (mul_nonneg zero_le_two hB0) (mul_nonneg zero_le_two (pow_nonneg hB0 2))
    (add_nonneg hW0 hR) hsite
  have a1b := Bd.mul hΔTb.transpose hFbd' (mul_nonneg zero_le_two hB0)
    (mul_nonneg zero_le_two (pow_nonneg hB0 2)) hsite
  have n1 : Near Subtype.val Q (ρg + q + (invRange R m + R)) (B ^ 22 * (e + δ ^ 2)) ((T' - T)ᵀ * F') := by
    refine a1.mono le_rfl ((le_of_eq ?_).trans habs)
    ring
  have a1' := Near.mul_band (Q := Q) n1 (hTband g₁' g₂') a1b hTB' (mul_nonneg (pow_nonneg hB0 _) hu0) le_rfl
    (mul_nonneg hB0 (mul_nonneg (mul_nonneg zero_le_two hB0) (mul_nonneg zero_le_two (pow_nonneg hB0 2)))) hB0 hq hsite
  have t1 : Near Subtype.val Q (quantRange R q m) (B ^ 24 * (e + δ ^ 2)) ((T' - T)ᵀ * F' * T') := by
    refine a1'.mono (by rw [quantRange, hρg]; linarith) (le_of_eq (by ring))
  -- second term: `Tᵗ Δ𝓕 T'`
  have hFFb : Bd (4 * B ^ 2) (F' - F) := (hFbd'.sub hFbd).mono (le_of_eq (by ring))
  have a2 := Near.band_mul (Q := Q) hFF (hTband g₁ g₂).transpose hFFb hTB.transpose hu37 le_rfl
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg hB0 2)) hB0 hq hsite
  have a2b := Bd.mul hTB.transpose hFFb hB0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg hB0 2)) hsite
  have n2 : Near Subtype.val Q (ρF + q) (B ^ 39 * (e + δ ^ 2)) (Tᵀ * (F' - F)) := by
    refine a2.mono le_rfl (le_of_eq (by ring))
  have a2' := Near.mul_band (Q := Q) n2 (hTband g₁' g₂') a2b hTB' (mul_nonneg (pow_nonneg hB0 _) hu0) le_rfl
    (mul_nonneg hB0 (mul_nonneg hB0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg hB0 2)))) hB0 hq hsite
  have t2 : Near Subtype.val Q (quantRange R q m) (B ^ 41 * (e + δ ^ 2)) (Tᵀ * (F' - F) * T') := by
    refine a2'.mono (by rw [quantRange, hρF, hρG]; linarith) (le_of_eq (by ring))
  -- third term: `Tᵗ 𝓕 ΔT`
  have a3 := Near.band_mul (Q := Q) hΔT hFR hΔTb hFbd hu18
    (mul_nonneg (pow_nonneg hB0 8) he) (mul_nonneg zero_le_two hB0) (mul_nonneg zero_le_two (pow_nonneg hB0 2))
    (add_nonneg hW0 hR) hsite
  have a3b := Bd.mul hFbd hΔTb (mul_nonneg zero_le_two (pow_nonneg hB0 2)) (mul_nonneg zero_le_two hB0) hsite
  have n3 : Near Subtype.val Q (ρg + q + (invRange R m + R)) (B ^ 22 * (e + δ ^ 2)) (F * (T' - T)) := by
    refine a3.mono le_rfl ((le_of_eq ?_).trans habs)
    ring
  have a3' := Near.band_mul (Q := Q) n3 (hTband g₁ g₂).transpose a3b hTB.transpose
    (mul_nonneg (pow_nonneg hB0 _) hu0) le_rfl
    (mul_nonneg hB0 (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hB0 2)) (mul_nonneg zero_le_two hB0))) hB0 hq hsite
  have t3 : Near Subtype.val Q (quantRange R q m) (B ^ 24 * (e + δ ^ 2)) (Tᵀ * (F * (T' - T))) := by
    refine a3'.mono (by rw [quantRange, hρg]; linarith) (le_of_eq (by ring))
  have hsum : comparisonC T' F' - comparisonC T F =
      (T' - T)ᵀ * F' * T' + Tᵀ * (F' - F) * T' + Tᵀ * (F * (T' - T)) := by
    rw [comparisonC, comparisonC, Matrix.transpose_sub]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [hsum]
  refine ((t1.add t2).add t3).mono le_rfl ?_
  have h1 : B ^ 24 * (e + δ ^ 2) ≤ B ^ 41 * (e + δ ^ 2) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by norm_num)) hu0
  have h2 := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ B by linarith) (mul_nonneg (pow_nonneg hB0 41) hu0)
  linear_combination 2 * h1 + h2

end QD.M9Locality
