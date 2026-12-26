module

public import QD.Lib.ResidualBox.Frame
public import QD.Lib.ModDirection

/-!
# Library: The box estimate of the residual drift (proof of Lemma 7.8, Steps 1-3)

Testing `X_res f` against a site vector `u`, each term becomes a normalized trace `M⁻¹ Tr(X Y)` with `X` built from `u` and the
resolvents and `Y` from `Φ(f) = G₁ diag(f) G₂`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Lib.ResidualBox

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma tr_bound (hM : 0 < M) (X Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : ∑ p, ∑ q, ‖X p q‖ ^ 2 ≤ M * x ^ 2) (hY : ∑ p, ∑ q, ‖Y p q‖ ^ 2 ≤ M * y ^ 2) :
    ‖(M : ℂ)⁻¹ * (X * Y).trace‖ ≤ x * y := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (norm_trace_mul_le X Y) (inv_nonneg.2 (Nat.cast_nonneg M))).trans
    (inv_sqrt_mul_sqrt_le (Nat.cast_pos.2 hM) hx hy hX hY)

lemma dot_sum_twoRes {κ : Type*} (u f : Λ → ℂ) (I : Finset κ) (A B : κ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    u ⬝ᵥ ((∑ k ∈ I, twoRes (A k) (B k)) *ᵥ f) =
      (M : ℂ)⁻¹ * (∑ k ∈ I, orbDiag u * A k * orbDiag f * B k).trace := by
  rw [Matrix.sum_mulVec, dotProduct_sum, Matrix.trace_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => dot_twoRes_mulVec u f (A k) (B k)

/-- The cyclic form of a cross term: `Tr(D_u G₁ P G₁ D_f G₂ Q G₂) = Tr((G₂ D_u G₁)(P Φ Q))`. -/
lemma trace_cross (Du Df G₁ G₂ P Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    (Du * (G₁ * P * G₁) * Df * (G₂ * Q * G₂)).trace = ((G₂ * Du * G₁) * (P * (G₁ * Df * G₂) * Q)).trace := by
  calc (Du * (G₁ * P * G₁) * Df * (G₂ * Q * G₂)).trace = ((Du * G₁ * P * G₁ * Df * G₂ * Q) * G₂).trace := by
        simp only [Matrix.mul_assoc]
    _ = (G₂ * (Du * G₁ * P * G₁ * Df * G₂ * Q)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The squared Hilbert–Schmidt norm of `∑_k diag(d₁ k) Φ diag(d₂ k)`. -/
lemma hs_diag_sandwich {κ : Type*} (I : Finset κ) (d₁ d₂ : κ → Λ → ℂ) (Φ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    {B : ℝ} (hB : 0 ≤ B) (h₁ : ∀ z, ∑ k ∈ I, ‖d₁ k z‖ ^ 2 ≤ B ^ 2) (h₂ : ∀ z, ∑ k ∈ I, ‖d₂ k z‖ ^ 2 ≤ B ^ 2) :
    ∑ p, ∑ q, ‖(∑ k ∈ I, orbDiag (M := M) (d₁ k) * Φ * orbDiag (d₂ k) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p q‖ ^ 2 ≤
      (B ^ 2) ^ 2 * ∑ p, ∑ q, ‖Φ p q‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  have e : (∑ k ∈ I, orbDiag (M := M) (d₁ k) * Φ * orbDiag (d₂ k) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p q =
      (∑ k ∈ I, d₁ k p.1 * d₂ k q.1) * Φ p q := by
    rw [Matrix.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [orbDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  have hc : ‖∑ k ∈ I, d₁ k p.1 * d₂ k q.1‖ ≤ B ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    calc √(∑ k ∈ I, ‖d₁ k p.1‖ ^ 2) * √(∑ k ∈ I, ‖d₂ k q.1‖ ^ 2) ≤ √(B ^ 2) * √(B ^ 2) := by
          gcongr
          · exact h₁ _
          · exact h₂ _
      _ = B ^ 2 := by rw [Real.sqrt_sq hB, sq]
  rw [e, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc 2) (sq_nonneg _)

/-- The adjoint of `∑ diag(d k) Φ V_k`. -/
lemma conjTranspose_diag_dir {κ : Type*} (S : Matrix Λ Λ ℝ) (I : Finset κ) (d : κ → Λ → ℂ)
    (ι : κ → CubeDirection Λ M) (Φ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    (∑ k ∈ I, orbDiag (M := M) (d k) * Φ * direction S (ι k))ᴴ =
      ∑ k ∈ I, direction S (ι k) * Φᴴ * orbDiag (M := M) (star (d k)) := by
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (Lib.Direction.isHermitian_direction S (ι k)).eq,
    ← Lib.orbDiag_star, Matrix.mul_assoc]

lemma dot_split (u f : Λ → ℂ) (T₁ T₂ A B C : Matrix Λ Λ ℂ) (τ : ℂ) :
    u ⬝ᵥ ((T₁ + T₂ + (-(τ • A) - τ • B + τ ^ 2 • C)) *ᵥ f) =
      u ⬝ᵥ (T₁ *ᵥ f) + u ⬝ᵥ (T₂ *ᵥ f) + (-(τ * u ⬝ᵥ (A *ᵥ f)) - τ * u ⬝ᵥ (B *ᵥ f) + τ ^ 2 * u ⬝ᵥ (C *ᵥ f)) := by
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_neg, dotProduct_smul, smul_eq_mul]

lemma norm_split (t₁ t₂ a b c τ : ℂ) :
    ‖t₁ + t₂ + (-(τ * a) - τ * b + τ ^ 2 * c)‖ ≤ ‖t₁‖ + ‖t₂‖ + (‖τ‖ * ‖a‖ + ‖τ‖ * ‖b‖ + ‖τ‖ ^ 2 * ‖c‖) := by
  have h1 := norm_add_le (t₁ + t₂) (-(τ * a) - τ * b + τ ^ 2 * c)
  have h2 := norm_add_le t₁ t₂
  have h3 := norm_add_le (-(τ * a) - τ * b) (τ ^ 2 * c)
  have h4 := norm_sub_le (-(τ * a)) (τ * b)
  rw [norm_neg, norm_mul] at h4
  rw [norm_mul, norm_pow] at h3
  rw [norm_mul] at h4
  linarith

/-- A cross term as a trace against `G₂ D_u G₁` (proof of Lemma 7.8). -/
lemma dot_cross (hM : 0 < M) {κ : Type*} (u f : Λ → ℂ) (I : Finset κ) (P Q : κ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : ∑ p, ∑ q, ‖(G₂ * orbDiag (M := M) u * G₁) p q‖ ^ 2 ≤ M * x ^ 2)
    (hY : ∑ p, ∑ q, ‖(∑ k ∈ I, P k * (G₁ * orbDiag f * G₂) * Q k : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p q‖ ^ 2 ≤
      M * y ^ 2) :
    ‖u ⬝ᵥ ((∑ k ∈ I, twoRes (G₁ * P k * G₁) (G₂ * Q k * G₂)) *ᵥ f)‖ ≤ x * y := by
  rw [dot_sum_twoRes]
  have e : (∑ k ∈ I, orbDiag u * (G₁ * P k * G₁) * orbDiag f * (G₂ * Q k * G₂)).trace =
      ((G₂ * orbDiag u * G₁) * ∑ k ∈ I, P k * (G₁ * orbDiag f * G₂) * Q k).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun k _ => trace_cross _ _ _ _ _ _
  rw [e]
  exact tr_bound hM _ _ hx hy hX hY

/-- The box estimate of `X_res f` tested against a site vector `u` (proof of Lemma 7.8). -/
lemma residual_box_dot_le (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (hrow : ∀ x, ∑ y, S x y = 1) (𝒮 : Finset (Root Λ)) (hM : 0 < M) (s : ℝ) (hτ : 0 ≤ 1 - s)
    (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (h1 : M3.residualDrift S s G₁ G₂ 𝒮 = ∑ b ∈ 𝒮, pairRootDrift S s G₁ G₂ b) (f : Λ → ℂ)
    {a g υ' φ B U : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (hυ : 0 ≤ υ') (hφ : 0 ≤ φ) (hB : 0 ≤ B) (hU0 : 0 ≤ U)
    (hP₁ : ∀ y, ‖siteProj M y * G₁‖ ≤ a) (hQ₂ : ∀ y, ‖G₂ * siteProj M y‖ ≤ a) (hn₂ : ‖G₂‖ ≤ g)
    (hΥ₁ : ‖M3.upsilonOn S s G₁ 𝒮‖ ≤ υ') (hΥ₂ : ‖M3.upsilonOn S s G₂ 𝒮‖ ≤ υ')
    (hΦ : ∑ p, ∑ q, ‖(G₁ * orbDiag (M := M) f * G₂) p q‖ ^ 2 ≤ M * φ ^ 2) (w : Λ → ℝ)
    (hblk : ∀ y z, ∑ b, ∑ c, ‖(G₁ * orbDiag (M := M) f * G₂) (y, b) (z, c)‖ ^ 2 ≤ (M : ℝ) ^ 2 * (w y * w z))
    (hU : ∑ z, w z ^ 2 ≤ U ^ 2)
    (hr₁ : ∀ z, ∑ r ∈ 𝒮, ∑ ι ∈ rootDirs r, ‖(cplx S *ᵥ traceCoeff S s G₁ (direction S ι)) z‖ ^ 2 ≤ B ^ 2)
    (hc₁ : ∀ r ∈ 𝒮, ∑ z, ∑ ι ∈ rootDirs r, ‖(cplx S *ᵥ traceCoeff S s G₁ (direction S ι)) z‖ ^ 2 ≤ B ^ 2)
    (hr₂ : ∀ z, ∑ r ∈ 𝒮, ∑ ι ∈ rootDirs r, ‖(cplx S *ᵥ traceCoeff S s G₂ (direction S ι)) z‖ ^ 2 ≤ B ^ 2)
    (hc₂ : ∀ r ∈ 𝒮, ∑ z, ∑ ι ∈ rootDirs r, ‖(cplx S *ᵥ traceCoeff S s G₂ (direction S ι)) z‖ ^ 2 ≤ B ^ 2)
    (u : Λ → ℂ) :
    ‖u ⬝ᵥ (M3.residualDrift S s G₁ G₂ 𝒮 *ᵥ f)‖ ≤
      (2 * (φ * υ' * a) + 2 * (1 - s) * (g * a * (√32 * B * U)) + (1 - s) ^ 2 * (g * a * (B ^ 2 * φ))) *
        √(M3.euclidNormSq u) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  set nu := √(M3.euclidNormSq u) with hnu
  have hnu0 : 0 ≤ nu := Real.sqrt_nonneg _
  have hu2 : ∑ x, ‖u x‖ ^ 2 = nu ^ 2 := by
    rw [hnu, Real.sq_sqrt (by simp only [M3.euclidNormSq]; positivity)]
    rfl
  set Du : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbDiag u with hDu
  set Df : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbDiag f with hDf
  set Φ := G₁ * Df * G₂ with hΦdef
  set e₁ : CubeDirection Λ M → Λ → ℂ := fun ι => cplx S *ᵥ traceCoeff S s G₁ (direction S ι) with he₁
  set e₂ : CubeDirection Λ M → Λ → ℂ := fun ι => cplx S *ᵥ traceCoeff S s G₂ (direction S ι) with he₂
  set τ : ℂ := ((1 - s : ℝ) : ℂ) with hτc
  set I := 𝒮.sigma (rootDirs (M := M)) with hI
  have hnτ : ‖τ‖ = 1 - s := by rw [hτc, Complex.norm_real, Real.norm_of_nonneg hτ]
  have hsDuG : ∑ p, ∑ q, ‖(Du * G₁) p q‖ ^ 2 ≤ M * (a * nu) ^ 2 := by
    have h := hs_orbDiag_mul_le u G₁ hP₁
    rw [hu2] at h
    calc _ ≤ M * a ^ 2 * nu ^ 2 := h
      _ = M * (a * nu) ^ 2 := by ring
  have hsGDu : ∑ p, ∑ q, ‖(G₂ * Du) p q‖ ^ 2 ≤ M * (a * nu) ^ 2 := by
    have h := hs_mul_orbDiag_le u G₂ hQ₂
    rw [hu2] at h
    calc _ ≤ M * a ^ 2 * nu ^ 2 := h
      _ = M * (a * nu) ^ 2 := by ring
  have hsX : ∑ p, ∑ q, ‖(G₂ * Du * G₁) p q‖ ^ 2 ≤ M * (g * a * nu) ^ 2 := by
    rw [Matrix.mul_assoc]
    calc _ ≤ ‖G₂‖ ^ 2 * ∑ p, ∑ q, ‖(Du * G₁) p q‖ ^ 2 := hs_mul_left_le _ _
      _ ≤ g ^ 2 * (M * (a * nu) ^ 2) := by gcongr
      _ = M * (g * a * nu) ^ 2 := by ring
  have hsplit : ∑ k ∈ I, (-(τ • twoRes (G₁ * direction S k.2 * G₁) (G₂ * diagF S s G₂ k.2 * G₂)) -
        τ • twoRes (G₁ * diagF S s G₁ k.2 * G₁) (G₂ * direction S k.2 * G₂) +
        τ ^ 2 • twoRes (G₁ * diagF S s G₁ k.2 * G₁) (G₂ * diagF S s G₂ k.2 * G₂)) =
      -(τ • ∑ k ∈ I, twoRes (G₁ * direction S k.2 * G₁) (G₂ * orbDiag (e₂ k.2) * G₂)) -
        τ • ∑ k ∈ I, twoRes (G₁ * orbDiag (e₁ k.2) * G₁) (G₂ * direction S k.2 * G₂) +
        τ ^ 2 • ∑ k ∈ I, twoRes (G₁ * orbDiag (e₁ k.2) * G₁) (G₂ * orbDiag (e₂ k.2) * G₂) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.smul_sum]
    rfl
  rw [residual_eq S s G₁ G₂ 𝒮 h1, hsplit, dot_split]
  -- the single drifts
  have ht₁ : ‖u ⬝ᵥ (twoRes (M3.resolventDriftOn S s G₁ 𝒮) G₂ *ᵥ f)‖ ≤ φ * (υ' * (a * nu)) := by
    rw [dot_twoRes_mulVec]
    have e : (orbDiag u * M3.resolventDriftOn S s G₁ 𝒮 * orbDiag f * G₂).trace =
        (Φ * (Du * G₁ * M3.upsilonOn S s G₁ 𝒮)).trace := by
      calc (orbDiag u * M3.resolventDriftOn S s G₁ 𝒮 * orbDiag f * G₂).trace =
          ((Du * G₁ * M3.upsilonOn S s G₁ 𝒮) * Φ).trace := by
            simp only [M3.resolventDriftOn, hΦdef, hDu, hDf, Matrix.mul_assoc]
        _ = _ := Matrix.trace_mul_comm _ _
    rw [e]
    refine tr_bound hM _ _ hφ (by positivity) hΦ ?_
    calc _ ≤ ‖M3.upsilonOn S s G₁ 𝒮‖ ^ 2 * ∑ p, ∑ q, ‖(Du * G₁) p q‖ ^ 2 := hs_mul_right_le _ _
      _ ≤ υ' ^ 2 * (M * (a * nu) ^ 2) := by gcongr
      _ = M * (υ' * (a * nu)) ^ 2 := by ring
  have ht₂ : ‖u ⬝ᵥ (twoRes G₁ (M3.resolventDriftOn S s G₂ 𝒮) *ᵥ f)‖ ≤ φ * (υ' * (a * nu)) := by
    rw [dot_twoRes_mulVec]
    have e : (orbDiag u * G₁ * orbDiag f * M3.resolventDriftOn S s G₂ 𝒮).trace =
        (Φ * (M3.upsilonOn S s G₂ 𝒮 * (G₂ * Du))).trace := by
      calc (orbDiag u * G₁ * orbDiag f * M3.resolventDriftOn S s G₂ 𝒮).trace =
          (Du * (Φ * M3.upsilonOn S s G₂ 𝒮 * G₂)).trace := by
            simp only [M3.resolventDriftOn, hΦdef, hDu, hDf, Matrix.mul_assoc]
        _ = ((Φ * M3.upsilonOn S s G₂ 𝒮 * G₂) * Du).trace := Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [e]
    refine tr_bound hM _ _ hφ (by positivity) hΦ ?_
    calc _ ≤ ‖M3.upsilonOn S s G₂ 𝒮‖ ^ 2 * ∑ p, ∑ q, ‖(G₂ * Du) p q‖ ^ 2 := hs_mul_left_le _ _
      _ ≤ υ' ^ 2 * (M * (a * nu) ^ 2) := by gcongr
      _ = M * (υ' * (a * nu)) ^ 2 := by ring
  have hsX' : ∀ y : ℝ, 0 ≤ y → ∀ (I' : Finset (Σ _ : Root Λ, CubeDirection Λ M))
      (P Q : (Σ _ : Root Λ, CubeDirection Λ M) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      ∑ p, ∑ q, ‖(∑ k ∈ I', P k * Φ * Q k : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p q‖ ^ 2 ≤ M * y ^ 2 →
      ‖u ⬝ᵥ ((∑ k ∈ I', twoRes (G₁ * P k * G₁) (G₂ * Q k * G₂)) *ᵥ f)‖ ≤ g * a * nu * y :=
    fun y hy I' P Q hY => dot_cross hM u f I' P Q G₁ G₂ (by positivity) hy hsX hY
  have hσ : ∀ (F : (Σ _ : Root Λ, CubeDirection Λ M) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      ∑ k ∈ I, F k = ∑ r ∈ 𝒮, ∑ ι ∈ rootDirs r, F ⟨r, ι⟩ := fun F => Finset.sum_sigma _ _ _
  have hσr : ∀ (d : CubeDirection Λ M → Λ → ℂ) (z : Λ),
      ∑ k ∈ I, ‖d k.2 z‖ ^ 2 = ∑ r ∈ 𝒮, ∑ ι ∈ rootDirs r, ‖d ι z‖ ^ 2 := fun d z => Finset.sum_sigma _ _ _
  have hfr : (32 : ℝ) * M * B ^ 2 * ∑ z, w z ^ 2 ≤ M * (√32 * B * U) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    have := mul_le_mul_of_nonneg_left hU (by positivity : (0 : ℝ) ≤ 32 * M * B ^ 2)
    linarith
  -- the first cross term: `∑ V_k Φ D_k`
  have hA : ‖u ⬝ᵥ ((∑ k ∈ I, twoRes (G₁ * direction S k.2 * G₁) (G₂ * orbDiag (e₂ k.2) * G₂)) *ᵥ f)‖ ≤
      g * a * nu * (√32 * B * U) := by
    refine hsX' _ (by positivity) I _ _ ?_
    rw [hσ]
    exact (frame_hs S hS hsymm hrow 𝒮 hM Φ w hblk e₂ hr₂ hc₂).trans hfr
  -- the second cross term: `∑ D_k Φ V_k`, through its adjoint
  have hB' : ‖u ⬝ᵥ ((∑ k ∈ I, twoRes (G₁ * orbDiag (e₁ k.2) * G₁) (G₂ * direction S k.2 * G₂)) *ᵥ f)‖ ≤
      g * a * nu * (√32 * B * U) := by
    refine hsX' _ (by positivity) I _ _ ?_
    rw [← hs_conjTranspose, conjTranspose_diag_dir S I (fun k => e₁ k.2) (fun k => k.2) Φ, hσ]
    have hblk' : ∀ y z, ∑ b, ∑ c, ‖Φᴴ (y, b) (z, c)‖ ^ 2 ≤ (M : ℝ) ^ 2 * (w y * w z) := by
      intro y z
      simp only [Matrix.conjTranspose_apply, norm_star]
      rw [Finset.sum_comm, mul_comm (w y)]
      exact hblk z y
    have hr' : ∀ z, ∑ r ∈ 𝒮, ∑ ι ∈ rootDirs r, ‖(star (e₁ ι)) z‖ ^ 2 ≤ B ^ 2 := by
      simpa only [Pi.star_apply, norm_star] using hr₁
    have hc' : ∀ r ∈ 𝒮, ∑ z, ∑ ι ∈ rootDirs r, ‖(star (e₁ ι)) z‖ ^ 2 ≤ B ^ 2 := by
      simpa only [Pi.star_apply, norm_star] using hc₁
    exact (frame_hs S hS hsymm hrow 𝒮 hM Φᴴ w hblk' (fun ι => star (e₁ ι)) hr' hc').trans hfr
  -- the doubly modified term
  have hC' : ‖u ⬝ᵥ ((∑ k ∈ I, twoRes (G₁ * orbDiag (e₁ k.2) * G₁) (G₂ * orbDiag (e₂ k.2) * G₂)) *ᵥ f)‖ ≤
      g * a * nu * (B ^ 2 * φ) := by
    refine hsX' _ (by positivity) I _ _ ?_
    have h := hs_diag_sandwich I (fun k => e₁ k.2) (fun k => e₂ k.2) Φ hB
      (fun z => (hσr e₁ z).trans_le (hr₁ z)) (fun z => (hσr e₂ z).trans_le (hr₂ z))
    calc _ ≤ (B ^ 2) ^ 2 * ∑ p, ∑ q, ‖Φ p q‖ ^ 2 := h
      _ ≤ (B ^ 2) ^ 2 * (M * φ ^ 2) := by gcongr
      _ = M * (B ^ 2 * φ) ^ 2 := by ring
  refine (norm_split _ _ _ _ _ τ).trans ?_
  rw [hnτ]
  have hτ2 : 0 ≤ (1 - s) ^ 2 := sq_nonneg _
  have k1 := mul_le_mul_of_nonneg_left hA hτ
  have k2 := mul_le_mul_of_nonneg_left hB' hτ
  have k3 := mul_le_mul_of_nonneg_left hC' hτ2
  calc _ ≤ φ * (υ' * (a * nu)) + φ * (υ' * (a * nu)) + ((1 - s) * (g * a * nu * (√32 * B * U)) +
        (1 - s) * (g * a * nu * (√32 * B * U)) + (1 - s) ^ 2 * (g * a * nu * (B ^ 2 * φ))) := by
        gcongr
    _ = _ := by ring

end QD.Lib.ResidualBox
