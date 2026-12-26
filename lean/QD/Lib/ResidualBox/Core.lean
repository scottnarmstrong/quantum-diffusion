module

public import QD.Lib.ResidualBox.Box
public import QD.Lib.ResidualBox.RowBound
public import QD.Defs.M3.Columns
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Library: The residual estimates from the supplied bounds (proof of Lemma 7.8)

The row, column and operator bounds of `X_res`, and the box bound, with the powers of `R`, `υ`, `h` of the inputs.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

namespace QD.Lib.ResidualBox

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The normalized Schatten 2-norm is the scaled Hilbert–Schmidt norm. -/
lemma hs_eq_schatten {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (hM : 0 < M) (Y : Matrix m n ℂ) :
    ∑ i, ∑ j, ‖Y i j‖ ^ 2 = M * M3.normSchattenM M 2 Y ^ 2 := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  set hH := Matrix.isHermitian_conjTranspose_mul_self Y with hHdef
  have hT : (∑ k, hH.eigenvalues k : ℝ) = ∑ j, ∑ i, ‖Y i j‖ ^ 2 := by
    have h := hH.trace_eq_sum_eigenvalues
    apply Complex.ofReal_injective
    have e : (∑ k, hH.eigenvalues k : ℝ) = ((Yᴴ * Y).trace).re := by
      rw [h]
      simp
    rw [e]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [Complex.re_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [show star (Y i j) = conj (Y i j) from rfl, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hnn : 0 ≤ ∑ k, hH.eigenvalues k := Finset.sum_nonneg fun k _ =>
    (Matrix.posSemidef_conjTranspose_mul_self Y).eigenvalues_nonneg k
  rw [Finset.sum_comm]
  unfold M3.normSchattenM
  have e2 : ∀ k, hH.eigenvalues k ^ ((2 : ℝ) / 2) = hH.eigenvalues k := fun k => by norm_num
  simp only [e2]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (mul_nonneg (inv_nonneg.2 hMr.le) hnn), hT]
  field_simp

lemma sq_le_of_sqrt_add_le {X Y K : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : √X + √Y ≤ K) : X ≤ K ^ 2 ∧ Y ≤ K ^ 2 := by
  have h1 : √X ≤ K := le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) h
  have h2 : √Y ≤ K := le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)) h
  constructor
  · calc X = √X ^ 2 := (Real.sq_sqrt hX).symm
      _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  · calc Y = √Y ^ 2 := (Real.sq_sqrt hY).symm
      _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2

/-- Both square sums of (7.10) from the form of `QD.M3Trace.Stmt`. -/
lemma trace_sums (𝒮 : Finset (Root Λ)) (e : CubeDirection Λ M → Λ → ℂ) {K : ℝ}
    (hT : ∀ r ∈ 𝒮, ∀ x : Λ, √(∑ r' ∈ 𝒮, ∑ ι ∈ rootDirs r', ‖e ι x‖ ^ 2) +
      √(∑ x' : Λ, ∑ ι ∈ rootDirs r, ‖e ι x'‖ ^ 2) ≤ K) :
    (∀ z, ∑ r ∈ 𝒮, ∑ ι ∈ rootDirs r, ‖e ι z‖ ^ 2 ≤ K ^ 2) ∧
      (∀ r ∈ 𝒮, ∑ z, ∑ ι ∈ rootDirs r, ‖e ι z‖ ^ 2 ≤ K ^ 2) ∧
      (∀ z, ∑ k ∈ 𝒮.sigma rootDirs, ‖e k.2 z‖ ^ 2 ≤ K ^ 2) := by
  have hrow : ∀ z, ∑ r ∈ 𝒮, ∑ ι ∈ rootDirs r, ‖e ι z‖ ^ 2 ≤ K ^ 2 := by
    intro z
    rcases 𝒮.eq_empty_or_nonempty with h0 | ⟨r, hr⟩
    · rw [h0, Finset.sum_empty]
      exact sq_nonneg K
    · exact (sq_le_of_sqrt_add_le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (hT r hr z)).1
  refine ⟨hrow, fun r hr => ?_, fun z => ?_⟩
  · rcases (Finset.univ : Finset Λ).eq_empty_or_nonempty with h0 | ⟨z, -⟩
    · rw [h0, Finset.sum_empty]
      exact sq_nonneg K
    · exact (sq_le_of_sqrt_add_le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (hT r hr z)).2
  · rw [Finset.sum_sigma]
    exact hrow z

/-- `τ h² ≤ 1` for `h = (τ + η)^{-1/2}`. -/
lemma tau_mul_height_sq_le (τ η : ℝ) (hτ : 0 ≤ τ) (hη : 0 ≤ η) : τ * heightLength τ η ^ 2 ≤ 1 := by
  unfold heightLength
  rcases eq_or_lt_of_le (add_nonneg hτ hη) with h0 | hpos
  · have : τ = 0 := by linarith
    rw [this, zero_mul]
    exact zero_le_one
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hpos]
    linarith

/-- (7.30): the operator norm and the row and column sums of `X_res` (proof of Lemma 7.8). -/
lemma residual_core (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (hrow : ∀ x, ∑ y, S x y = 1) (hall : ∀ (𝒮 : Finset (Root Λ)) x y, ∑ r ∈ 𝒮, rootMatrix S r x y ≤ S x y)
    (hM : 0 < M) (s : ℝ) (hs1 : s ≤ 1)
    (h1 : ∀ (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (𝒮 : Finset (Root Λ)),
      M3.residualDrift S s A B 𝒮 = ∑ b ∈ 𝒮, pairRootDrift S s A B b)
    {R υ h CD CT : ℝ} (hR : 1 ≤ R) (hυ0 : 0 < υ) (hυ1 : υ ≤ 1) (hh : 0 ≤ h) (hτh : (1 - s) * h ^ 2 ≤ 1)
    (hCD : 0 ≤ CD) (hCT : 0 ≤ CT) (Pr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop)
    (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hG₁ : Pr G₁) (hG₂ : Pr G₂)
    (hn : ∀ G', Pr G' → ‖G'‖ ≤ R ^ 2 * h ^ 2)
    (hP : ∀ G', Pr G' → ∀ x, ‖siteProj M x * G'‖ ≤ R ^ 2 * h)
    (hQ : ∀ G', Pr G' → ∀ x, ‖G' * siteProj M x‖ ≤ R ^ 2 * h)
    (hW : ∀ G', Pr G' → ∀ (𝒮 : Finset (Root Λ)) x, ‖siteProj M x * M3.resolventDriftOn S s G' 𝒮‖ +
      ‖M3.resolventDriftOn S s G' 𝒮 * siteProj M x‖ ≤ CD * R ^ 200 * υ * h ^ 3)
    (hT : ∀ G', Pr G' → ∀ 𝒮 : Finset (Root Λ), ∀ r ∈ 𝒮, ∀ x : Λ,
      √(∑ r' ∈ 𝒮, ∑ ι ∈ rootDirs r', ‖(cplx S *ᵥ traceCoeff S s G' (direction S ι)) x‖ ^ 2) +
      √(∑ x' : Λ, ∑ ι ∈ rootDirs r, ‖(cplx S *ᵥ traceCoeff S s G' (direction S ι)) x'‖ ^ 2) ≤ CT * R ^ 30 * υ * h)
    (𝒮 : Finset (Root Λ)) (x y : Λ) :
    matOpNorm (M3.residualDrift S s G₁ G₂ 𝒮) + ∑ y', ‖M3.residualDrift S s G₁ G₂ 𝒮 x y'‖ +
      ∑ x', ‖M3.residualDrift S s G₁ G₂ 𝒮 x' y‖ ≤ 3 * (2 * CD + 2 * CT + CT ^ 2) * R ^ 1000 * υ * h ^ 4 := by
  have hτ : 0 ≤ 1 - s := by linarith
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  set K := (2 * CD + 2 * CT + CT ^ 2) * R ^ 1000 * υ * h ^ 4 with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hrows : ∀ A B, Pr A → Pr B → ∀ x, ∑ y, ‖M3.residualDrift S s A B 𝒮 x y‖ ≤ K := by
    intro A B hA hB x
    have hdA := (trace_sums 𝒮 _ (hT A hA 𝒮)).2.2
    have hdB := (trace_sums 𝒮 _ (hT B hB 𝒮)).2.2
    refine (residual_row_le S hS hsymm hrow 𝒮 (hall 𝒮) hM s hτ A B (h1 A B 𝒮) (by positivity) (by positivity)
      (by positivity) (by positivity) (hP A hA) (hQ B hB) (hn A hA) (hn B hB)
      (fun y => le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hW A hA 𝒮 y))
      (fun y => le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hW B hB 𝒮 y)) hdA hdB x).trans ?_
    set t := (1 - s) * h ^ 2 with ht
    have ht0 : 0 ≤ t := by positivity
    have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht0 hτh
    have hυ2 : υ ^ 2 ≤ υ := by nlinarith
    have r1 : R ^ 202 ≤ R ^ 1000 := pow_le_pow_right₀ hR (by norm_num)
    have r2 : R ^ 38 ≤ R ^ 1000 := pow_le_pow_right₀ hR (by norm_num)
    have r3 : R ^ 68 ≤ R ^ 1000 := pow_le_pow_right₀ hR (by norm_num)
    calc _ = 2 * (CD * R ^ 202 * υ * h ^ 4) + 2 * (CT * R ^ 38 * υ * h ^ 4 * t) +
          CT ^ 2 * R ^ 68 * υ ^ 2 * h ^ 4 * t ^ 2 := by rw [ht]; ring
      _ ≤ 2 * (CD * R ^ 1000 * υ * h ^ 4) + 2 * (CT * R ^ 1000 * υ * h ^ 4 * 1) +
          CT ^ 2 * R ^ 1000 * υ * h ^ 4 * 1 := by gcongr
      _ = K := by rw [hKdef]; ring
  have hcol : ∀ y, ∑ x, ‖M3.residualDrift S s G₁ G₂ 𝒮 x y‖ ≤ K := by
    intro y
    have h := hrows G₂ G₁ hG₂ hG₁ y
    rw [← residual_transpose S hsymm s G₁ G₂ 𝒮] at h
    simpa only [Matrix.transpose_apply] using h
  have hop : matOpNorm (M3.residualDrift S s G₁ G₂ 𝒮) ≤ K := by
    rw [matOpNorm_eq]
    exact Lib.Schur.norm_le_of_row_col_sum _ hK0 (hrows G₁ G₂ hG₁ hG₂) hcol
  calc _ ≤ K + K + K := add_le_add (add_le_add hop (hrows G₁ G₂ hG₁ hG₂ x)) (hcol y)
    _ = _ := by rw [hKdef]; ring

lemma sqrt32_mul_sqrt2 : √32 * √2 = 8 := by
  rw [← Real.sqrt_mul (by norm_num), show (32 : ℝ) * 2 = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- (7.31) for one orientation and one set of roots (proof of Lemma 7.8). -/
lemma box_core_at (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (hrow : ∀ x, ∑ y, S x y = 1) (hM : 0 < M) (s : ℝ) (hs1 : s ≤ 1)
    (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (h1 : ∀ 𝒮 : Finset (Root Λ), M3.residualDrift S s G₁ G₂ 𝒮 = ∑ b ∈ 𝒮, pairRootDrift S s G₁ G₂ b)
    {R υ h CD CT bQ : ℝ} (hR : 1 ≤ R) (hυ0 : 0 < υ) (hυ1 : υ ≤ 1) (hh : 0 ≤ h) (hτh : (1 - s) * h ^ 2 ≤ 1)
    (hCD : 0 ≤ CD) (hCT : 0 ≤ CT)
    (hP₁ : ∀ x, ‖siteProj M x * G₁‖ ≤ R ^ 2 * h) (hQ₂ : ∀ x, ‖G₂ * siteProj M x‖ ≤ R ^ 2 * h)
    (hn₂ : ‖G₂‖ ≤ R ^ 2 * h ^ 2)
    (𝒮 : Finset (Root Λ)) (hΥ₁ : ‖M3.upsilonOn S s G₁ 𝒮‖ ≤ CD * R ^ 150 * υ)
    (hΥ₂ : ‖M3.upsilonOn S s G₂ 𝒮‖ ≤ CD * R ^ 150 * υ)
    (hT₁ : ∀ r ∈ 𝒮, ∀ x : Λ,
      √(∑ r' ∈ 𝒮, ∑ ι ∈ rootDirs r', ‖(cplx S *ᵥ traceCoeff S s G₁ (direction S ι)) x‖ ^ 2) +
      √(∑ x' : Λ, ∑ ι ∈ rootDirs r, ‖(cplx S *ᵥ traceCoeff S s G₁ (direction S ι)) x'‖ ^ 2) ≤ CT * R ^ 30 * υ * h)
    (hT₂ : ∀ r ∈ 𝒮, ∀ x : Λ,
      √(∑ r' ∈ 𝒮, ∑ ι ∈ rootDirs r', ‖(cplx S *ᵥ traceCoeff S s G₂ (direction S ι)) x‖ ^ 2) +
      √(∑ x' : Λ, ∑ ι ∈ rootDirs r, ‖(cplx S *ᵥ traceCoeff S s G₂ (direction S ι)) x'‖ ^ 2) ≤ CT * R ^ 30 * υ * h)
    (f : Λ → ℂ)
    (hΦ : ∑ p, ∑ q, ‖(G₁ * orbDiag (M := M) f * G₂) p q‖ ^ 2 ≤ M * (R ^ 2 * h ^ 2 * √bQ) ^ 2) (w : Λ → ℝ)
    (hblk : ∀ y z, ∑ b, ∑ c, ‖(G₁ * orbDiag (M := M) f * G₂) (y, b) (z, c)‖ ^ 2 ≤ (M : ℝ) ^ 2 * (w y * w z))
    (hU : ∑ z, w z ^ 2 ≤ (√2 * h * √bQ) ^ 2) :
    √(M3.euclidNormSq (M3.residualDrift S s G₁ G₂ 𝒮 *ᵥ f)) ≤
      (2 * CD + 16 * CT + CT ^ 2) * R ^ 154 * υ * h ^ 3 * √bQ := by
  have hτ : 0 ≤ 1 - s := by linarith
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hsq : 0 ≤ √bQ := Real.sqrt_nonneg _
  obtain ⟨hr₁, hc₁, -⟩ := trace_sums 𝒮 _ hT₁
  obtain ⟨hr₂, hc₂, -⟩ := trace_sums 𝒮 _ hT₂
  refine sqrt_euclidNormSq_le_of_dot _ (by positivity) fun u => ?_
  refine (residual_box_dot_le S hS hsymm hrow 𝒮 hM s hτ G₁ G₂ (h1 𝒮) f (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) hP₁ hQ₂ hn₂ hΥ₁ hΥ₂ hΦ w hblk hU
    hr₁ hc₁ hr₂ hc₂ u).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  set t := (1 - s) * h ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht0 hτh
  have hυ2 : υ ^ 2 ≤ υ := by nlinarith
  have r2 : R ^ 34 ≤ R ^ 154 := pow_le_pow_right₀ hR (by norm_num)
  have r3 : R ^ 66 ≤ R ^ 154 := pow_le_pow_right₀ hR (by norm_num)
  calc _ = 2 * (CD * R ^ 154 * υ * h ^ 3 * √bQ) + 2 * (√32 * √2) * (CT * R ^ 34 * υ * h ^ 3 * √bQ * t) +
        CT ^ 2 * R ^ 66 * υ ^ 2 * h ^ 3 * √bQ * t ^ 2 := by rw [ht]; ring
    _ = 2 * (CD * R ^ 154 * υ * h ^ 3 * √bQ) + 2 * 8 * (CT * R ^ 34 * υ * h ^ 3 * √bQ * t) +
        CT ^ 2 * R ^ 66 * υ ^ 2 * h ^ 3 * √bQ * t ^ 2 := by rw [sqrt32_mul_sqrt2]
    _ ≤ 2 * (CD * R ^ 154 * υ * h ^ 3 * √bQ) + 2 * 8 * (CT * R ^ 154 * υ * h ^ 3 * √bQ * 1) +
        CT ^ 2 * R ^ 154 * υ * h ^ 3 * √bQ * 1 := by gcongr
    _ = _ := by ring

/-- (7.31) for one orientation (proof of Lemma 7.8). -/
lemma box_core (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (hrow : ∀ x, ∑ y, S x y = 1) (hM : 0 < M) (s : ℝ) (hs1 : s ≤ 1)
    (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (h1 : ∀ 𝒮 : Finset (Root Λ), M3.residualDrift S s G₁ G₂ 𝒮 = ∑ b ∈ 𝒮, pairRootDrift S s G₁ G₂ b)
    {R υ h CD CT bQ : ℝ} (hR : 1 ≤ R) (hυ0 : 0 < υ) (hυ1 : υ ≤ 1) (hh : 0 ≤ h) (hτh : (1 - s) * h ^ 2 ≤ 1)
    (hCD : 0 ≤ CD) (hCT : 0 ≤ CT)
    (hP₁ : ∀ x, ‖siteProj M x * G₁‖ ≤ R ^ 2 * h) (hQ₂ : ∀ x, ‖G₂ * siteProj M x‖ ≤ R ^ 2 * h)
    (hn₂ : ‖G₂‖ ≤ R ^ 2 * h ^ 2)
    (hΥ₁ : ∀ 𝒮 : Finset (Root Λ), ‖M3.upsilonOn S s G₁ 𝒮‖ ≤ CD * R ^ 150 * υ)
    (hΥ₂ : ∀ 𝒮 : Finset (Root Λ), ‖M3.upsilonOn S s G₂ 𝒮‖ ≤ CD * R ^ 150 * υ)
    (hT₁ : ∀ 𝒮 : Finset (Root Λ), ∀ r ∈ 𝒮, ∀ x : Λ,
      √(∑ r' ∈ 𝒮, ∑ ι ∈ rootDirs r', ‖(cplx S *ᵥ traceCoeff S s G₁ (direction S ι)) x‖ ^ 2) +
      √(∑ x' : Λ, ∑ ι ∈ rootDirs r, ‖(cplx S *ᵥ traceCoeff S s G₁ (direction S ι)) x'‖ ^ 2) ≤ CT * R ^ 30 * υ * h)
    (hT₂ : ∀ 𝒮 : Finset (Root Λ), ∀ r ∈ 𝒮, ∀ x : Λ,
      √(∑ r' ∈ 𝒮, ∑ ι ∈ rootDirs r', ‖(cplx S *ᵥ traceCoeff S s G₂ (direction S ι)) x‖ ^ 2) +
      √(∑ x' : Λ, ∑ ι ∈ rootDirs r, ‖(cplx S *ᵥ traceCoeff S s G₂ (direction S ι)) x'‖ ^ 2) ≤ CT * R ^ 30 * υ * h)
    (f : Λ → ℂ)
    (hΦ : ∑ p, ∑ q, ‖(G₁ * orbDiag (M := M) f * G₂) p q‖ ^ 2 ≤ M * (R ^ 2 * h ^ 2 * √bQ) ^ 2) (w : Λ → ℝ)
    (hblk : ∀ y z, ∑ b, ∑ c, ‖(G₁ * orbDiag (M := M) f * G₂) (y, b) (z, c)‖ ^ 2 ≤ (M : ℝ) ^ 2 * (w y * w z))
    (hU : ∑ z, w z ^ 2 ≤ (√2 * h * √bQ) ^ 2) (𝒮 : Finset (Root Λ)) :
    √(M3.euclidNormSq (M3.residualDrift S s G₁ G₂ 𝒮 *ᵥ f)) ≤
      (2 * CD + 16 * CT + CT ^ 2) * R ^ 154 * υ * h ^ 3 * √bQ :=
  box_core_at S hS hsymm hrow hM s hs1 G₁ G₂ h1 hR hυ0 hυ1 hh hτh hCD hCT hP₁ hQ₂ hn₂ 𝒮 (hΥ₁ 𝒮) (hΥ₂ 𝒮)
    (hT₁ 𝒮) (hT₂ 𝒮) f hΦ w hblk hU

end QD.Lib.ResidualBox
