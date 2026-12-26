module

public import QD.Lib.M9FullCore.AgrT
public import QD.Lib.M9FullCore.Series
public import QD.Lib.FormChange
public import QD.Lib.BranchRegularity.Limit
public import QD.Lib.RefInverse
public import QD.Statements.M8.PolyinverseClaim

/-!
# Lemma 14.20: the banded reference form `𝒰` (Step 3)

"truncate … `τ((1+τ)Id - S)⁻¹` at `J²` by (14.32). For the bounded inverses in
(3.1) … use the polynomials of degree `O_N(log n)` … Thus `𝒞, 𝓕` and the expression for `𝒰` agree there". With
`B₀ = (1 + τ) - S`, `R₀ = τB₀⁻¹` and `Z = R₀(P - 1)`, `1 - S + τP = B₀(1 + Z)`, so `τ(1 - S + τP)⁻¹ = (1 + Z)⁻¹R₀`
(`tau_inv_eq`). The banded form `formUL` replaces `R₀` by the partial sum `resL` of its series in `S` (range `L`) and
`(1 + Z)⁻¹` by the polynomial inverse of `PolyinverseClaim` (`exists_formUL`); it agrees on a cube and a subcube near a
site
when `P` does (`agr_formUL`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

open QD.Lib.Approx

variable {Λ Λ₂ : Finset (Fin 3 → ℤ)}

/-- The partial sum of the series of `τ((1 + τ) - S)⁻¹`, of range `L`. -/
noncomputable def resL (Sc : Matrix Λ Λ ℂ) (τ : ℝ) (L : ℕ) : Matrix Λ Λ ℂ :=
  (τ : ℂ) • serS ((1 + τ : ℝ) : ℂ) 1 Sc L

/-- The banded reference form `P - P P_m(1 + R_L(P - 1)) R_L P`. -/
noncomputable def formUL (Sc : Matrix Λ Λ ℂ) (τ : ℝ) (β : ℂ) (m L : ℕ) (P : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  P - P * (QD.polyInverse β m (1 + resL Sc τ L * (P - 1)) * resL Sc τ L) * P

/-- `τ((1 + τ) - S)⁻¹`. -/
noncomputable def resK (Sc : Matrix Λ Λ ℂ) (τ : ℝ) : Matrix Λ Λ ℂ :=
  (τ : ℂ) • ((((1 + τ : ℝ) : ℂ)) • (1 : Matrix Λ Λ ℂ) - (1 : ℂ) • Sc)⁻¹

lemma resK_facts {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {τ : ℝ} (hτ : 0 < τ) (L : ℕ) :
    IsUnit ((((1 + τ : ℝ) : ℂ)) • (1 : Matrix Λ Λ ℂ) - (1 : ℂ) • cplx S) ∧ ‖resK (cplx S) τ‖ ≤ 1 ∧
      ‖resK (cplx S) τ - resL (cplx S) τ L‖ ≤ τ * ((1 / (1 + τ)) ^ L / τ) := by
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have ha : ‖((1 + τ : ℝ) : ℂ)‖ = 1 + τ := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h1S : ‖(1 : ℂ) • cplx S‖ ≤ 1 := by rwa [one_smul]
  obtain ⟨hu, hn⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le (a := ((1 + τ : ℝ) : ℂ)) h1S (by rw [ha]; linarith)
  rw [ha, add_sub_cancel_left] at hn
  obtain ⟨-, hser⟩ := norm_inv_sub_serS_le (a := ((1 + τ : ℝ) : ℂ)) (c := 1) hS (by rw [ha, norm_one]; linarith) L
  rw [ha, norm_one, add_sub_cancel_left] at hser
  refine ⟨hu, ?_, ?_⟩
  · rw [resK, norm_smul, hτn]
    calc τ * _ ≤ τ * τ⁻¹ := mul_le_mul_of_nonneg_left hn hτ.le
      _ = 1 := mul_inv_cancel₀ hτ.ne'
  · rw [resK, resL, ← smul_sub, norm_smul, hτn]
    exact mul_le_mul_of_nonneg_left hser hτ.le

/-- `τ(1 - S + τP)⁻¹ = (1 + R₀(P - 1))⁻¹R₀`. -/
lemma tau_inv_eq {Sc P : Matrix Λ Λ ℂ} {τ : ℝ}
    (hB : IsUnit ((((1 + τ : ℝ) : ℂ)) • (1 : Matrix Λ Λ ℂ) - (1 : ℂ) • Sc)) :
    (τ : ℂ) • (1 - Sc + (τ : ℂ) • P)⁻¹ = (1 + resK Sc τ * (P - 1))⁻¹ * resK Sc τ := by
  set B := (((1 + τ : ℝ) : ℂ)) • (1 : Matrix Λ Λ ℂ) - (1 : ℂ) • Sc with hBdef
  have hBd := (Matrix.isUnit_iff_isUnit_det _).1 hB
  have e : 1 - Sc + (τ : ℂ) • P = B * (1 + resK Sc τ * (P - 1)) := by
    rw [resK, ← hBdef, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hBd, Matrix.one_mul, hBdef]
    push_cast
    module
  rw [e, Matrix.mul_inv_rev, resK, ← hBdef, Matrix.mul_smul]

lemma norm_inv_one_add_le {Z : Matrix Λ Λ ℂ} (hZ : ‖Z‖ ≤ 1 / 2) : IsUnit (1 + Z) ∧ ‖(1 + Z)⁻¹‖ ≤ 2 := by
  have h := QD.Lib.RefInverse.isUnit_and_norm_inv_le_of_near (A := 1 + Z) (B := 1) (Bi := 1) (b := 1) (e := 1 / 2)
    (Matrix.one_mul 1) norm_one_le (by rwa [sub_add_cancel_left, norm_neg]) (by norm_num)
  exact ⟨h.1, by linarith [h.2]⟩

/-- **The error of the banded form.** -/
theorem norm_formU_sub_formUL_le {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {τ : ℝ} (hτ : 0 < τ) {P : Matrix Λ Λ ℂ}
    (β : ℂ) (m L : ℕ) {ep δ : ℝ}
    (hpoly : ‖(1 + resK (cplx S) τ * (P - 1))⁻¹ - QD.polyInverse β m (1 + resL (cplx S) τ L * (P - 1))‖ ≤ ep)
    (hδ : ‖resK (cplx S) τ - resL (cplx S) τ L‖ ≤ δ) (hP : ‖P - 1‖ ≤ 1 / 2) :
    ‖generalMinForm S τ P - formUL (cplx S) τ β m L P‖ ≤ ‖P‖ * (ep + (2 + ep) * δ) * ‖P‖ := by
  obtain ⟨hB, hR, -⟩ := resK_facts hS hτ L
  have hZ : ‖resK (cplx S) τ * (P - 1)‖ ≤ 1 / 2 :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (resK (cplx S) τ), norm_nonneg (P - 1)])
  have hYi := (norm_inv_one_add_le hZ).2
  have hPm : ‖QD.polyInverse β m (1 + resL (cplx S) τ L * (P - 1))‖ ≤ 2 + ep := by
    have := norm_le_norm_add_norm_sub' (QD.polyInverse β m (1 + resL (cplx S) τ L * (P - 1)))
      (1 + resK (cplx S) τ * (P - 1))⁻¹
    rw [norm_sub_rev] at this
    linarith
  have hW : ‖(1 + resK (cplx S) τ * (P - 1))⁻¹ * resK (cplx S) τ -
      QD.polyInverse β m (1 + resL (cplx S) τ L * (P - 1)) * resL (cplx S) τ L‖ ≤ ep + (2 + ep) * δ := by
    have h := QD.Lib.FormChange.norm_product_change_le hPm hR hpoly hδ
    linarith
  have e : formUL (cplx S) τ β m L P - generalMinForm S τ P =
      P * ((1 + resK (cplx S) τ * (P - 1))⁻¹ * resK (cplx S) τ -
        QD.polyInverse β m (1 + resL (cplx S) τ L * (P - 1)) * resL (cplx S) τ L) * P := by
    rw [generalMinForm, formUL, ← tau_inv_eq hB]
    set Q := QD.polyInverse β m (1 + resL (cplx S) τ L * (P - 1)) * resL (cplx S) τ L with hQ
    set W := (τ : ℂ) • (1 - cplx S + (τ : ℂ) • P)⁻¹ with hWdef
    have e1 : (τ : ℂ) • (P * (1 - cplx S + (τ : ℂ) • P)⁻¹ * P) = P * W * P := by
      rw [hWdef, Matrix.mul_smul, Matrix.smul_mul]
    rw [e1, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [norm_sub_rev, e]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (norm_nonneg _))
  exact mul_le_mul_of_nonneg_left hW (norm_nonneg _)

lemma rng_resL (Sc : Matrix Λ Λ ℂ) (hS : Rng id 1 Sc) (τ : ℝ) (L : ℕ) : Rng id L (resL Sc τ L) :=
  (rng_serS _ _ hS L).smul _

/-- The agreement error of the banded forms (`agr_formUL`). -/
noncomputable def uErr (β : ℂ) (m : ℕ) (ηP ρR z p pp : ℝ) : ℝ :=
  ηP + ((ηP * (p * ρR) + pp * (‖β‖ * (m * ((1 + ‖β‖ * z ^ 2) ^ m * (2 * m * ‖β‖ * z ^ 2 + 1) * (ρR * ηP))) *
    ρR)) * pp + pp * p * ρR * ηP)

/-- **Agreement of the banded forms** of a cube and of a subcube about a site, from the agreement of `P` (range `r_P`) on
a ball where the walks agree. -/
theorem agr_formUL {h : Λ₂ ⊆ Λ} {x : Fin 3 → ℤ} (c : Cond) (τ : ℝ) (β : ℂ) (m L : ℕ) {ρ rP ηP ρR z p pp : ℝ}
    (hrP : 0 ≤ rP) (hz : 0 ≤ z) {P : Matrix Λ Λ ℂ} {P₂ : Matrix Λ₂ Λ₂ ℂ} (hPr : Rng id rP P) (hP₂r : Rng id rP P₂)
    (hPn : ‖P‖ ≤ pp) (hP₂n : ‖P₂‖ ≤ pp) (hP1 : ‖P - 1‖ ≤ 1 / 2)
    (hRn : ‖resL (cplx (walkMatrix c Λ)) τ L‖ ≤ ρR) (hR₂n : ‖resL (cplx (walkMatrix c Λ₂)) τ L‖ ≤ ρR)
    (hYn : ‖1 + resL (cplx (walkMatrix c Λ)) τ L * (P - 1)‖ ≤ z)
    (hY₂n : ‖1 + resL (cplx (walkMatrix c Λ₂)) τ L * (P₂ - 1)‖ ≤ z)
    (hPm : ‖QD.polyInverse β m (1 + resL (cplx (walkMatrix c Λ)) τ L * (P - 1))‖ ≤ p)
    (hPm₂ : ‖QD.polyInverse β m (1 + resL (cplx (walkMatrix c Λ₂)) τ L * (P₂ - 1))‖ ≤ p)
    (hin : ∀ w ∈ Λ, (supDist w x : ℝ) ≤ ρ + (rP + ((2 * m + 1) * (L + rP) + L)) + L + 1 → w ∈ Λ₂)
    (hP : Agr h x (ρ + (rP + ((2 * m + 1) * (L + rP) + L))) ηP P P₂) :
    Agr h x ρ (uErr β m ηP ρR z p pp) (formUL (cplx (walkMatrix c Λ)) τ β m L P)
      (formUL (cplx (walkMatrix c Λ₂)) τ β m L P₂) := by
  set D := ρ + (rP + ((2 * m + 1) * (L + rP) + L)) with hD
  set Sc := cplx (walkMatrix c Λ) with hSc
  set Sc₂ := cplx (walkMatrix c Λ₂) with hSc₂
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hk : (0 : ℝ) ≤ (2 * m + 1) * (L + rP) := by positivity
  have hp0 : 0 ≤ p := (norm_nonneg _).trans hPm₂
  have hR : ∀ y : Λ, y.1 ∈ ball x D → y.1 ∈ Λ₂ := fun y hy => hin y.1 y.2 (by have := mem_ball.1 hy; linarith)
  have hrow : cut (ball x (D + L)) * (Sc - ext h Sc₂) = 0 := cut_cplx_walk_sub h c x (fun w hw hw' => hin w hw hw')
  have hone : ∀ y : Λ, y.1 ∈ ball x (D + L) → y.1 ∈ Λ₂ :=
    fun y hy => hin y.1 y.2 (by have := mem_ball.1 hy; linarith)
  -- the series parts agree exactly
  have hA0 : ∀ ρ' : ℝ, ρ' ≤ D → Agr h x ρ' 0 (resL Sc τ L) (resL Sc₂ τ L) := fun ρ' hρ' => by
    unfold Agr
    rw [resL, resL, ext_smul, ← smul_sub, Matrix.mul_smul,
      cut_serS_sub_eq_zero h (rng_cplx_walk c Λ₂) x hrow hone _ _ L (by linarith), smul_zero, norm_zero]
  have hRL₂ := rng_resL Sc₂ (rng_cplx_walk c Λ₂) τ L
  have hRL := rng_resL Sc (rng_cplx_walk c Λ) τ L
  have hPm1 : Rng id rP (P - 1) := Rng.sub' hPr (Rng.one hrP)
  have hP₂m1 : Rng id rP (P₂ - 1) := Rng.sub' hP₂r (Rng.one hrP)
  have hYr : Rng id (L + rP) (1 + resL Sc τ L * (P - 1)) :=
    (Rng.one (by positivity)).add (hRL.mul hPm1 le_rfl)
  have hY₂r : Rng id (L + rP) (1 + resL Sc₂ τ L * (P₂ - 1)) :=
    (Rng.one (by positivity)).add (hRL₂.mul hP₂m1 le_rfl)
  -- `1 + R_L(P - 1)`
  have hA2 : Agr h x (ρ + rP + (2 * m + 1) * (L + rP)) (ρR * ηP) (1 + resL Sc τ L * (P - 1))
      (1 + resL Sc₂ τ L * (P₂ - 1)) := by
    have hA1 : Agr h x (ρ + rP + (2 * m + 1) * (L + rP) + L) (ηP + 0) (P - 1) (P₂ - 1) :=
      (hP.mono_radius (by linarith)).sub (Agr.one fun y hy => hR y (ball_mono (by linarith) hy))
    have h2 := (Agr.one (h := h) fun y hy => hR y (ball_mono (by linarith) hy)).add
      ((hA0 _ (by linarith)).mul hA1 hRL₂ hR₂n hP1)
    exact h2.mono (le_of_eq (by ring))
  -- the polynomial inverse
  have hA3 := Agr.polyInverse (ρ := ρ + rP) (by positivity) hz β m hYr hY₂r hYn hY₂n
    (fun y hy => hR y (ball_mono (by linarith) hy)) (by simpa only [add_assoc] using hA2)
  have hPmr : Rng id ((2 * m + 1) * (L + rP)) (QD.polyInverse β m (1 + resL Sc₂ τ L * (P₂ - 1))) :=
    rng_polyInverse' (by positivity) β m hY₂r
  have hA4 := hA3.mul (hA0 (ρ + rP + (2 * m + 1) * (L + rP)) (by linarith)) hPmr hPm₂ hRn
  have hWn : ‖QD.polyInverse β m (1 + resL Sc₂ τ L * (P₂ - 1)) * resL Sc₂ τ L‖ ≤ p * ρR :=
    (norm_mul_le _ _).trans (mul_le_mul hPm₂ hR₂n (norm_nonneg _) hp0)
  have hWn₁ : ‖QD.polyInverse β m (1 + resL Sc τ L * (P - 1)) * resL Sc τ L‖ ≤ p * ρR :=
    (norm_mul_le _ _).trans (mul_le_mul hPm hRn (norm_nonneg _) hp0)
  have hA5 := (hP.mono_radius (ρ' := ρ) (by linarith)).mul (by simpa only [add_assoc] using hA4) hP₂r hP₂n hWn₁
  have hQr : Rng id (rP + ((2 * m + 1) * (L + rP) + L))
      (P₂ * (QD.polyInverse β m (1 + resL Sc₂ τ L * (P₂ - 1)) * resL Sc₂ τ L)) :=
    hP₂r.mul (hPmr.mul hRL₂ le_rfl) le_rfl
  have hQn : ‖P₂ * (QD.polyInverse β m (1 + resL Sc₂ τ L * (P₂ - 1)) * resL Sc₂ τ L)‖ ≤ pp * (p * ρR) :=
    (norm_mul_le _ _).trans (mul_le_mul hP₂n hWn (norm_nonneg _) ((norm_nonneg _).trans hP₂n))
  have hA6 := hA5.mul hP hQr hQn hPn
  have hA7 := (hP.mono_radius (ρ' := ρ) (by linarith)).sub hA6
  have herr : ηP + ((ηP * (p * ρR) + pp * (‖β‖ * (m * ((1 + ‖β‖ * z ^ 2) ^ m * (2 * m * ‖β‖ * z ^ 2 + 1) *
      (ρR * ηP))) * ρR + p * 0)) * pp + pp * (p * ρR) * ηP) = uErr β m ηP ρR z p pp := by
    unfold uErr
    ring
  rw [← herr]
  exact hA7

/-- **The banded form from `PolyinverseClaim`** (with `C₁ = 4`): one `β₀, c', C, ε₀` for every walk matrix and every
`P`
within `1/2` of the identity. -/
theorem exists_formUL (hPoly : QD.PolyinverseClaim.Stmt) :
    ∃ β₀ c' C ε₀ : ℝ, 0 < β₀ ∧ 0 < c' ∧ 0 < C ∧ 0 < ε₀ ∧
      ∀ (Λ : Finset (Fin 3 → ℤ)) (S : Matrix Λ Λ ℝ) (τ : ℝ) (P : Matrix Λ Λ ℂ) (m L : ℕ) (δ : ℝ),
        ‖cplx S‖ ≤ 1 → 0 < τ → ‖P - 1‖ ≤ 1 / 2 → 1 ≤ m → ‖resK (cplx S) τ - resL (cplx S) τ L‖ ≤ δ →
        δ ≤ ε₀ →
        ‖generalMinForm S τ P - formUL (cplx S) τ (β₀ : ℂ) m L P‖ ≤
          ‖P‖ * (C * (δ + Real.exp (-(c' * m))) + (2 + C * (δ + Real.exp (-(c' * m)))) * δ) * ‖P‖ ∧
        ‖QD.polyInverse (β₀ : ℂ) m (1 + resL (cplx S) τ L * (P - 1))‖ ≤ 2 + C * (δ + Real.exp (-(c' * m))) ∧
        ‖resL (cplx S) τ L‖ ≤ 1 + δ ∧ ‖1 + resL (cplx S) τ L * (P - 1)‖ ≤ 2 + δ := by
  obtain ⟨β₀, c', C, ε₀, hβ, hc', hC, hε, h⟩ := hPoly 4 (by norm_num)
  refine ⟨β₀, c', C, ε₀, hβ, hc', hC, hε, fun Λ S τ P m L δ hS hτ hP hm hδ hδε => ?_⟩
  obtain ⟨-, hR, -⟩ := resK_facts hS hτ L
  have hZ : ‖resK (cplx S) τ * (P - 1)‖ ≤ 1 / 2 :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (resK (cplx S) τ), norm_nonneg (P - 1)])
  obtain ⟨hU, hYi⟩ := norm_inv_one_add_le hZ
  have hYn : ‖1 + resK (cplx S) τ * (P - 1)‖ ≤ 3 / 2 :=
    (norm_add_le _ _).trans (by linarith [norm_one_le (n := Λ)])
  have hd : ‖(1 + resK (cplx S) τ * (P - 1)) - (1 + resL (cplx S) τ L * (P - 1))‖ ≤ δ := by
    rw [add_sub_add_left_eq_sub, ← Matrix.sub_mul]
    refine (norm_mul_le _ _).trans ?_
    nlinarith [norm_nonneg (resK (cplx S) τ - resL (cplx S) τ L), norm_nonneg (P - 1)]
  have h2 := (h Λ _ (1 + resL (cplx S) τ L * (P - 1)) m hm hU
    (by rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm, QD.Lib.BranchRegularity.matOpNorm_eq_norm]; linarith)).2
    (by rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm]; linarith)
  simp only [QD.Lib.BranchRegularity.matOpNorm_eq_norm] at h2
  have hpoly := h2.trans (mul_le_mul_of_nonneg_left (add_le_add hd le_rfl) hC.le)
  have hRL : ‖resL (cplx S) τ L‖ ≤ 1 + δ := by
    have := norm_le_norm_add_norm_sub' (resL (cplx S) τ L) (resK (cplx S) τ)
    rw [norm_sub_rev] at this
    linarith
  refine ⟨norm_formU_sub_formUL_le hS hτ (β₀ : ℂ) m L hpoly hδ hP, ?_, hRL, ?_⟩
  · have := norm_le_norm_add_norm_sub' (QD.polyInverse (β₀ : ℂ) m (1 + resL (cplx S) τ L * (P - 1)))
      (1 + resK (cplx S) τ * (P - 1))⁻¹
    rw [norm_sub_rev] at this
    linarith
  · refine (norm_add_le _ _).trans ?_
    have h1 : ‖resL (cplx S) τ L * (P - 1)‖ ≤ (1 + δ) * (1 / 2) :=
      (norm_mul_le _ _).trans (mul_le_mul hRL hP (norm_nonneg _) (by linarith [norm_nonneg (resK (cplx S) τ -
        resL (cplx S) τ L)]))
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
    linarith [norm_one_le (n := Λ)]

/-- `P = TᵗT` agrees when `T` (range `r`, norm at most `2`) does. -/
lemma agr_formP {h : Λ₂ ⊆ Λ} {x : Fin 3 → ℤ} {ρ r ηT : ℝ} {T : Matrix Λ Λ ℂ} {T₂ : Matrix Λ₂ Λ₂ ℂ}
    (hTr : Rng id r T) (hT₂r : Rng id r T₂) (hTn : ‖T‖ ≤ 2) (hT₂n : ‖T₂‖ ≤ 2) (hT : Agr h x (ρ + r) ηT T T₂) :
    Agr h x ρ (ηT * 2 + 2 * ηT) (formP T) (formP T₂) :=
  (Agr.transpose hTr hT₂r hT).mul hT hT₂r.transpose
    ((QD.Lib.MatrixBasics.norm_transpose_le_self _).trans hT₂n) hTn

lemma norm_formP_le {T : Matrix Λ Λ ℂ} (hT : ‖T‖ ≤ 2) : ‖formP T‖ ≤ 4 := by
  rw [formP]
  refine (norm_mul_le _ _).trans ?_
  have := (QD.Lib.MatrixBasics.norm_transpose_le_self T).trans hT
  nlinarith [norm_nonneg Tᵀ, norm_nonneg T]

/-- The error of `formU` against its banded form, for `‖T - 1‖ ≤ 1/8`. -/
noncomputable def uBandErr (C c' δ : ℝ) (m : ℕ) : ℝ :=
  4 * (C * (δ + Real.exp (-(c' * m))) + (2 + C * (δ + Real.exp (-(c' * m)))) * δ) * 4

/-- **Agreement of the reference forms** `𝒰 = formU S τ T` of a cube and of a subcube about a site, from agreeing transforms
`T` of range `r` within `1/8` of the identity, on a ball where the walks agree (`PolyinverseClaim` at `C₁ = 4`). -/
theorem exists_agr_formU (hPoly : QD.PolyinverseClaim.Stmt) :
    ∃ β₀ c' C ε₀ : ℝ, 0 < β₀ ∧ 0 < c' ∧ 0 < C ∧ 0 < ε₀ ∧
      ∀ {Λ Λ₂ : Finset (Fin 3 → ℤ)} (h : Λ₂ ⊆ Λ) (x : Fin 3 → ℤ) (c : Cond) (τ : ℝ) (m L : ℕ) (ρ r ηT δ : ℝ)
        (T : Matrix Λ Λ ℂ) (T₂ : Matrix Λ₂ Λ₂ ℂ),
        ‖cplx (walkMatrix c Λ)‖ ≤ 1 → ‖cplx (walkMatrix c Λ₂)‖ ≤ 1 → 0 < τ → 1 ≤ m → 0 ≤ r →
        ‖resK (cplx (walkMatrix c Λ)) τ - resL (cplx (walkMatrix c Λ)) τ L‖ ≤ δ →
        ‖resK (cplx (walkMatrix c Λ₂)) τ - resL (cplx (walkMatrix c Λ₂)) τ L‖ ≤ δ → δ ≤ ε₀ →
        Rng id r T → Rng id r T₂ → ‖T - 1‖ ≤ 1 / 8 → ‖T₂ - 1‖ ≤ 1 / 8 →
        (∀ w ∈ Λ, (supDist w x : ℝ) ≤ ρ + (2 * r + ((2 * m + 1) * (L + 2 * r) + L)) + L + 1 → w ∈ Λ₂) →
        Agr h x (ρ + (2 * r + ((2 * m + 1) * (L + 2 * r) + L)) + r) ηT T T₂ →
        Agr h x ρ (uErr (β₀ : ℂ) m (ηT * 2 + 2 * ηT) (1 + δ) (2 + δ) (2 + C * (δ + Real.exp (-(c' * m)))) 4 +
            uBandErr C c' δ m + uBandErr C c' δ m)
          (formU (walkMatrix c Λ) τ T) (formU (walkMatrix c Λ₂) τ T₂) := by
  obtain ⟨β₀, c', C, ε₀, hβ, hc', hC, hε, hU⟩ := exists_formUL hPoly
  refine ⟨β₀, c', C, ε₀, hβ, hc', hC, hε, fun {Λ Λ₂} h x c τ m L ρ r ηT δ T T₂ hS hS₂ hτ hm hr hδ hδ₂ hδε hTr hT₂r
    hT1 hT₂1 hin hT => ?_⟩
  obtain ⟨hP1, hTn⟩ := QD.Lib.FormChange.formP_near_one hT1
  obtain ⟨hP₂1, hT₂n⟩ := QD.Lib.FormChange.formP_near_one hT₂1
  obtain ⟨hE₁, hPm₁, hR₁, hY₁⟩ := hU Λ (walkMatrix c Λ) τ (formP T) m L δ hS hτ hP1 hm hδ hδε
  obtain ⟨hE₂, hPm₂, hR₂, hY₂⟩ := hU Λ₂ (walkMatrix c Λ₂) τ (formP T₂) m L δ hS₂ hτ hP₂1 hm hδ₂ hδε
  have hPr : Rng id (2 * r) (formP T) := hTr.transpose.mul hTr (by linarith)
  have hP₂r : Rng id (2 * r) (formP T₂) := hT₂r.transpose.mul hT₂r (by linarith)
  have hPn := norm_formP_le hTn
  have hP₂n := norm_formP_le hT₂n
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hAP := agr_formP hTr hT₂r hTn hT₂n hT
  have hA := agr_formUL (h := h) c τ (β₀ : ℂ) m L (by linarith) (by linarith) hPr hP₂r hPn hP₂n hP1 hR₁ hR₂ hY₁ hY₂
    hPm₁ hPm₂ hin hAP
  have hb : ∀ P : Matrix Λ Λ ℂ, ‖P‖ ≤ 4 → ∀ e : ℝ, 0 ≤ e → ‖P‖ * e * ‖P‖ ≤ 4 * e * 4 := fun P hP e he => by
    have := norm_nonneg P
    have h1 : ‖P‖ * e ≤ 4 * e := mul_le_mul_of_nonneg_right hP he
    calc ‖P‖ * e * ‖P‖ ≤ 4 * e * ‖P‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ 4 * e * 4 := mul_le_mul_of_nonneg_left hP (by positivity)
  have hb₂ : ∀ P : Matrix Λ₂ Λ₂ ℂ, ‖P‖ ≤ 4 → ∀ e : ℝ, 0 ≤ e → ‖P‖ * e * ‖P‖ ≤ 4 * e * 4 := fun P hP e he => by
    have := norm_nonneg P
    have h1 : ‖P‖ * e ≤ 4 * e := mul_le_mul_of_nonneg_right hP he
    calc ‖P‖ * e * ‖P‖ ≤ 4 * e * ‖P‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ 4 * e * 4 := mul_le_mul_of_nonneg_left hP (by positivity)
  have he0 : 0 ≤ C * (δ + Real.exp (-(c' * m))) + (2 + C * (δ + Real.exp (-(c' * m)))) * δ := by
    have := Real.exp_pos (-(c' * m))
    positivity
  exact hA.of_near (hE₁.trans (hb _ hPn _ he0)) (hE₂.trans (hb₂ _ hP₂n _ he0))

end QD.Lib.M9FullCore
