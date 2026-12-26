module

public import QD.Proofs.Inputchange.PairStep

/-!
# Proposition 12.3: the change of `C°` in one step of the telescoping

"Thus the product rule and (12.7) give a bound `J^{60}` for either centered derivative per site or bond ... Thus both
indices of each centered derivative lie within `CJ⁸` of the site or bond."

`step_circ`: if the four old solutions (two parameters, before and after the step) are given and the changes of the solutions
are localized at the root `o` (`chain_step`), then `C°(k+1) - C°(k)` is localized at `o` at slope `J^{-9}/2` with constant
`4 C_c L⁴ · 4J^{51}‖V‖`, `L = 17 C_c J⁶`; here `C_c` bounds `|τ/(Δ + τv_*)|` and `|α_τ|`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The walk is conjugation bounded with constant `e^κ`. -/
lemma cb_walk {S : Matrix Λ Λ ℝ} (hS : WalkFacts S) {κ : ℝ} (hκ : 0 ≤ κ) : CB κ (Real.exp κ) (cplx S) := by
  have h := cb_stochastic (R := 1) hκ hS.nonneg (fun x => (hS.row x).le) (fun y => (hS.col y).le)
    fun x y hxy => by exact_mod_cast hS.range x y hxy
  rwa [mul_one] at h

/-- `T_τ - 1` is conjugation bounded. -/
lemma cb_transformT_sub {𝒬 : Matrix Λ Λ ℂ} {κ E Cc B τ : ℝ} {Δ vs : ℂ} {v : Λ → ℂ} (hκ : 0 ≤ κ) (hE : 0 ≤ E)
    (hQ : CB κ E 𝒬) (hc : ‖(τ : ℂ) / (Δ + τ * vs)‖ ≤ Cc) (hB : 0 ≤ B) (hv : ∀ x, ‖v x - vs‖ ≤ B) :
    CB κ (Cc * (B * E)) (transformT 𝒬 τ Δ vs v - 1) := by
  rw [transformT, add_sub_cancel_left]
  exact (((cb_diagonal hκ hB hv).mul hQ).smul ((τ : ℂ) / (Δ + τ * vs))).mono
    (mul_le_mul_of_nonneg_right hc (mul_nonneg hB hE))

/-- The trace field of an old solution is bounded by `2J³`. -/
lemma Old.norm_g_le {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z : ℂ} {g : Λ → ℂ}
    (h : Old H S J z g) (hS : WalkFacts S) (hJ : 1 ≤ J) (x : Λ) : ‖g x‖ ≤ 2 * J ^ 3 := by
  rw [h.sol.2 x]
  exact (QD.Lib.SiteBounds.norm_siteTrace_le _ x).trans (h.norm_res_le hS hJ)

/-- The pair datum `v` stays within `3J³` of `v_*`. -/
lemma Old.v_sub_le {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z₁ z₂ vs : ℂ} {g₁ g₂ : Λ → ℂ}
    (h₁ : Old H S J z₁ g₁) (h₂ : Old H S J z₂ g₂) (hS : WalkFacts S) (hJ : 1 ≤ J) (hvs : ‖vs‖ ≤ 1) (x : Λ) :
    ‖traceGap g₁ (fun y => conj (g₂ y)) x - vs‖ ≤ 3 * J ^ 3 := by
  have a := h₁.norm_g_le hS hJ x
  have b := h₂.norm_g_le hS hJ x
  have hJ3 : 1 ≤ J ^ 3 := one_le_pow₀ hJ
  have e : ‖traceGap g₁ (fun y => conj (g₂ y)) x‖ ≤ 2 * J ^ 3 := by
    rw [traceGap, norm_div, norm_mul, Complex.norm_I, Complex.norm_two, mul_one, div_le_iff₀ (by norm_num)]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_conj]
    linarith
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- **One step of the telescoping: `C°(k+1) - C°(k)` is localized at the root.** -/
theorem step_circ (hM : 0 < M) {S : Matrix Λ Λ ℝ} (hS : WalkFacts S) {J : ℝ} (hJ : 4000 ≤ J)
    {H H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {z₁ z₂ : ℂ} {g₁ g₂ g₁' g₂' : Λ → ℂ}
    (o₁ : Old H S J z₁ g₁) (o₂ : Old H S J z₂ g₂) (o₁' : Old H' S J z₁ g₁') (o₂' : Old H' S J z₂ g₂')
    {o : Λ} {V : ℝ} (hV : 0 ≤ V)
    (d₁ : ∀ x, ‖g₁' x - g₁ x‖ ≤ J ^ 43 * V * Real.exp (-((J ^ 9)⁻¹ * supDist x.1 o.1)))
    (d₂ : ∀ x, ‖g₂' x - g₂ x‖ ≤ J ^ 43 * V * Real.exp (-((J ^ 9)⁻¹ * supDist x.1 o.1)))
    (l₁ : OLoc ((J ^ 9)⁻¹ / 2) o (J ^ 48 * V)
      (shiftedResolvent H' S (timeOf J) z₁ g₁' - shiftedResolvent H S (timeOf J) z₁ g₁))
    (l₂ : OLoc ((J ^ 9)⁻¹ / 2) o (J ^ 48 * V)
      (shiftedResolvent H' S (timeOf J) z₂ g₂' - shiftedResolvent H S (timeOf J) z₂ g₂))
    (𝒢 : Finpartition Λ) (hb : Real.exp (2 * ((J ^ 9)⁻¹ / 2) * M3.gridDiameter 𝒢) ≤ 2)
    (hκ2 : Real.exp ((J ^ 9)⁻¹ / 2) ≤ 2) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {Δ vs : ℂ} {Cc : ℝ} (hCc : 1 ≤ Cc)
    (hc : ‖(τ : ℂ) / (Δ + τ * vs)‖ ≤ Cc) (hα : ‖alphaTau τ Δ vs‖ ≤ Cc) (hvs : ‖vs‖ ≤ 1) :
    SLoc ((J ^ 9)⁻¹ / 2) o (4 * Cc * (17 * Cc * J ^ 6) ^ 4 * (4 * J ^ 51 * V))
      (centredCirc S τ Δ vs
          (twoRes (shiftedResolvent H' S (timeOf J) z₁ g₁') (shiftedResolvent H' S (timeOf J) z₂ g₂')ᴴ)
          (transformT (cellAverage 𝒢) τ Δ vs (traceGap g₁' fun y => conj (g₂' y))) -
        centredCirc S τ Δ vs
          (twoRes (shiftedResolvent H S (timeOf J) z₁ g₁) (shiftedResolvent H S (timeOf J) z₂ g₂)ᴴ)
          (transformT (cellAverage 𝒢) τ Δ vs (traceGap g₁ fun y => conj (g₂ y)))) := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hCc0 : 0 < Cc := by linarith
  set κ : ℝ := (J ^ 9)⁻¹ / 2 with hκdef
  have hκ : 0 ≤ κ := by positivity
  set L : ℝ := 17 * Cc * J ^ 6 with hLdef
  set K : ℝ := 4 * J ^ 51 * V with hKdef
  have hJ6 : 1 ≤ J ^ 6 := one_le_pow₀ hJ1
  have hJ3 : J ^ 3 ≤ J ^ 6 := pow_le_pow_right₀ hJ1 (by norm_num)
  have hL1 : 2 ≤ L := by nlinarith
  have hCL : Cc ≤ L := by nlinarith
  have hK0 : 0 ≤ K := by positivity
  -- the factors
  have hb' : Real.exp (κ * M3.gridDiameter 𝒢) ≤ 2 :=
    le_trans (Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg (M3.gridDiameter 𝒢) : (0 : ℝ) ≤ _)])) hb
  have cS : CB κ 2 (cplx S) := (cb_walk hS hκ).mono hκ2
  have cQ : CB κ 2 (cellAverage 𝒢) := (cb_cellAverage 𝒢 hκ).mono hb'
  have cTs : ∀ {g₁ g₂ : Λ → ℂ}, Old H S J z₁ g₁ → Old H S J z₂ g₂ →
      CB κ (Cc * (3 * J ^ 3 * 2)) (transformT (cellAverage 𝒢) τ Δ vs (traceGap g₁ fun y => conj (g₂ y)) - 1) :=
    fun a b => cb_transformT_sub hκ (by norm_num) cQ hc (by positivity) (a.v_sub_le b hS hJ1 hvs)
  have cTs' : CB κ (Cc * (3 * J ^ 3 * 2)) (transformT (cellAverage 𝒢) τ Δ vs (traceGap g₁' fun y => conj (g₂' y)) - 1) :=
    cb_transformT_sub hκ (by norm_num) cQ hc (by positivity) (o₁'.v_sub_le o₂' hS hJ1 hvs)
  have cT' : CB κ L (transformT (cellAverage 𝒢) τ Δ vs (traceGap g₁' fun y => conj (g₂' y))) := by
    have h := (cb_one κ).add cTs'
    rw [add_sub_cancel] at h
    exact h.mono (by nlinarith)
  have cA : CB κ L (transformS S (transformT (cellAverage 𝒢) τ Δ vs (traceGap g₁ fun y => conj (g₂ y)))) := by
    rw [transformS]
    exact ((cb_one κ).add (cS.mul (cTs o₁ o₂))).mono (by nlinarith)
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ0]
  have cB : ∀ {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₁ g₂ : Λ → ℂ}, Old H S J z₁ g₁ → Old H S J z₂ g₂ →
      CB κ L (1 - (τ : ℂ) • (twoRes (shiftedResolvent H S (timeOf J) z₁ g₁)
        (shiftedResolvent H S (timeOf J) z₂ g₂)ᴴ * cplx S)) := fun a b => by
    refine ((cb_one κ).sub (((cb_res_pair hM hS hJ a b).mul cS).smul (τ : ℂ))).mono ?_
    rw [hτn]
    nlinarith
  -- the localized factors
  have dv : ∀ x, ‖((traceGap g₁' fun y => conj (g₂' y)) - traceGap g₁ fun y => conj (g₂ y)) x‖ ≤
      J ^ 43 * V * Real.exp (-(2 * κ * supDist x.1 o.1)) := fun x => by
    rw [hκdef, show 2 * ((J ^ 9)⁻¹ / 2) = (J ^ 9)⁻¹ by ring]
    exact dv_le d₁ d₂ x
  have hdv : SLoc κ o K (Matrix.diagonal ((traceGap g₁' fun y => conj (g₂' y)) - traceGap g₁ fun y => conj (g₂ y))) :=
    (sLoc_diagonal (by positivity) o dv).mono (by nlinarith [pow_le_pow_right₀ hJ1 (show 43 ≤ 51 by norm_num)])
  have hdX := dX_loc hM hS hJ1 o₁ o₂' l₁ l₂ (by positivity)
  have hdq : SLoc κ o K (Matrix.diagonal ((cellAverage 𝒢)ᵀ *ᵥ
      ((traceGap g₁' fun y => conj (g₂' y)) - traceGap g₁ fun y => conj (g₂ y)))) := by
    have h := sLoc_diagonal (by positivity) o (mulVec_loc hκ (by positivity) (cellAverage_col_le 𝒢)
      (cellAverage_transpose_range 𝒢) o dv)
    refine h.mono ?_
    have h43 := pow_le_pow_right₀ hJ1 (show 43 ≤ 51 by norm_num)
    have : J ^ 43 * V * Real.exp (2 * κ * M3.gridDiameter 𝒢) ≤ J ^ 43 * V * 2 :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    nlinarith
  have key := circ_loc (cS.mono hL1) (cQ.mono hL1) cT' cA (cB o₁ o₂) (cB o₁' o₂') hdv
    (hdX.mono (show 4 * J ^ 3 * (J ^ 48 * V) ≤ K by rw [hKdef]; ring_nf; exact le_rfl)) hdq
  refine key.mono ?_
  rw [hτn]
  have hτC : τ ≤ Cc := by linarith
  have hL0 : 0 ≤ L := by linarith
  calc L * (‖(τ : ℂ) / (Δ + τ * vs)‖ * (K * L)) * L * L + L * (τ * (K * L)) * L +
        L * (L * (‖(τ : ℂ) / (Δ + τ * vs)‖ * (K * L))) + ‖alphaTau τ Δ vs‖ * (‖(τ : ℂ) / (Δ + τ * vs)‖ * K) ≤
        L * (Cc * (K * L)) * L * L + L * (Cc * (K * L)) * L + L * (L * (Cc * (K * L))) + Cc * (Cc * K) := by
        gcongr
    _ ≤ 4 * Cc * L ^ 4 * K := by
        have a : Cc * K * L ^ 3 ≤ Cc * K * L ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) (by positivity)
        have hL4 : L ≤ L ^ 4 := by
          calc L = L ^ 1 := (pow_one L).symm
            _ ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have b : Cc * (Cc * K) ≤ Cc * K * L ^ 4 := by
          rw [show Cc * (Cc * K) = Cc * K * Cc by ring]
          exact mul_le_mul_of_nonneg_left (hCL.trans hL4) (by positivity)
        rw [show L * (Cc * (K * L)) * L * L + L * (Cc * (K * L)) * L + L * (L * (Cc * (K * L))) + Cc * (Cc * K) =
          Cc * K * L ^ 4 + 2 * (Cc * K * L ^ 3) + Cc * (Cc * K) by ring]
        linarith

end QD.Inputchange
