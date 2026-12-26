module

public import QD.Proofs.Initial.Far

/-!
# Proposition 10.3, Steps 1–2: entry bounds for products through the walk

The entries of `A S B` for a walk `S` (nonnegative entries, row sums one, range one) and entrywise profile bounds on `A, B`:
one step of the walk moves a site by one, which changes the profile by at most a factor `κ` ("including a one-step shift in
one leg"), so `|(A S B)_{xy}| ≤ a b κ ∑_w f(x,w) f(w,y)`. Step 2 (the far interval): integrating the forcing identity of
(10.24) with `X₀ = 0` off the diagonal and (10.7) gives `|X⁺_s(x,y)| ≤ (4 C κ C_pos²/q + e) f_s(x,y)`.
-/

@[expose] public section

namespace QD.Initial

open QD.Lib.BlockRun MeasureTheory Set
open scoped Matrix

variable {Λ : Finset (Fin 3 → ℤ)}

lemma norm_mul_cplx_mul_le (A B : Matrix Λ Λ ℂ) (S : Matrix Λ Λ ℝ) (hS0 : ∀ w v, 0 ≤ S w v) (x y : Λ) :
    ‖(A * cplx S * B) x y‖ ≤ ∑ w, ‖A x w‖ * ∑ v, S w v * ‖B v y‖ := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [norm_mul, Matrix.mul_apply]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)) (norm_nonneg _)
  rw [norm_mul]
  simp only [cplx, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hS0 w v), le_refl]

/-- One step of the walk: `∑_v S_{wv} f(v, y) ≤ κ f(w, y)` if `f` changes by at most `κ` under one step. -/
lemma sum_walk_le (S : Matrix Λ Λ ℝ) (hS0 : ∀ w v, 0 ≤ S w v) (hS1 : ∀ w, ∑ v, S w v = 1)
    (hSloc : ∀ w v, S w v ≠ 0 → supDist w.1 v.1 ≤ 1) (F : Λ → ℝ) (κ : ℝ) (w : Λ)
    (hF : ∀ v, supDist w.1 v.1 ≤ 1 → F v ≤ κ * F w) : ∑ v, S w v * F v ≤ κ * F w := by
  calc ∑ v, S w v * F v ≤ ∑ v, S w v * (κ * F w) := Finset.sum_le_sum fun v _ => by
        by_cases h : S w v = 0
        · rw [h, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hF v (hSloc w v h)) (hS0 w v)
    _ = κ * F w := by rw [← Finset.sum_mul, hS1, one_mul]

/-- `|(A S B)_{xy}| ≤ a b κ ∑_w f(x,w) f(w,y)` for entrywise bounds `|A| ≤ a f`, `|B| ≤ b f`. -/
lemma norm_mul_walk_mul_le (A B : Matrix Λ Λ ℂ) (S : Matrix Λ Λ ℝ) (hS0 : ∀ w v, 0 ≤ S w v)
    (hS1 : ∀ w, ∑ v, S w v = 1) (hSloc : ∀ w v, S w v ≠ 0 → supDist w.1 v.1 ≤ 1) (f : Λ → Λ → ℝ) {a b κ : ℝ}
    (hb : 0 ≤ b) (hA : ∀ u v, ‖A u v‖ ≤ a * f u v) (hB : ∀ u v, ‖B u v‖ ≤ b * f u v)
    (hshift : ∀ w v y, supDist w.1 v.1 ≤ 1 → f v y ≤ κ * f w y) (x y : Λ) :
    ‖(A * cplx S * B) x y‖ ≤ a * b * κ * ∑ w, f x w * f w y := by
  refine (norm_mul_cplx_mul_le A B S hS0 x y).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have h1 : ∑ v, S w v * ‖B v y‖ ≤ b * (κ * f w y) := by
    calc ∑ v, S w v * ‖B v y‖ ≤ ∑ v, S w v * (b * f v y) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hB v y) (hS0 w v)
      _ = b * ∑ v, S w v * f v y := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ b * (κ * f w y) := mul_le_mul_of_nonneg_left
          (sum_walk_le S hS0 hS1 hSloc (fun v => f v y) κ w fun v hv => hshift w v y hv) hb
  have h2 : 0 ≤ ∑ v, S w v * ‖B v y‖ := Finset.sum_nonneg fun v _ => mul_nonneg (hS0 w v) (norm_nonneg _)
  calc ‖A x w‖ * ∑ v, S w v * ‖B v y‖ ≤ (a * f x w) * (b * (κ * f w y)) :=
        mul_le_mul (hA x w) h1 h2 ((norm_nonneg _).trans (hA x w))
    _ = a * b * κ * (f x w * f w y) := by ring

/-- Step 2 (proof of Proposition 10.3): in the far interval, the forcing identity integrated from
`X₀(x,y) = 0` gives
`|X_s(x,y)| ≤ (4 C κ C_pos²/q + e) f_s(x,y)`. -/
lemma far_entry_le (hProf : QD.M6Profiles.Stmt) (S : Matrix Λ Λ ℝ) (hS0 : ∀ w v, 0 ≤ S w v)
    (hS1 : ∀ w, ∑ v, S w v = 1) (hSloc : ∀ w v, S w v ≠ 0 → supDist w.1 v.1 ≤ 1) {Cpr q η s Cpos κ C e : ℝ}
    (hCpr : 1 ≤ Cpr) (hq : 40 ≤ q) (hη : 0 ≤ η) (hs0 : 0 ≤ s) (hs : 0 < 1 - s + η) (hCpos : 0 ≤ Cpos) (hκ : 0 ≤ κ)
    (hC : 0 ≤ C) (X : ℝ → Matrix Λ Λ ℂ) (x y : Λ)
    (hX : ∀ u ∈ Icc 0 s, ∀ a b : Λ, ‖X u a b‖ ≤ Cpos * profAt Cpr q η a.1 b.1 u)
    (hshift : ∀ u ∈ Icc 0 s, ∀ w v b : Λ, supDist w.1 v.1 ≤ 1 →
      profAt Cpr q η v.1 b.1 u ≤ κ * profAt Cpr q η w.1 b.1 u)
    (hconv : ∀ u ∈ Icc 0 s, ∑ w : Λ, profAt Cpr q η x.1 w.1 u * profAt Cpr q η w.1 y.1 u ≤
      C * heightLength (1 - u) η ^ 2 * profAt Cpr q η x.1 y.1 u)
    (hforce : ‖(X s - X 0) x y - ∫ u in (0 : ℝ)..s, (X u * cplx S * X u) x y‖ ≤ e * profAt Cpr q η x.1 y.1 s)
    (hX0 : X 0 x y = 0) (hfar : M6.IsFarTime Cpr q η x.1 y.1 s) :
    ‖X s x y‖ ≤ (4 * C * κ * Cpos ^ 2 / q + e) * profAt Cpr q η x.1 y.1 s := by
  obtain ⟨hint, hle⟩ := integral_far_le hProf hCpr hq hη hs0 hs x.1 y.1 hfar
  have hq0 : 0 < q := by linarith
  have hbound : ∀ u ∈ Ioc 0 s, ‖(X u * cplx S * X u) x y‖ ≤
      Cpos * Cpos * κ * C * (heightLength (1 - u) η ^ 2 * profAt Cpr q η x.1 y.1 u) := by
    intro u hu
    have hu' : u ∈ Icc 0 s := ⟨hu.1.le, hu.2⟩
    refine (norm_mul_walk_mul_le (X u) (X u) S hS0 hS1 hSloc (fun a b => profAt Cpr q η a.1 b.1 u) hCpos
      (hX u hu') (hX u hu') (hshift u hu') x y).trans ?_
    have := mul_le_mul_of_nonneg_left (hconv u hu') (mul_nonneg (mul_nonneg hCpos hCpos) hκ)
    calc Cpos * Cpos * κ * ∑ w : Λ, profAt Cpr q η x.1 w.1 u * profAt Cpr q η w.1 y.1 u ≤
        Cpos * Cpos * κ * (C * heightLength (1 - u) η ^ 2 * profAt Cpr q η x.1 y.1 u) := this
      _ = _ := by ring
  have hI : ‖∫ u in (0 : ℝ)..s, (X u * cplx S * X u) x y‖ ≤
      Cpos * Cpos * κ * C * ∫ u in (0 : ℝ)..s, heightLength (1 - u) η ^ 2 * profAt Cpr q η x.1 y.1 u := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.norm_integral_le_of_norm_le hs0 (Filter.Eventually.of_forall hbound) (hint.const_mul _)
  have hI2 : ‖∫ u in (0 : ℝ)..s, (X u * cplx S * X u) x y‖ ≤
      4 * C * κ * Cpos ^ 2 / q * profAt Cpr q η x.1 y.1 s := by
    refine hI.trans ?_
    have h4 := mul_le_mul_of_nonneg_left hle (mul_nonneg (mul_nonneg (mul_nonneg hCpos hCpos) hκ) hC)
    refine h4.trans (le_of_eq ?_)
    field_simp
  have e1 : X s x y = ((X s - X 0) x y - ∫ u in (0 : ℝ)..s, (X u * cplx S * X u) x y) +
      ∫ u in (0 : ℝ)..s, (X u * cplx S * X u) x y := by
    rw [Matrix.sub_apply, hX0, sub_zero, sub_add_cancel]
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  linarith

end QD.Initial
