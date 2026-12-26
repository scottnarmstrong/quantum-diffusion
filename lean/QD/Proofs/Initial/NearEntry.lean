module

public import QD.Proofs.Initial.Near

/-!
# Proposition 10.3, Step 1: the entry bound in the near interval

For `Z = X⁺ - K⁺` and a pair `(x, y)` in the near interval at the time `s`: the forcing identity of (10.24) minus
`∂_u K⁺ = K⁺ S K⁺` (with `Z₀(x,y) = 0`) writes `Z_s(x,y)` as the integral of `(Z S X⁺ + K⁺ S Z)_{xy}` up to the forcing
error. The integrand is at most `2εR h` (rows, Lemma 10.11) and at most `B h² f_h(x,y)` ((10.6)), and the split
integral gives `|Z_s(x,y)| ≤ (e + (1+q)^q (4εR(a+1) + B(2/q)(2C_pr q/a)^q)) f_s(x,y)`.
-/

@[expose] public section

namespace QD.Initial

open QD.Lib.BlockRun MeasureTheory Set
open scoped Matrix

variable {Λ : Finset (Fin 3 → ℤ)}

lemma heightLength_sq_mul_rpow {η u q : ℝ} (hb : 0 < 1 - u + η) :
    heightLength (1 - u) η ^ 2 * heightLength (1 - u) η ^ q = (1 - u + η) ^ (-((q + 2) / 2)) := by
  have hb' : 0 < 1 - u + η := hb
  unfold heightLength
  have e : 1 - u + η = (1 - u) + η := by ring
  rw [← e, ← Real.rpow_natCast, ← Real.rpow_mul hb'.le, ← Real.rpow_mul hb'.le, ← Real.rpow_add hb']
  congr 1
  push_cast
  ring

lemma walk_diff_eq (X K S : Matrix Λ Λ ℂ) (x y : Λ) :
    (X * S * X) x y - (K * S * K) x y = ((X - K) * S * X) x y + (K * S * (X - K)) x y := by
  have e : X * S * X - K * S * K = (X - K) * S * X + K * S * (X - K) := by noncomm_ring
  rw [← Matrix.sub_apply, e, Matrix.add_apply]

/-- The first bound of Step 1: `|(Z S X + K S Z)_{xy}| ≤ 2εR h` from the rows. -/
lemma near_bound_rows (S : Matrix Λ Λ ℝ) (hS0 : ∀ w v, 0 ≤ S w v) (hS1 : ∀ w, ∑ v, S w v = 1)
    (hSsym : ∀ w v, S w v = S v w) {ε R h : ℝ} (hh : 0 < h) (hε : 0 ≤ ε) (hR : 0 ≤ R) (X K : Matrix Λ Λ ℂ) (x y : Λ)
    (hrowZ : √(∑ w, ‖(X - K) x w‖ ^ 2) ≤ ε * √h) (hcolZ : √(∑ w, ‖(X - K) w y‖ ^ 2) ≤ ε * √h)
    (hrowK : √(∑ w, ‖K x w‖ ^ 2) ≤ R * √h) (hcolX : √(∑ w, ‖X w y‖ ^ 2) ≤ R * √h) :
    ‖(X * cplx S * X) x y - (K * cplx S * K) x y‖ ≤ 2 * ε * R * h := by
  have h1 := norm_mul_walk_mul_le_rows (X - K) X S hS0 hS1 hSsym x y
  have h2 := norm_mul_walk_mul_le_rows K (X - K) S hS0 hS1 hSsym x y
  have hsq : √h * √h = h := Real.mul_self_sqrt hh.le
  have h3 : √(∑ w, ‖(X - K) x w‖ ^ 2) * √(∑ v, ‖X v y‖ ^ 2) ≤ ε * R * h := by
    calc _ ≤ (ε * √h) * (R * √h) := mul_le_mul hrowZ hcolX (Real.sqrt_nonneg _) (by positivity)
      _ = ε * R * (√h * √h) := by ring
      _ = ε * R * h := by rw [hsq]
  have h4 : √(∑ w, ‖K x w‖ ^ 2) * √(∑ v, ‖(X - K) v y‖ ^ 2) ≤ ε * R * h := by
    calc _ ≤ (R * √h) * (ε * √h) := mul_le_mul hrowK hcolZ (Real.sqrt_nonneg _) (by positivity)
      _ = ε * R * (√h * √h) := by ring
      _ = ε * R * h := by rw [hsq]
  rw [walk_diff_eq]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- The second bound of Step 1: `|(Z S X + K S Z)_{xy}| ≤ (C_pos + C_ref)² κ C_c h² f(x,y)`. -/
lemma near_bound_conv (S : Matrix Λ Λ ℝ) (hS0 : ∀ w v, 0 ≤ S w v) (hS1 : ∀ w, ∑ v, S w v = 1)
    (hSloc : ∀ w v, S w v ≠ 0 → supDist w.1 v.1 ≤ 1) {Cpos Cref κ Cc h : ℝ} (hCpos : 0 ≤ Cpos) (hCref : 0 ≤ Cref)
    (hκ : 0 ≤ κ) (X K : Matrix Λ Λ ℂ) (f : Λ → Λ → ℝ) (x y : Λ)
    (hX : ∀ a b, ‖X a b‖ ≤ Cpos * f a b) (hK : ∀ a b, ‖K a b‖ ≤ Cref * f a b)
    (hshift : ∀ w v b, supDist w.1 v.1 ≤ 1 → f v b ≤ κ * f w b)
    (hconv : ∑ w, f x w * f w y ≤ Cc * h ^ 2 * f x y) :
    ‖(X * cplx S * X) x y - (K * cplx S * K) x y‖ ≤ (Cpos + Cref) ^ 2 * κ * Cc * h ^ 2 * f x y := by
  have hZ : ∀ a b, ‖(X - K) a b‖ ≤ (Cpos + Cref) * f a b := fun a b => by
    rw [Matrix.sub_apply]
    exact (norm_sub_le _ _).trans (by linarith [hX a b, hK a b])
  have h1 := norm_mul_walk_mul_le (X - K) X S hS0 hS1 hSloc f hCpos hZ hX hshift x y
  have h2 := norm_mul_walk_mul_le K (X - K) S hS0 hS1 hSloc f (by linarith) hK hZ hshift x y
  rw [walk_diff_eq]
  refine (norm_add_le _ _).trans ?_
  have hk : 0 ≤ (Cpos + Cref) ^ 2 * κ := by positivity
  have := mul_le_mul_of_nonneg_left hconv hk
  calc _ ≤ (Cpos + Cref) * Cpos * κ * ∑ w, f x w * f w y + Cref * (Cpos + Cref) * κ * ∑ w, f x w * f w y :=
        add_le_add h1 h2
    _ = (Cpos + Cref) ^ 2 * κ * ∑ w, f x w * f w y := by ring
    _ ≤ (Cpos + Cref) ^ 2 * κ * (Cc * h ^ 2 * f x y) := this
    _ = _ := by ring

/-- The integral of Step 1: `|∫₀ˢ F| ≤ (1+ℓ)^{-1}(4εR(a+1) + B(2/q)(2C_pr q/a)^q)` for an integrand bounded by `2εR h` and
by `B h² f_h(x,y)`. -/
lemma near_integral_le {Cpr q η s ε R B a : ℝ} (hCpr : 0 < Cpr) (hq : 1 ≤ q) (hη1 : η ≤ 1)
    (hs0 : 0 ≤ s) (hs : 0 < 1 - s + η) (hε : 0 ≤ ε) (hR : 0 ≤ R) (hB0 : 0 ≤ B) (ha1 : 1 ≤ a)
    (x y : Fin 3 → ℤ) (F : ℝ → ℂ) (hFint : IntervalIntegrable F volume 0 s)
    (hF1 : ∀ u ∈ Icc 0 s, ‖F u‖ ≤ 2 * ε * R * heightLength (1 - u) η)
    (hF2' : ∀ u ∈ Icc 0 s, ‖F u‖ ≤ B * heightLength (1 - u) η ^ 2 * profAt Cpr q η x y u) :
    ‖∫ u in (0 : ℝ)..s, F u‖ ≤
      (1 + (supDist x y : ℝ))⁻¹ * (4 * ε * R * (a + 1) + B * (2 / q * (2 * Cpr * q / a) ^ q)) := by
  set l := (supDist x y : ℝ) with hl
  have hl0 : 0 ≤ l := Nat.cast_nonneg _
  have hq0 : 0 < q := by linarith
  have ha0 : 0 < a := by linarith
  have hbU : ∀ u ∈ Icc 0 s, 0 < 1 - u + η := fun u hu => by linarith [hu.2]
  have hhU : ∀ u ∈ Icc 0 s, 0 < heightLength (1 - u) η := fun u hu => heightLength_pos _ _ (by linarith [hbU u hu])
  rcases hl0.lt_or_eq with hlpos | hl0'
  · have hpos : 0 < supDist x y := by rw [hl] at hlpos; exact_mod_cast hlpos
    have hl1 : 1 ≤ l := by rw [hl]; exact_mod_cast hpos
    set A₂ := B * ((1 + l)⁻¹ * (Cpr * q / l) ^ q) with hA₂
    have hA₂0 : 0 ≤ A₂ := mul_nonneg hB0 (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
    have hF2 : ∀ u ∈ Icc 0 s, ‖F u‖ ≤ A₂ * (1 - u + η) ^ (-((q + 2) / 2)) := by
      intro u hu
      have hh := hhU u hu
      refine (hF2' u hu).trans ?_
      have hp := sqProfile_le_pow hCpr hq0.le hh x y hlpos
      have e1 : (Cpr * q * heightLength (1 - u) η / l) ^ q = (Cpr * q / l) ^ q * heightLength (1 - u) η ^ q := by
        rw [show Cpr * q * heightLength (1 - u) η / l = (Cpr * q / l) * heightLength (1 - u) η by ring,
          Real.mul_rpow (by positivity) hh.le]
      rw [← heightLength_sq_mul_rpow (hbU u hu)]
      change B * heightLength (1 - u) η ^ 2 * M6.sqProfile Cpr q (heightLength (1 - u) η) x y ≤ _
      calc B * heightLength (1 - u) η ^ 2 * M6.sqProfile Cpr q (heightLength (1 - u) η) x y ≤
          B * heightLength (1 - u) η ^ 2 * ((1 + l)⁻¹ * (Cpr * q * heightLength (1 - u) η / l) ^ q) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
        _ = _ := by rw [e1, hA₂]; ring
    have hH₀ : 0 < (1 + l) / a := by positivity
    have key := integral_split_le hs0 hs hq0 (by positivity) hA₂0 hH₀ F hFint hF1 hF2
    refine key.trans ?_
    have e0 : (Cpr * q / l) ^ q * ((1 + l) / a) ^ q = (Cpr * q * (1 + l) / (l * a)) ^ q := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      field_simp
    have e2 : A₂ * (2 / q * ((1 + l) / a) ^ q) =
        (1 + l)⁻¹ * (B * (2 / q * (Cpr * q * (1 + l) / (l * a)) ^ q)) := by
      rw [hA₂, ← e0]
      ring
    have h3 : (Cpr * q * (1 + l) / (l * a)) ^ q ≤ (2 * Cpr * q / a) ^ q := by
      refine Real.rpow_le_rpow (by positivity) ?_ hq0.le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hk : 0 ≤ Cpr * q * a := by positivity
      calc Cpr * q * (1 + l) * a = (Cpr * q * a) * (1 + l) := by ring
        _ ≤ (Cpr * q * a) * (2 * l) := mul_le_mul_of_nonneg_left (by linarith) hk
        _ = 2 * Cpr * q * (l * a) := by ring
    have e3 : 2 * (2 * ε * R) / ((1 + l) / a) = (1 + l)⁻¹ * (4 * ε * R * a) := by
      field_simp
      ring
    rw [e2, e3, ← mul_add]
    have h4 : B * (2 / q * (Cpr * q * (1 + l) / (l * a)) ^ q) ≤ B * (2 / q * (2 * Cpr * q / a) ^ q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) hB0
    have h5 : 4 * ε * R * a ≤ 4 * ε * R * (a + 1) := by nlinarith [mul_nonneg hε hR]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [← hl0', add_zero, inv_one, one_mul]
    obtain ⟨hi, hle⟩ := integral_heightLength_le hs0 hs
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hs0
      (Filter.Eventually.of_forall fun u hu => hF1 u ⟨hu.1.le, hu.2⟩) (hi.const_mul (2 * ε * R))
    rw [intervalIntegral.integral_const_mul] at h1
    have h2 : √(1 - 0 + η) ≤ 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have h3 : 2 * ε * R * ∫ u in (0 : ℝ)..s, heightLength (1 - u) η ≤ 2 * ε * R * (2 * 2) :=
      mul_le_mul_of_nonneg_left (hle.trans (by linarith)) (by positivity)
    have h4 : 2 * ε * R * (2 * 2) ≤ 4 * ε * R * (a + 1) := by nlinarith [mul_nonneg hε hR]
    have h5 : 0 ≤ B * (2 / q * (2 * Cpr * q / a) ^ q) :=
      mul_nonneg hB0 (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
    linarith

/-- Step 1 (proof of Proposition 10.3), the entry bound of `Z_s = X_s - K_s` at a pair in the near
interval. -/
lemma near_entry_le (S : Matrix Λ Λ ℝ) (hS0 : ∀ w v, 0 ≤ S w v) (hS1 : ∀ w, ∑ v, S w v = 1)
    (hSsym : ∀ w v, S w v = S v w) (hSloc : ∀ w v, S w v ≠ 0 → supDist w.1 v.1 ≤ 1)
    {Cpr q η s Cpos Cref κ Cc ε R e a : ℝ} (hCpr : 0 < Cpr) (hq : 1 ≤ q) (hη1 : η ≤ 1) (hs0 : 0 ≤ s)
    (hs : 0 < 1 - s + η) (hCpos : 0 ≤ Cpos) (hCref : 0 ≤ Cref) (hκ : 0 ≤ κ) (hCc : 0 ≤ Cc) (hε : 0 ≤ ε)
    (hR : 0 ≤ R) (ha1 : 1 ≤ a)
    (X K : ℝ → Matrix Λ Λ ℂ) (x y : Λ)
    (hX : ∀ u ∈ Icc 0 s, ∀ a b : Λ, ‖X u a b‖ ≤ Cpos * profAt Cpr q η a.1 b.1 u)
    (hK : ∀ u ∈ Icc 0 s, ∀ a b : Λ, ‖K u a b‖ ≤ Cref * profAt Cpr q η a.1 b.1 u)
    (hshift : ∀ u ∈ Icc 0 s, ∀ w v b : Λ, supDist w.1 v.1 ≤ 1 →
      profAt Cpr q η v.1 b.1 u ≤ κ * profAt Cpr q η w.1 b.1 u)
    (hconv : ∀ u ∈ Icc 0 s, ∑ w : Λ, profAt Cpr q η x.1 w.1 u * profAt Cpr q η w.1 y.1 u ≤
      Cc * heightLength (1 - u) η ^ 2 * profAt Cpr q η x.1 y.1 u)
    (hrowZ : ∀ u ∈ Icc 0 s, √(∑ w, ‖(X u - K u) x w‖ ^ 2) ≤ ε * √(heightLength (1 - u) η))
    (hcolZ : ∀ u ∈ Icc 0 s, √(∑ w, ‖(X u - K u) w y‖ ^ 2) ≤ ε * √(heightLength (1 - u) η))
    (hrowK : ∀ u ∈ Icc 0 s, √(∑ w, ‖K u x w‖ ^ 2) ≤ R * √(heightLength (1 - u) η))
    (hcolX : ∀ u ∈ Icc 0 s, √(∑ w, ‖X u w y‖ ^ 2) ≤ R * √(heightLength (1 - u) η))
    (hXint : IntervalIntegrable (fun u => (X u * cplx S * X u) x y) volume 0 s)
    (hKint : IntervalIntegrable (fun u => (K u * cplx S * K u) x y) volume 0 s)
    (hforce : ‖(X s - X 0) x y - ∫ u in (0 : ℝ)..s, (X u * cplx S * X u) x y‖ ≤ e * profAt Cpr q η x.1 y.1 s)
    (hKforce : (K s - K 0) x y = ∫ u in (0 : ℝ)..s, (K u * cplx S * K u) x y)
    (hX0 : X 0 x y = K 0 x y)
    (hnear : (supDist x.1 y.1 : ℝ) < Cpr * q ^ 2 * heightLength (1 - s) η) :
    ‖(X s - K s) x y‖ ≤ (e + (1 + q) ^ q * (4 * ε * R * (a + 1) +
      (Cpos + Cref) ^ 2 * κ * Cc * (2 / q * (2 * Cpr * q / a) ^ q))) * profAt Cpr q η x.1 y.1 s := by
  have hq0 : 0 < q := by linarith
  have hhU : ∀ u ∈ Icc 0 s, 0 < heightLength (1 - u) η := fun u hu =>
    heightLength_pos _ _ (by linarith [hu.2])
  set B := (Cpos + Cref) ^ 2 * κ * Cc with hB
  have hB0 : 0 ≤ B := by positivity
  have hIF := near_integral_le hCpr hq hη1 hs0 hs hε hR hB0 ha1 x.1 y.1
    (fun u => (X u * cplx S * X u) x y - (K u * cplx S * K u) x y) (hXint.sub hKint)
    (fun u hu => near_bound_rows S hS0 hS1 hSsym (hhU u hu) hε hR (X u) (K u) x y (hrowZ u hu) (hcolZ u hu)
      (hrowK u hu) (hcolX u hu))
    (fun u hu => near_bound_conv S hS0 hS1 hSloc hCpos hCref hκ (X u) (K u)
      (fun a b => profAt Cpr q η a.1 b.1 u) x y (hX u hu) (hK u hu) (hshift u hu) (hconv u hu))
  have hZs : (X s - K s) x y = ((X s - X 0) x y - ∫ u in (0 : ℝ)..s, (X u * cplx S * X u) x y) +
      ∫ u in (0 : ℝ)..s, ((X u * cplx S * X u) x y - (K u * cplx S * K u) x y) := by
    rw [intervalIntegral.integral_sub hXint hKint, ← hKforce]
    simp only [Matrix.sub_apply, hX0]
    ring
  have hnear' : (1 + (supDist x.1 y.1 : ℝ))⁻¹ ≤ (1 + q) ^ q * profAt Cpr q η x.1 y.1 s :=
    inv_le_of_near hCpr hq0 (hhU s ⟨hs0, le_rfl⟩) x.1 y.1 hnear
  have hW : 0 ≤ 4 * ε * R * (a + 1) + B * (2 / q * (2 * Cpr * q / a) ^ q) :=
    add_nonneg (by positivity) (mul_nonneg hB0 (mul_nonneg (by positivity)
      (Real.rpow_nonneg (by positivity) _)))
  have h7 := mul_le_mul_of_nonneg_right hnear' hW
  have e4 : (e + (1 + q) ^ q * (4 * ε * R * (a + 1) + B * (2 / q * (2 * Cpr * q / a) ^ q))) *
      profAt Cpr q η x.1 y.1 s = e * profAt Cpr q η x.1 y.1 s +
      (1 + q) ^ q * profAt Cpr q η x.1 y.1 s * (4 * ε * R * (a + 1) + B * (2 / q * (2 * Cpr * q / a) ^ q)) := by
    ring
  rw [hZs, e4]
  exact (norm_add_le _ _).trans (add_le_add hforce (hIF.trans h7))

end QD.Initial
