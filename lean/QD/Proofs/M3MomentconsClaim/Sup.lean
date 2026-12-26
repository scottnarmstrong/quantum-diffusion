module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real

/-!
# The substitution of (7.49) into (7.48)

§7.6, the arithmetic of the consequences (a), (b) of `M3MomentconsClaim`: a quantity `f` on the
times of the stopped interval which satisfies both inequalities of Lemma 7.12 against every upper bound of itself.
-/

public section

open scoped ENNReal

namespace QD.M3MomentconsClaim

variable {T : Type*} (live : T → Prop) (f height e : T → ℝ) (t₀ : T) (h₀ ε₃ : ℝ) (D : ℝ≥0∞)

/-- Removing the extended sum with `Δ`. -/
lemma le_of_ofReal_le_add {a x Δ : ℝ} (hx : 0 ≤ x) (hΔ : 0 ≤ Δ) {D : ℝ≥0∞} (hD : D ≤ ENNReal.ofReal Δ)
    (h : ENNReal.ofReal a ≤ ENNReal.ofReal x + D) : a ≤ x + Δ := by
  refine (ENNReal.ofReal_le_ofReal_iff (add_nonneg hx hΔ)).1 (h.trans ?_)
  rw [ENNReal.ofReal_add hx hΔ]
  gcongr

/-- The supremum `mstar`, its bound from (7.49) and the value at a full doubling from (7.48). -/
lemma doubling_bound (ht₀ : live t₀) (hf0 : ∀ t, 0 ≤ f t) (hf1 : ∀ t, live t → f t ≤ 1) (hε : 0 ≤ ε₃)
    (hdbl : ∀ t, live t → height t = 2 * h₀ → e t = (2 : ℝ) ^ (-202 : ℤ))
    (hpath : ∀ mstar : ℝ, (∀ t, live t → f t ≤ mstar) → ∀ t, live t →
      ENNReal.ofReal (f t) ≤ ENNReal.ofReal (e t * f t₀ + (1 - e t) / 101 * (10 * mstar + ε₃)) + D ∧
        ENNReal.ofReal (f t) ≤ ENNReal.ofReal (f t₀ + 10 / 101 * mstar + 1 / 101 * ε₃) + D)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hD : D ≤ ENNReal.ofReal Δ) :
    (∀ t, live t → f t ≤ 101 / 91 * (f t₀ + ε₃ / 101 + Δ)) ∧
      ∀ t, live t → height t = 2 * h₀ →
        f t ≤ ((2 : ℝ) ^ (-202 : ℤ) + 10 / 91) * f t₀ + 2 * (ε₃ + Δ) := by
  set s : Set ℝ := f '' {t | live t} with hs
  have hne : s.Nonempty := ⟨f t₀, t₀, ht₀, rfl⟩
  have hbdd : BddAbove s := ⟨1, by
    rintro _ ⟨t, ht, rfl⟩
    exact hf1 t ht⟩
  have hle : ∀ t, live t → f t ≤ sSup s := fun t ht => le_csSup hbdd ⟨t, ht, rfl⟩
  have hm0 : 0 ≤ sSup s := (hf0 t₀).trans (hle t₀ ht₀)
  have hf00 := hf0 t₀
  have hsup : sSup s ≤ f t₀ + 10 / 101 * sSup s + 1 / 101 * ε₃ + Δ := by
    refine csSup_le hne ?_
    rintro _ ⟨t, ht, rfl⟩
    exact le_of_ofReal_le_add (by positivity) hΔ hD (hpath _ hle t ht).2
  have hm : sSup s ≤ 101 / 91 * (f t₀ + ε₃ / 101 + Δ) := by linarith
  refine ⟨fun t ht => (hle t ht).trans hm, fun t ht hh => ?_⟩
  have h := (hpath _ hle t ht).1
  rw [hdbl t ht hh] at h
  set q : ℝ := (2 : ℝ) ^ (-202 : ℤ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
  have hY : 0 ≤ 10 * sSup s + ε₃ := by positivity
  have hx : 0 ≤ q * f t₀ + (1 - q) / 101 * (10 * sSup s + ε₃) :=
    add_nonneg (mul_nonneg hq0 hf00) (mul_nonneg (div_nonneg (sub_nonneg.2 hq1) (by norm_num)) hY)
  have h1 := le_of_ofReal_le_add hx hΔ hD h
  have h2 : (1 - q) / 101 * (10 * sSup s + ε₃) ≤ 1 / 101 * (10 * sSup s + ε₃) :=
    mul_le_mul_of_nonneg_right (by linarith) hY
  nlinarith

/-- **(a)**: entering value at most `1/4` and `Δ ≤ 1/10` give values below `1/2`, and below `1/4` at a full doubling. -/
lemma consequence_small (ht₀ : live t₀) (hf0 : ∀ t, 0 ≤ f t) (hf1 : ∀ t, live t → f t ≤ 1) (hε : 0 ≤ ε₃)
    (hdbl : ∀ t, live t → height t = 2 * h₀ → e t = (2 : ℝ) ^ (-202 : ℤ))
    (hpath : ∀ mstar : ℝ, (∀ t, live t → f t ≤ mstar) → ∀ t, live t →
      ENNReal.ofReal (f t) ≤ ENNReal.ofReal (e t * f t₀ + (1 - e t) / 101 * (10 * mstar + ε₃)) + D ∧
        ENNReal.ofReal (f t) ≤ ENNReal.ofReal (f t₀ + 10 / 101 * mstar + 1 / 101 * ε₃) + D)
    (hε1 : ε₃ ≤ 1) (hin : f t₀ ≤ 1 / 4) (hD : D ≤ ENNReal.ofReal (1 / 10)) (t : T) (ht : live t) :
    f t < 1 / 2 ∧ (height t = 2 * h₀ → f t < 1 / 4) := by
  have hm := (doubling_bound live f height e t₀ h₀ ε₃ D ht₀ hf0 hf1 hε hdbl hpath (by norm_num) hD).1
  refine ⟨(hm t ht).trans_lt (by linarith), fun hh => ?_⟩
  have h := (hpath _ hm t ht).1
  rw [hdbl t ht hh] at h
  set q : ℝ := (2 : ℝ) ^ (-202 : ℤ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 100 := by
    rw [hq]
    refine (zpow_le_zpow_right₀ one_le_two (show (-202 : ℤ) ≤ -7 by norm_num)).trans (by norm_num)
  have hf00 := hf0 t₀
  set B : ℝ := 101 / 91 * (f t₀ + ε₃ / 101 + 1 / 10) with hB
  have hY : 0 ≤ 10 * B + ε₃ := by positivity
  have hx : 0 ≤ q * f t₀ + (1 - q) / 101 * (10 * B + ε₃) :=
    add_nonneg (mul_nonneg hq0 hf00) (mul_nonneg (div_nonneg (sub_nonneg.2 (hq1.trans (by norm_num))) (by norm_num)) hY)
  have h1 := le_of_ofReal_le_add hx (by norm_num) hD h
  have h2 : (1 - q) / 101 * (10 * B + ε₃) ≤ 1 / 101 * (10 * B + ε₃) :=
    mul_le_mul_of_nonneg_right (by linarith) hY
  have h3 : q * f t₀ ≤ 1 / 100 * (1 / 4) := mul_le_mul hq1 hin hf00 (by norm_num)
  have h4 : B ≤ 2 / 5 := by
    rw [hB]
    linarith
  linarith

/-- The thresholds of (b): `C(ε₂^{1/200} + h₀⁻¹) ≤ δ/4`. -/
lemma threshold {C δ ε₂ h₀ : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hε : 0 < ε₂) (hε' : ε₂ ≤ (δ / (8 * C)) ^ 200)
    (hh : 8 * C / δ ≤ h₀) : C * (ε₂ ^ (1 / 200 : ℝ) + h₀⁻¹) ≤ δ / 4 := by
  have hr : 0 ≤ δ / (8 * C) := by positivity
  have h1 : ε₂ ^ (1 / 200 : ℝ) ≤ δ / (8 * C) := by
    refine (Real.rpow_le_rpow hε.le hε' (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
    norm_num
  have h2 : h₀⁻¹ ≤ δ / (8 * C) := by
    refine (inv_anti₀ (by positivity) hh).trans_eq ?_
    rw [inv_div]
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC.le).trans_eq ?_
  field_simp
  ring

end QD.M3MomentconsClaim
