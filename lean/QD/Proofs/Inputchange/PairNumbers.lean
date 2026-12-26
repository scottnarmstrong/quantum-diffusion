module

public import QD.Proofs.Inputchange.SumsFacts
public import QD.Lib.PairBounds
public import QD.Lib.Semicircle

/-!
# Proposition 12.3: the multipliers of an opposite pair

At an opposite pair `z₁ = E₁ + iη`, `conj z₂ = E₂ - iη` with `E₁, E₂ ∈ [a, b]`, the multipliers of the transform and of the
centring are bounded: `|τ/(Δ + τv_*)|, |α_τ| ≤ (κ+2)/κ` with `κ = √((4 - A²)/64)`, `A = max(|a|, |b|)`
(`QD.Lib.PairBounds.trace_bound`, `msc_bounds`), `|v_*| ≤ 1`, `|Δ| ≤ 3` (`pair_numbers`).
-/

public section

open scoped ComplexConjugate

namespace QD.Inputchange

/-- The constant `(κ+2)/κ` of the multipliers. -/
noncomputable def pairConst (a b : ℝ) : ℝ :=
  (√((4 - max |a| |b| ^ 2) / 64) + 2) / √((4 - max |a| |b| ^ 2) / 64)

lemma ratio_le {x y d k : ℝ} (hk : 0 < k) (hy : 0 ≤ y) (hxy : 0 < x + y) (h : k * (x + y) ≤ d) :
    x / d ≤ 1 / k := by
  have hd : 0 < d := lt_of_lt_of_le (mul_pos hk hxy) h
  rw [div_le_div_iff₀ hd hk, one_mul]
  nlinarith

/-- **The multipliers of an opposite pair.** -/
lemma pair_numbers {a b E₁ E₂ η τ : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) (hE₁ : E₁ ∈ Set.Icc a b)
    (hE₂ : E₂ ∈ Set.Icc a b) (hη : 0 ≤ η) (hη1 : η ≤ 1) {m₁ m₂ : ℂ}
    (hm₁ : m₁ = if 0 < η then scStieltjes ⟨E₁, η⟩ else mscBoundary E₁)
    (hm₂ : m₂ = if 0 < η then scStieltjes ⟨E₂, η⟩ else mscBoundary E₂) (hτ : 0 < τ) :
    ‖(τ : ℂ) / (specGap ⟨E₁, η⟩ ⟨E₂, -η⟩ + τ * vStarPair m₁ (conj m₂))‖ ≤ pairConst a b ∧
      ‖alphaTau τ (specGap ⟨E₁, η⟩ ⟨E₂, -η⟩) (vStarPair m₁ (conj m₂))‖ ≤ pairConst a b ∧
      ‖vStarPair m₁ (conj m₂)‖ ≤ 1 ∧ ‖specGap (⟨E₁, η⟩ : ℂ) ⟨E₂, -η⟩‖ ≤ 3 ∧ 1 ≤ pairConst a b := by
  set A := max |a| |b| with hAdef
  have hA : A < 2 := max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)
  have hA0 : 0 ≤ A := (abs_nonneg a).trans (le_max_left _ _)
  have hκ : 0 < √((4 - A ^ 2) / 64) := Real.sqrt_pos.2 (by nlinarith)
  set κ := √((4 - A ^ 2) / 64) with hκdef
  have hEA : ∀ {E}, E ∈ Set.Icc a b → |E| ≤ A := fun hE => abs_le_max_abs_abs hE.1 hE.2
  obtain ⟨k1, n1⟩ := QD.Lib.PairBounds.msc_bounds (hEA hE₁) hA hη hη1 m₁ hm₁
  obtain ⟨k2, n2⟩ := QD.Lib.PairBounds.msc_bounds (hEA hE₂) hA hη hη1 m₂ hm₂
  have htb := QD.Lib.PairBounds.trace_bound (z₁ := ⟨E₁, η⟩) (z₂ := ⟨E₂, η⟩) hκ hη rfl rfl n1 n2 k1 k2 hτ.le
  rw [conj_mk] at htb
  set Δ := specGap (⟨E₁, η⟩ : ℂ) ⟨E₂, -η⟩ with hΔ
  set vs := vStarPair m₁ (conj m₂) with hvs
  have hk : 0 < κ / (κ + 2) := by positivity
  have hP : pairConst a b = 1 / (κ / (κ + 2)) := by rw [pairConst, ← hAdef, ← hκdef]; field_simp
  have hpos : 0 < ‖Δ‖ + τ := by have := norm_nonneg Δ; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hτ.le, hP]
    exact ratio_le hk (norm_nonneg Δ) (by linarith) (by have h := htb; rwa [add_comm ‖Δ‖ τ] at h)
  · rw [alphaTau, norm_div, hP]
    exact ratio_le hk hτ.le hpos htb
  · rw [hvs, vStarPair, norm_div, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, div_le_one two_pos]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_conj]
    linarith
  · rw [hΔ, specGap, norm_div, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, div_le_iff₀ two_pos]
    refine (norm_sub_le _ _).trans ?_
    have h1 := Complex.norm_le_abs_re_add_abs_im (⟨E₁, η⟩ : ℂ)
    have h2 := Complex.norm_le_abs_re_add_abs_im (⟨E₂, -η⟩ : ℂ)
    simp only [abs_neg] at h1 h2
    have e1 := hEA hE₁
    have e2 := hEA hE₂
    rw [abs_of_nonneg hη] at h1 h2
    linarith
  · rw [hP, one_div_div, le_div_iff₀ hκ]
    linarith

end QD.Inputchange
