module

public import QD.Statements.M1.WalkScalarClaim
public import QD.Statements.P1.MscEquationClaim
public import QD.Lib.Walk
public import QD.Lib.Semicircle
public import Mathlib.Analysis.Complex.Exponential

/-!
# Proof of `WalkScalarClaim`: scalar bounds of the walk resolvent

Every value `m = msc(z)` in the statement is a root of `m² + z m + 1 = 0` whose imaginary part has the sign of the side of `z`.
All scalar bounds follow from this; the matrix clauses follow from `‖S‖ ≤ 1`, `‖2S - 1‖ ≤ 1` and the range of `S`.
With `c₀ = (4 - A²)^{1/2}/8`, `A = max |a| |b|`, the constants are `c = 4 c₀²/9` and `C = 2/c`.
The input `MscEquationClaim` is a declared dependency of the statement; the facts of `msc` used here come from
`QD.Lib.Semicircle`.
-/

public section

open Complex
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.WalkScalarClaim

open QD.Lib.Walk QD.Lib.Semicircle

/-- `s / |λ| ≤ exp(-c (τ + η))` when `|λ| ≥ 1 + η`, `τ = 1 - s` and `c ≤ 1/2`. -/
lemma div_le_exp {s η l c : ℝ} (hs1 : s ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hl : 1 + η ≤ l)
    (hc : c ≤ 1 / 2) : s / l ≤ Real.exp (-c * (1 - s + η)) := by
  have h1 : s ≤ Real.exp (-(1 - s)) := by
    have := Real.add_one_le_exp (-(1 - s))
    linarith
  have h2 : l⁻¹ ≤ Real.exp (-(η / 2)) := by
    have h3 : Real.exp (η / 2) ≤ 1 + η := by
      refine (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) (h3.trans hl)
  rw [div_eq_mul_inv]
  refine (mul_le_mul h1 h2 (inv_nonneg.2 (by linarith)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h4 : 0 ≤ (1 - c) * (1 - s) := mul_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ (1 / 2 - c) * η := mul_nonneg (by linarith) hη0
  linear_combination h4 + h5

/-- The ratio `μ/(2 - μ)` of the expansion for equal signs. -/
lemma norm_ratio_le {μ : ℂ} {δ : ℝ} (hμ : ‖μ‖ ≤ 1) (hre : μ.re ≤ 1 - δ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    1 ≤ ‖2 - μ‖ ∧ ‖μ / (2 - μ)‖ ≤ 1 - 2 * δ / 9 := by
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  have hlow : 1 ≤ ‖2 - μ‖ := by
    have := norm_sub_norm_le (2 : ℂ) μ
    linarith
  have hup : ‖2 - μ‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith)
  refine ⟨hlow, ?_⟩
  have hsq : ‖2 - μ‖ ^ 2 = 4 - 4 * μ.re + ‖μ‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp
    ring
  have hq : 0 ≤ 1 - 2 * δ / 9 := by linarith
  rw [norm_div, div_le_iff₀ (lt_of_lt_of_le one_pos hlow)]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hq (norm_nonneg _))).1 ?_
  have h9 : ‖2 - μ‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg (2 - μ)]
  have h10 : δ * ‖2 - μ‖ ^ 2 ≤ δ * 9 := mul_le_mul_of_nonneg_left h9 hδ0
  have h11 : 0 ≤ δ ^ 2 * ‖2 - μ‖ ^ 2 := by positivity
  rw [mul_pow]
  linear_combination (4 / 9 : ℝ) * h10 + (4 / 81 : ℝ) * h11 - hsq + 4 * hre

/-- Opposite signs: `λ = 1 + Δ/v_*` with `Re v_* ≥ c₀`, `|v_*| ≤ 1`, and the two-sided bound (5.8). -/
lemma opposite_signs {m₁ m₂ z₁ z₂ lam : ℂ} {s c₀ κ : ℝ} (hr1 : m₁ * m₁ + z₁ * m₁ + 1 = 0)
    (hr2 : m₂ * m₂ + z₂ * m₂ + 1 = 0) (hn1 : ‖m₁‖ ≤ 1) (hn2 : ‖m₂‖ ≤ 1) (hlamdef : lam = (m₁ * m₂)⁻¹)
    (hlam1 : 1 ≤ ‖lam‖) (hy1 : c₀ ≤ m₁.im) (hy2 : c₀ ≤ -m₂.im) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (hκ : 0 < κ) (hκc₀ : κ ≤ c₀) (hκ4 : κ ≤ 1 / 4) :
    let Δ : ℂ := specGap z₁ z₂
    let vs : ℂ := vStarPair m₁ m₂
    vs ≠ 0 ∧ lam = 1 + Δ / vs ∧ κ ≤ vs.re ∧ ‖vs‖ ≤ 2 / κ ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        κ * (‖Δ‖ + (1 - s) + 1 - u) ≤ ‖lam - s * u‖ ∧ ‖lam - s * u‖ ≤ 2 / κ * (‖Δ‖ + (1 - s) + 1 - u) := by
  intro Δ vs
  have hm1 : m₁ ≠ 0 := by
    rintro rfl
    simp at hr1
  have hm2 : m₂ ≠ 0 := by
    rintro rfl
    simp at hr2
  have hC1 : 1 ≤ 2 / κ := by
    rw [le_div_iff₀ hκ]
    linarith
  have hvsdef : vs = (m₁ - m₂) / (2 * I) := rfl
  have hvsre : vs.re = (m₁.im - m₂.im) / 2 := by
    rw [hvsdef, div_mul_eq_div_div, div_I]
    simp
  have hre : c₀ ≤ vs.re := by
    rw [hvsre]
    linarith
  have hvs : vs ≠ 0 := by
    intro h0
    rw [h0, zero_re] at hre
    linarith
  have hvsn : ‖vs‖ ≤ 1 := by
    rw [hvsdef, norm_div, norm_mul, norm_I, mul_one, show ‖(2 : ℂ)‖ = 2 by simp, div_le_one two_pos]
    exact (norm_sub_le _ _).trans (by linarith)
  have hΔ : Δ = vs * (lam - 1) := by
    have hz1 : z₁ = -(m₁ + m₁⁻¹) := by
      field_simp
      linear_combination hr1
    have hz2 : z₂ = -(m₂ + m₂⁻¹) := by
      field_simp
      linear_combination hr2
    change (z₁ - z₂) / (2 * I) = (m₁ - m₂) / (2 * I) * (lam - 1)
    rw [hz1, hz2, hlamdef]
    field_simp
    ring
  have hlam' : lam - 1 = Δ / vs := by
    rw [hΔ, mul_div_cancel_left₀ _ hvs]
  refine ⟨hvs, by rw [← hlam']; ring, hκc₀.trans hre, hvsn.trans hC1, fun u hu0 hu1 => ?_⟩
  have hsu : s * u ≤ 1 := (mul_le_of_le_one_left hu0 hs1).trans hu1
  have hnsu : ‖((s : ℂ) * (u : ℂ))‖ = s * u := by
    rw [← ofReal_mul, norm_real, Real.norm_of_nonneg (mul_nonneg hs0 hu0)]
  have hn1su : ‖(1 : ℂ) - (s : ℂ) * (u : ℂ)‖ = 1 - s * u := by
    rw [← ofReal_mul, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (sub_nonneg.2 hsu)]
  have hlow : 1 - s * u ≤ ‖lam - s * u‖ := by
    have := norm_sub_norm_le lam ((s : ℂ) * (u : ℂ))
    rw [hnsu] at this
    linarith
  have hT : (1 - s) + 1 - u ≤ 2 * (1 - s * u) := by
    have h3 : 0 ≤ s * (1 - u) := mul_nonneg hs0 (sub_nonneg.2 hu1)
    have h4 : 0 ≤ u * (1 - s) := mul_nonneg hu0 (sub_nonneg.2 hs1)
    linear_combination h3 + h4
  have hT' : 1 - s * u ≤ (1 - s) + 1 - u := by
    have h4 : 0 ≤ (1 - u) * (1 - s) := mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hs1)
    linear_combination h4
  have hT0 : 0 ≤ (1 - s) + 1 - u := by linarith
  have hΔ0 : 0 ≤ ‖Δ‖ := norm_nonneg _
  constructor
  · have h3 : ‖lam - 1‖ ≤ 2 * ‖lam - s * u‖ := by
      have : lam - 1 = (lam - s * u) - (1 - s * u) := by ring
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      rw [hn1su]
      linarith
    have h4 : ‖Δ‖ ≤ 2 * ‖lam - s * u‖ := by
      rw [hΔ, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hvsn).trans h3
    have h5 : ‖Δ‖ + (1 - s) + 1 - u ≤ 4 * ‖lam - s * u‖ := by linarith
    have h6 : κ * (‖Δ‖ + (1 - s) + 1 - u) ≤ κ * (4 * ‖lam - s * u‖) := mul_le_mul_of_nonneg_left h5 hκ.le
    have h7 : κ * (4 * ‖lam - s * u‖) ≤ (1 / 4) * (4 * ‖lam - s * u‖) :=
      mul_le_mul_of_nonneg_right hκ4 (mul_nonneg (by norm_num) (norm_nonneg _))
    linarith
  · have h3 : ‖lam - s * u‖ ≤ ‖Δ‖ / c₀ + (1 - s * u) := by
      have : lam - s * u = (lam - 1) + (1 - s * u) := by ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [hn1su, hlam', norm_div]
      refine add_le_add (div_le_div_of_nonneg_left (norm_nonneg _) hc₀ ?_) le_rfl
      exact hre.trans (re_le_norm _)
    have h4 : 1 ≤ c₀⁻¹ := (one_le_inv₀ hc₀).2 hc₀1
    have h5 : c₀⁻¹ ≤ 2 / κ := by
      have h8 := inv_anti₀ hκ hκc₀
      have h9 : 0 ≤ κ⁻¹ := inv_nonneg.2 hκ.le
      rw [div_eq_mul_inv]
      linarith
    have h6 : (1 - s) + 1 - u ≤ c₀⁻¹ * ((1 - s) + 1 - u) := le_mul_of_one_le_left hT0 h4
    have h7 : ‖lam - s * u‖ ≤ c₀⁻¹ * (‖Δ‖ + (1 - s) + 1 - u) := by
      rw [div_eq_inv_mul] at h3
      linear_combination h3 + hT' + h6
    refine h7.trans (mul_le_mul_of_nonneg_right h5 ?_)
    linarith

/-- Equal signs: `Re(m₁ m₂) ≤ 1 - 2 c₀²`. -/
lemma re_mul_le {m₁ m₂ : ℂ} {c₀ : ℝ} (hn1 : ‖m₁‖ ≤ 1) (hn2 : ‖m₂‖ ≤ 1) (hy1 : c₀ ≤ |m₁.im|) (hy2 : c₀ ≤ |m₂.im|)
    (hsign : 0 ≤ m₁.im * m₂.im) (hc₀ : 0 ≤ c₀) : (m₁ * m₂).re ≤ 1 - 2 * c₀ ^ 2 := by
  have hyy : c₀ ^ 2 ≤ m₁.im * m₂.im := by
    rw [sq, ← abs_of_nonneg hsign, abs_mul]
    exact mul_le_mul hy1 hy2 hc₀ (abs_nonneg _)
  have hx : ∀ m : ℂ, ‖m‖ ≤ 1 → c₀ ≤ |m.im| → m.re ^ 2 ≤ 1 - c₀ ^ 2 := by
    intro m hn hy
    have h1 : m.re ^ 2 + m.im ^ 2 ≤ 1 := by
      have : normSq m ≤ 1 := by
        rw [normSq_eq_norm_sq]
        exact pow_le_one₀ (norm_nonneg _) hn
      rw [normSq_apply] at this
      linear_combination this
    have h2 : c₀ ^ 2 ≤ m.im ^ 2 := by
      rw [← sq_abs m.im]
      exact pow_le_pow_left₀ hc₀ hy 2
    linarith
  have h1 := hx m₁ hn1 hy1
  have h2 := hx m₂ hn2 hy2
  have h3 := two_mul_le_add_sq m₁.re m₂.re
  rw [mul_re]
  linarith

/-- A number outside the open unit disc and different from `1` is at distance more than `1/2` from `1/2`. -/
lemma half_lt_norm_sub_half {lam : ℂ} (hlam1 : 1 ≤ ‖lam‖) (hlamne : lam ≠ 1) : (1 / 2 : ℝ) < ‖lam - 2⁻¹‖ := by
  have h3 : 1 ≤ normSq lam := by
    rw [normSq_eq_norm_sq]
    exact one_le_pow₀ hlam1
  have h4 : lam.re < normSq lam := by
    refine lt_of_le_of_ne ?_ fun h5 => hlamne ?_
    · refine (re_le_norm lam).trans ?_
      rw [normSq_eq_norm_sq]
      exact le_self_pow₀ hlam1 two_ne_zero
    · rw [normSq_apply] at h3 h5
      have h6 : lam.re = 1 := by nlinarith [sq_nonneg (lam.re - 1), sq_nonneg lam.im]
      have h7 : lam.im = 0 := by
        rw [h6] at h5
        exact mul_self_eq_zero.1 (by linarith)
      exact Complex.ext h6 h7
  have h8 : (1 / 2 : ℝ) ^ 2 < ‖lam - 2⁻¹‖ ^ 2 := by
    have h9 : normSq (lam - 2⁻¹) = normSq lam - lam.re + 1 / 4 := by
      rw [normSq_apply, normSq_apply]
      simp
      ring
    rw [← normSq_eq_norm_sq, h9]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h8

variable {Λ : Finset (Fin 3 → ℤ)}

/-- `λ - s S` is invertible with `‖(λ - s S)⁻¹‖ ≤ (τ + η)⁻¹` when `|λ| ≥ 1 + η` and `‖S‖ ≤ 1`. -/
lemma walk_resolvent {S : Matrix Λ Λ ℂ} (hS : ‖S‖ ≤ 1) {lam : ℂ} {s η : ℝ} (hs0 : 0 ≤ s) (hlam : 1 + η ≤ ‖lam‖)
    (hτη : 0 < 1 - s + η) :
    IsUnit (lam • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • S) ∧ ‖(lam • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • S)⁻¹‖ ≤ (1 - s + η)⁻¹ := by
  have hsS : ‖(s : ℂ) • S‖ ≤ s := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg hs0]
    exact mul_le_of_le_one_right hs0 hS
  have hs' : s < ‖lam‖ := by linarith
  obtain ⟨hu, hn⟩ := isUnit_and_norm_inv_le hsS hs'
  exact ⟨hu, hn.trans (inv_anti₀ hτη (by linarith))⟩

/-- `λ - S` is invertible when `S = (1 + B)/2`, `‖B‖ ≤ 1`, `|λ| ≥ 1` and `λ ≠ 1`. -/
lemma walk_resolvent_one {S B : Matrix Λ Λ ℂ} (hSB : S = (2⁻¹ : ℂ) • (1 + B)) (hB : ‖B‖ ≤ 1) {lam : ℂ} (hlam1 : 1 ≤ ‖lam‖)
    (hlamne : lam ≠ 1) : IsUnit (lam • (1 : Matrix Λ Λ ℂ) - S) := by
  have hB2 : ‖(2⁻¹ : ℂ) • B‖ ≤ 1 / 2 := by
    rw [norm_smul, norm_inv, show ‖(2 : ℂ)‖ = 2 by simp]
    linarith
  have hu := (isUnit_and_norm_inv_le hB2 (half_lt_norm_sub_half hlam1 hlamne)).1
  have : lam • (1 : Matrix Λ Λ ℂ) - S = (lam - 2⁻¹) • (1 : Matrix Λ Λ ℂ) - (2⁻¹ : ℂ) • B := by
    rw [hSB]
    module
  rw [this]
  exact hu

/-- (5.9): the entries of `(1 - μ S)⁻¹` decay exponentially when `|μ| ≤ 1`, `Re μ ≤ 1 - δ` and `S = (1 + B)/2` with
`B` of norm at most one and range one. -/
lemma walk_same_signs {S B : Matrix Λ Λ ℂ} (hSB : S = (2⁻¹ : ℂ) • (1 + B)) (hB : ‖B‖ ≤ 1)
    (hrange : ∀ x y : Λ, B x y ≠ 0 → supDist x.1 y.1 ≤ 1) {μ : ℂ} {δ κ : ℝ} (hμ : ‖μ‖ ≤ 1) (hre : μ.re ≤ 1 - δ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hκ : 0 < κ) (hκδ : κ = 2 * δ / 9) :
    IsUnit (1 - μ • S) ∧ ∀ x y : Λ, ‖(1 - μ • S)⁻¹ x y‖ ≤ 2 / κ * Real.exp (-κ * (supDist x.1 y.1 : ℝ)) := by
  obtain ⟨hlow, hρ⟩ := norm_ratio_le hμ hre hδ0 hδ1
  rw [← hκδ] at hρ
  have h2μ : (2 : ℂ) - μ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlow
    linarith
  set ρ : ℂ := μ / (2 - μ) with hρdef
  have hρB : ‖ρ • B‖ ≤ 1 - κ := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hB).trans hρ
  have hq1 : 1 - κ < 1 := by linarith
  have hfac : 1 - μ • S = ((2 - μ) / 2) • (1 - ρ • B) := by
    have h1 : (2 - μ) / 2 * ρ = μ / 2 := by
      rw [hρdef]
      field_simp
    rw [smul_sub, smul_smul, h1, hSB]
    module
  have hX : IsUnit (1 - ρ • B) := by
    have := (isUnit_and_norm_inv_le (a := 1) hρB (by rwa [norm_one])).1
    rwa [one_smul] at this
  have hinv : (1 - μ • S) * ((2 / (2 - μ)) • (1 - ρ • B)⁻¹) = 1 := by
    have h1 : (2 - μ) / 2 * (2 / (2 - μ)) = 1 := by field_simp
    rw [hfac, smul_mul_smul_comm, h1, one_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hX)]
  refine ⟨IsUnit.of_mul_eq_one _ hinv, fun x y => ?_⟩
  rw [Matrix.inv_eq_right_inv hinv, Matrix.smul_apply, smul_eq_mul, norm_mul]
  have hent := norm_inv_one_sub_apply_le hρB hq1 (fun x y : Λ => supDist x.1 y.1) (fun x => supDist_self _)
    (fun x y z => supDist_triangle _ _ _) (fun x y hxy => hrange x y fun h0 => hxy (by simp [h0])) x y
  rw [sub_sub_cancel] at hent
  have hpow : (1 - κ) ^ supDist x.1 y.1 ≤ Real.exp (-κ * (supDist x.1 y.1 : ℝ)) := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg κ) _
  have hpre : ‖2 / (2 - μ)‖ ≤ 2 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by simp]
    exact div_le_self two_pos.le hlow
  refine (mul_le_mul hpre (hent.trans (mul_le_mul_of_nonneg_right hpow (inv_nonneg.2 hκ.le)))
    (norm_nonneg _) two_pos.le).trans_eq ?_
  ring

theorem proof : QD.MscEquationClaim.Stmt → QD.WalkScalarClaim.Stmt := by
  intro _ a b ha hab hb
  set A : ℝ := max |a| |b| with hAdef
  have hA2 : A < 2 := by
    refine max_lt (abs_lt.2 ⟨ha, ?_⟩) (abs_lt.2 ⟨?_, hb⟩) <;> linarith
  have hA0 : 0 ≤ A := (abs_nonneg a).trans (le_max_left _ _)
  have hIcc : ∀ E ∈ Set.Icc a b, |E| ≤ A := by
    intro E hE
    refine abs_le.2 ⟨?_, ?_⟩
    · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans hE.1)
    · exact hE.2.trans ((le_abs_self b).trans (le_max_right _ _))
  set c₀ : ℝ := Real.sqrt (4 - A ^ 2) / 8 with hc₀def
  have h4A : 0 < 4 - A ^ 2 := by nlinarith
  have hc₀ : 0 < c₀ := by
    have := Real.sqrt_pos.2 h4A
    positivity
  have hc₀sq : c₀ ^ 2 = (4 - A ^ 2) / 64 := by
    rw [hc₀def, div_pow, Real.sq_sqrt h4A.le]
    norm_num
  have hc₀4 : c₀ ≤ 1 / 4 := by nlinarith
  set κ : ℝ := 4 * c₀ ^ 2 / 9 with hκdef
  have hκ : 0 < κ := by positivity
  have hsqle : c₀ ^ 2 ≤ c₀ / 4 := by nlinarith
  have hκc₀ : κ ≤ c₀ := by
    rw [hκdef]
    linarith
  have hκ4 : κ ≤ 1 / 4 := hκc₀.trans hc₀4
  have hκinv : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ).2 (by linarith)
  have hC1 : 1 ≤ 2 / κ := by
    rw [div_eq_mul_inv]
    linarith
  -- the facts on one value of `msc`
  have one : ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 → ∀ (up : Bool) (z m : ℂ),
      z = ⟨E, if up then η else -η⟩ →
      m = (if 0 < η then scStieltjes z else if up then mscBoundary E else conj (mscBoundary E)) →
      m * m + z * m + 1 = 0 ∧ (if up then 0 < m.im else m.im < 0) ∧ c₀ ≤ |m.im| ∧ |m.im| ≤ 1 ∧
        (‖m‖ ^ 2)⁻¹ = 1 + η / |m.im| ∧ ‖m‖ ≤ 1 := by
    intro E η hE hη0 hη1 up z m hz hm
    have hEA := hIcc E hE
    obtain ⟨hroot, hsign, hm0, hside⟩ := param_root (hEA.trans_lt hA2) hη0 up z m hz hm
    have hzre : z.re = E := by rw [hz]
    have hzim : |z.im| = η := by
      rw [hz]
      cases up <;> simp [abs_of_nonneg hη0]
    obtain ⟨h1, h2, h3⟩ := root_bounds (A := A) hroot (hzre ▸ hEA) hA2 (hzim ▸ hη1) hsign hm0
    refine ⟨hroot, hside, ?_, (abs_im_le_norm m).trans h1, hzim ▸ h2, h1⟩
    rw [← hc₀sq] at h3
    have := abs_le_abs_of_nonneg hc₀.le (le_of_sq_le_sq (h3.trans_eq (sq_abs _).symm) (abs_nonneg _))
    rwa [abs_of_pos hc₀, abs_abs] at this
  refine ⟨κ, 2 / κ, hκ, by positivity, ?_, ?_⟩
  · intro E η hE hη0 hη1 up z m
    obtain ⟨-, -, h1, h2, h3, h4⟩ := one E η hE hη0 hη1 up z m rfl rfl
    exact ⟨hκc₀.trans h1, h2.trans hC1, h3, h4⟩
  intro E₁ E₂ η hE₁ hE₂ hη0 hη1 up₁ up₂ z₁ z₂ m₁ m₂ lam s hs0 hs1 τ h
  obtain ⟨hr1, hside1, hy1, hy1', hinv1, hn1⟩ := one E₁ η hE₁ hη0 hη1 up₁ z₁ m₁ rfl rfl
  obtain ⟨hr2, hside2, hy2, hy2', hinv2, hn2⟩ := one E₂ η hE₂ hη0 hη1 up₂ z₂ m₂ rfl rfl
  have hm1 : m₁ ≠ 0 := by
    intro h0
    rw [h0] at hr1
    simp at hr1
  have hm2 : m₂ ≠ 0 := by
    intro h0
    rw [h0] at hr2
    simp at hr2
  have hlamdef : lam = (m₁ * m₂)⁻¹ := rfl
  have sqb : ∀ m : ℂ, m ≠ 0 → |m.im| ≤ 1 → c₀ ≤ |m.im| → (‖m‖ ^ 2)⁻¹ = 1 + η / |m.im| → ‖m‖ ^ 2 ≤ (1 + η)⁻¹ := by
    intro m _ hy' hy hinv
    have hypos : 0 < |m.im| := hc₀.trans_le hy
    have : 1 + η ≤ (‖m‖ ^ 2)⁻¹ := by
      rw [hinv]
      have : η ≤ η / |m.im| := by
        rw [le_div_iff₀ hypos]
        exact mul_le_of_le_one_right hη0 hy'
      linarith
    have h' := inv_anti₀ (by linarith) this
    rwa [inv_inv] at h'
  have hlam : 1 + η ≤ ‖lam‖ := by
    have h1 := sqb m₁ hm1 hy1' hy1 hinv1
    have h2 := sqb m₂ hm2 hy2' hy2 hinv2
    have h3 : ‖m₁‖ * ‖m₂‖ ≤ (1 + η)⁻¹ := by
      have h4 := two_mul_le_add_sq ‖m₁‖ ‖m₂‖
      linarith
    have h5 : 0 < ‖m₁‖ * ‖m₂‖ := mul_pos (norm_pos_iff.2 hm1) (norm_pos_iff.2 hm2)
    have h6 := inv_anti₀ h5 h3
    rw [inv_inv] at h6
    rwa [hlamdef, norm_inv, norm_mul]
  have hlam1 : 1 ≤ ‖lam‖ := by linarith
  have hτ : τ = 1 - s := rfl
  have hτ0 : 0 ≤ τ := by rw [hτ]; linarith
  have hh : h ^ 2 = (τ + η)⁻¹ := by
    change ((τ + η) ^ (-(1 / 2 : ℝ))) ^ 2 = (τ + η)⁻¹
    rw [← Real.rpow_mul_natCast (add_nonneg hτ0 hη0)]
    norm_num [Real.rpow_neg_one]
  -- opposite signs
  have opp : up₁ = true → up₂ = false →
      let Δ : ℂ := specGap z₁ z₂
      let vs : ℂ := vStarPair m₁ m₂
      vs ≠ 0 ∧ lam = 1 + Δ / vs ∧ κ ≤ vs.re ∧ ‖vs‖ ≤ 2 / κ ∧
        ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
          κ * (‖Δ‖ + τ + 1 - u) ≤ ‖lam - s * u‖ ∧ ‖lam - s * u‖ ≤ 2 / κ * (‖Δ‖ + τ + 1 - u) := by
    intro h1 h2
    rw [h1] at hside1
    rw [h2] at hside2
    simp only [↓reduceIte, Bool.false_eq_true] at hside1 hside2
    rw [abs_of_pos hside1] at hy1
    rw [abs_of_neg hside2] at hy2
    exact opposite_signs hr1 hr2 hn1 hn2 hlamdef hlam1 hy1 hy2 hs0 hs1 hc₀ (by linarith) hκ hκc₀ hκ4
  -- equal signs
  have same : up₁ = up₂ → ((s : ℂ) / lam).re ≤ 1 - 2 * c₀ ^ 2 := by
    intro hup
    have hsign : 0 ≤ m₁.im * m₂.im := by
      rw [← hup] at hside2
      cases up₁
      · simp only [Bool.false_eq_true, ↓reduceIte] at hside1 hside2
        exact mul_nonneg_of_nonpos_of_nonpos hside1.le hside2.le
      · simp only [↓reduceIte] at hside1 hside2
        exact mul_nonneg hside1.le hside2.le
    have hprod := re_mul_le hn1 hn2 hy1 hy2 hsign hc₀.le
    have heq : (s : ℂ) / lam = (s : ℂ) * (m₁ * m₂) := by
      rw [hlamdef, div_inv_eq_mul]
    rw [heq, re_ofReal_mul]
    have h4 : 0 ≤ 1 - 2 * c₀ ^ 2 := by linarith
    exact (mul_le_mul_of_nonneg_left hprod hs0).trans (mul_le_of_le_one_left h4 hs1)
  have hκδ : κ ≤ 2 * c₀ ^ 2 := by
    rw [hκdef]
    linarith [sq_nonneg c₀]
  refine ⟨fun _ => ⟨hlam, ?_⟩, ?_, opp, fun hup => (same hup).trans (by linarith)⟩
  · have hexp : -κ / h ^ 2 = -κ * (1 - s + η) := by
      rw [hh, div_inv_eq_mul, hτ]
    rw [hexp, norm_div, norm_real, Real.norm_of_nonneg hs0]
    exact div_le_exp hs1 hη0 hη1 hlam (by linarith)
  intro cstar hcstar _ Λ _ cf hcf hdeg S
  have hcf0 : ∀ x j, 0 ≤ cf x j := fun x j => hcstar.le.trans (hcf x j)
  obtain ⟨B, hSB, hB, hS, hpsd, hpsd', hrange⟩ := walkMatrix_facts (Λ := Λ) hcf0 hdeg
  refine ⟨hpsd, hpsd', fun hτη => ?_, fun h1 h2 _ hgap => ?_, fun hup => ?_⟩
  · obtain ⟨hu, hn⟩ := walk_resolvent hS hs0 hlam hτη
    refine ⟨hu, ?_⟩
    rw [hh]
    exact hn
  · obtain ⟨hvs, hlamv, -⟩ := opp h1 h2
    refine walk_resolvent_one hSB hB hlam1 fun h0 => ?_
    rw [h0] at hlamv
    have : specGap z₁ z₂ / vStarPair m₁ m₂ = 0 := by linear_combination -hlamv
    rcases div_eq_zero_iff.1 this with h3 | h3
    · exact hgap h3
    · exact hvs h3
  · have hμ1 : ‖(s : ℂ) / lam‖ ≤ 1 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hs0]
      exact div_le_one_of_le₀ (hs1.trans hlam1) (norm_nonneg _)
    refine walk_same_signs hSB hB hrange hμ1 (same hup) (mul_nonneg zero_le_two (sq_nonneg _)) (by linarith) hκ ?_
    rw [hκdef]
    ring

end QD.WalkScalarClaim
