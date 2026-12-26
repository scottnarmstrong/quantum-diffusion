module

public import QD.Defs.M1.Semicircle
public import QD.Defs.M1.Shifted
public import QD.Lib.PairBounds
public import QD.Lib.MscLipschitz
public import QD.Lib.MomentKernel
public import QD.Lib.Semicircle

/-!
# Lemma 17.3: the parameters of the pair and the weights of the transforms

The semicircle value `v_*(z₁, z₂)` of the pair against `v_*(E)`, the size of `Δ`, and the entries of the difference of a transform
and the real transform (proof of Lemma 17.3).
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.M12Averages

/-- The bulk floor `κ` at the energies of the window of radius `A`: it is taken at the half-way radius `(A + 2)/2`. -/
@[expose] noncomputable def floorOf (A : ℝ) : ℝ := √((4 - ((A + 2) / 2) ^ 2) / 64)

lemma floorOf_pos {A : ℝ} (hA0 : 0 ≤ A) (hA : A < 2) : 0 < floorOf A := by
  refine Real.sqrt_pos.2 (div_pos ?_ (by norm_num))
  nlinarith

/-- **The parameters of the pair** `z₁ = E₁ + iη`, `z₂ = E₂ - iη` near `E`. -/
lemma pair_facts {A E E₁ E₂ η δ : ℝ} (hE : |E| ≤ A) (hA : A < 2) (hE1 : |E₁ - E| ≤ δ) (hE2 : |E₂ - E| ≤ δ)
    (hpos : 0 < η) (hηδ : η ≤ δ) (hδ : δ ≤ (2 - A) / 2) (hδ1 : δ ≤ 1) {z₁ z₂ : ℂ} (hz1 : z₁ = ⟨E₁, η⟩)
    (hz2 : z₂ = conj (⟨E₂, η⟩ : ℂ)) :
    floorOf A ≤ vStarReal E ∧ vStarReal E ≤ 1 ∧ floorOf A ≤ (vStarPair (scStieltjes z₁) (scStieltjes z₂)).re ∧
      0 ≤ (specGap z₁ z₂).re ∧ ‖specGap z₁ z₂‖ ≤ 2 * δ ∧
      ‖vStarPair (scStieltjes z₁) (scStieltjes z₂) - (vStarReal E : ℂ)‖ ≤ δ / floorOf A := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hE
  set A' := (A + 2) / 2 with hA'
  have hA'2 : A' < 2 := by rw [hA']; linarith
  have hE' : |E| ≤ A' := hE.trans (by rw [hA']; linarith)
  have hnear : ∀ E' : ℝ, |E' - E| ≤ δ → |E'| ≤ A' := by
    intro E' h
    have h1 := abs_sub_abs_le_abs_sub E' E
    rw [hA']
    linarith
  have hη : 0 ≤ η := hpos.le
  have hη1 : η ≤ 1 := hηδ.trans hδ1
  have hm : ∀ E' : ℝ, |E' - E| ≤ δ → floorOf A ≤ (QD.Lib.Moment.mval E' η).im ∧ ‖QD.Lib.Moment.mval E' η‖ ≤ 1 :=
    fun E' h => QD.Lib.PairBounds.msc_bounds (hnear E' h) hA'2 hη hη1 _ (QD.Lib.Moment.mval_eq E' η)
  have h0 : QD.Lib.Moment.mval E 0 = mscBoundary E := by rw [QD.Lib.Moment.mval_eq, ite_eq_right (lt_irrefl 0)]
  have hreal := QD.Lib.PairBounds.msc_bounds hE' hA'2 le_rfl zero_le_one _ (QD.Lib.Moment.mval_eq E 0)
  rw [h0] at hreal
  have hδ0 : 0 ≤ δ := hη.trans hηδ
  have hΔ : ‖specGap z₁ z₂‖ ≤ 2 * δ := by
    rw [specGap, norm_div, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, div_le_iff₀ two_pos]
    have e : z₁ - z₂ = (((E₁ - E) - (E₂ - E) : ℝ) : ℂ) + ((2 * η : ℝ) : ℂ) * Complex.I := by
      rw [hz1, hz2]
      apply Complex.ext
      · simp
      · simp [two_mul]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg two_pos.le hη)]
    have h := abs_sub (E₁ - E) (E₂ - E)
    linarith
  refine ⟨hreal.1, (Complex.im_le_norm _).trans hreal.2, ?_⟩
  have hs : ∀ E' : ℝ, scStieltjes ⟨E', η⟩ = QD.Lib.Moment.mval E' η := fun E' => by
    rw [QD.Lib.Moment.mval_eq, ite_eq_left hpos]
  have e1 : scStieltjes z₁ = QD.Lib.Moment.mval E₁ η := by rw [hz1, hs]
  have e2 : scStieltjes z₂ = conj (QD.Lib.Moment.mval E₂ η) := by rw [hz2, QD.Lib.Semicircle.scStieltjes_conj, hs]
  have hspec := QD.Lib.PairBounds.spec_bounds (E₁ := E₁) (E₂ := E₂) (hm E₁ hE1).1 (hm E₂ hE2).1 (hm E₁ hE1).2
    (hm E₂ hE2).2 hη
  rw [← hz1, ← hz2, ← e1, ← e2] at hspec
  refine ⟨hspec.2.1, hspec.1, hΔ, ?_⟩
  have hL : ∀ E' : ℝ, |E' - E| ≤ δ → ‖QD.Lib.Moment.mval E' η - mscBoundary E‖ ≤ δ / floorOf A := by
    intro E' h
    have hl := QD.Lib.MscLipschitz.norm_mval_sub_le (hnear E' h) hE' hA'2 hη hη1 le_rfl zero_le_one
    rw [h0] at hl
    have hk : 0 < floorOf A := floorOf_pos hA0 hA
    have hn : ‖(⟨E', η⟩ : ℂ) - ⟨E, 0⟩‖ ≤ 2 * δ := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im, sub_zero, abs_of_nonneg hη]
      linarith
    refine hl.trans ?_
    change ‖(⟨E', η⟩ : ℂ) - ⟨E, 0⟩‖ / (2 * floorOf A) ≤ _
    refine (div_le_div_of_nonneg_right hn (by positivity)).trans_eq ?_
    rw [mul_div_mul_left _ _ two_ne_zero]
  set a := QD.Lib.Moment.mval E₁ η - mscBoundary E with ha
  set b := QD.Lib.Moment.mval E₂ η - mscBoundary E with hb
  have e3 : vStarPair (scStieltjes z₁) (scStieltjes z₂) - (vStarReal E : ℂ) = (a - conj b) / (2 * Complex.I) := by
    have hv : (vStarReal E : ℂ) = (mscBoundary E - conj (mscBoundary E)) / (2 * Complex.I) := by
      rw [vStarReal, Complex.sub_conj]
      push_cast
      field_simp
    rw [vStarPair, e1, e2, hv, ha, hb, map_sub]
    ring
  rw [e3, norm_div, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, div_le_iff₀ two_pos, mul_two]
  refine (norm_sub_le _ _).trans (add_le_add (hL E₁ hE1) ?_)
  rw [Complex.norm_conj]
  exact hL E₂ hE2

/-- The difference of the weights of a transform at `(Δ, c)` and of the real transform at `v_*(E)`. -/
lemma weight_le {Δ c v : ℂ} {τ κ vs ω β δv : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) (hvs : κ ≤ vs) (hc : κ ≤ c.re) (hΔ : 0 ≤ Δ.re)
    (hβ : ‖c - (vs : ℂ)‖ ≤ β) (hv : ‖v - (ω : ℂ)‖ ≤ δv) :
    ‖(τ : ℂ) / (Δ + τ * c) * (v - c) - (((ω / vs : ℝ) : ℂ) - 1)‖ ≤
      δv / κ + |ω| * β / κ ^ 2 + (|ω| + vs) * ‖Δ‖ / (τ * κ ^ 2) := by
  set D := Δ + (τ : ℂ) * c with hD
  have hvs0 : 0 < vs := hκ.trans_le hvs
  have hDn : τ * κ ≤ ‖D‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [hD, Complex.add_re, Complex.re_ofReal_mul]
    exact (mul_le_mul_of_nonneg_left hc hτ.le).trans (le_add_of_nonneg_left hΔ)
  have hD0 : D ≠ 0 := norm_pos_iff.1 ((mul_pos hτ hκ).trans_le hDn)
  have hvsc : (vs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hvs0.ne'
  have e : (τ : ℂ) / D * (v - c) - (((ω / vs : ℝ) : ℂ) - 1) =
      ((τ : ℂ) * ((v - ω) * vs + ω * (vs - c)) - ((ω : ℂ) - vs) * Δ) / (D * vs) := by
    rw [Complex.ofReal_div]
    field_simp
    rw [hD]
    ring
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  have hδ0 : 0 ≤ δv := (norm_nonneg _).trans hv
  have hn : ‖(τ : ℂ) * ((v - ω) * vs + ω * (vs - c)) - ((ω : ℂ) - vs) * Δ‖ ≤
      τ * (δv * vs + |ω| * β) + (|ω| + vs) * ‖Δ‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hτ.le
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hvs0.le]
        exact mul_le_mul_of_nonneg_right hv hvs0.le
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev]
        exact mul_le_mul_of_nonneg_left hβ (abs_nonneg _)
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans_eq ?_) (norm_nonneg _)
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hvs0.le]
  have hd : τ * κ * vs ≤ ‖D * (vs : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hvs0.le]
    exact mul_le_mul_of_nonneg_right hDn hvs0.le
  have hd0 : 0 < τ * κ * vs := mul_pos (mul_pos hτ hκ) hvs0
  rw [e, norm_div]
  refine (div_le_div₀ ?_ hn hd0 hd).trans ?_
  · exact add_nonneg (mul_nonneg hτ.le (add_nonneg (mul_nonneg hδ0 hvs0.le) (mul_nonneg (abs_nonneg _) hβ0)))
      (mul_nonneg (add_nonneg (abs_nonneg _) hvs0.le) (norm_nonneg _))
  have e2 : (τ * (δv * vs + |ω| * β) + (|ω| + vs) * ‖Δ‖) / (τ * κ * vs) =
      δv / κ + |ω| * β / (κ * vs) + (|ω| + vs) * ‖Δ‖ / (τ * κ * vs) := by
    field_simp
  rw [e2]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · rw [sq]
    exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) hβ0) (mul_pos hκ hκ)
      (mul_le_mul_of_nonneg_left hvs hκ.le)
  · refine div_le_div_of_nonneg_left (mul_nonneg (add_nonneg (abs_nonneg _) hvs0.le) (norm_nonneg _))
      (mul_pos hτ (pow_pos hκ 2)) ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hvs (mul_pos hτ hκ).le

end QD.M12Averages
