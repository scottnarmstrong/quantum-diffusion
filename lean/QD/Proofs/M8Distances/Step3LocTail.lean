module

public import QD.Proofs.M8Distances.Step3Tail
public import QD.Proofs.M8Distances.Step3
public import QD.Defs.M3.Increments

/-!
# Lemma 13.8, Step 3 (Step 3 ): the far entries of a group increment

"The tails of the integrated coefficients satisfy the estimate of that step by the scalar exponential martingale inequality
applied entrywise to the stopped coefficients of Step 1. More precisely, the square root of the bracket per entry is at most
`(7n³M²)^{1/2} ℓ_in^{-10⁶C_vol}`, and the drift integral is bounded by the same quantity."

`group_far_tail`: for an increment `I` over a group `𝒮` of roots up to a stopping time `σ ≤ s_in + 1`
(`QD.M3.IsGroupIncrement`), whose noise coefficients have entries `≤ δ` and whose drift has entries `≤ δ_D` on a set `far` of
pairs (outside the enlargement of the group) on `(s_in, σ]`, conditionally on `A ∈ ℱ_{s_in}`, some far entry of `I_t - I_{s_in}`,
`s_in ≤ t ≤ σ`, exceeds `2√(2w)K + δ_D` with `K = (#directions + 1)^{1/2} δ` with probability at most `2·#(Λ × Λ × Bool)·e^{-w}`.
It applies `family_tail` (`QD.Lib.ExpBracket.abs_tail`, from `ItoFormula` and `SupermartingaleMaximal`) to the
real and imaginary parts of the far entries of the martingale part; the drift part is bounded pathwise
(`norm_matTimeIntegral_entry_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

/-- An entry of the time integral of a matrix process over `[s₀, t]` is at most `δ (t - s₀)` when that entry is at most `δ` on
`(s₀, t]`. -/
lemma norm_matTimeIntegral_entry_le {D : ℝ≥0 → Matrix Λ Λ ℂ} {s₀ t : ℝ≥0} (hst : s₀ ≤ t) {δ : ℝ} {x y : Λ}
    (hD : ∀ u : ℝ≥0, s₀ < u → u ≤ t → ‖D u x y‖ ≤ δ) :
    ‖M3.matTimeIntegral D s₀ t x y‖ ≤ δ * ((t : ℝ) - s₀) := by
  have hst' : (s₀ : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s₀ : ℝ)) (b := (t : ℝ)) (C := δ)
    (f := fun s : ℝ => D s.toNNReal x y) fun s hs => by
      rw [Set.uIoc_of_le hst'] at hs
      have hs0 : 0 ≤ s := (NNReal.coe_nonneg s₀).trans hs.1.le
      refine hD _ ?_ ?_
      · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs0]
        exact hs.1
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]
        exact hs.2
  rw [abs_of_nonneg (sub_nonneg.2 hst')] at h
  exact h

/-- The square of the real or imaginary part of an entry is at most the square of its modulus. -/
lemma entryPart_sq_le (e : Λ × Λ × Bool) (Z : Matrix Λ Λ ℂ) : entryPart e Z ^ 2 ≤ ‖Z e.1 e.2.1‖ ^ 2 := by
  obtain ⟨x, y, b⟩ := e
  rw [entryPart_apply, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  cases b
  · exact Complex.abs_im_le_norm _
  · exact Complex.abs_re_le_norm _

/-- The bracket of a far entry of the cut noise of a group increment on `[s_in, t]`, `t ≤ σ ≤ s_in + 1`, is at most
`(#directions + 1) δ²`. -/
lemma far_bracket_le {𝒮 : Finset (Root Λ)} {sIn t σ₀ : ℝ≥0} (hst : sIn ≤ t) (htσ : t ≤ σ₀) (hσ1 : (σ₀ : ℝ) ≤ sIn + 1)
    {N : CubeDirection Λ M → ℝ≥0 → Matrix Λ Λ ℂ} {δ : ℝ} (e : Λ × Λ × Bool)
    (hN : ∀ ι s, ι.root ∈ 𝒮 → sIn < s → s ≤ σ₀ → ‖N ι s e.1 e.2.1‖ ≤ δ) :
    timeIntegral (fun s => ∑ ι, entryPart e (if ι.root ∈ 𝒮 ∧ sIn < s ∧ s ≤ σ₀ then N ι s else 0) ^ 2) sIn t ≤
      (√(Fintype.card (CubeDirection Λ M) + 1) * δ) ^ 2 := by
  have hb : ∀ s : ℝ≥0, sIn < s → s ≤ t →
      ∑ ι, entryPart e (if ι.root ∈ 𝒮 ∧ sIn < s ∧ s ≤ σ₀ then N ι s else 0) ^ 2 ≤
        (Fintype.card (CubeDirection Λ M) : ℝ) * δ ^ 2 := fun s h1 h2 => by
    calc _ ≤ ∑ _ι : CubeDirection Λ M, δ ^ 2 := Finset.sum_le_sum fun ι _ => by
          refine (entryPart_sq_le e _).trans ?_
          split_ifs with hc
          · exact pow_le_pow_left₀ (norm_nonneg _) (hN ι s hc.1 hc.2.1 hc.2.2) 2
          · simpa using sq_nonneg δ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (timeIntegral_sum_sq_le hst hb).trans ?_
  have ht : (t : ℝ) ≤ σ₀ := NNReal.coe_le_coe.2 htσ
  have hst' : (sIn : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hc0 : 0 ≤ (Fintype.card (CubeDirection Λ M) : ℝ) * δ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (show (t : ℝ) - sIn ≤ 1 by linarith) hc0, sq_nonneg δ]

/-- **The far entries of a group increment** (proof of Lemma 13.8). See the module docstring. -/
theorem group_far_tail (hItoF : QD.ItoFormula.Stmt) (hVille : QD.SupermartingaleMaximal.Stmt)
    {Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ Wc) {𝒮 : Finset (Root Λ)} {sIn : ℝ≥0}
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0))) (hσ1 : ∀ ω, (σ ω : ℝ) ≤ sIn + 1)
    {N : CubeDirection Λ M → ℝ≥0 → Ω → Matrix Λ Λ ℂ} {D : ℝ≥0 → Ω → Matrix Λ Λ ℂ} {I : ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    (hI : M3.IsGroupIncrement P ℱ Wc 𝒮 sIn σ N D I) (far : Λ → Λ → Prop) [DecidableRel far] {δ δD w : ℝ}
    (hδ : 0 < δ) (hδD : 0 ≤ δD) (hw : 0 < w)
    (hN : ∀ ω ι t, ι.root ∈ 𝒮 → sIn < t → t ≤ σ ω → ∀ x y, far x y → ‖N ι t ω x y‖ ≤ δ)
    (hD : ∀ ω t, sIn < t → t ≤ σ ω → ∀ x y, far x y → ‖D t ω x y‖ ≤ δD)
    {A : Set Ω} (hA : MeasurableSet[ℱ sIn] A) :
    P (A ∩ {ω | ∃ t : ℝ≥0, sIn ≤ t ∧ t ≤ σ ω ∧ ∃ x y, far x y ∧
        2 * (√(2 * w) * (√(Fintype.card (CubeDirection Λ M) + 1) * δ)) + δD < ‖(I t ω - I sIn ω) x y‖}) ≤
      (2 * Fintype.card (Λ × Λ × Bool) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-w)) * P A := by
  classical
  obtain ⟨Mart, hMart, hIeq⟩ := hI
  set K : ℝ := √(Fintype.card (CubeDirection Λ M) + 1) * δ with hKdef
  have hK : 0 < K := mul_pos (Real.sqrt_pos.2 (by positivity)) hδ
  let ℓ : {e : Λ × Λ × Bool // far e.1 e.2.1} → Module.Dual ℝ (Matrix Λ Λ ℂ) := fun e => entryPart e.1
  have hbr : ∀ᵐ ω ∂P, ∀ k (t : ℝ≥0), sIn ≤ t → (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) →
      timeIntegral (fun s => ∑ ι, ℓ k (if ι.root ∈ 𝒮 ∧ sIn < s ∧ s ≤ σ ω then N ι s ω else 0) ^ 2) sIn t ≤
        K ^ 2 :=
    ae_of_all _ fun ω k t hst htσ => far_bracket_le hst (WithTop.coe_le_coe.1 htσ) (hσ1 ω) k.1
      (fun ι s h1 h2 h3 => hN ω ι s h1 h2 h3 _ _ k.2)
  have hft := family_tail hItoF hVille hW hMart ℓ hσ sIn hA hw hK hbr
  refine le_trans (measure_mono ?_) (hft.trans ?_)
  · rintro ω ⟨hωA, t, hst, htσ, x, y, hxy, hbig⟩
    refine ⟨hωA, t, hst, WithTop.coe_le_coe.2 htσ, ?_⟩
    set J : ℝ≥0 → Matrix Λ Λ ℂ := fun u => if u ≤ σ ω then D u ω else 0 with hJ
    have hlen : (t : ℝ) - sIn ≤ 1 := by
      have h1 := hσ1 ω
      have h2 : (t : ℝ) ≤ σ ω := NNReal.coe_le_coe.2 htσ
      linarith
    have hdr := norm_matTimeIntegral_entry_le (D := J) hst (δ := δD) (x := x) (y := y) fun u h1 h2 => by
      simp only [hJ, h2.trans htσ, ite_true]
      exact hD ω u h1 (h2.trans htσ) x y hxy
    have hdr' : ‖M3.matTimeIntegral J sIn t x y‖ ≤ δD :=
      hdr.trans (by nlinarith [mul_le_mul_of_nonneg_left hlen hδD])
    have e00 : M3.matTimeIntegral J sIn sIn = 0 := by
      ext p q
      simp [M3.matTimeIntegral, timeIntegral]
    have hdiff : (I t ω - I sIn ω) x y = (Mart t ω - Mart sIn ω) x y + M3.matTimeIntegral J sIn t x y := by
      rw [hIeq t ω hst, hIeq sIn ω le_rfl, e00, add_zero, Matrix.sub_apply, Matrix.sub_apply, Matrix.add_apply]
      ring
    have hM : 2 * (√(2 * w) * K) < ‖(Mart t ω - Mart sIn ω) x y‖ := by
      have := norm_add_le ((Mart t ω - Mart sIn ω) x y) (M3.matTimeIntegral J sIn t x y)
      rw [← hdiff] at this
      linarith
    have hn := Complex.norm_le_abs_re_add_abs_im ((Mart t ω - Mart sIn ω) x y)
    simp only [Matrix.sub_apply, Complex.sub_re, Complex.sub_im] at hn hM
    by_cases hre : √(2 * w) * K ≤ |(Mart t ω x y).re - (Mart sIn ω x y).re|
    · exact ⟨⟨(x, y, true), hxy⟩, by simpa [ℓ, entryPart_apply] using hre⟩
    · refine ⟨⟨(x, y, false), hxy⟩, ?_⟩
      simp only [ℓ, entryPart_apply, Bool.false_eq_true, ite_false]
      linarith
  · gcongr
    exact_mod_cast Fintype.card_subtype_le _

end QD.M8Distances
