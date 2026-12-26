module

public import QD.Statements.M2.M2DampingClaim
public import QD.Statements.Background.ItoFormula
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Claim `M2DampingClaim`: a damping rate at most doubles the maximal bound

With `e = exp ∫ b` and `W = -∫ b Z`, the function `e W + ∫ e b (Y + jumps)` is absolutely continuous with zero derivative
almost everywhere, hence vanishes. The claim is pathwise and does not use Itô's formula.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace QD.M2DampingClaim

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The indefinite integral of an integrable vector-valued function is absolutely continuous. -/
lemma absolutelyContinuous_integral {f : ℝ → E} {a c : ℝ} (hf : IntervalIntegrable f volume a c) :
    AbsolutelyContinuousOnInterval (fun x => ∫ v in a..x, f v) a c := by
  have hG := hf.norm.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  rw [absolutelyContinuousOnInterval_iff] at hG ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hG ε hε
  refine ⟨δ, hδ, fun I hI hlen => lt_of_le_of_lt (Finset.sum_le_sum fun i hi => ?_) (h I hI hlen)⟩
  have hsub : ∀ x ∈ uIcc a c, IntervalIntegrable f volume a x := fun x hx =>
    hf.mono_set (uIcc_subset_uIcc_left hx)
  have h1 := hsub _ (hI.1 i hi).1
  have h2 := hsub _ (hI.1 i hi).2
  rw [dist_eq_norm, Real.dist_eq, intervalIntegral.integral_interval_sub_left h1 h2,
    intervalIntegral.integral_interval_sub_left h1.norm h2.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- The integrating factor `exp ∫ b`. -/
lemma absolutelyContinuous_exp_integral {b : ℝ → ℝ} {a c : ℝ} (hb : IntervalIntegrable b volume a c) :
    AbsolutelyContinuousOnInterval (fun x => Real.exp (∫ v in a..x, b v)) a c := by
  have hB := hb.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hI : IsCompact ((fun x => ∫ v in a..x, b v) '' uIcc a c) := isCompact_uIcc.image_of_continuousOn hB.continuousOn
  have hconv : Convex ℝ ((fun x => ∫ v in a..x, b v) '' uIcc a c) :=
    ((isPreconnected_uIcc.image _ hB.continuousOn).ordConnected).convex
  obtain ⟨L, hL⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith one_ne_zero hconv hI
  exact hL.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hB

lemma ae_hasDerivAt_exp_integral {b : ℝ → ℝ} {a c : ℝ} (hb : IntervalIntegrable b volume a c) :
    ∀ᵐ x, x ∈ uIcc a c → HasDerivAt (fun x => Real.exp (∫ v in a..x, b v))
      (Real.exp (∫ v in a..x, b v) * b x) x := by
  filter_upwards [hb.ae_hasDerivAt_integral] with x hx hmem
  exact (hx hmem a left_mem_uIcc).exp

lemma integral_exp_integral_mul {b : ℝ → ℝ} {a c : ℝ} (hb : IntervalIntegrable b volume a c) :
    ∫ r in a..c, Real.exp (∫ v in a..r, b v) * b r = Real.exp (∫ v in a..c, b v) - 1 := by
  have h := (absolutelyContinuous_exp_integral hb).integral_deriv_eq_sub
  rw [intervalIntegral.integral_same, Real.exp_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_hasDerivAt_exp_integral hb] with x hx hmem
  exact (hx (uIoc_subset_uIcc hmem)).deriv.symm

/-- The solution of `Z = V - ∫ b Z` by the integrating factor. -/
lemma variation_of_constants [CompleteSpace E] {b : ℝ → ℝ} {V Z : ℝ → E} {a c : ℝ} (hac : a ≤ c)
    (hb : IntervalIntegrable b volume a c) (hbZ : IntervalIntegrable (fun r => b r • Z r) volume a c)
    (hV : IntervalIntegrable (fun r => (Real.exp (∫ v in a..r, b v) * b r) • V r) volume a c)
    (heq : ∀ x ∈ Icc a c, Z x = V x - ∫ r in a..x, b r • Z r) :
    Z c = V c - (Real.exp (∫ v in a..c, b v))⁻¹ •
      ∫ r in a..c, (Real.exp (∫ v in a..r, b v) * b r) • V r := by
  set e : ℝ → ℝ := fun x => Real.exp (∫ v in a..x, b v) with he
  set W : ℝ → E := fun x => ∫ r in a..x, b r • Z r with hW
  set U : ℝ → E := fun x => ∫ r in a..x, (e r * b r) • V r with hU
  have hAC : AbsolutelyContinuousOnInterval (U - e • W) a c :=
    (absolutelyContinuous_integral hV).sub
      ((absolutelyContinuous_exp_integral hb).smul (absolutelyContinuous_integral hbZ))
  have hder : ∀ᵐ x, x ∈ uIcc a c → HasDerivAt (U - e • W) 0 x := by
    filter_upwards [ae_hasDerivAt_exp_integral hb, hbZ.ae_hasDerivAt_integral, hV.ae_hasDerivAt_integral]
      with x h1 h2 h3 hx
    have h := (h3 hx a left_mem_uIcc).sub ((h1 hx).smul (h2 hx a left_mem_uIcc))
    refine h.congr_deriv ?_
    have hx' : x ∈ Icc a c := by rwa [uIcc_of_le hac] at hx
    change (e x * b x) • V x - (e x • (b x • Z x) + (e x * b x) • W x) = 0
    have hVx : V x = Z x + W x := by
      rw [heq x hx']
      exact (sub_add_cancel _ _).symm
    rw [hVx, smul_add, smul_smul]
    abel
  obtain ⟨C, hC⟩ := hAC.const_of_ae_hasDerivAt_zero hder
  have h0 : (U - e • W) a = 0 := by simp [hU, hW]
  have h1 : U c = e c • W c := by
    have : (U - e • W) c = 0 := by rw [hC c right_mem_uIcc, ← hC a left_mem_uIcc, h0]
    exact sub_eq_zero.1 this
  change Z c = V c - (e c)⁻¹ • U c
  rw [h1, inv_smul_smul₀ (show e c ≠ 0 from (Real.exp_pos _).ne')]
  exact heq c (right_mem_Icc.2 hac)

end

theorem proof : QD.ItoFormula.Stmt → QD.M2DampingClaim.Stmt := by
  intro _ E _ _ _ s₀ s₁ b Y Z K t J h01 hb hb0 hY hY0 ht hbZ heq s hs
  have hsub : uIcc s₀ s ⊆ uIcc s₀ s₁ :=
    uIcc_subset_uIcc_left (by rw [uIcc_of_le h01]; exact hs)
  have hIcc : Icc s₀ s ⊆ Icc s₀ s₁ := Icc_subset_Icc_right hs.2
  have hbs : IntervalIntegrable b volume s₀ s := hb.mono_set hsub
  set e : ℝ → ℝ := fun x => Real.exp (∫ v in s₀..x, b v) with he
  have hes : 0 < e s := Real.exp_pos _
  have hec : ContinuousOn e (uIcc s₀ s) := (absolutelyContinuous_exp_integral hbs).continuousOn
  have heb : IntervalIntegrable (fun r => e r * b r) volume s₀ s := hbs.continuousOn_mul hec
  set k : ℝ → ℝ := fun r => b r * Real.exp (-∫ q in r..s, b q) with hk
  have hkeq : EqOn (fun r => (e s)⁻¹ * (e r * b r)) k (uIcc s₀ s) := by
    intro r hr
    have h := intervalIntegral.integral_interval_sub_left hbs (hbs.mono_set (uIcc_subset_uIcc_left hr))
    change (e s)⁻¹ * (e r * b r) = b r * Real.exp (-∫ q in r..s, b q)
    rw [← h, neg_sub, Real.exp_sub]
    change _ = b r * (e r / e s)
    ring
  have hki : IntervalIntegrable k volume s₀ s :=
    (heb.const_mul (e s)⁻¹).congr (hkeq.mono uIoc_subset_uIcc)
  have hk0 : ∀ r ∈ Icc s₀ s, 0 ≤ k r := fun r hr => mul_nonneg (hb0 r (hIcc hr)) (Real.exp_pos _).le
  have hkint : ∫ r in s₀..s, k r ≤ 1 := by
    rw [← intervalIntegral.integral_congr hkeq, intervalIntegral.integral_const_mul,
      integral_exp_integral_mul hbs]
    change (e s)⁻¹ * (e s - 1) ≤ 1
    rw [mul_sub, inv_mul_cancel₀ hes.ne', mul_one]
    exact sub_le_self _ (inv_nonneg.2 hes.le)
  have hYc : ContinuousOn Y (uIcc s₀ s) := by
    rw [uIcc_of_le hs.1]
    exact hY.mono hIcc
  set S : Fin K → ℝ → E := fun i => (Ici (t i)).indicator fun _ => J i with hS
  have hSsum : ∀ r, ∑ i with t i ≤ r, J i = ∑ i, S i r := by
    intro r
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by simp [hS, indicator_apply]
  have hind : ∀ (i : Fin K) (f : ℝ → ℝ), IntervalIntegrable f volume s₀ s →
      IntervalIntegrable (fun r => f r • S i r) volume s₀ s := by
    intro i f hf
    have h : (fun r => f r • S i r) = (Ici (t i)).indicator fun r => f r • J i := by
      funext r
      by_cases hr : r ∈ Ici (t i) <;> simp [hS, hr]
    have hfJ : IntervalIntegrable (fun r => f r • J i) volume s₀ s :=
      ⟨hf.1.smul_const _, hf.2.smul_const _⟩
    rw [h]
    exact ⟨hfJ.1.indicator measurableSet_Ici, hfJ.2.indicator measurableSet_Ici⟩
  have hsplit : ∀ f : ℝ → ℝ, IntervalIntegrable f volume s₀ s →
      IntervalIntegrable (fun r => f r • Y r) volume s₀ s →
      IntervalIntegrable (fun r => f r • (Y r + ∑ i, S i r)) volume s₀ s ∧
        ∫ r in s₀..s, f r • (Y r + ∑ i, S i r) =
          (∫ r in s₀..s, f r • Y r) + ∑ i, ∫ r in s₀..s, f r • S i r := by
    intro f hf hfY
    have hsum : IntervalIntegrable (fun r => ∑ i, f r • S i r) volume s₀ s := by
      have h := IntervalIntegrable.sum Finset.univ fun i _ => hind i f hf
      simpa only [Finset.sum_fn] using h
    simp only [smul_add, Finset.smul_sum]
    refine ⟨hfY.add hsum, ?_⟩
    rw [intervalIntegral.integral_add hfY hsum, intervalIntegral.integral_finsetSum fun i _ => hind i f hf]
  have hebV := (hsplit _ heb (heb.smul_continuousOn hYc)).1
  have hsol := variation_of_constants (V := fun r => Y r + ∑ i, S i r) (Z := Z) hs.1 hbs (hbZ.mono_set hsub) hebV
    (fun x hx => by
      rw [heq x (hIcc hx), hSsum])
  have hkY : IntervalIntegrable (fun r => k r • Y r) volume s₀ s := hki.smul_continuousOn hYc
  have hform : Z s = (Y s - ∫ r in s₀..s, k r • Y r) + ∑ i, (S i s - ∫ r in s₀..s, k r • S i r) := by
    have hconv : (e s)⁻¹ • ∫ r in s₀..s, (e r * b r) • (Y r + ∑ i, S i r) =
        ∫ r in s₀..s, k r • (Y r + ∑ i, S i r) := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun r hr => ?_
      change (e s)⁻¹ • ((e r * b r) • (Y r + ∑ i, S i r)) = k r • (Y r + ∑ i, S i r)
      rw [smul_smul]
      exact congrArg (fun c : ℝ => c • (Y r + ∑ i, S i r)) (hkeq hr)
    rw [hsol]
    change Y s + ∑ i, S i s - (e s)⁻¹ • ∫ r in s₀..s, (e r * b r) • (Y r + ∑ i, S i r) = _
    rw [hconv, (hsplit k hki hkY).2, Finset.sum_sub_distrib]
    abel
  refine ⟨⟨hki, hkint⟩, ?_, ?_⟩
  · rintro rfl
    rw [hform, Fin.sum_univ_zero, add_zero]
  · have hbdd : BddAbove (range fun r : Icc s₀ s => ‖Y r‖) := by
      have h := (isCompact_Icc.image_of_continuousOn (hY.mono hIcc).norm).bddAbove
      rwa [image_eq_range] at h
    set M : ℝ := ⨆ r : Icc s₀ s, ‖Y r‖ with hM
    have hYM : ∀ r ∈ Icc s₀ s, ‖Y r‖ ≤ M := fun r hr => le_ciSup hbdd ⟨r, hr⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hYM s₀ (left_mem_Icc.2 hs.1))
    have h1 : ‖∫ r in s₀..s, k r • Y r‖ ≤ M := by
      have h : ‖∫ r in s₀..s, k r • Y r‖ ≤ ∫ r in s₀..s, k r * M := by
        refine intervalIntegral.norm_integral_le_of_norm_le hs.1 (ae_of_all _ fun r hr => ?_) (hki.mul_const M)
        have hr' := Ioc_subset_Icc_self hr
        rw [norm_smul, Real.norm_of_nonneg (hk0 r hr')]
        exact mul_le_mul_of_nonneg_left (hYM r hr') (hk0 r hr')
      rw [intervalIntegral.integral_mul_const] at h
      exact h.trans (mul_le_of_le_one_left hM0 hkint)
    have h2 : ∀ i, ‖S i s - ∫ r in s₀..s, k r • S i r‖ ≤ ‖J i‖ := by
      intro i
      set χ : ℝ → ℝ := (Ici (t i)).indicator 1 with hχ
      have hSχ : ∀ r, S i r = χ r • J i := by
        intro r
        by_cases hr : r ∈ Ici (t i) <;> simp [hS, hχ, hr]
      have hkχ : (fun r => k r * χ r) = (Ici (t i)).indicator k := by
        funext r
        by_cases hr : r ∈ Ici (t i) <;> simp [hχ, hr]
      have hkχi : IntervalIntegrable (fun r => k r * χ r) volume s₀ s := by
        rw [hkχ]
        exact ⟨hki.1.indicator measurableSet_Ici, hki.2.indicator measurableSet_Ici⟩
      have hχ0 : ∀ r, 0 ≤ χ r := fun r => indicator_nonneg (fun _ _ => zero_le_one) r
      have hχ1 : ∀ r, χ r ≤ 1 := fun r => indicator_le_self' (fun _ _ => zero_le_one) r
      set I : ℝ := ∫ r in s₀..s, k r * χ r with hI
      have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hs.1 fun r hr => mul_nonneg (hk0 r hr) (hχ0 r)
      have hI1 : I ≤ 1 := (intervalIntegral.integral_mono_on hs.1 hkχi hki fun r hr =>
        mul_le_of_le_one_right (hk0 r hr) (hχ1 r)).trans hkint
      have hint : ∫ r in s₀..s, k r • S i r = I • J i := by
        simp only [hSχ, smul_smul]
        exact intervalIntegral.integral_smul_const _ _
      have hc : |χ s - I| ≤ 1 := by
        by_cases hts : t i ≤ s
        · have : χ s = 1 := by simp [hχ, hts]
          rw [this, abs_le]
          exact ⟨by linarith, by linarith⟩
        · have hχs : χ s = 0 := by simp [hχ, hts]
          have hI' : I = 0 := by
            rw [hI, intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
            intro r hr
            rw [uIcc_of_le hs.1] at hr
            have : ¬ t i ≤ r := fun h => hts (h.trans hr.2)
            simp [hχ, this]
          rw [hχs, hI', sub_zero, abs_zero]
          exact zero_le_one
      rw [hint, hSχ, ← sub_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hc
    rw [hform]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h2 i)))
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add (hYM s (right_mem_Icc.2 hs.1)) h1

end QD.M2DampingClaim
