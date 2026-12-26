module

public import QD.Lib.M11CorrectorFields.L2Group
public import QD.Statements.Exist.ExistPhiRPoly
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Lemma 16.8: the symbol of `Φ_R(𝓛)` and `∑_z k_R(z)² ≤ 216 R⁻³`

The kernel `k_R` of `Φ_R(𝓛)` has the symbol `Φ_R(2∑(1 - cos ξ_i))`; orthogonality of the characters on `(-π, π]³` turns
the
paper's integral bound `∫ |Φ_R|² ≤ C R⁻³` into the bound for the squares of the kernel. The integrand is dominated by a
product
`∏_i 2/(1 + (Rξ_i/6)²)`.
-/

@[expose] public section

open MeasureTheory Polynomial
open scoped Real ComplexConjugate

namespace QD.M11Projection

open QD.Lib.M11CorrectorFields

/-! ### The characters -/

/-- The character `e^{i n·ξ}`. -/
noncomputable def chr (n : Site) (ξ : Fin 3 → ℝ) : ℂ :=
  ∏ i, Complex.exp ((n i : ℂ) * (ξ i : ℂ) * Complex.I)

lemma chr_zero (ξ : Fin 3 → ℝ) : chr 0 ξ = 1 := by
  simp [chr]

lemma chr_add (n m : Site) (ξ : Fin 3 → ℝ) : chr (n + m) ξ = chr n ξ * chr m ξ := by
  simp only [chr, Pi.add_apply, Int.cast_add, add_mul, Complex.exp_add, Finset.prod_mul_distrib]

lemma conj_chr (n : Site) (ξ : Fin 3 → ℝ) : conj (chr n ξ) = chr (-n) ξ := by
  simp only [chr, map_prod, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, Pi.neg_apply,
    Int.cast_neg, neg_mul, mul_neg]

lemma norm_chr (n : Site) (ξ : Fin 3 → ℝ) : ‖chr n ξ‖ = 1 := by
  rw [chr, norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [show (n i : ℂ) * (ξ i : ℂ) = (((n i : ℝ) * ξ i : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

lemma continuous_chr (n : Site) : Continuous (chr n) :=
  continuous_finsetProd _ fun i _ =>
    Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i))).mul continuous_const)

/-- The symbol map `ℝ[ℤ³] → ℂ` at the frequency `ξ`. -/
noncomputable def symb (ξ : Fin 3 → ℝ) : AlgHom ℝ Grp ℂ :=
  AddMonoidAlgebra.lift ℝ ℂ Site
    { toFun := fun z => chr z.toAdd ξ
      map_one' := chr_zero ξ
      map_mul' := fun z z' => chr_add z.toAdd z'.toAdd ξ }

lemma symb_apply (ξ : Fin 3 → ℝ) (a : Grp) : symb ξ a = ∑ z ∈ a.coeff.support, (a.coeff z : ℂ) * chr z ξ := by
  rw [symb, AddMonoidAlgebra.lift_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun z _ => Complex.real_smul

lemma symb_single (ξ : Fin 3 → ℝ) (z : Site) : symb ξ (AddMonoidAlgebra.single z 1) = chr z ξ := by
  rw [symb, AddMonoidAlgebra.lift_single, one_smul]
  rfl

lemma chr_coordVec (j : Fin 3) (ξ : Fin 3 → ℝ) : chr (coordVec j) ξ = Complex.exp ((ξ j : ℂ) * Complex.I) := by
  rw [chr, Finset.prod_eq_single j]
  · simp [coordVec]
  · intro i _ hi
    simp [coordVec, hi]
  · simp

lemma chr_neg_coordVec (j : Fin 3) (ξ : Fin 3 → ℝ) :
    chr (-coordVec j) ξ = Complex.exp (-(ξ j : ℂ) * Complex.I) := by
  rw [← conj_chr, chr_coordVec, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]

/-- The symbol `2∑(1 - cos ξ_i)` of `𝓛`. -/
noncomputable def lam (ξ : Fin 3 → ℝ) : ℝ :=
  ∑ i, (2 - 2 * Real.cos (ξ i))

lemma symb_lap (ξ : Fin 3 → ℝ) : symb ξ lap = (lam ξ : ℂ) := by
  rw [lap, map_sum, lam, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : chr (-coordVec j) ξ * chr (coordVec j) ξ = 1 := by rw [← chr_add, neg_add_cancel, chr_zero]
  have h2 : chr (coordVec j) ξ + chr (-coordVec j) ξ = 2 * (Real.cos (ξ j) : ℂ) := by
    rw [chr_coordVec, chr_neg_coordVec, Complex.ofReal_cos, Complex.two_cos]
  rw [map_mul, dB, dF, map_sub, map_sub, map_one, symb_single, symb_single]
  push_cast at h2 ⊢
  linear_combination h1 - h2

lemma symb_kPhi (ξ : Fin 3 → ℝ) (R : ℕ) : symb ξ (kPhi R) = (((phiRPoly R).eval (lam ξ) : ℝ) : ℂ) := by
  rw [kPhi, ← aeval_algHom_apply, symb_lap]
  exact aeval_algebraMap_apply_eq_algebraMap_eval (lam ξ) (phiRPoly R)

/-! ### Orthogonality -/

/-- Lebesgue measure on `(-π, π]³`. -/
noncomputable def boxMeasure : Measure (Fin 3 → ℝ) :=
  Measure.pi fun _ => volume.restrict (Set.Ioc (-π) π)

instance boxMeasure.instIsFiniteMeasure : IsFiniteMeasure boxMeasure := by
  unfold boxMeasure
  infer_instance

lemma integral_exp_int (n : ℤ) :
    ∫ θ in Set.Ioc (-π) π, Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) = if n = 0 then (2 * π : ℂ) else 0 := by
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  rw [← intervalIntegral.integral_of_le hπ]
  split_ifs with hn
  · simp [hn, two_mul]
  have hc : (n : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hn) Complex.I_ne_zero
  have e : (fun θ : ℝ => Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) =
      fun θ : ℝ => Complex.exp ((n : ℂ) * Complex.I * θ) := by
    funext θ
    ring_nf
  have h : Complex.exp ((n : ℂ) * Complex.I * (π : ℂ)) = Complex.exp ((n : ℂ) * Complex.I * ((-π : ℝ) : ℂ)) := by
    rw [show (n : ℂ) * Complex.I * (π : ℂ) = (n : ℂ) * Complex.I * ((-π : ℝ) : ℂ) + (n : ℂ) * (2 * π * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [e, integral_exp_mul_complex hc, h, sub_self, zero_div]

lemma integral_chr (n : Site) : ∫ ξ, chr n ξ ∂boxMeasure = if n = 0 then (2 * π : ℂ) ^ 3 else 0 := by
  unfold chr boxMeasure
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) fun i (θ : ℝ) => Complex.exp ((n i : ℂ) * (θ : ℂ) * Complex.I)]
  simp only [integral_exp_int]
  split_ifs with hn
  · simp [hn]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- **Plancherel** on `ℤ³`. -/
lemma integral_normSq_symb (a : Grp) :
    ∫ ξ, Complex.normSq (symb ξ a) ∂boxMeasure = (2 * π) ^ 3 * ∑ z ∈ a.coeff.support, a.coeff z ^ 2 := by
  set S := a.coeff.support with hS
  have hi : ∀ z w : Site, Integrable (fun ξ => ((a.coeff z : ℂ) * a.coeff w) * chr (z + -w) ξ) boxMeasure := by
    intro z w
    refine (Integrable.of_bound (continuous_chr _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ξ => (norm_chr _ ξ).le)).const_mul _
  have e : ∀ ξ, (Complex.normSq (symb ξ a) : ℂ) = ∑ z ∈ S, ∑ w ∈ S, ((a.coeff z : ℂ) * a.coeff w) * chr (z + -w) ξ := by
    intro ξ
    rw [← Complex.mul_conj, symb_apply, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, Complex.conj_ofReal, conj_chr, chr_add]
    ring
  have h : ∫ ξ, (Complex.normSq (symb ξ a) : ℂ) ∂boxMeasure = (2 * π : ℂ) ^ 3 * ∑ z ∈ S, (a.coeff z : ℂ) ^ 2 := by
    simp_rw [e]
    rw [integral_finsetSum _ fun z _ => integrable_finsetSum _ fun w _ => hi z w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [integral_finsetSum _ fun w _ => hi z w, Finset.sum_eq_single z]
    · rw [integral_const_mul, integral_chr, ite_eq_left (add_neg_cancel z)]
      ring
    · intro w _ hw
      rw [integral_const_mul, integral_chr, ite_eq_right, mul_zero]
      rw [← sub_eq_add_neg, sub_eq_zero]
      exact hw.symm
    · exact fun hz' => (hz' hz).elim
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-! ### The bounds on `Φ_R` -/

lemma lam_nonneg (ξ : Fin 3 → ℝ) : 0 ≤ lam ξ :=
  Finset.sum_nonneg fun i _ => by linarith [Real.cos_le_one (ξ i)]

lemma lam_le (ξ : Fin 3 → ℝ) : lam ξ ≤ 12 := by
  have h : lam ξ ≤ ∑ _i : Fin 3, (4 : ℝ) := Finset.sum_le_sum fun i _ => by linarith [Real.neg_one_le_cos (ξ i)]
  exact h.trans (by norm_num)

lemma le_lam {ξ : Fin 3 → ℝ} (i : Fin 3) (hi : |ξ i| ≤ π) : 4 / π ^ 2 * ξ i ^ 2 ≤ lam ξ := by
  have h := Real.cos_le_one_sub_mul_cos_sq hi
  have h1 : 2 - 2 * Real.cos (ξ i) ≤ lam ξ :=
    Finset.single_le_sum (f := fun j => 2 - 2 * Real.cos (ξ j)) (fun j _ => by linarith [Real.cos_le_one (ξ j)])
      (Finset.mem_univ i)
  have h2 : 4 / π ^ 2 * ξ i ^ 2 = 2 * (2 / π ^ 2 * ξ i ^ 2) := by ring
  linarith

/-- The square of the symbol of `Φ_R(𝓛)` is dominated by a product of integrable functions of one variable. -/
lemma sq_phiR_lam_le {R : ℕ} (hR : 2 ≤ R) {ξ : Fin 3 → ℝ} (hξ : ∀ i, |ξ i| ≤ π) :
    phiR R (lam ξ) ^ 2 ≤ ∏ i, 2 / (1 + (ξ i * (R / 6)) ^ 2) := by
  obtain ⟨hq0, hq1, hqd⟩ := phiR_bounds hR (lam_nonneg ξ) (lam_le ξ)
  set q := phiR R (lam ξ) with hq
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 (by omega)
  have key : ∀ i, q ^ 2 ≤ (2 / (1 + (ξ i * (R / 6)) ^ 2)) ^ 3 := by
    intro i
    set y := ξ i * (R / 6) with hy
    by_cases h : y ^ 2 ≤ 1
    · have h1 : 1 ≤ 2 / (1 + y ^ 2) := (one_le_div (by positivity)).2 (by linarith)
      exact (pow_le_one₀ hq0 hq1).trans (one_le_pow₀ h1)
    push Not at h
    have hy0 : 0 < y ^ 2 := one_pos.trans h
    have hξ0 : ξ i ≠ 0 := by
      intro h0
      rw [hy, h0, zero_mul] at hy0
      simp at hy0
    have hl := le_lam i (hξ i)
    have hlam : 0 < lam ξ :=
      lt_of_lt_of_le (mul_pos (by positivity) (sq_pos_of_ne_zero hξ0)) hl
    have h2 : 12 / ((R : ℝ) ^ 2 * lam ξ) ≤ (y ^ 2)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hy0, one_mul]
      have hπ : π ^ 2 ≤ 12 := by nlinarith only [Real.pi_lt_d2, Real.pi_pos]
      have h3 : 4 * ξ i ^ 2 ≤ π ^ 2 * lam ξ := by
        have h4 := mul_le_mul_of_nonneg_left hl (sq_nonneg π)
        rwa [show π ^ 2 * (4 / π ^ 2 * ξ i ^ 2) = 4 * ξ i ^ 2 by field_simp] at h4
      have h5 : 4 * ξ i ^ 2 ≤ 12 * lam ξ := h3.trans (mul_le_mul_of_nonneg_right hπ hlam.le)
      have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (R : ℝ))
      rw [hy]
      nlinarith only [h6]
    have h7 : q ≤ ((y ^ 2)⁻¹) ^ 2 := (hqd hlam).trans (pow_le_pow_left₀ (by positivity) h2 2)
    have h8 : (y ^ 2)⁻¹ ≤ 2 / (1 + y ^ 2) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hy0 (by positivity)]
      linarith
    have h9 : (y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.le
    calc q ^ 2 ≤ (((y ^ 2)⁻¹) ^ 2) ^ 2 := pow_le_pow_left₀ hq0 h7 2
      _ = ((y ^ 2)⁻¹) ^ 4 := by ring
      _ ≤ ((y ^ 2)⁻¹) ^ 3 := pow_le_pow_of_le_one (by positivity) h9 (by norm_num)
      _ ≤ (2 / (1 + y ^ 2)) ^ 3 := pow_le_pow_left₀ (by positivity) h8 3
  have hp : (q ^ 2) ^ 3 ≤ (∏ i, 2 / (1 + (ξ i * (R / 6)) ^ 2)) ^ 3 := by
    rw [← Finset.prod_pow]
    have h := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin 3 => q ^ 2) (fun _ _ => sq_nonneg _)
      fun i _ => key i
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact (pow_le_pow_iff_left₀ (sq_nonneg _) (Finset.prod_nonneg fun i _ => by positivity) three_ne_zero).1 hp

lemma integrable_two_div {a : ℝ} (ha : a ≠ 0) : Integrable fun x : ℝ => 2 / (1 + (x * a) ^ 2) := by
  have h := (integrable_inv_one_add_sq.comp_mul_right' ha).const_mul 2
  simpa only [div_eq_mul_inv] using h

lemma setIntegral_two_div_le {R : ℕ} (hR : 2 ≤ R) :
    ∫ x in Set.Ioc (-π) π, 2 / (1 + (x * ((R : ℝ) / 6)) ^ 2) ≤ 12 * π / R := by
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 (by omega)
  have ha : (R : ℝ) / 6 ≠ 0 := by positivity
  refine (setIntegral_le_integral (integrable_two_div ha)
    (Filter.Eventually.of_forall fun x => by positivity)).trans_eq ?_
  simp_rw [div_eq_mul_inv (2 : ℝ)]
  rw [integral_const_mul, Measure.integral_comp_mul_right (fun y : ℝ => (1 + y ^ 2)⁻¹), integral_univ_inv_one_add_sq,
    abs_of_pos (inv_pos.2 (by positivity)), smul_eq_mul]
  field_simp
  ring

/-- `∑_z k_R(z)² ≤ 216 R⁻³`. -/
lemma sum_sq_kPhi_le (hpoly : QD.ExistPhiRPoly.Stmt) {R : ℕ} (hR : 2 ≤ R) :
    ∑ z ∈ (kPhi R).coeff.support, (kPhi R).coeff z ^ 2 ≤ 216 / (R : ℝ) ^ 3 := by
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 (by omega)
  have hπ := Real.pi_pos
  have hbox : ∀ᵐ ξ ∂boxMeasure, ∀ i, |ξ i| ≤ π := by
    have e : boxMeasure = (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ioc (-π) π) := by
      rw [Measure.restrict_pi_pi]
      rfl
    rw [e]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] with ξ hξ i
    have h := hξ i (Set.mem_univ i)
    exact abs_le.2 ⟨h.1.le, h.2⟩
  have hf : Integrable (fun ξ : Fin 3 → ℝ => ∏ i, 2 / (1 + (ξ i * ((R : ℝ) / 6)) ^ 2)) boxMeasure :=
    Integrable.fintype_prod (f := fun _ x => 2 / (1 + (x * ((R : ℝ) / 6)) ^ 2))
      fun _ => (integrable_two_div (by positivity)).restrict
  have hle : ∫ ξ, Complex.normSq (symb ξ (kPhi R)) ∂boxMeasure ≤
      ∫ ξ, ∏ i, 2 / (1 + (ξ i * ((R : ℝ) / 6)) ^ 2) ∂boxMeasure := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => Complex.normSq_nonneg _) hf ?_
    filter_upwards [hbox] with ξ hξ
    rw [symb_kPhi, Complex.normSq_ofReal, ← sq, (((hpoly R hR).1 _ (lam_nonneg ξ) (lam_le ξ))).1]
    exact sq_phiR_lam_le hR hξ
  have hprod : ∫ ξ, ∏ i, 2 / (1 + (ξ i * ((R : ℝ) / 6)) ^ 2) ∂boxMeasure ≤ (12 * π / R) ^ 3 := by
    unfold boxMeasure
    rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) fun _ x => 2 / (1 + (x * ((R : ℝ) / 6)) ^ 2), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (integral_nonneg fun x => by positivity) (setIntegral_two_div_le hR) 3
  have h := hle.trans hprod
  rw [integral_normSq_symb] at h
  have e : (12 * π / R) ^ 3 = (2 * π) ^ 3 * (216 / (R : ℝ) ^ 3) := by
    field_simp
    ring
  rw [e] at h
  exact le_of_mul_le_mul_left h (by positivity)

end QD.M11Projection
