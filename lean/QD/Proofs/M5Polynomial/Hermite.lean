module

public import QD.Proofs.M5Polynomial.Fischer
public import QD.Statements.Background.HermiteOrthogonality
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The `L²` norm of a polynomial of Gaussians dominates `∑ ι! |u_ι|²` of its top-degree coefficients
-/

public section

open MeasureTheory MvPolynomial

namespace QD.M5Polynomial

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The product of Hermite polynomials with multi-index `β`, as a complex polynomial. -/
noncomputable def herm (β : κ →₀ ℕ) : MvPolynomial κ ℂ :=
  ∏ i, Polynomial.aeval (X i : MvPolynomial κ ℂ) (Polynomial.hermite (β i))

/-- The same product as a real function. -/
noncomputable def hermR (β : κ →₀ ℕ) (x : κ → ℝ) : ℝ :=
  ∏ i, Polynomial.aeval (x i) (Polynomial.hermite (β i))

omit [DecidableEq κ] in
theorem eval_herm (β : κ →₀ ℕ) (x : κ → ℝ) :
    eval (fun i => (x i : ℂ)) (herm β) = (hermR β x : ℂ) := by
  rw [herm, hermR, map_prod, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 := Polynomial.aeval_algHom_apply
    ((aeval fun i => (x i : ℂ) : AlgHom ℂ (MvPolynomial κ ℂ) ℂ).restrictScalars ℤ) (X i) (Polynomial.hermite (β i))
  have h2 := Polynomial.aeval_algHom_apply (Complex.ofRealHom.toIntAlgHom) (x i) (Polynomial.hermite (β i))
  simp only [AlgHom.restrictScalars_apply, aeval_X] at h1
  exact h1.symm.trans h2

theorem coeff_herm (β m : κ →₀ ℕ) :
    (herm β).coeff m = ∏ i, (((Polynomial.hermite (β i)).coeff (m i) : ℤ) : ℂ) := by
  set N := ∑ i, (β i + m i) + 1 with hN
  have hlt : ∀ i, β i < N ∧ m i < N := by
    intro i
    have h := Finset.single_le_sum (f := fun i => β i + m i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    constructor <;> omega
  have h1 : ∀ i, Polynomial.aeval (X i : MvPolynomial κ ℂ) (Polynomial.hermite (β i)) =
      ∑ n ∈ Finset.range N, C (((Polynomial.hermite (β i)).coeff n : ℤ) : ℂ) * X i ^ n := by
    intro i
    rw [Polynomial.aeval_eq_sum_range' (n := N) (by rw [Polynomial.natDegree_hermite]; exact (hlt i).1)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [zsmul_eq_mul, map_intCast]
  have h2 : ∀ f : κ → ℕ, (∏ i, C (((Polynomial.hermite (β i)).coeff (f i) : ℤ) : ℂ) * X i ^ f i :
      MvPolynomial κ ℂ) = monomial (Finsupp.equivFunOnFinite.symm f)
        (∏ i, (((Polynomial.hermite (β i)).coeff (f i) : ℤ) : ℂ)) := by
    intro f
    rw [Finset.prod_mul_distrib, ← map_prod, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp
  rw [herm, Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_univ_sum, coeff_sum,
    Finset.sum_eq_single (⇑m)]
  · rw [h2, coeff_monomial, ite_eq_left (Finsupp.equivFunOnFinite_symm_coe m)]
  · intro f _ hf
    rw [h2, coeff_monomial, ite_eq_right]
    intro h
    apply hf
    rw [← h]
    rfl
  · intro h
    exact absurd (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (hlt i).2) h

theorem le_of_coeff_herm_ne_zero {β m : κ →₀ ℕ} (h : (herm β).coeff m ≠ 0) : m ≤ β := by
  intro i
  by_contra hi
  refine h ?_
  rw [coeff_herm]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [Polynomial.coeff_hermite_of_lt (not_le.1 hi), Int.cast_zero]

theorem coeff_herm_self (β : κ →₀ ℕ) : (herm β).coeff β = 1 := by
  rw [coeff_herm]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Polynomial.coeff_hermite_self, Int.cast_one]

theorem coeff_herm_of_degree_le {α β : κ →₀ ℕ} (h : β.degree ≤ α.degree) :
    (herm β).coeff α = if β = α then 1 else 0 := by
  split_ifs with hab
  · rw [hab, coeff_herm_self]
  · by_contra h0
    obtain ⟨γ, rfl⟩ := le_iff_exists_add.1 (le_of_coeff_herm_ne_zero h0)
    rw [map_add] at h
    have : γ = 0 := (Finsupp.degree_eq_zero_iff γ).1 (by omega)
    exact hab (by rw [this, add_zero])

theorem monomial_mem_span (m : κ →₀ ℕ) :
    monomial m (1 : ℂ) ∈ Submodule.span ℂ (herm '' {β : κ →₀ ℕ | β.degree ≤ m.degree}) := by
  induction h : m.degree using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    have hm : herm m ∈ Submodule.span ℂ (herm '' {β : κ →₀ ℕ | β.degree ≤ n}) :=
      Submodule.subset_span ⟨m, h.le, rfl⟩
    have hr : herm m - monomial m 1 ∈ Submodule.span ℂ (herm '' {β : κ →₀ ℕ | β.degree ≤ n}) := by
      rw [← support_sum_monomial_coeff (herm m - monomial m 1)]
      refine Submodule.sum_mem _ fun a ha => ?_
      rw [mem_support_iff, coeff_sub, coeff_monomial] at ha
      have ham : m ≠ a := by
        rintro rfl
        simp [coeff_herm_self] at ha
      rw [ite_eq_right ham, sub_zero] at ha
      obtain ⟨γ, hγ⟩ := le_iff_exists_add.1 (le_of_coeff_herm_ne_zero ha)
      have hlt : a.degree < n := by
        have h1 : m.degree = a.degree + γ.degree := by rw [hγ, map_add]
        have h2 : γ.degree ≠ 0 := fun h0 => ham (by
          rw [hγ, (Finsupp.degree_eq_zero_iff γ).1 h0, add_zero])
        omega
      have h3 := ih a.degree hlt a rfl
      have h4 : monomial a ((herm m - monomial m 1).coeff a) =
          (herm m - monomial m 1).coeff a • monomial a (1 : ℂ) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [h4]
      refine Submodule.smul_mem _ _ (Submodule.span_mono (Set.image_mono fun β hβ => ?_) h3)
      exact le_trans hβ hlt.le
    simpa using Submodule.sub_mem _ hm hr

theorem mem_span_herm (Q : MvPolynomial κ ℂ) (k : ℕ) (hQ : Q.totalDegree ≤ k) :
    Q ∈ Submodule.span ℂ (herm '' {β : κ →₀ ℕ | β.degree ≤ k}) := by
  rw [Q.as_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have h4 : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : ℂ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h4]
  refine Submodule.smul_mem _ _ (Submodule.span_mono (Set.image_mono fun β hβ => ?_) (monomial_mem_span a))
  exact le_trans (le_trans hβ (le_totalDegree ha)) hQ

theorem fnorm_top_le (hH : QD.HermiteOrthogonality.Stmt) (Q R : MvPolynomial κ ℂ) (k : ℕ)
    (hQ : Q.totalDegree ≤ k) (hR : ∀ α ∈ R.support, α.degree = k ∧ R.coeff α = Q.coeff α) :
    Integrable (fun x : κ → ℝ => ‖eval (fun i => (x i : ℂ)) Q‖ ^ 2) (stdGaussianVec κ) ∧
      fnorm R ≤ ∫ x : κ → ℝ, ‖eval (fun i => (x i : ℂ)) Q‖ ^ 2 ∂stdGaussianVec κ := by
  obtain ⟨d, hd, hdQ⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 (mem_span_herm Q k hQ)
  have hdeg : ∀ β ∈ d.support, β.degree ≤ k := fun β hβ => (Finsupp.mem_supported ℂ d).1 hd hβ
  have hQ' : Q = ∑ β ∈ d.support, d β • herm β := by
    rw [← hdQ, Finsupp.linearCombination_apply, Finsupp.sum]
  have heval : ∀ x : κ → ℝ, ‖eval (fun i => (x i : ℂ)) Q‖ ^ 2 =
      ∑ β ∈ d.support, ∑ γ ∈ d.support, (d β * (starRingEnd ℂ) (d γ)).re * (hermR β x * hermR γ x) := by
    intro x
    have h1 : eval (fun i => (x i : ℂ)) Q = ∑ β ∈ d.support, d β * (hermR β x : ℂ) := by
      conv_lhs => rw [hQ']
      rw [map_sum]
      exact Finset.sum_congr rfl fun β _ => by rw [smul_eval, eval_herm]
    rw [← Complex.normSq_eq_norm_sq, h1, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj,
      map_sum, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.re_mul_ofReal, Complex.ofReal_mul]
    ring_nf
  have hint : ∀ β γ : κ →₀ ℕ, Integrable (fun x => hermR β x * hermR γ x) (stdGaussianVec κ) :=
    fun β γ => (hH κ β γ).1
  have hval : ∀ β γ : κ →₀ ℕ, ∫ x, hermR β x * hermR γ x ∂stdGaussianVec κ =
      if β = γ then mfact β else 0 := by
    intro β γ
    refine (hH κ β γ).2.trans ?_
    simp only [DFunLike.coe_fn_eq, mfact_def]
  have hfun : (fun x : κ → ℝ => ‖eval (fun i => (x i : ℂ)) Q‖ ^ 2) = fun x =>
      ∑ β ∈ d.support, ∑ γ ∈ d.support, (d β * (starRingEnd ℂ) (d γ)).re * (hermR β x * hermR γ x) :=
    funext heval
  have hInt : Integrable (fun x : κ → ℝ => ‖eval (fun i => (x i : ℂ)) Q‖ ^ 2) (stdGaussianVec κ) := by
    rw [hfun]
    exact integrable_finsetSum _ fun β _ => integrable_finsetSum _ fun γ _ => (hint β γ).const_mul _
  have hI : ∫ x : κ → ℝ, ‖eval (fun i => (x i : ℂ)) Q‖ ^ 2 ∂stdGaussianVec κ =
      ∑ β ∈ d.support, mfact β * ‖d β‖ ^ 2 := by
    rw [hfun, integral_finsetSum _ fun β _ =>
      integrable_finsetSum _ fun γ _ => (hint β γ).const_mul _]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [integral_finsetSum _ fun γ _ => (hint β γ).const_mul _]
    simp only [integral_const_mul, hval, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq d.support β, ite_eq_left hβ, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, mul_comm]
  refine ⟨hInt, ?_⟩
  have hcoeff : ∀ α : κ →₀ ℕ, α.degree = k → Q.coeff α = d α := by
    intro α hα
    conv_lhs => rw [hQ']
    rw [coeff_sum]
    have h1 : ∀ β ∈ d.support, (d β • herm β).coeff α = if β = α then d β else 0 := by
      intro β hβ
      rw [coeff_smul, coeff_herm_of_degree_le (by rw [hα]; exact hdeg β hβ), smul_eq_mul, mul_ite,
        mul_one, mul_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' d.support α]
    split_ifs with h
    · rfl
    · exact (Finsupp.notMem_support_iff.1 h).symm
  have hsub : R.support ⊆ d.support := by
    intro α hα
    rw [Finsupp.mem_support_iff, ← hcoeff α (hR α hα).1, ← (hR α hα).2]
    exact mem_support_iff.1 hα
  rw [hI, fnorm_eq_sum R d.support hsub]
  refine Finset.sum_le_sum fun α _ => ?_
  by_cases h : α ∈ R.support
  · rw [(hR α h).2, hcoeff α (hR α h).1]
  · rw [notMem_support_iff.1 h, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (zero_le_one.trans (one_le_mfact α)) (sq_nonneg _)

end QD.M5Polynomial
