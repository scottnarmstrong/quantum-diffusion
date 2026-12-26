module

public import QD.Proofs.M5Groups.Partial
public import QD.Proofs.M5Groups.Moments
public import QD.Proofs.M5Groups.Gram

/-!
# Orthonormal expansion in one group

Write `p(y on T, z off T) = ∑ β c_β(z) y^β`. The second moment in `y` is the Gram form of the coefficient vector
`c(z)`, so it is `∑ j |p_j(z)|²` for polynomials `p_j` in the variables off `T`, built from the monomials of `p`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MvPolynomial Matrix

namespace QD.M5Groups

variable {κ : Type} [Fintype κ] [DecidableEq κ] (T : κ → Prop) [DecidablePred T] (p : MvPolynomial κ ℂ)

/-- The `T`-parts of the monomials of `p`. -/
noncomputable def tParts : Finset (κ →₀ ℕ) := p.support.image fun m => m.filter T

/-- The coefficient of `y^β` in `p(y on T, z off T)`, a polynomial in `z`. -/
noncomputable def coefPoly (β : κ →₀ ℕ) : MvPolynomial κ ℂ :=
  ∑ m ∈ p.support with m.filter T = β, monomial (m.filter fun i => ¬ T i) (p.coeff m)

/-- The monomial `y^β` as a function of a real point. -/
noncomputable def monoFun (β : κ →₀ ℕ) (y : κ → ℝ) : ℂ := ∏ i, (y i : ℂ) ^ β i

example : monoFun (0 : Fin 1 →₀ ℕ) (fun _ => 2) = 1 := by simp [monoFun]

omit [DecidableEq κ] in
lemma prod_mergeOn (m : κ →₀ ℕ) (y z : κ → ℝ) :
    ∏ i, ((mergeOn T y z i : ℝ) : ℂ) ^ m i =
      monoFun (m.filter T) y * ∏ i, (z i : ℂ) ^ (m.filter fun i => ¬ T i) i := by
  rw [monoFun, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [mergeOn, Finsupp.filter_apply]
  split_ifs <;> simp

lemma evalR_mergeOn (y z : κ → ℝ) :
    evalR p (mergeOn T y z) = ∑ β ∈ tParts T p, evalR (coefPoly T p β) z * monoFun β y := by
  rw [evalR, eval_eq']
  simp_rw [prod_mergeOn]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun m => m.filter T) (t := tParts T p)
    (fun m hm => Finset.mem_image_of_mem _ hm)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [coefPoly, evalR, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [(Finset.mem_filter.1 hm).2, eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  ring

omit [Fintype κ] in
lemma support_coefPoly {β : κ →₀ ℕ} {m' : κ →₀ ℕ} (h : m' ∈ (coefPoly T p β).support) :
    ∃ m ∈ p.support, m' = m.filter fun i => ¬ T i := by
  rw [coefPoly] at h
  obtain ⟨m, hm, hm'⟩ := Finset.mem_biUnion.1 (support_sum h)
  exact ⟨m, (Finset.mem_filter.1 hm).1, Finset.mem_singleton.1 (support_monomial_subset hm')⟩

omit [DecidableEq κ] in
lemma continuous_monoFun (β : κ →₀ ℕ) : Continuous (monoFun β) :=
  continuous_finsetProd _ fun i _ => (Complex.continuous_ofReal.comp (continuous_apply i)).pow _

omit [DecidableEq κ] in
lemma integrable_star_monoFun_mul (β β' : κ →₀ ℕ) :
    Integrable (fun y => star (monoFun β y) * monoFun β' y) (stdGaussianVec κ) := by
  have hb : Integrable (fun y : κ → ℝ => ∏ i, |y i| ^ (β i + β' i)) (stdGaussianVec κ) :=
    Integrable.fintype_prod (f := fun i (t : ℝ) => |t| ^ (β i + β' i)) fun i => integrable_abs_pow_gaussianReal _
  refine hb.mono' ((continuous_star.comp (continuous_monoFun β)).mul (continuous_monoFun β')).aestronglyMeasurable
    (ae_of_all _ fun y => le_of_eq ?_)
  rw [norm_mul, norm_star, monoFun, monoFun, norm_prod, norm_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_add]

/-- **Orthonormal expansion in the group `T`.** -/
theorem exists_decomp :
    ∃ pj : tParts T p → MvPolynomial κ ℂ,
      (∀ j, ∀ m' ∈ (pj j).support, ∃ m ∈ p.support, m' = m.filter fun i => ¬ T i) ∧
      ∀ z, ∫ y, ‖evalR p (mergeOn T y z)‖ ^ 2 ∂stdGaussianVec κ = ∑ j, ‖evalR (pj j) z‖ ^ 2 := by
  set f : tParts T p → (κ → ℝ) → ℂ := fun β y => monoFun β y
  have hsum : ∀ c : tParts T p → ℂ, ∫ y, ‖∑ β, c β * f β y‖ ^ 2 ∂stdGaussianVec κ =
      (star c ⬝ᵥ (gram (stdGaussianVec κ) f *ᵥ c)).re :=
    integral_norm_sq_sum _ f fun β β' => integrable_star_monoFun_mul _ _
  obtain ⟨M, hM⟩ := exists_sum_sq (gram_isHermitian (stdGaussianVec κ) f) (fun c => by
    rw [← hsum]
    exact integral_nonneg fun _ => by positivity)
  refine ⟨fun j => ∑ β, M j β • coefPoly T p β, fun j m' hm' => ?_, fun z => ?_⟩
  · obtain ⟨β, -, hβ⟩ := Finset.mem_biUnion.1 (support_sum hm')
    exact support_coefPoly T p (support_smul hβ)
  · have h1 : ∀ y, evalR p (mergeOn T y z) = ∑ β, (fun β : tParts T p => evalR (coefPoly T p β) z) β * f β y := by
      intro y
      rw [evalR_mergeOn, ← Finset.sum_coe_sort]
    simp_rw [h1]
    rw [hsum, hM]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    simp only [mulVec, dotProduct, evalR, map_sum, smul_eval]

end QD.M5Groups
