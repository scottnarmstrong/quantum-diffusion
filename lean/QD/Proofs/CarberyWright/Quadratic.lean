module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import QD.Defs.M5.Gaussian

/-!
# Polynomials of degree at most two: Taylor expansion and diagonalization

A real polynomial of total degree at most two is its second-order Taylor expansion at the origin; an orthonormal
eigenbasis of the (symmetrized) Hessian turns it into `m + ∑ᵢ (dᵢ (yᵢ² - 1) + βᵢ yᵢ)`, and the change of variables
preserves the standard Gaussian law (rotation invariance, Mathlib's `stdGaussian_eq_map_pi_orthonormalBasis`).
-/

@[expose] public section

open MvPolynomial Matrix MeasureTheory ProbabilityTheory

namespace QD.CarberyWright

variable {κ : Type*} [Fintype κ]

/-- The second-order Taylor expression of `p` at the origin, evaluated at `x`. -/
noncomputable def taylor2 (p : MvPolynomial κ ℝ) (x : κ → ℝ) : ℝ :=
  eval 0 p + ∑ i, eval 0 (pderiv i p) * x i +
    (1 / 2) * ∑ i, ∑ j, eval 0 (pderiv j (pderiv i p)) * x i * x j

example : taylor2 (1 : MvPolynomial (Fin 1) ℝ) 0 = 1 := by simp [taylor2]

lemma taylor2_add (p q : MvPolynomial κ ℝ) (x : κ → ℝ) :
    taylor2 (p + q) x = taylor2 p x + taylor2 q x := by
  simp only [taylor2, map_add, add_mul, Finset.sum_add_distrib]
  ring

lemma taylor2_smul (a : ℝ) (p : MvPolynomial κ ℝ) (x : κ → ℝ) :
    taylor2 (a • p) x = a * taylor2 p x := by
  simp only [taylor2, smul_eq_C_mul, pderiv_C_mul, eval_mul, eval_C, Finset.mul_sum, mul_add]
  ring_nf

lemma taylor2_X_mul_X (a b : κ) (x : κ → ℝ) :
    eval x (X a * X b) = taylor2 (X a * X b) x := by
  classical
  simp [taylor2, Derivation.leibniz, pderiv_X, Pi.single_apply]
  have h1 : ∀ (c k : κ) (q : MvPolynomial κ ℝ), constantCoeff (if c = k then q else 0) =
      if c = k then constantCoeff q else 0 := fun c k q => by split_ifs <;> simp
  have h2 : ∀ (c k l : κ) (q : MvPolynomial κ ℝ), pderiv l (if c = k then q else 0) =
      if c = k then pderiv l q else 0 := fun c k l q => by split_ifs <;> simp
  simp only [h1, h2, constantCoeff_X, pderiv_X, Pi.single_apply, ite_self]
  simp [Finset.sum_add_distrib, add_mul, ite_mul, Finset.sum_ite_eq]
  ring

lemma taylor2_X (a : κ) (x : κ → ℝ) : eval x (X a) = taylor2 (X a) x := by
  classical
  have h2 : ∀ (c k l : κ), pderiv l (if c = k then (1 : MvPolynomial κ ℝ) else 0) = 0 :=
    fun c k l => by split_ifs <;> simp
  simp [taylor2, pderiv_X, Pi.single_apply, h2]

lemma taylor2_one (x : κ → ℝ) : eval x (1 : MvPolynomial κ ℝ) = taylor2 1 x := by
  simp [taylor2]

lemma taylor2_zero (x : κ → ℝ) : taylor2 (0 : MvPolynomial κ ℝ) x = 0 := by
  simp [taylor2]

lemma taylor2_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial κ ℝ) (x : κ → ℝ) :
    taylor2 (∑ i ∈ s, f i) x = ∑ i ∈ s, taylor2 (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [taylor2_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, taylor2_add, ih]

omit [Fintype κ] in
/-- An exponent of total degree at most two is `0`, `eₐ` or `eₐ + e_b`. -/
lemma exponent_cases (m : κ →₀ ℕ) (hm : (m.sum fun _ e => e) ≤ 2) :
    m = 0 ∨ (∃ a, m = Finsupp.single a 1) ∨ ∃ a b, m = Finsupp.single a 1 + Finsupp.single b 1 := by
  classical
  have hc : Multiset.card (Finsupp.toMultiset m) ≤ 2 := by
    rw [Finsupp.card_toMultiset]
    exact hm
  have hm' : m = Multiset.toFinsupp (Finsupp.toMultiset m) := (Multiset.toFinsupp_eq_iff.2 rfl).symm
  rcases (by omega : Multiset.card (Finsupp.toMultiset m) = 0 ∨ Multiset.card (Finsupp.toMultiset m) = 1 ∨
      Multiset.card (Finsupp.toMultiset m) = 2) with h | h | h
  · left
    rw [Multiset.card_eq_zero] at h
    rw [hm', h, Multiset.toFinsupp_zero]
  · right; left
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 h
    exact ⟨a, by rw [hm', ha, Multiset.toFinsupp_singleton]⟩
  · right; right
    obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.1 h
    refine ⟨a, b, ?_⟩
    rw [hm', hab, Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton, Multiset.toFinsupp_singleton]

/-- **Taylor's formula** for polynomials of total degree at most two. -/
theorem eval_eq_taylor2 (p : MvPolynomial κ ℝ) (hp : p.totalDegree ≤ 2) (x : κ → ℝ) :
    eval x p = taylor2 p x := by
  rw [as_sum p, map_sum, taylor2_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg := (le_totalDegree hm).trans hp
  rw [show monomial m (p.coeff m) = p.coeff m • monomial m 1 by rw [smul_monomial, smul_eq_mul, mul_one],
    smul_eval, taylor2_smul]
  congr 1
  rcases exponent_cases m hdeg with h | ⟨a, h⟩ | ⟨a, b, h⟩
  · rw [h, ← C_apply, map_one]
    exact taylor2_one x
  · rw [h]
    exact taylor2_X a x
  · rw [h, ← mul_one (1 : ℝ), ← monomial_mul_monomial]
    exact taylor2_X_mul_X a b x

/-- The symmetrized half Hessian of `p` at the origin. -/
noncomputable def hessHalf (p : MvPolynomial κ ℝ) : Matrix κ κ ℝ :=
  fun i j => (eval 0 (pderiv j (pderiv i p)) + eval 0 (pderiv i (pderiv j p))) / 4

omit [Fintype κ] in
lemma hessHalf_isHermitian (p : MvPolynomial κ ℝ) : (hessHalf p).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, hessHalf]
  ring

lemma taylor2_eq_dotProduct (p : MvPolynomial κ ℝ) (x : κ → ℝ) :
    taylor2 p x = eval 0 p + ∑ i, eval 0 (pderiv i p) * x i + x ⬝ᵥ (hessHalf p *ᵥ x) := by
  simp only [taylor2, dotProduct, mulVec, hessHalf, Finset.mul_sum]
  congr 1
  have h := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j => x i * ((eval 0 (pderiv j (pderiv i p))) / 4 * x j))
  have e : ∀ i j, x i * ((eval 0 (pderiv j (pderiv i p)) + eval 0 (pderiv i (pderiv j p))) / 4 * x j) =
      x i * ((eval 0 (pderiv j (pderiv i p))) / 4 * x j) + x j * ((eval 0 (pderiv i (pderiv j p))) / 4 * x i) := by
    intro i j; ring
  simp only [e, Finset.sum_add_distrib]
  rw [← h]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Diagonal form.** A real polynomial of total degree at most two is, after a Gaussian-measure-preserving
bijective linear change of variables, `m + ∑ᵢ (dᵢ (yᵢ² - 1) + βᵢ yᵢ)`. -/
theorem exists_diagonal_form (p : MvPolynomial κ ℝ) (hp : p.totalDegree ≤ 2) :
    ∃ (T : (κ → ℝ) → κ → ℝ) (m : ℝ) (d β : κ → ℝ),
      MeasurePreserving T (stdGaussianVec κ) (stdGaussianVec κ) ∧ Function.Surjective T ∧
      ∀ y, eval (T y) p = m + ∑ i, (d i * (y i ^ 2 - 1) + β i * y i) := by
  classical
  set hA := hessHalf_isHermitian p
  set b := hA.eigenvectorBasis
  set lam := hA.eigenvalues
  let w : κ → κ → ℝ := fun i => WithLp.ofLp (b i)
  let T : (κ → ℝ) → κ → ℝ := fun y => ∑ i, y i • w i
  have hT : T = WithLp.ofLp ∘ (fun y : κ → ℝ => ∑ i, y i • b i) := by
    funext y
    simp [T, w, WithLp.ofLp_sum]
  have hmeas : Measurable T := by rw [hT]; fun_prop
  have hmap : (stdGaussianVec κ).map T = stdGaussianVec κ := by
    have h1 := stdGaussian_eq_map_pi_orthonormalBasis b
    have h2 : (Measure.pi fun _ : κ => gaussianReal 0 1).map (WithLp.toLp 2) =
        stdGaussian (EuclideanSpace ℝ κ) := map_pi_eq_stdGaussian
    rw [hT, stdGaussianVec, ← Measure.map_map (by fun_prop) (by fun_prop), ← h1, ← h2,
      Measure.map_map (by fun_prop) (by fun_prop)]
    have : (WithLp.ofLp ∘ WithLp.toLp 2 : (κ → ℝ) → κ → ℝ) = id := by funext y; rfl
    rw [this, Measure.map_id]
  have hsurj : Function.Surjective T := by
    intro x
    refine ⟨fun i => b.repr (WithLp.toLp 2 x) i, ?_⟩
    rw [hT, Function.comp_apply, b.sum_repr]
  have horth : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0 := by
    intro i j
    have := (orthonormal_iff_ite.1 b.orthonormal) j i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simp only [star_trivial] at this
    rw [this]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  have heig : ∀ j, hessHalf p *ᵥ w j = lam j • w j := fun j => hA.mulVec_eigenvectorBasis j
  refine ⟨T, eval 0 p + ∑ i, lam i, lam, fun i => ∑ k, eval 0 (pderiv k p) * w i k, ⟨hmeas, hmap⟩, hsurj,
    fun y => ?_⟩
  rw [eval_eq_taylor2 p hp, taylor2_eq_dotProduct]
  have hq : T y ⬝ᵥ (hessHalf p *ᵥ T y) = ∑ i, lam i * y i ^ 2 := by
    simp only [T, mulVec_sum, mulVec_smul, heig, sum_dotProduct, dotProduct_sum, smul_dotProduct,
      dotProduct_smul, horth, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hl : ∑ k, eval 0 (pderiv k p) * T y k = ∑ i, (∑ k, eval 0 (pderiv k p) * w i k) * y i := by
    simp only [T, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hq, hl]
  simp only [mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

end QD.CarberyWright
