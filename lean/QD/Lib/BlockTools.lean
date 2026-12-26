module

public import QD.Defs.M2.Displacement
public import QD.Defs.M3.Families
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Library: adjoints of displacements, a weighted Cauchy-Schwarz inequality, the test denominators

The displacement of an adjoint, the Cauchy-Schwarz inequality for a weighted sum of splits summed over the directions, and the
lower bounds on the denominators of the orbital tests (Definition 7.4).
-/

public section

open scoped Matrix

namespace QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma displacementMonomial_neg (k : Fin 3 → ℕ) (d : Fin 3 → ℤ) :
    displacementMonomial k (-d) = (-1) ^ multiIndexAbs k * displacementMonomial k d := by
  unfold displacementMonomial multiIndexAbs
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.neg_apply, neg_pow]

/-- The displacement of an adjoint. -/
lemma orbDisplaceNorm_conjTranspose (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    orbDisplaceNorm γ k Zᴴ = ((-1 : ℂ) ^ multiIndexAbs k) • (orbDisplaceNorm γ k Z)ᴴ := by
  ext p q
  have e : p.1.1 - q.1.1 = -(q.1.1 - p.1.1) := by abel
  simp only [orbDisplaceNorm, orbDisplace, Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul, star_mul',
    e, displacementMonomial_neg]
  push_cast
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal, map_intCast]
  ring

/-- The weighted Cauchy–Schwarz inequality, summed over the directions. -/
lemma sum_norm_sum_sq_le {β κ : Type*} [Fintype κ] (s : Finset β) (c : β → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (T : β → κ → ℂ) (L : β → ℝ) (hL : ∀ i ∈ s, ∑ ι, ‖T i ι‖ ^ 2 ≤ L i) :
    ∑ ι, ‖∑ i ∈ s, (c i : ℂ) * T i ι‖ ^ 2 ≤ (∑ i ∈ s, c i) * ∑ i ∈ s, c i * L i := by
  have hpt : ∀ ι, ‖∑ i ∈ s, (c i : ℂ) * T i ι‖ ^ 2 ≤ (∑ i ∈ s, c i) * ∑ i ∈ s, c i * ‖T i ι‖ ^ 2 := by
    intro ι
    have h1 : ‖∑ i ∈ s, (c i : ℂ) * T i ι‖ ≤ ∑ i ∈ s, c i * ‖T i ι‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc i hi)]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => √(c i)) (fun i => √(c i) * ‖T i ι‖)
    have e1 : ∑ i ∈ s, √(c i) * (√(c i) * ‖T i ι‖) = ∑ i ∈ s, c i * ‖T i ι‖ :=
      Finset.sum_congr rfl fun i hi => by rw [← mul_assoc, Real.mul_self_sqrt (hc i hi)]
    have e2 : ∑ i ∈ s, √(c i) ^ 2 = ∑ i ∈ s, c i := Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hc i hi)
    have e3 : ∑ i ∈ s, (√(c i) * ‖T i ι‖) ^ 2 = ∑ i ∈ s, c i * ‖T i ι‖ ^ 2 :=
      Finset.sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hc i hi)]
    rw [e1, e2, e3] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  refine (Finset.sum_le_sum fun ι _ => hpt ι).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg hc)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hL i hi) (hc i hi)

lemma le_familyLength {C a J h hJ : ℝ} (hC : 1 ≤ C) (hh : 0 ≤ h) : h ≤ M3.familyLength C a J h hJ :=
  le_mul_of_one_le_right hh (hC.trans (le_max_left _ _))

lemma familyDenominators_facts {h hd : ℝ} (hh : 1 ≤ h) (hhd : h ≤ hd) :
    (∀ j, 1 ≤ M3.familyDenominators hd j) ∧ M3.familyDenominators hd 0 = 1 ∧ h ≤ M3.familyDenominators hd 1 := by
  refine ⟨fun j => one_le_pow₀ (hh.trans hhd), pow_zero _, ?_⟩
  rw [M3.familyDenominators, pow_one]
  exact hhd

lemma jumpDenominators_facts {L ht h : ℝ} {qstar : ℕ} (hL : 1 ≤ L) (hh : 1 ≤ h) (hht : h ≤ ht) :
    (∀ j, 1 ≤ M3.jumpDenominators L ht qstar j) ∧ M3.jumpDenominators L ht qstar 0 = 1 ∧
      h ≤ M3.jumpDenominators L ht qstar 1 := by
  have hL' : ∀ j : ℕ, 1 ≤ L ^ (2 / 10 ^ 8 * (j : ℝ) + 10 * ((j - qstar : ℕ) : ℝ)) :=
    fun j => Real.one_le_rpow hL (by positivity)
  have hf : ∀ j : ℕ, 1 ≤ ((j.factorial : ℝ) ^ (if qstar < j then 2 else 0)) :=
    fun j => one_le_pow₀ (by exact_mod_cast j.factorial_pos)
  have ht1 : 1 ≤ ht := hh.trans hht
  refine ⟨fun j => ?_, by simp [M3.jumpDenominators], ?_⟩
  · unfold M3.jumpDenominators
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht1) (hL' j)) (hf j)
  · unfold M3.jumpDenominators
    rw [pow_one]
    exact hht.trans (le_mul_of_one_le_right (by linarith) (hL' 1) |>.trans
      (le_mul_of_one_le_right (by positivity) (hf 1)))

end QD.Lib
