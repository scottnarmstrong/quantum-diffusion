module

public import QD.Defs.M2.Displacement
public import Mathlib.Algebra.Order.Sub.Prod
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.Complex.Exponential

/-!
# The product rule (6.13) for displacements

Source: §6.3 ((6.13)).
-/

public section

open scoped Matrix

namespace QD.Lib

/-- The binomial coefficient of two multi-indices. -/
@[expose] def multiChoose (k j : Fin 3 → ℕ) : ℕ :=
  ∏ i, (k i).choose (j i)

/-- The binomial formula for a displacement. -/
lemma displacementMonomial_add (k : Fin 3 → ℕ) (a b : Fin 3 → ℤ) :
    displacementMonomial k (a + b) =
      ∑ j ∈ Finset.Iic k, (multiChoose k j : ℤ) * displacementMonomial j a * displacementMonomial (k - j) b := by
  have h : ∀ i, (a i + b i) ^ k i = ∑ m ∈ Finset.Iic (k i), ((k i).choose m : ℤ) * a i ^ m * b i ^ (k i - m) := by
    intro i
    rw [add_pow, ← Nat.range_succ_eq_Iic]
    exact Finset.sum_congr rfl fun m _ => by ring
  unfold displacementMonomial multiChoose
  simp only [Pi.add_apply, h]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.prod_mul_distrib, Nat.cast_prod, Pi.sub_apply]

lemma multiChoose_mul_fact {k j : Fin 3 → ℕ} (h : j ≤ k) :
    multiChoose k j * multiIndexFact j * multiIndexFact (k - j) = multiIndexFact k := by
  unfold multiChoose multiIndexFact
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Nat.choose_mul_factorial_mul_factorial (h i)

lemma multiIndexFact_pos (k : Fin 3 → ℕ) : 0 < multiIndexFact k :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

/-- The coefficient of a split with three parts, as a product of two binomial coefficients and the denominators. -/
lemma splitCoeff_eq {γ : ℕ → ℝ} {k j₁ j₂ : Fin 3 → ℕ} (h₁ : j₁ ≤ k) (h₂ : j₂ ≤ k - j₁) :
    splitCoeff γ j₁ j₂ (k - j₁ - j₂) = (multiChoose k j₁ : ℝ) * multiChoose (k - j₁) j₂ *
      (γ (multiIndexAbs j₁) * γ (multiIndexAbs j₂) * γ (multiIndexAbs (k - j₁ - j₂)) / γ (multiIndexAbs k)) := by
  have e : j₁ + j₂ + (k - j₁ - j₂) = k := by
    rw [add_assoc, add_tsub_cancel_of_le h₂, add_tsub_cancel_of_le h₁]
  have hf : multiIndexFact k = multiChoose k j₁ * multiChoose (k - j₁) j₂ *
      (multiIndexFact j₁ * multiIndexFact j₂ * multiIndexFact (k - j₁ - j₂)) := by
    rw [← multiChoose_mul_fact h₁, ← multiChoose_mul_fact h₂]
    ring
  unfold splitCoeff
  rw [e, hf]
  have h3 : ∀ a : Fin 3 → ℕ, (multiIndexFact a : ℝ) ≠ 0 := fun a => Nat.cast_ne_zero.2 (multiIndexFact_pos a).ne'
  push_cast
  field_simp [h3]

lemma splitCoeff_nonneg {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j) (j₁ j₂ j₃ : Fin 3 → ℕ) : 0 ≤ splitCoeff γ j₁ j₂ j₃ := by
  unfold splitCoeff
  have := hγ (multiIndexAbs j₁)
  have := hγ (multiIndexAbs j₂)
  have := hγ (multiIndexAbs j₃)
  have := hγ (multiIndexAbs (j₁ + j₂ + j₃))
  positivity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma orbDisplaceNorm_apply (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (p q : Λ × Fin M) :
    orbDisplaceNorm γ k Z p q =
      ((γ (multiIndexAbs k))⁻¹ : ℂ) * ((displacementMonomial k (p.1.1 - q.1.1) : ℂ) * Z p q) :=
  rfl

/-- The product rule (6.13) for three factors. -/
lemma orbDisplaceNorm_mul_mul {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (k : Fin 3 → ℕ)
    (A U B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    orbDisplaceNorm γ k (A * U * B) = ∑ j₁ ∈ Finset.Iic k, ∑ j₂ ∈ Finset.Iic (k - j₁),
      (splitCoeff γ j₁ j₂ (k - j₁ - j₂) : ℂ) •
        (orbDisplaceNorm γ j₁ A * orbDisplaceNorm γ j₂ U * orbDisplaceNorm γ (k - j₁ - j₂) B) := by
  have hγ' : ∀ n, (γ n : ℂ) ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (hγ n).ne'
  ext p q
  have expand : ∀ (A U B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      (A * U * B) p q = ∑ t, ∑ r, A p r * U r t * B t q := by
    intro A U B
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun t _ => by rw [Matrix.mul_apply, Finset.sum_mul]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, expand, orbDisplaceNorm_apply, Finset.mul_sum]
  symm
  rw [Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hd : displacementMonomial k (p.1.1 - q.1.1) = ∑ j₁ ∈ Finset.Iic k, ∑ j₂ ∈ Finset.Iic (k - j₁),
      (multiChoose k j₁ : ℤ) * multiChoose (k - j₁) j₂ * displacementMonomial j₁ (p.1.1 - r.1.1) *
        displacementMonomial j₂ (r.1.1 - t.1.1) * displacementMonomial (k - j₁ - j₂) (t.1.1 - q.1.1) := by
    have e : p.1.1 - q.1.1 = (p.1.1 - r.1.1) + ((r.1.1 - t.1.1) + (t.1.1 - q.1.1)) := by abel
    rw [e, displacementMonomial_add]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [displacementMonomial_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j₂ _ => by ring
  rw [hd]
  push_cast
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ h₁ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₂ h₂ => ?_
  rw [splitCoeff_eq (Finset.mem_Iic.1 h₁) (Finset.mem_Iic.1 h₂)]
  push_cast
  have := hγ' (multiIndexAbs j₁)
  have := hγ' (multiIndexAbs j₂)
  have := hγ' (multiIndexAbs (k - j₁ - j₂))
  field_simp


end QD.Lib
