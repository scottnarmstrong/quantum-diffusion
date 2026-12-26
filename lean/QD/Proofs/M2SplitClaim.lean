module

public import QD.Statements.M2.M2SplitClaim
public import QD.Lib.SplitSums
import QD.Lib.Split
import QD.Lib.FourthTools

/-!
# Proof of Claim `M2SplitClaim`, the product rule (6.13) for displacements

Source: §6.3. The scalar identity is the binomial formula for displacements applied twice. The rule
for three orbital matrices is in the library; two factors are the case where the third factor is the identity, and site matrices are
orbital matrices with one orbital.
-/

public section

open scoped Matrix

namespace QD.M2SplitClaim

open QD.Lib.SplitSums

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The splits of `k` into three parts, as an iterated sum. -/
lemma sum_splits_three {β : Type*} [AddCommMonoid β] (k : Fin 3 → ℕ)
    (f : (Fin 3 → ℕ) → (Fin 3 → ℕ) → (Fin 3 → ℕ) → β) :
    ∑ t ∈ (Finset.Iic k ×ˢ Finset.Iic k ×ˢ Finset.Iic k).filter (fun t => t.1 + t.2.1 + t.2.2 = k), f t.1 t.2.1 t.2.2 =
      ∑ j₁ ∈ Finset.Iic k, ∑ j₂ ∈ Finset.Iic (k - j₁), f j₁ j₂ (k - j₁ - j₂) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_nbij' (fun a => (a.1, a.2, k - a.1 - a.2)) (fun t => ⟨t.1, t.2.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_sigma, Finset.mem_Iic] at ha
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
    have h1 : ∀ i, a.1 i ≤ k i := ha.1
    have h2 : ∀ i, a.2 i ≤ k i - a.1 i := ha.2
    refine ⟨⟨ha.1, fun i => ?_, fun i => ?_⟩, funext fun i => ?_⟩
    all_goals
      have := h1 i
      have := h2 i
      simp only [Pi.sub_apply, Pi.add_apply]
      omega
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at ht
    simp only [Finset.mem_sigma, Finset.mem_Iic]
    refine ⟨ht.1.1, fun i => ?_⟩
    have := congrFun ht.2 i
    simp only [Pi.sub_apply, Pi.add_apply] at this ⊢
    omega
  · intro a _
    rfl
  · intro t ht
    simp only [Finset.mem_filter] at ht
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    have := congrFun ht.2 i
    simp only [Pi.sub_apply, Pi.add_apply] at this ⊢
    omega
  · intro a _
    rfl

/-- A displacement of positive order of the identity vanishes. -/
lemma orbDisplaceNorm_one_of_ne_zero (γ : ℕ → ℝ) {j : Fin 3 → ℕ} (hj : j ≠ 0) :
    orbDisplaceNorm γ j (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by
  ext p q
  rw [QD.Lib.orbDisplaceNorm_apply, Matrix.zero_apply]
  by_cases h : p = q
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hj
    have h0 : displacementMonomial j (p.1.1 - q.1.1) = 0 := by
      rw [h, sub_self]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
    rw [h0, Int.cast_zero, zero_mul, mul_zero]
  · rw [Matrix.one_apply_ne h, mul_zero, mul_zero]

/-- The product rule for two orbital factors. -/
lemma orbDisplaceNorm_mul_two {γ : ℕ → ℝ} (hγ : IsDenominatorSeq γ) (k : Fin 3 → ℕ)
    (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    orbDisplaceNorm γ k (A * B) = ∑ j ∈ Finset.Iic k,
      (splitCoeff γ j (k - j) 0 : ℂ) • (orbDisplaceNorm γ j A * orbDisplaceNorm γ (k - j) B) := by
  conv_lhs => rw [← Matrix.mul_one (A * B), QD.Lib.orbDisplaceNorm_mul_mul hγ.1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (k - j)]
  · rw [tsub_self, QD.Lib.displace_zero γ hγ.2, Matrix.mul_one]
  · intro b hb hne
    rw [Finset.mem_Iic] at hb
    have h : k - j - b ≠ 0 := fun h => hne (le_antisymm hb (tsub_eq_zero_iff_le.1 h))
    rw [orbDisplaceNorm_one_of_ne_zero γ h, Matrix.mul_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_Iic.2 le_rfl) h

/-- A site matrix as an orbital matrix with one orbital. -/
def oneOrbital (A : Matrix Λ Λ ℂ) : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ :=
  A.submatrix Prod.fst Prod.fst

lemma oneOrbital_injective : Function.Injective (oneOrbital (Λ := Λ)) := by
  intro A B h
  ext x y
  exact congrFun (congrFun h (x, 0)) (y, 0)

lemma oneOrbital_mul (A B : Matrix Λ Λ ℂ) : oneOrbital (A * B) = oneOrbital A * oneOrbital B :=
  (Matrix.submatrix_mul_equiv A B Prod.fst (Equiv.prodUnique Λ (Fin 1)) Prod.fst).symm

lemma oneOrbital_displace (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (A : Matrix Λ Λ ℂ) :
    oneOrbital (siteDisplaceNorm γ k A) = orbDisplaceNorm γ k (oneOrbital A) := by
  ext p q
  rfl

lemma oneOrbital_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (A : ι → Matrix Λ Λ ℂ) :
    oneOrbital (∑ i ∈ s, c i • A i) = ∑ i ∈ s, c i • oneOrbital (A i) := by
  ext p q
  simp only [oneOrbital, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]

/-- The scalar identity (6.13). -/
lemma scalar_split {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (k : Fin 3 → ℕ) (x x' y' y : Fin 3 → ℤ) :
    (displacementMonomial k (x - y) : ℝ) / γ (multiIndexAbs k) =
      ∑ j₁ ∈ Finset.Iic k, ∑ j₂ ∈ Finset.Iic (k - j₁),
        splitCoeff γ j₁ j₂ (k - j₁ - j₂) * ((displacementMonomial j₁ (x - x') : ℝ) / γ (multiIndexAbs j₁)) *
          ((displacementMonomial j₂ (x' - y') : ℝ) / γ (multiIndexAbs j₂)) *
          ((displacementMonomial (k - j₁ - j₂) (y' - y) : ℝ) / γ (multiIndexAbs (k - j₁ - j₂))) := by
  have hd : displacementMonomial k (x - y) = ∑ j₁ ∈ Finset.Iic k, ∑ j₂ ∈ Finset.Iic (k - j₁),
      (QD.Lib.multiChoose k j₁ : ℤ) * QD.Lib.multiChoose (k - j₁) j₂ * displacementMonomial j₁ (x - x') *
        displacementMonomial j₂ (x' - y') * displacementMonomial (k - j₁ - j₂) (y' - y) := by
    have e : x - y = (x - x') + ((x' - y') + (y' - y)) := by abel
    rw [e, QD.Lib.displacementMonomial_add]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [QD.Lib.displacementMonomial_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j₂ _ => by ring
  rw [hd]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j₁ h₁ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j₂ h₂ => ?_
  rw [QD.Lib.splitCoeff_eq (Finset.mem_Iic.1 h₁) (Finset.mem_Iic.1 h₂)]
  have := (hγ (multiIndexAbs j₁)).ne'
  have := (hγ (multiIndexAbs j₂)).ne'
  have := (hγ (multiIndexAbs (k - j₁ - j₂))).ne'
  field_simp

/-- A pure split has coefficient one. -/
lemma splitCoeff_pure {γ : ℕ → ℝ} (hγ : IsDenominatorSeq γ) {k₁ k₂ k₃ : Fin 3 → ℕ} (h : IsPureSplit k₁ k₂ k₃) :
    splitCoeff γ k₁ k₂ k₃ = 1 := by
  have hf0 : multiIndexFact 0 = 1 := by simp [multiIndexFact]
  have ha0 : multiIndexAbs 0 = 0 := by simp [multiIndexAbs]
  have hf : ∀ a : Fin 3 → ℕ, (multiIndexFact a : ℝ) ≠ 0 := fun a =>
    Nat.cast_ne_zero.2 (QD.Lib.multiIndexFact_pos a).ne'
  have hg : ∀ n, γ n ≠ 0 := fun n => (hγ.1 n).ne'
  have zero_of : ∀ a b c : Fin 3 → ℕ, a = a + b + c → b = 0 ∧ c = 0 := by
    intro a b c habc
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    all_goals
      have := congrFun habc i
      simp only [Pi.add_apply] at this
      simp only [Pi.zero_apply]
      omega
  unfold splitCoeff
  rcases h with h | h | h
  · obtain ⟨rfl, rfl⟩ := zero_of k₁ k₂ k₃ h
    simp only [add_zero, hf0, ha0, hγ.2, Nat.cast_one, mul_one]
    rw [div_self (hf _), div_self (hg _), one_mul]
  · obtain ⟨rfl, rfl⟩ := zero_of k₂ k₁ k₃ (by rwa [add_comm k₂ k₁])
    simp only [add_zero, zero_add, hf0, ha0, hγ.2, Nat.cast_one, mul_one, one_mul]
    rw [div_self (hf _), div_self (hg _), one_mul]
  · obtain ⟨rfl, rfl⟩ := zero_of k₃ k₁ k₂ (by rwa [add_assoc, add_comm k₃])
    simp only [add_zero, zero_add, hf0, ha0, hγ.2, Nat.cast_one, mul_one, one_mul]
    rw [div_self (hf _), div_self (hg _), one_mul]

theorem proof : QD.M2SplitClaim.Stmt := by
  intro γ hγ k splits3 splits2
  have orb3 : ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (A B D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      orbDisplaceNorm γ k (A * B * D) = ∑ t ∈ splits3, (splitCoeff γ t.1 t.2.1 t.2.2 : ℂ) •
        (orbDisplaceNorm γ t.1 A * orbDisplaceNorm γ t.2.1 B * orbDisplaceNorm γ t.2.2 D) := by
    intro Λ M A B D
    rw [QD.Lib.orbDisplaceNorm_mul_mul hγ.1]
    exact (sum_splits_three k fun a b c => (splitCoeff γ a b c : ℂ) •
      (orbDisplaceNorm γ a A * orbDisplaceNorm γ b B * orbDisplaceNorm γ c D)).symm
  have orb2 : ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      orbDisplaceNorm γ k (A * B) = ∑ t ∈ splits2, (splitCoeff γ t.1 t.2 0 : ℂ) •
        (orbDisplaceNorm γ t.1 A * orbDisplaceNorm γ t.2 B) := by
    intro Λ M A B
    rw [orbDisplaceNorm_mul_two hγ]
    exact (sum_splits_two k fun a b => (splitCoeff γ a b 0 : ℂ) •
      (orbDisplaceNorm γ a A * orbDisplaceNorm γ b B)).symm
  refine ⟨fun x x' y' y => ?_, fun Λ M A B D => ⟨orb3 Λ M A B D, orb2 Λ M A B⟩, fun Λ A B D => ⟨?_, ?_⟩,
    fun k₁ k₂ k₃ _ h => splitCoeff_pure hγ h⟩
  · rw [scalar_split hγ.1 k x x' y' y]
    exact (sum_splits_three k fun a b c => splitCoeff γ a b c *
      ((displacementMonomial a (x - x') : ℝ) / γ (multiIndexAbs a)) *
      ((displacementMonomial b (x' - y') : ℝ) / γ (multiIndexAbs b)) *
      ((displacementMonomial c (y' - y) : ℝ) / γ (multiIndexAbs c))).symm
  · apply oneOrbital_injective
    simp only [oneOrbital_sum, oneOrbital_mul, oneOrbital_displace]
    exact orb3 Λ 1 _ _ _
  · apply oneOrbital_injective
    simp only [oneOrbital_sum, oneOrbital_mul, oneOrbital_displace]
    exact orb2 Λ 1 _ _

end QD.M2SplitClaim
