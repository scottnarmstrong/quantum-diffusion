module

public import QD.Defs.M1.Shifted
public import QD.Lib.Resolvent
public import QD.Lib.Semicircle

/-!
# The conjugate parameter and the start of the path

`E - iη = conj (E + iη)`; the semicircle value at the lower parameter is `m̄`; `𝒳(m Id, (m Id)^*) = |m|² Id`.
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.Lib.ConjStart

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {M : ℕ}

/-- `E - iη = conj (E + iη)`. -/
lemma mk_neg_eq_conj (E η : ℝ) : (⟨E, -η⟩ : ℂ) = conj ⟨E, η⟩ := by
  apply Complex.ext <;> simp

/-- The semicircle value of Proposition 5.9 at the lower parameter is `m̄`. -/
lemma lower_value_eq (E η : ℝ) :
    (if 0 < η then scStieltjes ⟨E, -η⟩ else conj (mscBoundary E)) =
      conj (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) := by
  rw [mk_neg_eq_conj]
  split_ifs
  · exact QD.Lib.Semicircle.scStieltjes_conj _
  · rfl

omit [Fintype Λ] in
/-- `𝒳(m Id, (m Id)^*) = |m|² Id`. -/
lemma twoRes_smul_one_conj (hM : 0 < M) (m : ℂ) :
    twoRes (m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) (m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))ᴴ =
      (m * conj m) • (1 : Matrix Λ Λ ℂ) := by
  ext x y
  rw [QD.Lib.Resolvent.twoRes_conjTranspose]
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [Complex.mul_conj, Matrix.smul_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    have : ∀ a b : Fin M, ‖(m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) (x, a) (x, b)‖ ^ 2 =
        if a = b then ‖m‖ ^ 2 else 0 := by
      intro a b
      rw [Matrix.smul_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · have : (x, a) ≠ (x, b) := fun h => hab (Prod.ext_iff.1 h).2
        simp [this, hab]
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
    rw [Complex.normSq_eq_norm_sq]
    have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    push_cast
    field_simp
  · have : ∀ a b : Fin M, (m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) (x, a) (y, b) = 0 := by
      intro a b
      have : (x, a) ≠ (y, b) := fun h => hxy (Prod.ext_iff.1 h).1
      simp [this]
    simp [this, hxy]

end QD.Lib.ConjStart
