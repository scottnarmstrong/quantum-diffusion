module

public import QD.Defs.M1.Walk
public import QD.Defs.Model.Semicircle
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Lemma 14.8: orbital matrices on a smaller cube, extended by zero to a larger one

proof of Lemma 14.8 compares inverses on nested cubes `Λ_k ⊆ Λ_{k+1}` ("changing to the next cube changes
the inverse on `Q`"). An orbital matrix `A` on `Λ_s` is carried to `Λ_b ⊇ Λ_s` as `ι A ιᴴ`, with `ι` the inclusion of the
orbitals. This file collects the algebra of this extension.
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.M9Transport

variable {M : ℕ} {Λs Λb Λc : Finset (Fin 3 → ℤ)}

/-- The orbital of `Λ_b` of an orbital of `Λ_s ⊆ Λ_b`. -/
def emb (h : Λs ⊆ Λb) (q : Λs × Fin M) : Λb × Fin M :=
  (⟨q.1.1, h q.1.2⟩, q.2)

lemma emb_injective (h : Λs ⊆ Λb) : Function.Injective (emb (M := M) h) := by
  intro q q' e
  simp only [emb, Prod.mk.injEq, Subtype.mk.injEq] at e
  exact Prod.ext (Subtype.ext e.1) e.2

/-- The inclusion `ι` of the orbitals of `Λ_s` into those of `Λ_b`. -/
def incl (h : Λs ⊆ Λb) : Matrix (Λb × Fin M) (Λs × Fin M) ℂ :=
  Matrix.of fun p q => if p = emb h q then 1 else 0

/-- The extension by zero `ι A ιᴴ`. -/
def push (h : Λs ⊆ Λb) (A : Matrix (Λs × Fin M) (Λs × Fin M) ℂ) : Matrix (Λb × Fin M) (Λb × Fin M) ℂ :=
  incl (M := M) h * A * (incl (M := M) h)ᴴ

lemma mul_incl_apply (h : Λs ⊆ Λb) {κ : Type*} (X : Matrix κ (Λb × Fin M) ℂ) (r : κ) (q : Λs × Fin M) :
    (X * incl (M := M) h) r q = X r (emb h q) := by
  simp [Matrix.mul_apply, incl]

lemma incl_conjTranspose_mul_apply (h : Λs ⊆ Λb) {κ : Type*} (X : Matrix (Λb × Fin M) κ ℂ) (q : Λs × Fin M) (r : κ) :
    ((incl (M := M) h)ᴴ * X) q r = X (emb h q) r := by
  simp [Matrix.mul_apply, incl, Matrix.conjTranspose_apply]

lemma incl_conjTranspose_mul_incl (h : Λs ⊆ Λb) : (incl (M := M) h)ᴴ * incl (M := M) h = 1 := by
  ext q q'
  rw [incl_conjTranspose_mul_apply]
  simp only [incl, Matrix.of_apply, Matrix.one_apply, (emb_injective h).eq_iff]

lemma conjTranspose_push (h : Λs ⊆ Λb) (A : Matrix (Λs × Fin M) (Λs × Fin M) ℂ) : (push h A)ᴴ = push h Aᴴ := by
  simp only [push, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma push_mul (h : Λs ⊆ Λb) (A B : Matrix (Λs × Fin M) (Λs × Fin M) ℂ) : push h A * push h B = push h (A * B) := by
  simp only [push, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (incl (M := M) h)ᴴ (incl (M := M) h), incl_conjTranspose_mul_incl, Matrix.one_mul]

lemma push_sub (h : Λs ⊆ Λb) (A B : Matrix (Λs × Fin M) (Λs × Fin M) ℂ) : push h (A - B) = push h A - push h B := by
  simp only [push, Matrix.mul_sub, Matrix.sub_mul]

lemma push_add (h : Λs ⊆ Λb) (A B : Matrix (Λs × Fin M) (Λs × Fin M) ℂ) : push h (A + B) = push h A + push h B := by
  simp only [push, Matrix.mul_add, Matrix.add_mul]

lemma push_smul (h : Λs ⊆ Λb) (c : ℂ) (A : Matrix (Λs × Fin M) (Λs × Fin M) ℂ) : push h (c • A) = c • push h A := by
  simp only [push, Matrix.mul_smul, Matrix.smul_mul]

lemma push_apply_emb (h : Λs ⊆ Λb) (A : Matrix (Λs × Fin M) (Λs × Fin M) ℂ) (q q' : Λs × Fin M) :
    push h A (emb h q) (emb h q') = A q q' := by
  have e : (incl (M := M) h)ᴴ * push h A * incl h = A := by
    rw [push, ← Matrix.mul_assoc, ← Matrix.mul_assoc, incl_conjTranspose_mul_incl, Matrix.one_mul, Matrix.mul_assoc,
      incl_conjTranspose_mul_incl, Matrix.mul_one]
  have := congrFun (congrFun e q) q'
  rwa [mul_incl_apply, incl_conjTranspose_mul_apply] at this

lemma trace_push (h : Λs ⊆ Λb) (A : Matrix (Λs × Fin M) (Λs × Fin M) ℂ) : (push h A).trace = A.trace := by
  rw [push, Matrix.trace_mul_comm, ← Matrix.mul_assoc, incl_conjTranspose_mul_incl, Matrix.one_mul]

lemma isHermitian_push (h : Λs ⊆ Λb) {A : Matrix (Λs × Fin M) (Λs × Fin M) ℂ} (hA : A.IsHermitian) :
    (push h A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_push, hA.eq]

lemma posSemidef_push (h : Λs ⊆ Λb) {A : Matrix (Λs × Fin M) (Λs × Fin M) ℂ} (hA : A.PosSemidef) :
    (push h A).PosSemidef :=
  hA.mul_mul_conjTranspose_same _

lemma rank_push_le (h : Λs ⊆ Λb) (A : Matrix (Λs × Fin M) (Λs × Fin M) ℂ) : (push h A).rank ≤ A.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

lemma norm_incl_le (h : Λs ⊆ Λb) : ‖incl (M := M) h‖ ≤ 1 := by
  have e := Matrix.l2_opNorm_conjTranspose_mul_self (incl (M := M) h)
  rw [incl_conjTranspose_mul_incl] at e
  have h1 : ‖(1 : Matrix (Λs × Fin M) (Λs × Fin M) ℂ)‖ ≤ 1 := by
    rcases isEmpty_or_nonempty (Λs × Fin M) with hE | hE
    · rw [norm_eq_zero.2 (Subsingleton.elim _ _)]
      exact zero_le_one
    · rw [norm_one]
  have h2 : ‖incl (M := M) h‖ * ‖incl (M := M) h‖ ≤ 1 := e ▸ h1
  nlinarith [norm_nonneg (incl (M := M) h)]

lemma norm_push_le (h : Λs ⊆ Λb) (A : Matrix (Λs × Fin M) (Λs × Fin M) ℂ) : ‖push h A‖ ≤ ‖A‖ := by
  have h1 : ‖(incl (M := M) h)ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact norm_incl_le h
  calc ‖push h A‖ ≤ ‖incl (M := M) h * A‖ * ‖(incl (M := M) h)ᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖incl (M := M) h‖ * ‖A‖) * 1 :=
      mul_le_mul (Matrix.l2_opNorm_mul _ _) h1 (norm_nonneg _) (by positivity)
    _ ≤ ‖A‖ := by nlinarith [norm_incl_le (M := M) h, norm_nonneg A]

lemma matImPart_push (h : Λs ⊆ Λb) (A : Matrix (Λs × Fin M) (Λs × Fin M) ℂ) :
    matImPart (push h A) = push h (matImPart A) := by
  rw [matImPart, matImPart, conjTranspose_push, push_smul, push_sub]

lemma orbProjSet_conjTranspose {Λ : Finset (Fin 3 → ℤ)} (Q : Finset (Fin 3 → ℤ)) :
    (orbProjSet (Λ := Λ) M Q)ᴴ = orbProjSet M Q := by
  ext p q
  simp only [orbProjSet, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases e : q = p
  · subst e
    split_ifs <;> simp
  · simp [e, Ne.symm e]

/-- The projection on the orbitals of `Q` commutes with the inclusion. -/
lemma orbProjSet_mul_incl (h : Λs ⊆ Λb) (Q : Finset (Fin 3 → ℤ)) :
    orbProjSet M Q * incl (M := M) h = incl (M := M) h * orbProjSet M Q := by
  ext p q
  rw [mul_incl_apply]
  simp only [orbProjSet, Matrix.diagonal_apply, Matrix.mul_apply, incl, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hp : p = emb h q
  · subst hp
    by_cases hq : q.1.1 ∈ Q <;> simp [emb, hq]
  · simp [hp]

lemma push_compress (h : Λs ⊆ Λb) (Q : Finset (Fin 3 → ℤ)) (A : Matrix (Λs × Fin M) (Λs × Fin M) ℂ) :
    orbProjSet M Q * push h A * orbProjSet M Q = push h (orbProjSet M Q * A * orbProjSet M Q) := by
  have e : (incl (M := M) h)ᴴ * orbProjSet M Q = orbProjSet M Q * (incl (M := M) h)ᴴ := by
    have := congrArg Matrix.conjTranspose (orbProjSet_mul_incl (M := M) h Q)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, orbProjSet_conjTranspose, orbProjSet_conjTranspose] at this
    exact this
  simp only [push, ← Matrix.mul_assoc, orbProjSet_mul_incl]
  rw [Matrix.mul_assoc _ (incl (M := M) h)ᴴ, e, ← Matrix.mul_assoc]

lemma incl_mul_apply_of_not (h : Λs ⊆ Λb) {κ : Type*} (X : Matrix (Λs × Fin M) κ ℂ) {p : Λb × Fin M}
    (hp : p.1.1 ∉ Λs) (r : κ) : (incl (M := M) h * X) p r = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hne : p ≠ emb h q := fun e => hp (by rw [e]; exact q.1.2)
  simp [incl, hne]

lemma mul_incl_conjTranspose_apply_of_not (h : Λs ⊆ Λb) {κ : Type*} (X : Matrix κ (Λs × Fin M) ℂ)
    {p : Λb × Fin M} (hp : p.1.1 ∉ Λs) (r : κ) : (X * (incl (M := M) h)ᴴ) r p = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hne : p ≠ emb h q := fun e => hp (by rw [e]; exact q.1.2)
  simp [incl, Matrix.conjTranspose_apply, hne]

/-- On `Q ⊆ Λ_s`, the projection of `Λ_b` factors through `ι`. -/
lemma orbProjSet_eq_push (h : Λs ⊆ Λb) {Q : Finset (Fin 3 → ℤ)} (hQ : Q ⊆ Λs) :
    orbProjSet (Λ := Λb) M Q = push h (orbProjSet M Q) := by
  ext p p'
  by_cases hp : p.1.1 ∈ Λs
  · by_cases hp' : p'.1.1 ∈ Λs
    · obtain ⟨q, rfl⟩ : ∃ q, p = emb h q := ⟨(⟨p.1.1, hp⟩, p.2), rfl⟩
      obtain ⟨q', rfl⟩ : ∃ q', p' = emb h q' := ⟨(⟨p'.1.1, hp'⟩, p'.2), rfl⟩
      rw [push_apply_emb]
      simp only [orbProjSet, Matrix.diagonal_apply, (emb_injective h).eq_iff]
      rfl
    · have hne : p ≠ p' := fun e => hp' (e ▸ hp)
      have h0 : orbProjSet (Λ := Λb) M Q p p' = 0 := by simp [orbProjSet, hne]
      rw [h0, push, mul_incl_conjTranspose_apply_of_not h _ hp']
  · have hQp : p.1.1 ∉ Q := fun e => hp (hQ e)
    have h0 : orbProjSet (Λ := Λb) M Q p p' = 0 := by simp [orbProjSet, Matrix.diagonal_apply, hQp]
    rw [h0, push, Matrix.mul_assoc, incl_mul_apply_of_not h _ hp]

/-- Extensions compose. -/
lemma push_push (h₁ : Λs ⊆ Λb) (h₂ : Λb ⊆ Λc) (A : Matrix (Λs × Fin M) (Λs × Fin M) ℂ) :
    push h₂ (push h₁ A) = push (h₁.trans h₂) A := by
  have e : incl (M := M) h₂ * incl (M := M) h₁ = incl (M := M) (h₁.trans h₂) := by
    ext p q
    rw [mul_incl_apply]
    rfl
  simp only [push, ← Matrix.mul_assoc, e]
  rw [Matrix.mul_assoc _ (incl (M := M) h₁)ᴴ, ← Matrix.conjTranspose_mul, e]

/-- The extension to the same set is the identity. -/
lemma push_refl (A : Matrix (Λs × Fin M) (Λs × Fin M) ℂ) : push (subset_refl Λs) A = A := by
  have e : incl (M := M) (subset_refl Λs) = 1 := by
    ext p q
    simp only [incl, Matrix.of_apply, Matrix.one_apply]
    rfl
  rw [push, e, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The extension of a family to an equal set. -/
lemma push_of_eq (f : ∀ Λ' : Finset (Fin 3 → ℤ), Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ) (e : Λs = Λb) :
    push e.subset (f Λs) = f Λb := by
  subst e
  exact push_refl _

end QD.M9Transport
