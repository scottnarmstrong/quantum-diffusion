module

public import QD.Defs.M11.Forms
public import QD.Lib.ReconBoxes
public import QD.Lib.StatLattice

/-!
# Claim `WeakClaim`: `B^Λ` on the fields `(∂v, w)` is a symmetric matrix (§16.3)

The terms of (16.13) are bilinear forms at the diagonal and only finitely many boxes of the cube are nonempty, so the
quadratic form of `B^Λ` on the fields `(∂v, w)` of real site functions `v, w` is given by a symmetric matrix, and the form
obtained by polarization is that matrix.
-/

public section

open scoped Matrix

namespace QD.WeakClaim

open QD.Lib.StatLattice QD.Lib.ReconBoxes

/-- The field `(∂v, w)` of the real site functions `v = x ∘ inl`, `w = x ∘ inr`: `∂v` on the internal bonds of `Λ`, zero
elsewhere. -/
@[expose] def pairField (Λ : Finset Site) : (Λ ⊕ Λ → ℝ) →ₗ[ℝ] EdgeScalarField Site where
  toFun x y c :=
    match c with
    | some i =>
        if y ∈ Λ ∧ y + coordVec i ∈ Λ then
          siteValue (fun z => x (Sum.inl z)) (y + coordVec i) - siteValue (fun z => x (Sum.inl z)) y
        else 0
    | none => siteValue (fun z => x (Sum.inr z)) y
  map_add' x x' := by
    funext y c
    cases c <;> simp only [siteValue, Pi.add_apply] <;> split_ifs <;> ring
  map_smul' t x := by
    funext y c
    cases c <;> simp only [siteValue, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> split_ifs <;> ring

/-- The quadratic form of `B^Λ` on the fields `(∂v, w)` is a bilinear form at the diagonal. -/
lemma exists_bilin_cube (c : Cond) (a : Site) (n : ℕ) (J : ℝ) (R : Site → Site → ℝ) :
    ∃ B : LinearMap.BilinForm ℝ (EdgeScalarField Site), ∀ x,
      cubeQuadB c a n J R (pairField (cube a n) x) = B (pairField (cube a n) x) (pairField (cube a n) x) := by
  set L := ⌈J⌉₊ with hL
  set F : Site → Finset Site := fun t =>
    (cube a n).image fun y i => sideIndex (a i) (t i) n L (y i) with hF
  refine ⟨diagBilin c (cube a n) + (J ^ (-2 : ℝ) * ((L : ℝ) ^ 3)⁻¹) • ∑ t ∈ partitionTranslates L,
    ∑ mm ∈ F t ×ˢ F t, termForm J (cubeBox a n t L) R mm.1 mm.2, fun x => ?_⟩
  set p := pairField (cube a n) x with hp
  unfold cubeQuadB
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  congr 1
  · simp only [cubeDiagForm, diagBilin, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply, prodForm_apply,
      evalLin_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [sq]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) rfl
    split_ifs with h
    · rw [sq]
    · have h0 : p y (some i) = 0 := ite_eq_right fun h' => h h'.2
      rw [h0, mul_zero, mul_zero]
  · rw [← hL]
    congr 1
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hL0 : 0 < L := by
      have h := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 ht 0)
      omega
    have hmem : ∀ m, (cubeBox a n t L m).Nonempty → m ∈ F t := by
      rintro m ⟨y, hy⟩
      obtain ⟨h1, h2⟩ := (mem_cubeBox a t n L hL0 m y).1 hy
      exact Finset.mem_image.2 ⟨y, h1, h2.symm⟩
    rw [finsum_eq_sum_of_support_subset _ (s := F t ×ˢ F t) fun mm hmm => ?_, LinearMap.sum_apply, LinearMap.sum_apply]
    · exact Finset.sum_congr rfl fun mm _ => term_eq _ _ _ _ _ _
    · have h1 : (cubeBox a n t L mm.1).Nonempty := Finset.nonempty_iff_ne_empty.2 fun h =>
        hmm (by simp [meansTerm, h])
      have h2 : (cubeBox a n t L mm.2).Nonempty := Finset.nonempty_iff_ne_empty.2 fun h =>
        hmm (by simp [meansTerm, h])
      exact Finset.mem_product.2 ⟨hmem _ h1, hmem _ h2⟩

/-- `B^Λ` on the fields `(∂v, w)` is given by a symmetric matrix. -/
theorem exists_formMatrix (c : Cond) (a : Site) (n : ℕ) (J : ℝ) (R : Site → Site → ℝ) :
    ∃ H : Matrix (cube a n ⊕ cube a n) (cube a n ⊕ cube a n) ℝ, Hᵀ = H ∧
      (∀ x y, cubeFormB c a n J R (pairField (cube a n) x) (pairField (cube a n) y) = x ⬝ᵥ (H *ᵥ y)) ∧
      ∀ x, x ⬝ᵥ (H *ᵥ x) = cubeQuadB c a n J R (pairField (cube a n) x) := by
  obtain ⟨B, hB⟩ := exists_bilin_cube c a n J R
  set P := pairField (cube a n) with hP
  set β : LinearMap.BilinForm ℝ (cube a n ⊕ cube a n → ℝ) := (1 / 2 : ℝ) • (B.compl₁₂ P P + (B.compl₁₂ P P).flip)
    with hβ
  have hval : ∀ x y, β x y = (B (P x) (P y) + B (P y) (P x)) / 2 := fun x y => by
    simp only [hβ, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.flip_apply, LinearMap.compl₁₂_apply, smul_eq_mul]
    ring
  have hsymm : ∀ x y, β x y = β y x := fun x y => by rw [hval, hval, add_comm]
  set H := LinearMap.toMatrix₂' ℝ β with hH
  have hdot : ∀ x y, x ⬝ᵥ (H *ᵥ y) = β x y := fun x y => by
    rw [← Matrix.toLinearMap₂'_apply', hH, Matrix.toLinearMap₂'_toMatrix']
  have hquad : ∀ x, β x x = cubeQuadB c a n J R (P x) := fun x => by
    rw [hval, hB]
    ring
  refine ⟨H, ?_, fun x y => ?_, fun x => by rw [hdot, hquad]⟩
  · ext i j
    rw [Matrix.transpose_apply, hH, LinearMap.toMatrix₂'_apply, LinearMap.toMatrix₂'_apply, hsymm]
  · rw [hdot, cubeFormB, polarize, ← map_add, ← map_sub, ← hquad, ← hquad]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    rw [hsymm y x]
    ring

end QD.WeakClaim
