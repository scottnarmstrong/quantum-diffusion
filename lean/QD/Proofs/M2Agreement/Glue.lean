module

public import QD.Proofs.M2Agreement.Cube
public import QD.Defs.M2.Localization
public import QD.Lib.SupDist

/-!
# Lemma 6.17, Step 1: the comparison matrix on the larger cube

`Ĝ⁻¹` is the direct sum of `G_{Λ₂}⁻¹` and of the compression of `H₁ - z` to the complement
(proof of Lemma 6.17).
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.M2Agreement

variable {Λ₁ Λ₂ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The input of `Ĝ`: `H₂` on `Λ₂`, the compression of `H₁` to the complement, no coupling. -/
def glueH (H₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) (H₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) :
    Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ :=
  Matrix.of fun p q => if h : p.1.1 ∈ Λ₂ ∧ q.1.1 ∈ Λ₂ then H₂ (⟨p.1.1, h.1⟩, p.2) (⟨q.1.1, h.2⟩, q.2)
    else if p.1.1 ∈ Λ₂ ∨ q.1.1 ∈ Λ₂ then 0 else H₁ p q

/-- The diagonal shift of `Ĝ`. -/
def glueD (Λ₁ : Finset (Fin 3 → ℤ)) (z : ℂ) (d₂ : Λ₂ → ℂ) : Λ₁ → ℂ :=
  fun x => if h : x.1 ∈ Λ₂ then d₂ ⟨x.1, h⟩ else z

/-- `Ĝ⁻¹`. -/
def glue (H₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) (H₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) (z : ℂ)
    (d₂ : Λ₂ → ℂ) : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ :=
  glueH H₁ H₂ - orbDiag (glueD Λ₁ z d₂)

lemma glueH_hermitian {H₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ} {H₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) : (glueH H₁ H₂).IsHermitian := by
  refine Matrix.IsHermitian.ext fun p q => ?_
  simp only [glueH, Matrix.of_apply]
  by_cases hp : p.1.1 ∈ Λ₂ <;> by_cases hq : q.1.1 ∈ Λ₂
  · rw [dite_eq_left ⟨hq, hp⟩, dite_eq_left ⟨hp, hq⟩]
    exact h₂.apply _ _
  · simp [hp, hq]
  · simp [hp, hq]
  · simp [hp, hq, h₁.apply p q]

lemma block_glueH (H₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) (H₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ)
    (x y : Λ₁) :
    block (glueH H₁ H₂) x y = if h : x.1 ∈ Λ₂ ∧ y.1 ∈ Λ₂ then block H₂ ⟨x.1, h.1⟩ ⟨y.1, h.2⟩
      else if x.1 ∈ Λ₂ ∨ y.1 ∈ Λ₂ then 0 else block H₁ x y := by
  ext a b
  simp only [block, glueH, Matrix.of_apply]
  split_ifs <;> rfl

lemma glueH_block_far {H₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ} {H₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ}
    (h₁ : IsRangeOne H₁) (h₂ : IsRangeOne H₂) (x y : Λ₁) (h : 1 < supDist x.1 y.1) : block (glueH H₁ H₂) x y = 0 := by
  rw [block_glueH]
  split_ifs with h1 h2
  · exact block_eq_zero_of_far h₂ _ _ h
  · rfl
  · exact block_eq_zero_of_far h₁ _ _ h

lemma glueH_block_norm {H₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ} {H₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ}
    {J : ℝ} (hJ : 0 ≤ J) (h₁ : ‖H₁‖ ≤ J) (h₂ : ‖H₂‖ ≤ J) (x y : Λ₁) : ‖block (glueH H₁ H₂) x y‖ ≤ J := by
  rw [block_glueH]
  split_ifs with h1 h2
  · exact (QD.Lib.norm_block_le _ _ _).trans h₂
  · rwa [norm_zero]
  · exact (QD.Lib.norm_block_le _ _ _).trans h₁

lemma norm_glueH_le {H₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ} {H₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ}
    {J : ℝ} (hJ : 0 ≤ J) (h₁ : ‖H₁‖ ≤ J) (h₂ : ‖H₂‖ ≤ J) (r₁ : IsRangeOne H₁) (r₂ : IsRangeOne H₂) :
    ‖glueH H₁ H₂‖ ≤ 27 * J := by
  refine QD.Lib.BlockSchur.norm_le_of_block_le _ (fun u v => if supDist u.1 v.1 ≤ 1 then J else 0) _
    (by positivity) (fun u v => ?_) (fun u v => ?_) (fun u => ?_) fun u v => ?_
  · split_ifs
    exacts [hJ, le_rfl]
  · simp only [QD.Lib.SupDist.supDist_comm u.1]
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast QD.Lib.SiteBounds.card_supDist_le_one u) hJ
  · split_ifs with h
    · exact glueH_block_norm hJ h₁ h₂ u v
    · rw [glueH_block_far r₁ r₂ u v (not_le.1 h), norm_zero]

/-! ### The inverse of the glued matrix agrees with `G_{Λ₂}` on the rows and columns of `Λ₂` -/

/-- The inclusion of the orbitals of `Λ₂`. -/
def emb (hsub : Λ₂ ⊆ Λ₁) (p : Λ₂ × Fin M) : Λ₁ × Fin M :=
  (⟨p.1.1, hsub p.1.2⟩, p.2)

lemma emb_injective (hsub : Λ₂ ⊆ Λ₁) : Function.Injective (emb (M := M) hsub) := by
  intro p q h
  simp only [emb, Prod.mk.injEq, Subtype.mk.injEq] at h
  exact Prod.ext (Subtype.ext h.1) h.2

lemma exists_emb (hsub : Λ₂ ⊆ Λ₁) (p : Λ₁ × Fin M) (h : p.1.1 ∈ Λ₂) : ∃ p', emb hsub p' = p :=
  ⟨(⟨p.1.1, h⟩, p.2), rfl⟩

lemma extendByZero_emb (hsub : Λ₂ ⊆ Λ₁) (G : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) (p q : Λ₂ × Fin M) :
    (extendByZero G : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) (emb hsub p) (emb hsub q) = G p q := by
  rw [extendByZero, dite_eq_left (show (emb hsub p).1.1 ∈ Λ₂ ∧ (emb hsub q).1.1 ∈ Λ₂ from ⟨p.1.2, q.1.2⟩)]
  rfl

lemma extendByZero_zero_left (G : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) (p q : Λ₁ × Fin M) (h : p.1.1 ∉ Λ₂) :
    (extendByZero G : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) p q = 0 := by
  rw [extendByZero, dite_eq_right fun h' => h h'.1]

lemma extendByZero_zero_right (G : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) (p q : Λ₁ × Fin M) (h : q.1.1 ∉ Λ₂) :
    (extendByZero G : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) p q = 0 := by
  rw [extendByZero, dite_eq_right fun h' => h h'.2]

/-- The projection onto the orbitals of `Λ₂` inside `Λ₁`. -/
def subProj (Λ₂ : Finset (Fin 3 → ℤ)) : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ :=
  orbDiag fun x => if x.1 ∈ Λ₂ then 1 else 0

variable {H₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ} {H₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ} {z : ℂ} {d₂ : Λ₂ → ℂ}

lemma glue_emb (hsub : Λ₂ ⊆ Λ₁) (p q : Λ₂ × Fin M) :
    (glue H₁ H₂ z d₂) (emb hsub p) (emb hsub q) =
      (H₂ - orbDiag d₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) p q := by
  have hpq : emb hsub p = emb hsub q ↔ p = q := (emb_injective hsub).eq_iff
  have h1 : (glueH H₁ H₂) (emb hsub p) (emb hsub q) = H₂ p q := by
    rw [glueH, Matrix.of_apply,
      dite_eq_left (show (emb hsub p).1.1 ∈ Λ₂ ∧ (emb hsub q).1.1 ∈ Λ₂ from ⟨p.1.2, q.1.2⟩)]
    rfl
  have h2 : (glueD Λ₁ z d₂) (emb hsub p).1 = d₂ p.1 := by
    rw [glueD, dite_eq_left (show (emb hsub p).1.1 ∈ Λ₂ from p.1.2)]
    rfl
  change glueH H₁ H₂ (emb hsub p) (emb hsub q) - Matrix.diagonal (fun p : Λ₁ × Fin M => glueD Λ₁ z d₂ p.1)
      (emb hsub p) (emb hsub q) = H₂ p q - Matrix.diagonal (fun p : Λ₂ × Fin M => d₂ p.1) p q
  simp only [Matrix.diagonal_apply, hpq, h1, h2]

lemma glue_cross (p q : Λ₁ × Fin M) (h : ¬(p.1.1 ∈ Λ₂ ↔ q.1.1 ∈ Λ₂)) :
    (glue H₁ H₂ z d₂) p q = 0 := by
  have hpq : p ≠ q := fun e => h (by rw [e])
  have h1 : ¬(p.1.1 ∈ Λ₂ ∧ q.1.1 ∈ Λ₂) := fun h' => h (iff_of_true h'.1 h'.2)
  have h2 : p.1.1 ∈ Λ₂ ∨ q.1.1 ∈ Λ₂ := by
    by_contra h'
    push Not at h'
    exact h (iff_of_false h'.1 h'.2)
  change glueH H₁ H₂ p q - Matrix.diagonal (fun p : Λ₁ × Fin M => glueD Λ₁ z d₂ p.1) p q = 0
  simp only [Matrix.diagonal_apply_ne _ hpq, sub_zero, glueH, Matrix.of_apply, dite_eq_right h1, ite_eq_left h2]

lemma glue_mul_extend (hsub : Λ₂ ⊆ Λ₁) (hu : IsUnit (H₂ - orbDiag d₂)) :
    (glue H₁ H₂ z d₂) * extendByZero (H₂ - orbDiag d₂)⁻¹ = subProj Λ₂ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hu
  ext p q
  by_cases hq : q.1.1 ∈ Λ₂
  swap
  · rw [Matrix.mul_apply, Finset.sum_eq_zero fun r _ => by rw [extendByZero_zero_right _ _ _ hq, mul_zero]]
    rcases eq_or_ne p q with rfl | h
    · simp [subProj, orbDiag, hq]
    · simp [subProj, orbDiag, h]
  obtain ⟨q', rfl⟩ := exists_emb hsub q hq
  rw [Matrix.mul_apply, ← Fintype.sum_of_injective (emb hsub) (emb_injective hsub)
    (fun r => (glue H₁ H₂ z d₂) p (emb hsub r) * ((H₂ - orbDiag d₂)⁻¹ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) r q') _
    (fun r hr => by
      rw [extendByZero_zero_left _ _ _ (fun h => hr (exists_emb hsub r h)), mul_zero])
    (fun r => by rw [extendByZero_emb])]
  by_cases hp : p.1.1 ∈ Λ₂
  · obtain ⟨p', rfl⟩ := exists_emb hsub p hp
    simp only [glue_emb]
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hdet]
    rcases eq_or_ne p' q' with rfl | h
    · simp [subProj, orbDiag, emb]
    · rw [Matrix.one_apply_ne h, subProj, orbDiag, Matrix.diagonal_apply_ne _ ((emb_injective hsub).ne h)]
  · rw [Finset.sum_eq_zero fun r _ => by
      rw [glue_cross p (emb hsub r) (fun h => hp (h.2 r.1.2)), zero_mul]]
    have : p ≠ emb hsub q' := fun e => hp (e ▸ q'.1.2)
    simp [subProj, orbDiag, this]

lemma extend_mul_glue (hsub : Λ₂ ⊆ Λ₁) (hu : IsUnit (H₂ - orbDiag d₂)) :
    extendByZero (H₂ - orbDiag d₂)⁻¹ * (glue H₁ H₂ z d₂) = subProj Λ₂ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hu
  ext p q
  by_cases hp : p.1.1 ∈ Λ₂
  swap
  · rw [Matrix.mul_apply, Finset.sum_eq_zero fun r _ => by rw [extendByZero_zero_left _ _ _ hp, zero_mul]]
    rcases eq_or_ne p q with rfl | h
    · simp [subProj, orbDiag, hp]
    · simp [subProj, orbDiag, h]
  obtain ⟨p', rfl⟩ := exists_emb hsub p hp
  rw [Matrix.mul_apply, ← Fintype.sum_of_injective (emb hsub) (emb_injective hsub)
    (fun r => ((H₂ - orbDiag d₂)⁻¹ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) p' r * (glue H₁ H₂ z d₂) (emb hsub r) q) _
    (fun r hr => by
      rw [extendByZero_zero_right _ _ _ (fun h => hr (exists_emb hsub r h)), zero_mul])
    (fun r => by rw [extendByZero_emb])]
  by_cases hq : q.1.1 ∈ Λ₂
  · obtain ⟨q', rfl⟩ := exists_emb hsub q hq
    simp only [glue_emb]
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hdet]
    rcases eq_or_ne p' q' with rfl | h
    · simp [subProj, orbDiag, emb]
    · rw [Matrix.one_apply_ne h, subProj, orbDiag, Matrix.diagonal_apply_ne _ ((emb_injective hsub).ne h)]
  · rw [Finset.sum_eq_zero fun r _ => by
      rw [glue_cross (emb hsub r) q (fun h => hq (h.1 r.1.2)), mul_zero]]
    have : emb hsub p' ≠ q := fun e => hq (e ▸ p'.1.2)
    simp [subProj, orbDiag, this]

/-- The rows of `Ĝ` at sites of `Λ₂` are those of the extension of `G_{Λ₂}` by zero. -/
lemma glue_inv_row (hsub : Λ₂ ⊆ Λ₁) (hu : IsUnit (H₂ - orbDiag d₂))
    (hX : IsUnit (glue H₁ H₂ z d₂)) (p q : Λ₁ × Fin M) (hp : p.1.1 ∈ Λ₂) :
    (glue H₁ H₂ z d₂)⁻¹ p q = extendByZero (H₂ - orbDiag d₂)⁻¹ p q := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hX
  have h : subProj Λ₂ * (glue H₁ H₂ z d₂)⁻¹ = extendByZero (H₂ - orbDiag d₂)⁻¹ := by
    rw [← extend_mul_glue (H₁ := H₁) (z := z) hsub hu, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  rw [← h]
  simp [subProj, orbDiag, Matrix.diagonal_mul, hp]

/-- The columns of `Ĝ` at sites of `Λ₂` are those of the extension of `G_{Λ₂}` by zero. -/
lemma glue_inv_col (hsub : Λ₂ ⊆ Λ₁) (hu : IsUnit (H₂ - orbDiag d₂))
    (hX : IsUnit (glue H₁ H₂ z d₂)) (p q : Λ₁ × Fin M) (hq : q.1.1 ∈ Λ₂) :
    (glue H₁ H₂ z d₂)⁻¹ p q = extendByZero (H₂ - orbDiag d₂)⁻¹ p q := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hX
  have h : (glue H₁ H₂ z d₂)⁻¹ * subProj Λ₂ = extendByZero (H₂ - orbDiag d₂)⁻¹ := by
    rw [← glue_mul_extend (H₁ := H₁) (z := z) hsub hu, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [← h]
  simp [subProj, orbDiag, Matrix.mul_diagonal, hq]

/-! ### The difference `Ψ` is diagonal on the rows and columns of the common region -/

/-- On the rows and columns of a set where the entire rows of `H₁` agree with those of `H₂`, the difference of the two matrices
is diagonal. -/
lemma glue_diff_diag {𝒜 : Finset (Fin 3 → ℤ)} (h𝒜 : 𝒜 ⊆ Λ₂) (hsub : Λ₂ ⊆ Λ₁) (h₁ : H₁.IsHermitian)
    (h₂ : H₂.IsHermitian)
    (hag : ∀ x : Λ₂, x.1 ∈ 𝒜 → ∀ y : Λ₁, (y.1 ∉ Λ₂ → block H₁ ⟨x.1, hsub x.2⟩ y = 0) ∧
      ∀ hy : y.1 ∈ Λ₂, block H₁ ⟨x.1, hsub x.2⟩ y = block H₂ x ⟨y.1, hy⟩)
    (d₁ : Λ₁ → ℂ) (p q : Λ₁ × Fin M) (h : p.1.1 ∈ 𝒜 ∨ q.1.1 ∈ 𝒜) :
    (glue H₁ H₂ z d₂ - (H₁ - orbDiag d₁) : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) p q =
      if p = q then d₁ p.1 - glueD Λ₁ z d₂ p.1 else 0 := by
  have hrow : ∀ p q : Λ₁ × Fin M, p.1.1 ∈ 𝒜 → glueH H₁ H₂ p q = H₁ p q := by
    intro p q hp
    have hx := hag ⟨p.1.1, h𝒜 hp⟩ hp q.1
    simp only [glueH, Matrix.of_apply]
    by_cases hq : q.1.1 ∈ Λ₂
    · rw [dite_eq_left ⟨h𝒜 hp, hq⟩]
      exact (congrFun (congrFun (hx.2 hq) p.2) q.2).symm
    · rw [dite_eq_right fun h' => hq h'.2, ite_eq_left (Or.inl (h𝒜 hp))]
      exact (congrFun (congrFun (hx.1 hq) p.2) q.2).symm
  have hΦ : glueH H₁ H₂ p q = H₁ p q := by
    rcases h with hp | hq
    · exact hrow p q hp
    · rw [← (glueH_hermitian h₁ h₂).apply p q, ← h₁.apply p q, hrow q p hq]
  change (glueH H₁ H₂ p q - Matrix.diagonal (fun p : Λ₁ × Fin M => glueD Λ₁ z d₂ p.1) p q) -
    (H₁ p q - Matrix.diagonal (fun p : Λ₁ × Fin M => d₁ p.1) p q) = _
  rcases eq_or_ne p q with rfl | hpq
  · simp only [Matrix.diagonal_apply_eq, hΦ, ite_true]
    ring
  · simp only [Matrix.diagonal_apply_ne _ hpq, hΦ, sub_zero, sub_self, ite_eq_right hpq]

end QD.M2Agreement
