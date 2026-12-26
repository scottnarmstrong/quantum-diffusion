module

public import QD.Lib.MatrixNorms
public import QD.Lib.Walk
public import QD.Lib.SupDist
public import QD.Lib.Lattice

/-!
# Lemma 14.20: the cube and a subcube share their blocks away from the cut

proof of Lemma 14.20 ("the restrictions to a subcube of the Brownian motion and of the walk of the full cube are those
of the subcube at the sites whose neighbours lie in the subcube"): if every lattice neighbour of `x ∈ Λ₂ ⊆ Λ₁` that lies in `Λ₁`
lies in `Λ₂`, then the rows at `x` of `walkMatrix c Λ₁` and `hermitianBM (walkMatrix c Λ₁) W s ω` are those of the subcube,
extended by zero. This is the hypothesis of Lemma 6.17 (`QD.M2Agreement.Stmt`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal
open QD.Lib.SupDist

namespace QD.Lib.M9FullCore

variable {Λ₁ Λ₂ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The site of `Λ₁` of a site of `Λ₂ ⊆ Λ₁`. -/
def embS (h : Λ₂ ⊆ Λ₁) (x : Λ₂) : Λ₁ := ⟨x.1, h x.2⟩

lemma embS_injective (h : Λ₂ ⊆ Λ₁) : Function.Injective (embS h) := fun _ _ hxy =>
  Subtype.ext (Subtype.mk.inj hxy)

lemma walkMatrix_apply_ne {Λ : Finset (Fin 3 → ℤ)} (c : Cond) {x y : Λ} (h : x ≠ y) :
    walkMatrix c Λ x y = c.bond x.1 y.1 := by
  simp [walkMatrix, h]

lemma walkMatrix_apply_self {Λ : Finset (Fin 3 → ℤ)} (c : Cond) (x : Λ) :
    walkMatrix c Λ x x = 1 - ∑ y' ∈ Λ.erase x.1, c.bond x.1 y' := by
  simp [walkMatrix]

/-! ### The walk matrix -/

lemma supDist_add_coordVec_le (x : Fin 3 → ℤ) (j : Fin 3) : supDist (x + coordVec j) x ≤ 1 := by
  refine Finset.sup_le fun i _ => ?_
  rw [Pi.add_apply, add_sub_cancel_left]
  by_cases hij : i = j
  · subst hij
    simp [coordVec]
  · simp [coordVec, hij]

lemma supDist_le_one_of_bond_ne_zero {c : Cond} {x y : Fin 3 → ℤ} (h : c.bond x y ≠ 0) : supDist x y ≤ 1 := by
  by_contra hxy
  refine h (Finset.sum_eq_zero fun j _ => ?_)
  have h1 : y ≠ x + coordVec j := by
    rintro rfl
    exact hxy (by rw [supDist_comm]; exact supDist_add_coordVec_le x j)
  have h2 : x ≠ y + coordVec j := by
    rintro rfl
    exact hxy (supDist_add_coordVec_le y j)
  simp [h1, h2]

/-- The row at `x` of the walk matrix of the cube is that of the subcube, extended by zero. -/
lemma walkMatrix_row (h : Λ₂ ⊆ Λ₁) (c : Cond) (x : Λ₂) (hnear : ∀ y ∈ Λ₁, supDist x.1 y ≤ 1 → y ∈ Λ₂) (y : Λ₁) :
    (y.1 ∉ Λ₂ → walkMatrix c Λ₁ (embS h x) y = 0) ∧
      ∀ hy : y.1 ∈ Λ₂, walkMatrix c Λ₁ (embS h x) y = walkMatrix c Λ₂ x ⟨y.1, hy⟩ := by
  constructor
  · intro hy
    have hne : embS h x ≠ y := fun e => hy (e ▸ x.2)
    rw [walkMatrix_apply_ne c hne]
    by_contra h0
    exact hy (hnear y.1 y.2 (supDist_le_one_of_bond_ne_zero h0))
  · intro hy
    by_cases hxy : x.1 = y.1
    · obtain ⟨y, hy1⟩ := y
      simp only at hxy hy
      subst hxy
      have e1 : walkMatrix c Λ₁ (embS h x) ⟨x.1, hy1⟩ = walkMatrix c Λ₁ (embS h x) (embS h x) := rfl
      have e2 : walkMatrix c Λ₂ x ⟨x.1, hy⟩ = walkMatrix c Λ₂ x x := rfl
      rw [e1, e2, walkMatrix_apply_self, walkMatrix_apply_self]
      congr 1
      refine (Finset.sum_subset (Finset.erase_subset_erase _ h) fun y' hy' hy'' => ?_).symm
      by_contra h0
      have hy1 := Finset.mem_erase.1 hy'
      exact hy'' (Finset.mem_erase.2 ⟨hy1.1, hnear y' hy1.2 (supDist_le_one_of_bond_ne_zero h0)⟩)
    · have h1 : embS h x ≠ y := fun e => hxy (Subtype.mk.inj e)
      have h2 : x ≠ ⟨y.1, hy⟩ := fun e => hxy (Subtype.mk.inj e)
      rw [walkMatrix_apply_ne c h1, walkMatrix_apply_ne c h2]
      rfl

/-- The walk matrices agree on the entries in the row or the column of `x`. -/
lemma walkMatrix_near (h : Λ₂ ⊆ Λ₁) (c : Cond) (x : Λ₂) (hnear : ∀ y ∈ Λ₁, supDist x.1 y ≤ 1 → y ∈ Λ₂) (u v : Λ₂)
    (huv : u = x ∨ v = x) : walkMatrix c Λ₂ u v = walkMatrix c Λ₁ (embS h u) (embS h v) := by
  rcases huv with rfl | rfl
  · exact ((walkMatrix_row h c u hnear (embS h v)).2 v.2).symm
  · rw [QD.Lib.Walk.walkMatrix_symm, QD.Lib.Walk.walkMatrix_symm (Λ := Λ₁)]
    exact ((walkMatrix_row h c v hnear (embS h u)).2 u.2).symm

/-! ### The Brownian motion -/

/-- The direction of `Λ₁` of a direction of `Λ₂ ⊆ Λ₁` (the same matrix entry). -/
def embDir (h : Λ₂ ⊆ Λ₁) : CubeDirection Λ₂ M → CubeDirection Λ₁ M
  | .inl (x, a) => .inl (embS h x, a)
  | .inr (.inl (p, r)) => .inr (.inl (⟨(embS h p.1.1, p.1.2), p.2⟩, r))
  | .inr (.inr (b, a, a', r)) => .inr (.inr (⟨(embS h b.1.1, b.1.2), h b.2⟩, a, a', r))

lemma toLattice_embDir (h : Λ₂ ⊆ Λ₁) (ι : CubeDirection Λ₂ M) : (embDir h ι).toLattice = ι.toLattice := by
  rcases ι with ⟨x, a⟩ | ⟨p, r⟩ | ⟨b, a, a', r⟩ <;> rfl

lemma embDir_injective (h : Λ₂ ⊆ Λ₁) : Function.Injective (embDir (M := M) h) := by
  intro ι κ e
  have := congrArg CubeDirection.toLattice e
  rw [toLattice_embDir, toLattice_embDir] at this
  exact QD.Lib.toLattice_injective this

/-- The direction of `Λ₁` at an embedded direction, read on `Λ₂`, is the direction of the restricted walk. -/
lemma direction_embDir (h : Λ₂ ⊆ Λ₁) (S : Matrix Λ₁ Λ₁ ℝ) (ι : CubeDirection Λ₂ M) (p q : Λ₂ × Fin M) :
    direction S (embDir h ι) (embS h p.1, p.2) (embS h q.1, q.2) =
      direction (S.submatrix (embS h) (embS h)) ι p q := by
  have hinj := embS_injective h
  rcases ι with ⟨x, a⟩ | ⟨p', r⟩ | ⟨b, a, a', r⟩
  · simp only [embDir, direction, Prod.ext_iff, hinj.eq_iff, Matrix.submatrix_apply]
  · simp only [embDir, direction, hermPair, Prod.ext_iff, hinj.eq_iff, Matrix.submatrix_apply]
  · have hup : BondIndex.upper (⟨(embS h b.1.1, b.1.2), h b.2⟩ : BondIndex Λ₁) = embS h b.upper := rfl
    simp only [embDir, direction, hermPair, Prod.ext_iff, hinj.eq_iff, Matrix.submatrix_apply, hup]

/-- A direction depends on the walk only through its value at the root. -/
lemma direction_congr (S S' : Matrix Λ₂ Λ₂ ℝ) (ι : CubeDirection Λ₂ M) (p q : Λ₂ × Fin M)
    (hS : ∀ u v : Λ₂, (u = p.1 ∨ v = p.1) → S u v = S' u v)
    (hne : direction S ι p q ≠ 0 ∨ direction S' ι p q ≠ 0) : direction S ι p q = direction S' ι p q := by
  have hroot : match ι.root with
      | .inl x => S x x = S' x x
      | .inr b => S b.1.1 b.upper = S' b.1.1 b.upper := by
    have hsupp : match ι.root with
        | .inl x => p.1 = x ∧ q.1 = x
        | .inr b => (p.1 = b.1.1 ∧ q.1 = b.upper) ∨ (p.1 = b.upper ∧ q.1 = b.1.1) := by
      rcases hne with hne | hne
      · exact QD.Lib.MatrixNorms.direction_support S ι p q hne
      · exact QD.Lib.MatrixNorms.direction_support S' ι p q hne
    rcases ι with ⟨x, a⟩ | ⟨p', r⟩ | ⟨b, a, a', r⟩
    · exact hS x x (Or.inl hsupp.1.symm)
    · exact hS _ _ (Or.inl hsupp.1.symm)
    · rcases hsupp with hs | hs
      · exact hS _ _ (Or.inl hs.1.symm)
      · exact hS _ _ (Or.inr hs.1.symm)
  rcases ι with ⟨x, a⟩ | ⟨p', r⟩ | ⟨b, a, a', r⟩
  · simp only [CubeDirection.root] at hroot
    simp only [direction, hroot]
  · simp only [CubeDirection.root] at hroot
    simp only [direction, hroot]
  · simp only [CubeDirection.root] at hroot
    simp only [direction, hroot]

lemma hermitianBM_apply {Ω : Type*} (S : Matrix Λ₁ Λ₁ ℝ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω)
    (p q : Λ₁ × Fin M) :
    hermitianBM S W s ω p q = ∑ ι : CubeDirection Λ₁ M, ((W ι.toLattice s ω : ℝ) : ℂ) * direction S ι p q := by
  simp only [hermitianBM, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- **The rows of the Brownian motion.** At a site `x` whose neighbours in `Λ₁` lie in `Λ₂`, the entries of the Brownian
motion of `Λ₁` in the row of `x` are those of `Λ₂`, and vanish outside `Λ₂`. -/
lemma hermitianBM_row (h : Λ₂ ⊆ Λ₁) (c : Cond) {Ω : Type*} (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω)
    (x : Λ₂) (hnear : ∀ y ∈ Λ₁, supDist x.1 y ≤ 1 → y ∈ Λ₂) (y : Λ₁) (a b : Fin M) :
    (y.1 ∉ Λ₂ → hermitianBM (walkMatrix c Λ₁) W s ω (embS h x, a) (y, b) = 0) ∧
      ∀ hy : y.1 ∈ Λ₂, hermitianBM (walkMatrix c Λ₁) W s ω (embS h x, a) (y, b) =
        hermitianBM (walkMatrix c Λ₂) W s ω (x, a) (⟨y.1, hy⟩, b) := by
  set S₁ := walkMatrix c Λ₁
  -- a nonzero direction in the row of `x` has its root at sites of `Λ₂`
  have hroot : ∀ ι : CubeDirection Λ₁ M, direction S₁ ι (embS h x, a) (y, b) ≠ 0 →
      y.1 ∈ Λ₂ ∧ ∃ κ : CubeDirection Λ₂ M, embDir h κ = ι := by
    intro ι hι
    have hsupp := QD.Lib.MatrixNorms.direction_support S₁ ι (embS h x, a) (y, b) hι
    rcases ι with ⟨u, a'⟩ | ⟨⟨⟨u, a', b'⟩, hab⟩, r⟩ | ⟨⟨⟨u, i⟩, hu⟩, a', b', r⟩
    · simp only [CubeDirection.root] at hsupp
      have hu : u.1 ∈ Λ₂ := hsupp.1 ▸ x.2
      refine ⟨hsupp.2 ▸ hu, .inl (⟨u.1, hu⟩, a'), ?_⟩
      rfl
    · simp only [CubeDirection.root] at hsupp
      have hu : u.1 ∈ Λ₂ := hsupp.1 ▸ x.2
      refine ⟨hsupp.2 ▸ hu, .inr (.inl (⟨(⟨u.1, hu⟩, a', b'), hab⟩, r)), ?_⟩
      rfl
    · simp only [CubeDirection.root] at hsupp
      -- both endpoints of the bond are within one of `x`
      have hup : supDist u.1 (u.1 + coordVec i) ≤ 1 := by
        rw [supDist_comm]
        exact supDist_add_coordVec_le _ _
      have hmem : u.1 ∈ Λ₂ ∧ u.1 + coordVec i ∈ Λ₂ := by
        rcases hsupp with hs | hs
        · have h1 : u.1 = x.1 := (Subtype.mk.inj hs.1).symm
          exact ⟨h1 ▸ x.2, hnear _ hu (h1 ▸ hup)⟩
        · have h1 : u.1 + coordVec i = x.1 := (Subtype.mk.inj hs.1).symm
          exact ⟨hnear _ u.2 (by rw [← h1, supDist_comm]; exact hup), h1 ▸ x.2⟩
      have hy : y.1 ∈ Λ₂ := by
        rcases hsupp with hs | hs
        · rw [hs.2]
          exact hmem.2
        · rw [hs.2]
          exact hmem.1
      exact ⟨hy, .inr (.inr (⟨(⟨u.1, hmem.1⟩, i), hmem.2⟩, a', b', r)), rfl⟩
  constructor
  · intro hy
    rw [hermitianBM_apply]
    refine Finset.sum_eq_zero fun ι _ => ?_
    by_cases hι : direction S₁ ι (embS h x, a) (y, b) = 0
    · rw [hι, mul_zero]
    · exact absurd (hroot ι hι).1 hy
  · intro hy
    rw [hermitianBM_apply, hermitianBM_apply]
    have hS : ∀ u v : Λ₂, (u = x ∨ v = x) → walkMatrix c Λ₂ u v = S₁.submatrix (embS h) (embS h) u v := fun u v huv =>
      walkMatrix_near h c x hnear u v huv
    have key : ∀ κ : CubeDirection Λ₂ M, direction S₁ (embDir h κ) (embS h x, a) (y, b) =
        direction (S₁.submatrix (embS h) (embS h)) κ (x, a) (⟨y.1, hy⟩, b) := fun κ =>
      direction_embDir h S₁ κ (x, a) (⟨y.1, hy⟩, b)
    refine (Finset.sum_bij_ne_zero (fun κ _ _ => embDir h κ) (fun _ _ _ => Finset.mem_univ _)
      (fun κ₁ _ _ κ₂ _ _ e => embDir_injective h e) (fun ι _ hι => ?_) (fun κ _ hκ => ?_)).symm
    · have hι' : direction S₁ ι (embS h x, a) (y, b) ≠ 0 := right_ne_zero_of_mul hι
      obtain ⟨-, κ, rfl⟩ := hroot ι hι'
      refine ⟨κ, Finset.mem_univ _, ?_, rfl⟩
      rw [toLattice_embDir, key] at hι
      have hne : direction (S₁.submatrix (embS h) (embS h)) κ (x, a) (⟨y.1, hy⟩, b) ≠ 0 := right_ne_zero_of_mul hι
      rw [direction_congr _ _ κ _ _ hS (Or.inr hne)]
      exact hι
    · have hκ' : direction (walkMatrix c Λ₂) κ (x, a) (⟨y.1, hy⟩, b) ≠ 0 := right_ne_zero_of_mul hκ
      rw [toLattice_embDir, key, direction_congr _ _ κ _ _ hS (Or.inl hκ')]

end QD.Lib.M9FullCore
