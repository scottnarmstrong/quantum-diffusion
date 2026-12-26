module

public import QD.Defs.M2.Directions
public import QD.Defs.M1.Walk
public import QD.Lib.MatrixNorms
public import QD.Lib.Lattice
public import QD.Proofs.M9Cells.Transfer

/-!
# The Hermitian Brownian motion of a subcube

proof of Lemma 14.5: "Complete the walk diagonal there and copy the Gaussian entries in `Ω⁺`." With the one family
`W` of lattice Brownian paths, the motion on a cube `Λa ⊆ Λ` has, at two orbitals of `Λa`, the entry of the motion on `Λ`, provided
the walk matrices agree at the two sites. The walk matrices agree at two sites of `Λa` all of whose neighbours in `Λ` lie in `Λa`.
-/

@[expose] public section

open Matrix
open scoped NNReal

namespace QD.M9Cells

variable {M : ℕ} {Λ Λa : Finset (Fin 3 → ℤ)} (hsub : Λa ⊆ Λ)

/-- The directions of `Λa` as directions of `Λ`. -/
def dirMap : CubeDirection Λa M → CubeDirection Λ M
  | .inl (x, a) => .inl (siteIncl hsub x, a)
  | .inr (.inl (p, r)) => .inr (.inl (⟨(siteIncl hsub p.1.1, p.1.2.1, p.1.2.2), p.2⟩, r))
  | .inr (.inr (b, a, a', r)) => .inr (.inr (⟨(siteIncl hsub b.1.1, b.1.2), hsub b.2⟩, a, a', r))

lemma toLattice_dirMap (ι : CubeDirection Λa M) : (dirMap hsub ι).toLattice = ι.toLattice := by
  rcases ι with ⟨x, a⟩ | ⟨p, r⟩ | ⟨b, a, a', r⟩ <;> rfl

lemma dirMap_injective : Function.Injective (dirMap (M := M) hsub) := by
  intro ι κ h
  have h' := congrArg CubeDirection.toLattice h
  rw [toLattice_dirMap, toLattice_dirMap] at h'
  exact QD.Lib.toLattice_injective h'

lemma incl_eq_iff {p q : Λa × Fin M} : incl hsub p = incl hsub q ↔ p = q :=
  (incl_injective hsub).eq_iff

lemma upper_dirMap (b : BondIndex Λa) :
    BondIndex.upper (⟨(siteIncl hsub b.1.1, b.1.2), hsub b.2⟩ : BondIndex Λ) = siteIncl hsub b.upper := rfl

lemma direction_dirMap (S : Matrix Λ Λ ℝ) (Sa : Matrix Λa Λa ℝ) (ι : CubeDirection Λa M) (p q : Λa × Fin M)
    (hS : ∀ x y : Λa, (x = p.1 ∨ x = q.1) → (y = p.1 ∨ y = q.1) → Sa x y = S (siteIncl hsub x) (siteIncl hsub y)) :
    direction S (dirMap hsub ι) (incl hsub p) (incl hsub q) = direction Sa ι p q := by
  have e : ∀ (u v : Λa × Fin M), incl hsub u = ((siteIncl hsub v.1, v.2) : Λ × Fin M) ↔ u = v :=
    fun u v => incl_eq_iff hsub (q := v)
  rcases ι with ⟨x, a⟩ | ⟨t, r⟩ | ⟨b, a, a', r⟩
  · simp only [dirMap, direction]
    simp only [e p (x, a), e q (x, a)]
    by_cases h : p = (x, a) ∧ q = (x, a)
    · have hv := hS x x (Or.inl (congrArg Prod.fst h.1).symm) (Or.inl (congrArg Prod.fst h.1).symm)
      simp only [h, and_self, ite_true, hv]
    · simp only [h, ite_false]
  · simp only [dirMap, direction, hermPair]
    simp only [e p (t.1.1, t.1.2.1), e q (t.1.1, t.1.2.2), e p (t.1.1, t.1.2.2), e q (t.1.1, t.1.2.1)]
    by_cases h1 : p = (t.1.1, t.1.2.1) ∧ q = (t.1.1, t.1.2.2)
    · have hv := hS t.1.1 t.1.1 (Or.inl (congrArg Prod.fst h1.1).symm) (Or.inl (congrArg Prod.fst h1.1).symm)
      rw [hv]
    · by_cases h2 : p = (t.1.1, t.1.2.2) ∧ q = (t.1.1, t.1.2.1)
      · have hv := hS t.1.1 t.1.1 (Or.inl (congrArg Prod.fst h2.1).symm) (Or.inl (congrArg Prod.fst h2.1).symm)
        rw [hv]
      · simp only [h1, h2, ite_false]
  · simp only [dirMap, direction, hermPair, upper_dirMap]
    simp only [e p (b.1.1, a), e q (b.upper, a'), e p (b.upper, a'), e q (b.1.1, a)]
    by_cases h1 : p = (b.1.1, a) ∧ q = (b.upper, a')
    · have hv := hS b.1.1 b.upper (Or.inl (congrArg Prod.fst h1.1).symm) (Or.inr (congrArg Prod.fst h1.2).symm)
      rw [hv]
    · by_cases h2 : p = (b.upper, a') ∧ q = (b.1.1, a)
      · have hv := hS b.1.1 b.upper (Or.inr (congrArg Prod.fst h2.2).symm) (Or.inl (congrArg Prod.fst h2.1).symm)
        rw [hv]
      · simp only [h1, h2, ite_false]

lemma direction_eq_zero (S : Matrix Λ Λ ℝ) (κ : CubeDirection Λ M) (hκ : ∀ ι, dirMap hsub ι ≠ κ) (p q : Λa × Fin M) :
    direction S κ (incl hsub p) (incl hsub q) = 0 := by
  by_contra h
  have hs := QD.Lib.MatrixNorms.direction_support S κ _ _ h
  rcases κ with ⟨x, a⟩ | ⟨s, r⟩ | ⟨b, a, a', r⟩
  · obtain ⟨h1, -⟩ := hs
    refine hκ (.inl (p.1, a)) ?_
    simp only [dirMap]
    rw [← h1]
    rfl
  · obtain ⟨h1, -⟩ := hs
    refine hκ (.inr (.inl (⟨(p.1, s.1.2.1, s.1.2.2), s.2⟩, r))) ?_
    simp only [dirMap]
    have : siteIncl hsub p.1 = s.1.1 := h1
    rw [this]
  · have hl : b.1.1.1 ∈ Λa ∧ b.1.1.1 + coordVec b.1.2 ∈ Λa := by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨?_, ?_⟩
        · rw [← congrArg Subtype.val h1]
          exact p.1.2
        · have := congrArg Subtype.val h2
          simp only [BondIndex.upper] at this
          rw [← this]
          exact q.1.2
      · refine ⟨?_, ?_⟩
        · rw [← congrArg Subtype.val h2]
          exact q.1.2
        · have := congrArg Subtype.val h1
          simp only [BondIndex.upper] at this
          rw [← this]
          exact p.1.2
    refine hκ (.inr (.inr (⟨(⟨b.1.1.1, hl.1⟩, b.1.2), hl.2⟩, a, a', r))) ?_
    rfl

/-- The motion on `Λa` at two orbitals equals the motion on `Λ`, when the walk matrices agree at the two sites. -/
lemma hermitianBM_incl {Ω : Type*} (S : Matrix Λ Λ ℝ) (Sa : Matrix Λa Λa ℝ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) (p q : Λa × Fin M)
    (hS : ∀ x y : Λa, (x = p.1 ∨ x = q.1) → (y = p.1 ∨ y = q.1) → Sa x y = S (siteIncl hsub x) (siteIncl hsub y)) :
    hermitianBM Sa W s ω p q = hermitianBM S W s ω (incl hsub p) (incl hsub q) := by
  unfold hermitianBM
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine (Fintype.sum_of_injective (dirMap hsub) (dirMap_injective hsub)
    (fun ι => ((W ι.toLattice s ω : ℝ) : ℂ) * direction Sa ι p q)
    (fun κ => ((W κ.toLattice s ω : ℝ) : ℂ) * direction S κ (incl hsub p) (incl hsub q)) (fun κ hκ => ?_) fun ι => ?_)
  · have hκ' : ∀ ι, dirMap hsub ι ≠ κ := fun ι h => hκ ⟨ι, h⟩
    rw [direction_eq_zero hsub S κ hκ' p q, mul_zero]
  · rw [toLattice_dirMap, direction_dirMap hsub S Sa ι p q hS]

/-- The walk matrices agree at two sites of `Λa` all of whose neighbours in `Λ` lie in `Λa`. -/
lemma walkMatrix_incl (c : Cond) (x y : Λa)
    (hx : ∀ y' ∈ Λ, (∃ j, y' = x.1 + coordVec j ∨ x.1 = y' + coordVec j) → y' ∈ Λa) :
    walkMatrix c Λa x y = walkMatrix c Λ (siteIncl hsub x) (siteIncl hsub y) := by
  unfold walkMatrix
  have e : (x = y) ↔ (siteIncl hsub x = siteIncl hsub y) :=
    ⟨fun h => by rw [h], fun h => Subtype.ext (by
      have := congrArg Subtype.val h
      exact this)⟩
  simp only [e]
  split_ifs
  · congr 1
    refine Finset.sum_subset (Finset.erase_subset_erase _ hsub) fun y' hy' hn => ?_
    have hy'Λ := (Finset.mem_erase.1 hy').2
    have hna : y' ∉ Λa := fun h => hn (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hy').1, h⟩)
    unfold Cond.bond
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : ¬ y' = x.1 + coordVec j := fun h => hna (hx y' hy'Λ ⟨j, Or.inl h⟩)
    have h2 : ¬ x.1 = y' + coordVec j := fun h => hna (hx y' hy'Λ ⟨j, Or.inr h⟩)
    simp only [h1, h2, ite_false, add_zero]
  · rfl

end QD.M9Cells
