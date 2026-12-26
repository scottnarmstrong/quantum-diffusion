module

public import QD.Lib.M9FullCore.Coupling
public import QD.Lib.M9FullCore.Geometry

/-!
# Lemma 14.20: the region of agreement of a subcube

"Lemma 6.17 applies with the subcube sites at distance at least two from every
artificial face, since both sets of rows agree there." We take for `𝒜` the sites of the subcube all of whose neighbours in the
cube lie in the subcube: there the rows of `hermitianBM` and of the walk matrix agree (`QD.Lib.M9FullCore.hermitianBM_row`). Near the
centre of an inward subcube every site of the cube within a given distance belongs to `𝒜`.
-/

@[expose] public section

namespace QD.Lib.M9FullCore

/-- The sites of `Λ₂` all of whose neighbours in `Λ₁` lie in `Λ₂`. -/
noncomputable def agreeSites (Λ₁ Λ₂ : Finset (Fin 3 → ℤ)) : Finset (Fin 3 → ℤ) :=
  open Classical in Λ₂.filter fun y => ∀ w ∈ Λ₁, supDist y w ≤ 1 → w ∈ Λ₂

lemma agreeSites_subset (Λ₁ Λ₂ : Finset (Fin 3 → ℤ)) : agreeSites Λ₁ Λ₂ ⊆ Λ₂ := fun _ hy => by
  unfold agreeSites at hy
  exact (Finset.mem_filter.1 hy).1

lemma near_of_mem_agreeSites {Λ₁ Λ₂ : Finset (Fin 3 → ℤ)} {y : Fin 3 → ℤ} (hy : y ∈ agreeSites Λ₁ Λ₂) :
    ∀ w ∈ Λ₁, supDist y w ≤ 1 → w ∈ Λ₂ := by
  unfold agreeSites at hy
  exact (Finset.mem_filter.1 hy).2

/-- **The rows agree on `𝒜`**, in the form of the hypothesis of Lemma 6.17. -/
lemma rows_agree {Λ₁ Λ₂ : Finset (Fin 3 → ℤ)} (h : Λ₂ ⊆ Λ₁) (c : Cond) {M : ℕ} {Ω : Type*}
    (W : LatticeDirection M → NNReal → Ω → ℝ) (s : NNReal) (ω : Ω) (x : Λ₂) (hx : x.1 ∈ agreeSites Λ₁ Λ₂) (y : Λ₁) :
    (y.1 ∉ Λ₂ → block (hermitianBM (walkMatrix c Λ₁) W s ω) ⟨x.1, h x.2⟩ y = 0 ∧
        walkMatrix c Λ₁ ⟨x.1, h x.2⟩ y = 0) ∧
      ∀ hy : y.1 ∈ Λ₂, block (hermitianBM (walkMatrix c Λ₁) W s ω) ⟨x.1, h x.2⟩ y =
          block (hermitianBM (walkMatrix c Λ₂) W s ω) x ⟨y.1, hy⟩ ∧
        walkMatrix c Λ₁ ⟨x.1, h x.2⟩ y = walkMatrix c Λ₂ x ⟨y.1, hy⟩ := by
  have hnear := near_of_mem_agreeSites hx
  have hW := walkMatrix_row h c x hnear y
  refine ⟨fun hy => ⟨?_, hW.1 hy⟩, fun hy => ⟨?_, hW.2 hy⟩⟩
  · funext a b
    exact (hermitianBM_row h c W s ω x hnear y a b).1 hy
  · funext a b
    exact (hermitianBM_row h c W s ω x hnear y a b).2 hy

/-- **Sites near the centre are far from the complement of `𝒜`.** -/
lemma far_from_agree {a₀ x : Fin 3 → ℤ} {n m : ℕ} {y : Fin 3 → ℤ} {ρ D : ℝ}
    (hy : (supDist y x : ℝ) ≤ ρ) (hD : D + ρ + 2 ≤ (((m + 1) / 2 : ℕ) : ℝ)) :
    ∀ w ∈ cube a₀ n, w ∉ agreeSites (cube a₀ n) (inwardSubcube a₀ n x m) → D ≤ supDist y w := by
  classical
  intro w hw hwA
  by_contra hlt
  push Not at hlt
  have hwx : (supDist w x : ℝ) ≤ D + ρ := by
    have := QD.Lib.Walk.supDist_triangle w y x
    rw [QD.Lib.SupDist.supDist_comm w y] at this
    have : (supDist w x : ℝ) ≤ supDist y w + supDist y x := by exact_mod_cast this
    linarith
  have hmem : ∀ u ∈ cube a₀ n, (supDist u x : ℝ) ≤ D + ρ + 1 → u ∈ inwardSubcube a₀ n x m := by
    intro u hu hux
    refine mem_inwardSubcube_of_near hu ?_
    have : ((supDist u x + 1 : ℕ) : ℝ) ≤ (((m + 1) / 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  unfold agreeSites at hwA
  refine hwA (Finset.mem_filter.2 ⟨hmem w hw (by linarith), fun u hu hwu => hmem u hu ?_⟩)
  have := QD.Lib.Walk.supDist_triangle u w x
  rw [QD.Lib.SupDist.supDist_comm u w] at this
  have : (supDist u x : ℝ) ≤ supDist w u + supDist w x := by exact_mod_cast this
  have h1 : (supDist w u : ℝ) ≤ 1 := by exact_mod_cast hwu
  linarith

end QD.Lib.M9FullCore
