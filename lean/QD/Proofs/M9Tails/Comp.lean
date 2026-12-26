module

public import QD.Lib.Walk
public import QD.Lib.SupDist
public import QD.Lib.TailsBasics
public import QD.Defs.M9.Replacement

/-!
# Lemma 14.18: the components of the support

"Join support points at distance at most `J^{1/2}`. The components have diameter at most `|𝒜| J^{1/2}`." For a set `A` of sites
and a step `ρ` we join two sites of `A` at distance at most `ρ` (`Joined`, the reflexive transitive closure). A component has
diameter below `|A| ρ`: some radial shell `[kρ, (k+1)ρ)` around `x`, `1 ≤ k ≤ |A|`, contains no point of `A`, and a chain from
`x` cannot cross it.

A matrix is block diagonal in a labelling `κ` of the sites if it commutes with the projections onto the fibres of `κ`
(`BlockDiag`); then its blocks between sites of different labels vanish, and block diagonal matrices are closed under sums,
products and inverses ("a matrix `Ψ₀` diagonal in the components").
-/

@[expose] public section

open Finset
open scoped Matrix

namespace QD.M9Tails

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Block diagonal matrices -/

section BlockDiag

variable {ι : Type*} [DecidableEq ι]

/-- The projection onto the fibres of the sites with label `c`. -/
def labelProj (κ : Λ → ι) (c : ι) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  orbDiag fun x => if κ x = c then 1 else 0

/-- `Z` commutes with every projection `labelProj κ c`. -/
def BlockDiag (κ : Λ → ι) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ c, labelProj κ c * Z = Z * labelProj κ c

variable {κ : Λ → ι} {Z Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

lemma labelProj_mul_apply (c : ι) (p q : Λ × Fin M) :
    (labelProj (M := M) κ c * Z) p q = (if κ p.1 = c then 1 else 0) * Z p q := by
  simp [labelProj, orbDiag, Matrix.diagonal_mul]

lemma mul_labelProj_apply (c : ι) (p q : Λ × Fin M) :
    (Z * labelProj (M := M) κ c) p q = Z p q * (if κ q.1 = c then 1 else 0) := by
  simp [labelProj, orbDiag, Matrix.mul_diagonal]

/-- Block diagonal matrices vanish between different labels. -/
lemma BlockDiag.apply_eq_zero (h : BlockDiag κ Z) {p q : Λ × Fin M} (hpq : κ p.1 ≠ κ q.1) : Z p q = 0 := by
  have := congrFun (congrFun (h (κ p.1)) p) q
  rw [labelProj_mul_apply, mul_labelProj_apply] at this
  have h2 : κ q.1 ≠ κ p.1 := Ne.symm hpq
  simpa [h2] using this

lemma BlockDiag.block_eq_zero (h : BlockDiag κ Z) {x y : Λ} (hxy : κ x ≠ κ y) : block Z x y = 0 := by
  ext a b
  exact h.apply_eq_zero hxy

/-- A matrix vanishing between different labels is block diagonal. -/
lemma blockDiag_of_apply (h : ∀ p q : Λ × Fin M, κ p.1 ≠ κ q.1 → Z p q = 0) : BlockDiag κ Z := fun c => by
  ext p q
  rw [labelProj_mul_apply, mul_labelProj_apply]
  by_cases hpq : κ p.1 = κ q.1
  · rw [hpq, mul_comm]
  · rw [h p q hpq]
    simp

lemma blockDiag_of_block (h : ∀ x y : Λ, κ x ≠ κ y → block Z x y = 0) : BlockDiag κ Z :=
  blockDiag_of_apply fun p q hpq => by
    simpa [block] using congrFun (congrFun (h p.1 q.1 hpq) p.2) q.2

lemma blockDiag_one : BlockDiag κ (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := fun c => by
  rw [Matrix.one_mul, Matrix.mul_one]

lemma BlockDiag.add (hZ : BlockDiag κ Z) (hY : BlockDiag κ Y) : BlockDiag κ (Z + Y) := fun c => by
  rw [Matrix.mul_add, Matrix.add_mul, hZ c, hY c]

lemma BlockDiag.mul (hZ : BlockDiag κ Z) (hY : BlockDiag κ Y) : BlockDiag κ (Z * Y) := fun c => by
  rw [← Matrix.mul_assoc, hZ c, Matrix.mul_assoc, hY c, Matrix.mul_assoc]

lemma BlockDiag.inv (hZ : BlockDiag κ Z) : BlockDiag κ Z⁻¹ := fun c => by
  by_cases hu : IsUnit Z.det
  · have h1 := Matrix.nonsing_inv_mul Z hu
    have h2 := Matrix.mul_nonsing_inv Z hu
    calc labelProj κ c * Z⁻¹ = Z⁻¹ * Z * labelProj κ c * Z⁻¹ := by rw [h1, Matrix.one_mul]
      _ = Z⁻¹ * (labelProj κ c * Z) * Z⁻¹ := by rw [hZ c]; simp only [Matrix.mul_assoc]
      _ = Z⁻¹ * labelProj κ c * (Z * Z⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Z⁻¹ * labelProj κ c := by rw [h2, Matrix.mul_one]
  · rw [Matrix.nonsing_inv_apply_not_isUnit Z hu, Matrix.mul_zero, Matrix.zero_mul]

/-- The part of `Z` between sites of the same label. -/
def labelMask (κ : Λ → ι) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  Matrix.of fun p q => if κ p.1 = κ q.1 then Z p q else 0

lemma blockDiag_labelMask : BlockDiag κ (labelMask κ Z) :=
  blockDiag_of_apply fun p q hpq => by simp [labelMask, hpq]

lemma block_labelMask (x y : Λ) : block (labelMask κ Z) x y = if κ x = κ y then block Z x y else 0 := by
  ext a b
  by_cases h : κ x = κ y <;> simp [block, labelMask, h]

end BlockDiag

/-! ### Components -/

/-- One step: two sites of `A` at distance at most `ρ`. -/
def JoinStep (A : Finset (Fin 3 → ℤ)) (ρ : ℕ) (x y : Λ) : Prop :=
  x.1 ∈ A ∧ y.1 ∈ A ∧ supDist x.1 y.1 ≤ ρ

/-- The sites are joined by a chain of steps (the same component, or the same site). -/
def Joined (A : Finset (Fin 3 → ℤ)) (ρ : ℕ) : Λ → Λ → Prop :=
  Relation.ReflTransGen (JoinStep A ρ)

variable {A : Finset (Fin 3 → ℤ)} {ρ : ℕ}

lemma joinStep_symm {x y : Λ} (h : JoinStep A ρ x y) : JoinStep A ρ y x :=
  ⟨h.2.1, h.1, by rw [QD.Lib.SupDist.supDist_comm]; exact h.2.2⟩

lemma joined_symm {x y : Λ} (h : Joined A ρ x y) : Joined A ρ y x :=
  by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih => exact Relation.ReflTransGen.head (joinStep_symm hst) ih

lemma joined_trans {x y z : Λ} (h₁ : Joined A ρ x y) (h₂ : Joined A ρ y z) : Joined A ρ x z :=
  Relation.ReflTransGen.trans h₁ h₂

/-- A chain from a site outside `A` stays there. -/
lemma eq_of_joined_of_notMem {x y : Λ} (h : Joined A ρ x y) (hx : x.1 ∉ A) : y = x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hst _ _ => exact absurd hst.1 hx

/-- **The diameter of a component** is below `|A| ρ`. -/
lemma supDist_lt_of_joined (hρ : 1 ≤ ρ) {x y : Λ} (h : Joined A ρ x y) (hxy : x ≠ y) :
    supDist x.1 y.1 < A.card * ρ := by
  have hx : x.1 ∈ A := by
    by_contra hx
    exact hxy (eq_of_joined_of_notMem h hx).symm
  set N := A.card
  set f : (Fin 3 → ℤ) → ℕ := fun a => supDist x.1 a / ρ
  have hfx : f x.1 = 0 := by simp [f, QD.Lib.Walk.supDist_self]
  have hcard : ((A.erase x.1).image f).card < (Icc 1 N).card := by
    rw [Nat.card_Icc]
    have := card_image_le (s := A.erase x.1) (f := f)
    rw [card_erase_of_mem hx] at this
    have hN : 1 ≤ N := card_pos.2 ⟨x.1, hx⟩
    omega
  obtain ⟨k, hk, hkS⟩ := exists_mem_notMem_of_card_lt_card hcard
  rw [mem_Icc] at hk
  have hfk : ∀ a ∈ A, f a ≠ k := by
    intro a ha hak
    by_cases hax : a = x.1
    · rw [hax, hfx] at hak
      omega
    · exact hkS (mem_image.2 ⟨a, mem_erase.2 ⟨hax, ha⟩, hak⟩)
  have hinv : ∀ z : Λ, Joined A ρ x z → supDist x.1 z.1 < k * ρ := by
    intro z hz
    induction hz with
    | refl =>
      rw [QD.Lib.Walk.supDist_self]
      exact Nat.mul_pos (by omega) (by omega)
    | @tail u w _ hst ih =>
      have h1 := QD.Lib.Walk.supDist_triangle x.1 u.1 w.1
      have h2 : supDist x.1 w.1 < (k + 1) * ρ := by
        have := hst.2.2
        rw [add_mul, one_mul]
        omega
      have h3 : f w.1 ≤ k := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < ρ)).2 h2
        simp only [f]
        omega
      have h4 : f w.1 < k := lt_of_le_of_ne h3 (hfk w.1 hst.2.1)
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < ρ)).1 h4
  calc supDist x.1 y.1 < k * ρ := hinv y h
    _ ≤ N * ρ := Nat.mul_le_mul_right ρ hk.2

open Classical in
/-- The label of a site: its component. -/
noncomputable def compLabel (A : Finset (Fin 3 → ℤ)) (ρ : ℕ) (x : Λ) : Finset Λ :=
  univ.filter fun y => Joined A ρ x y

lemma compLabel_eq_iff {x y : Λ} : compLabel A ρ x = compLabel A ρ y ↔ Joined A ρ x y := by
  constructor
  · intro h
    have : y ∈ compLabel A ρ y := by
      simp only [compLabel, mem_filter, mem_univ, true_and]
      exact Relation.ReflTransGen.refl
    rw [← h] at this
    simpa [compLabel] using this
  · intro h
    ext z
    simp only [compLabel, mem_filter, mem_univ, true_and]
    exact ⟨fun hz => joined_trans (joined_symm h) hz, fun hz => joined_trans h hz⟩

/-- A range-one matrix supported on `A` (`ρ ≥ 1`) is block diagonal in the components. -/
lemma blockDiag_compLabel_of_rangeOne (hρ : 1 ≤ ρ) {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hV : IsRangeOne V)
    (hVA : ∀ x y : Λ, block V x y ≠ 0 → x.1 ∈ A ∧ y.1 ∈ A) : BlockDiag (compLabel A ρ) V := by
  refine blockDiag_of_block fun x y hxy => ?_
  by_contra hne
  apply hxy
  rw [compLabel_eq_iff]
  by_cases he : x = y
  · rw [he]
    exact Relation.ReflTransGen.refl
  have hb : IsNNBond x.1 y.1 := by
    by_contra hb
    exact hne (hV x y he hb)
  exact Relation.ReflTransGen.single
    ⟨(hVA x y hne).1, (hVA x y hne).2, (QD.Lib.TailsBasics.supDist_le_one_of_isNNBond hb).trans hρ⟩

end QD.M9Tails
