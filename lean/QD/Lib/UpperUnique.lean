module

public import QD.Lib.Resolvent

/-!
# Library: uniqueness of the upper solution of the shifted resolvent (proof of Proposition 5.1)

The consequences of the Ward identity for one solution, the strict contraction of `τ Y S` for two solutions at `z` with
`Im z > 0`, and the resulting uniqueness of the upper solution.
-/

@[expose] public section

open scoped Matrix ComplexOrder ComplexConjugate Topology
open QD.Lib.Resolvent

namespace QD.Lib.UpperUnique

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

section Solutions

variable {H' : Matrix (σ × Fin M) (σ × Fin M) ℂ} {S : Matrix σ σ ℝ}

/-- The consequences of the Ward lemma used below, for one solution. -/
structure WardData (S : Matrix σ σ ℝ) (s η : ℝ) (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (g : σ → ℂ) : Prop where
  pos : ∀ x, 0 < (g x).im
  diag : ∀ x, 0 < blockSq G x x
  left : ∀ x, (g x).im = ∑ y, blockSq G x y * (η + (1 - s) * (S *ᵥ fun y => (g y).im) y)
  right : ∀ x, (g x).im = ∑ y, blockSq G y x * (η + (1 - s) * (S *ᵥ fun y => (g y).im) y)

omit [DecidableEq σ] in
/-- The strict inequality of the proof of Proposition 5.1 for two solutions at `z` with `Im z > 0`.
-/
lemma contraction_bound (hS : ∀ x y, 0 ≤ S x y) {s η : ℝ} (hs : s ≤ 1) (hη : 0 < η)
    {G G' : Matrix (σ × Fin M) (σ × Fin M) ℂ} {g g' : σ → ℂ} (h : WardData S s η G g) (h' : WardData S s η G' g') (x : σ) :
    (1 - s) * ∑ y, ‖twoRes G G' x y‖ * (S *ᵥ fun y => √((g y).im * (g' y).im)) y < √((g x).im * (g' x).im) := by
  set τ := 1 - s with hτdef
  have hτ : 0 ≤ τ := sub_nonneg.2 hs
  set a : σ → ℝ := fun y => (g y).im with ha
  set b : σ → ℝ := fun y => (g' y).im with hb
  set w : σ → ℝ := fun y => η + τ * (S *ᵥ a) y with hw
  set w' : σ → ℝ := fun y => η + τ * (S *ᵥ b) y with hw'
  have ha0 : ∀ y, 0 ≤ a y := fun y => (h.pos y).le
  have hb0 : ∀ y, 0 ≤ b y := fun y => (h'.pos y).le
  have hSa : ∀ y, 0 ≤ (S *ᵥ a) y := fun y => Finset.sum_nonneg fun z _ => mul_nonneg (hS y z) (ha0 z)
  have hSb : ∀ y, 0 ≤ (S *ᵥ b) y := fun y => Finset.sum_nonneg fun z _ => mul_nonneg (hS y z) (hb0 z)
  have hw0 : ∀ y, 0 < w y := fun y => add_pos_of_pos_of_nonneg hη (mul_nonneg hτ (hSa y))
  have hw'0 : ∀ y, 0 < w' y := fun y => add_pos_of_pos_of_nonneg hη (mul_nonneg hτ (hSb y))
  have hrow : ∀ y, τ * (S *ᵥ fun y => √(a y * b y)) y < √(w y) * √(w' y) := by
    intro y
    have h1 : (S *ᵥ fun y => √(a y * b y)) y ≤ √((S *ᵥ a) y) * √((S *ᵥ b) y) := by
      have := Real.sum_sqrt_mul_sqrt_le Finset.univ (f := fun z => S y z * a z) (g := fun z => S y z * b z)
        (fun z => mul_nonneg (hS y z) (ha0 z)) (fun z => mul_nonneg (hS y z) (hb0 z))
      refine le_trans (le_of_eq ?_) this
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Real.sqrt_mul (mul_nonneg (hS y z) (ha0 z)), mul_mul_mul_comm,
        Real.sqrt_mul (mul_nonneg (hS y z) (hS y z)), Real.sqrt_mul_self (hS y z)]
    have h2 : τ * (√((S *ᵥ a) y) * √((S *ᵥ b) y)) = √(τ * (S *ᵥ a) y) * √(τ * (S *ᵥ b) y) := by
      rw [Real.sqrt_mul hτ, Real.sqrt_mul hτ, mul_mul_mul_comm, Real.mul_self_sqrt hτ]
    refine (mul_le_mul_of_nonneg_left h1 hτ).trans_lt (h2 ▸ ?_)
    exact mul_lt_mul'' (Real.sqrt_lt_sqrt (mul_nonneg hτ (hSa y)) (lt_add_of_pos_left _ hη))
      (Real.sqrt_lt_sqrt (mul_nonneg hτ (hSb y)) (lt_add_of_pos_left _ hη)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  set P : σ → ℝ := fun y => blockSq G x y * w y with hP
  set Q : σ → ℝ := fun y => blockSq G' y x * w' y with hQ
  have hP0 : ∀ y, 0 ≤ P y := fun y => mul_nonneg (blockSq_nonneg _ _ _) (hw0 y).le
  have hQ0 : ∀ y, 0 ≤ Q y := fun y => mul_nonneg (blockSq_nonneg _ _ _) (hw'0 y).le
  have hPQ : ∀ y, √(P y) * √(Q y) = √(blockSq G x y) * √(blockSq G' y x) * (√(w y) * √(w' y)) := by
    intro y
    rw [hP, hQ, Real.sqrt_mul (blockSq_nonneg _ _ _), Real.sqrt_mul (blockSq_nonneg _ _ _), mul_mul_mul_comm]
  have hterm : ∀ y, ‖twoRes G G' x y‖ * (τ * (S *ᵥ fun y => √(a y * b y)) y) ≤ √(P y) * √(Q y) := by
    intro y
    rw [hPQ]
    exact mul_le_mul (norm_twoRes_le _ _ _ _) (hrow y).le
      (mul_nonneg hτ (Finset.sum_nonneg fun z _ => mul_nonneg (hS y z) (Real.sqrt_nonneg _)))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hstrict : ‖twoRes G G' x x‖ * (τ * (S *ᵥ fun y => √(a y * b y)) x) < √(P x) * √(Q x) := by
    rw [hPQ]
    have hpos : 0 < √(blockSq G x x) * √(blockSq G' x x) :=
      mul_pos (Real.sqrt_pos.2 (h.diag x)) (Real.sqrt_pos.2 (h'.diag x))
    refine (mul_le_mul_of_nonneg_right (norm_twoRes_le _ _ _ _)
      (mul_nonneg hτ (Finset.sum_nonneg fun z _ => mul_nonneg (hS x z) (Real.sqrt_nonneg _)))).trans_lt ?_
    exact mul_lt_mul_of_pos_left (hrow x) hpos
  have hsum : ∑ y, √(P y) * √(Q y) ≤ √(a x * b x) := by
    refine (Real.sum_sqrt_mul_sqrt_le Finset.univ hP0 hQ0).trans_eq ?_
    rw [Real.sqrt_mul (ha0 x)]
    exact congrArg₂ (fun u v => √u * √v) (h.left x).symm (h'.right x).symm
  rw [Finset.mul_sum]
  refine lt_of_lt_of_le ?_ hsum
  refine Finset.sum_lt_sum (fun y _ => ?_) ⟨x, Finset.mem_univ _, ?_⟩
  · rw [mul_left_comm]
    exact hterm y
  · rw [mul_left_comm]
    exact hstrict

/-- What the Ward lemma gives for every solution with `Im z + τ S Im g > 0`. -/
def WardFacts (H' : Matrix (σ × Fin M) (σ × Fin M) ℂ) (S : Matrix σ σ ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ z : ℂ, 0 ≤ z.im → ∀ g : σ → ℂ, SolvesShifted H' S t z g →
    (∀ x, 0 < z.im + (1 - t) * (S *ᵥ fun y => (g y).im) x) → WardData S t z.im (shiftedResolvent H' S t z g) g

omit [DecidableEq σ] in
lemma height_pos (hS : ∀ x y, 0 ≤ S x y) {t : ℝ} (ht : t ≤ 1) {z : ℂ} (hz : 0 < z.im) {g : σ → ℂ}
    (hg : ∀ x, 0 ≤ (g x).im) (x : σ) : 0 < z.im + (1 - t) * (S *ᵥ fun y => (g y).im) x :=
  add_pos_of_pos_of_nonneg hz (mul_nonneg (sub_nonneg.2 ht)
    (Finset.sum_nonneg fun y _ => mul_nonneg (hS x y) (hg y)))

lemma wardData_upper (hS : ∀ x y, 0 ≤ S x y) (wd : WardFacts H' S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ}
    (hz : 0 < z.im) {g : σ → ℂ} (hg : SolvesShifted H' S t z g) (him : ∀ x, 0 ≤ (g x).im) :
    WardData S t z.im (shiftedResolvent H' S t z g) g :=
  wd t ht0 ht1 z hz.le g hg (height_pos hS ht1 hz him)

/-- Uniqueness of the upper solution. -/
lemma upper_unique (hS : ∀ x y, 0 ≤ S x y) (wd : WardFacts H' S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ}
    (hz : 0 < z.im) {g g' : σ → ℂ} (hg : SolvesShifted H' S t z g) (him : ∀ x, 0 ≤ (g x).im)
    (hg' : SolvesShifted H' S t z g') (him' : ∀ x, 0 ≤ (g' x).im) : g = g' := by
  have h := wardData_upper hS wd ht0 ht1 hz hg him
  have h' := wardData_upper hS wd ht0 ht1 hz hg' him'
  exact sub_eq_zero.1 (eq_zero_of_contraction (τ := 1 - t) (sub_nonneg.2 ht1) hS _ _
    (fun x => Real.sqrt_pos.2 (mul_pos (h.pos x) (h'.pos x)))
    (contraction_bound hS ht1 hz h h') _ (sub_eq_twoRes t z hg hg'))

end Solutions

end QD.Lib.UpperUnique
