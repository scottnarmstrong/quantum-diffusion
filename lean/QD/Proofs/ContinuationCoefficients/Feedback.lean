module

public import QD.Proofs.ContinuationCoefficients.Noise

/-!
# Lemma 11.4: the feedback bound (11.14)

proof of Lemma 11.4.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.ContinuationCoefficients

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The root `b` is the site `y` or a bond with an end at `y`. -/
def Touches (y : Λ) : Root Λ → Prop
  | .inl x => x = y
  | .inr β => β.1.1 = y ∨ β.upper = y

open scoped Classical in
/-- The roots at `y`. -/
noncomputable def rootsAt (y : Λ) : Finset (Root Λ) :=
  Finset.univ.filter (Touches y)

lemma mem_rootsAt {y : Λ} {b : Root Λ} : b ∈ rootsAt y ↔ Touches y b := by
  classical
  simp [rootsAt]

lemma rootMatrix_nonneg' {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (b : Root Λ) (x y : Λ) :
    0 ≤ rootMatrix S b x y := by
  cases b <;> simp only [rootMatrix] <;> split_ifs <;> first | exact hS _ _ | exact le_rfl

/-- The part of `S` on the roots at `y` lives on the row and the column of `y`. -/
lemma sum_rootsAt_le {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hsum : ∑ b : Root Λ, rootMatrix S b = S)
    (y₀ y z : Λ) :
    ∑ b ∈ rootsAt y₀, rootMatrix S b y z ≤ (if y = y₀ then S y z else 0) + (if z = y₀ then S y z else 0) := by
  have h1 : ∑ b ∈ rootsAt y₀, rootMatrix S b y z ≤ S y z := by
    have e : ∑ b : Root Λ, rootMatrix S b y z = S y z := by
      conv_rhs => rw [← hsum]
      rw [Matrix.sum_apply]
    exact e ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => rootMatrix_nonneg' hS b y z
  by_cases hy : y = y₀
  · have : 0 ≤ if z = y₀ then S y z else 0 := by split_ifs <;> simp [hS]
    rw [ite_eq_left hy]
    linarith
  by_cases hz : z = y₀
  · rw [ite_eq_right hy, ite_eq_left hz, zero_add]
    exact h1
  rw [ite_eq_right hy, ite_eq_right hz, add_zero]
  refine le_of_eq (Finset.sum_eq_zero fun b hb => ?_)
  rw [mem_rootsAt] at hb
  cases b with
  | inl x =>
    change x = y₀ at hb
    simp only [rootMatrix]
    exact ite_eq_right fun h => hy (h.1.trans hb)
  | inr β =>
    change β.1.1 = y₀ ∨ β.upper = y₀ at hb
    simp only [rootMatrix]
    refine ite_eq_right ?_
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rcases hb with h | h
    · exact hy (h1.trans h)
    · exact hz (h2.trans h)
    · exact hz (h2.trans h)
    · exact hy (h1.trans h)

/-- A root touches at most two sites. -/
lemma sum_rootsAt_sum_le (b : Root Λ) {c : ℝ} (hc : 0 ≤ c) (I : Finset Λ) (hI : ∀ y ∈ I, Touches y b) :
    ∑ _y ∈ I, c ≤ 2 * c := by
  have hcard : I.card ≤ 2 := by
    cases b with
    | inl x =>
      have : I ⊆ {x} := fun y hy => by
        have := hI y hy
        change x = y at this
        simp [this]
      exact (Finset.card_le_card this).trans (by simp)
    | inr β =>
      have : I ⊆ {β.1.1, β.upper} := fun y hy => by
        have := hI y hy
        change β.1.1 = y ∨ β.upper = y at this
        rcases this with h | h <;> simp [h]
      exact (Finset.card_le_card this).trans Finset.card_le_two
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc

/-- A nonzero entry `V_ι(p, q)` has the site of `q` at the root of `ι`. -/
lemma touches_of_direction_ne_zero {S : Matrix Λ Λ ℝ} (ι : CubeDirection Λ M) (p q : Λ × Fin M)
    (h : direction S ι p q ≠ 0) : Touches q.1 ι.root := by
  have := QD.Lib.MatrixNorms.direction_support S ι p q h
  revert this
  cases ι.root with
  | inl x => exact fun h => h.2.symm
  | inr β =>
    rintro (⟨-, h⟩ | ⟨-, h⟩)
    · exact Or.inr h.symm
    · exact Or.inl h.symm

/-- The trace `⟨G V_ι G⟩ₓ`. -/
noncomputable def uvec (S : Matrix Λ Λ ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ι : CubeDirection Λ M) (x : Λ) : ℂ :=
  siteTrace (G * direction S ι * G) x

namespace Bulk

variable {S : Matrix Λ Λ ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s R h υ : ℝ} (D : Bulk S G s R h υ)

include D

open scoped Classical in
lemma sum_uvec_le (𝒜 : Finset (Root Λ)) (x : Λ) :
    ∑ ι : CubeDirection Λ M with ι.root ∈ 𝒜, ‖uvec S G ι x‖ ^ 2 ≤
      ((M : ℝ)⁻¹) ^ 3 * ∑ y, ∑ z, (∑ b ∈ 𝒜, rootMatrix S b y z) * (blk G z x * blk G x y) := by
  set Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun q p => (M : ℂ)⁻¹ * ∑ a, G q (x, a) * G (x, a) p with hZ
  have hu : ∀ ι : CubeDirection Λ M, uvec S G ι x = ∑ p, ∑ q, direction S ι p q * Z q p := by
    intro ι
    unfold uvec siteTrace
    simp only [hZ, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => by ring
  simp only [hu]
  rw [sum_norm_sq_contraction D.Snonneg D.Ssymm 𝒜 Z]
  have hZle : ∀ q p : Λ × Fin M, ‖Z q p‖ ^ 2 ≤
      ((M : ℝ)⁻¹) ^ 2 * ((∑ a, ‖G q (x, a)‖ ^ 2) * ∑ a, ‖G (x, a) p‖ ^ 2) := by
    intro q p
    rw [hZ]
    dsimp only
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h1 : ‖∑ a, G q (x, a) * G (x, a) p‖ ≤ ∑ a, ‖G q (x, a)‖ * ‖G (x, a) p‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_mul _ _).le)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  set ρ : Λ → Λ → ℝ := fun y z => ∑ b ∈ 𝒜, rootMatrix S b y z with hρ
  have hρ0 : ∀ y z, 0 ≤ ρ y z := fun y z => Finset.sum_nonneg fun b _ => rootMatrix_nonneg' D.Snonneg b y z
  have hcol : ∀ z, ∑ j : Fin M, ∑ a, ‖G (z, j) (x, a)‖ ^ 2 = blk G z x := fun z => by
    unfold blk
    rw [Finset.sum_comm]
  have hrow : ∀ y, ∑ i : Fin M, ∑ a, ‖G (x, a) (y, i)‖ ^ 2 = blk G x y := fun y => by
    unfold blk
    rw [Finset.sum_comm]
  have step : ∑ p : Λ × Fin M, ∑ q : Λ × Fin M, ρ p.1 q.1 / M * ‖Z q p‖ ^ 2 ≤
      ∑ p : Λ × Fin M, ∑ q : Λ × Fin M, ρ p.1 q.1 / M *
        (((M : ℝ)⁻¹) ^ 2 * ((∑ a, ‖G q (x, a)‖ ^ 2) * ∑ a, ‖G (x, a) p‖ ^ 2)) :=
    Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
      mul_le_mul_of_nonneg_left (hZle q p) (div_nonneg (hρ0 _ _) (Nat.cast_nonneg _))
  refine step.trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [show ∑ b ∈ 𝒜, rootMatrix S b y z = ρ y z from rfl, ← hcol z, ← hrow y, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- Fixed site, all directions. -/
lemma sum_uvec_site_le (hsum : ∑ b : Root Λ, rootMatrix S b = S) (x : Λ) :
    ∑ ι : CubeDirection Λ M, ‖uvec S G ι x‖ ^ 2 ≤ M * υ ^ 2 * h ^ 2 := by
  classical
  have h1 := D.sum_uvec_le Finset.univ x
  simp only [Finset.mem_univ, Finset.filter_true] at h1
  have hS : ∀ y z, ∑ b : Root Λ, rootMatrix S b y z = S y z := fun y z => by
    conv_rhs => rw [← hsum]
    rw [Matrix.sum_apply]
  simp only [hS] at h1
  refine h1.trans ?_
  have h2 : ∑ y, ∑ z, S y z * (blk G z x * blk G x y) ≤ (M : ℝ) ^ 4 * υ ^ 2 * h ^ 2 := by
    have h3 : ∑ y, ∑ z, S y z * (blk G z x * blk G x y) ≤
        ∑ y, ∑ z, (S y z * blk G z x ^ 2 / 2 + S y z * blk G x y ^ 2 / 2) := by
      refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
      have := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (blk G z x) (blk G x y)) (D.Snonneg y z)
      linarith
    have h4 : ∑ y, ∑ z, S y z * blk G z x ^ 2 = ∑ z, blk G z x ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_mul]
      have : ∑ y, S y z = 1 := by
        rw [← D.Srow z]
        exact Finset.sum_congr rfl fun y _ => D.Ssymm _ _
      rw [this, one_mul]
    have h5 : ∑ y, ∑ z, S y z * blk G x y ^ 2 = ∑ y, blk G x y ^ 2 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_mul, D.Srow, one_mul]
    refine h3.trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.sum_div]
    rw [h4, h5]
    have := D.sum_blk_sq_col x
    have := D.sum_blk_sq_row x
    linarith
  refine (mul_le_mul_of_nonneg_left h2 (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)).trans (le_of_eq ?_)
  have := D.M0.ne'
  field_simp

/-- The directions at one root site, all sites. -/
lemma sum_uvec_root_le (hsum : ∑ b : Root Λ, rootMatrix S b = S) (y₀ : Λ) [DecidablePred fun ι : CubeDirection Λ M =>
      ι.root ∈ rootsAt y₀] :
    ∑ ι : CubeDirection Λ M with ι.root ∈ rootsAt y₀, ∑ x, ‖uvec S G ι x‖ ^ 2 ≤ 2 * (M * υ ^ 2 * h ^ 2) := by
  classical
  rw [Finset.sum_comm]
  have h1 : ∀ x, ∑ ι : CubeDirection Λ M with ι.root ∈ rootsAt y₀, ‖uvec S G ι x‖ ^ 2 ≤
      ((M : ℝ)⁻¹) ^ 3 * ((∑ z, S y₀ z * (blk G z x * blk G x y₀)) + ∑ y, S y y₀ * (blk G y₀ x * blk G x y)) := by
    intro x
    refine le_trans (le_of_eq (Finset.sum_congr (by ext; simp) fun _ _ => rfl))
      ((D.sum_uvec_le (rootsAt y₀) x).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
    have h2 : ∑ y, ∑ z, (∑ b ∈ rootsAt y₀, rootMatrix S b y z) * (blk G z x * blk G x y) ≤
        ∑ y, ∑ z, ((if y = y₀ then S y z else 0) + (if z = y₀ then S y z else 0)) * (blk G z x * blk G x y) :=
      Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_right (sum_rootsAt_le D.Snonneg hsum y₀ y z)
          (mul_nonneg (blk_nonneg _ _ _) (blk_nonneg _ _ _))
    refine h2.trans (le_of_eq ?_)
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => by rw [Finset.sum_ite_eq' Finset.univ y₀]; simp
    · exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_ite_eq' Finset.univ y₀]; simp
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hmix : ∀ a b : Λ → ℝ, (∑ x, a x ^ 2) ≤ (M : ℝ) ^ 4 * υ ^ 2 * h ^ 2 →
      (∑ x, b x ^ 2) ≤ (M : ℝ) ^ 4 * υ ^ 2 * h ^ 2 → ∑ x, a x * b x ≤ (M : ℝ) ^ 4 * υ ^ 2 * h ^ 2 := by
    intro a b ha hb
    have : ∑ x, a x * b x ≤ ∑ x, (a x ^ 2 / 2 + b x ^ 2 / 2) := Finset.sum_le_sum fun x _ => by
      have := two_mul_le_add_sq (a x) (b x)
      linarith
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div] at this
    linarith
  have hA : ∑ x, ∑ z, S y₀ z * (blk G z x * blk G x y₀) ≤ (M : ℝ) ^ 4 * υ ^ 2 * h ^ 2 := by
    rw [Finset.sum_comm]
    have : ∀ z, ∑ x, S y₀ z * (blk G z x * blk G x y₀) ≤ S y₀ z * ((M : ℝ) ^ 4 * υ ^ 2 * h ^ 2) := fun z => by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hmix _ _ (D.sum_blk_sq_row z) (D.sum_blk_sq_col y₀)) (D.Snonneg _ _)
    refine (Finset.sum_le_sum fun z _ => this z).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, D.Srow, one_mul]
  have hB : ∑ x, ∑ y, S y y₀ * (blk G y₀ x * blk G x y) ≤ (M : ℝ) ^ 4 * υ ^ 2 * h ^ 2 := by
    rw [Finset.sum_comm]
    have : ∀ y, ∑ x, S y y₀ * (blk G y₀ x * blk G x y) ≤ S y₀ y * ((M : ℝ) ^ 4 * υ ^ 2 * h ^ 2) := fun y => by
      rw [← Finset.mul_sum, D.Ssymm]
      exact mul_le_mul_of_nonneg_left (hmix _ _ (D.sum_blk_sq_row y₀) (D.sum_blk_sq_col y)) (D.Snonneg _ _)
    refine (Finset.sum_le_sum fun y _ => this y).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, D.Srow, one_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add hA hB)
    (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)).trans (le_of_eq ?_)
  have := D.M0.ne'
  field_simp
  ring

end Bulk

end QD.ContinuationCoefficients
