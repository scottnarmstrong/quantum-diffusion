module

public import QD.Lib.M8Shared
public import QD.Lib.Schur
public import QD.Statements.M7.M7bTraceEndsClaim

/-!
# Proposition 12.1: the trial resolvent and the differences of the two-resolvent matrices

(12.3) (proof of Proposition 12.1) is stated for `(A - E)⁻¹` against `G = A⁻¹`. The row and column sums of a difference of
two-resolvent matrices follow from (12.4).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Paramchange

section Resolvent

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The perturbed matrix is invertible, its inverse is at most twice as large, and the two resolvent identities hold. -/
lemma inv_sub_facts (A E : Matrix n n ℂ) (hA : IsUnit A) {N₀ u : ℝ} (hG : ‖A⁻¹‖ ≤ N₀) (hE : ‖E‖ ≤ u)
    (hu : u * N₀ ≤ 1 / 2) :
    IsUnit (A - E) ∧ ‖(A - E)⁻¹‖ ≤ 2 * N₀ ∧ (A - E)⁻¹ - A⁻¹ = A⁻¹ * E * (A - E)⁻¹ ∧
      (A - E)⁻¹ - A⁻¹ = (A - E)⁻¹ * E * A⁻¹ := by
  have hu0 : 0 ≤ u := (norm_nonneg E).trans hE
  have hN0 : 0 ≤ N₀ := (norm_nonneg _).trans hG
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  have h1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have h2 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hGE : ‖A⁻¹ * E‖ ≤ 1 / 2 :=
    (norm_mul_le _ _).trans ((mul_le_mul hG hE (norm_nonneg _) hN0).trans (by rwa [mul_comm]))
  have hU : IsUnit (A - E) := by
    have e : A - E = A * (1 - A⁻¹ * E) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    rw [e]
    exact hA.mul (isUnit_one_sub_of_norm_lt_one (hGE.trans_lt (by norm_num)))
  have hdet' : IsUnit (A - E).det := (Matrix.isUnit_iff_isUnit_det _).1 hU
  have h3 : (A - E)⁻¹ * (A - E) = 1 := Matrix.nonsing_inv_mul _ hdet'
  have h4 : (A - E) * (A - E)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet'
  have e1 : (A - E)⁻¹ - A⁻¹ = A⁻¹ * E * (A - E)⁻¹ := by
    have : A⁻¹ * (A - (A - E)) * (A - E)⁻¹ = (A - E)⁻¹ - A⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, h1, Matrix.one_mul, Matrix.mul_assoc, h4, Matrix.mul_one]
    rw [sub_sub_cancel] at this
    exact this.symm
  have e2 : (A - E)⁻¹ - A⁻¹ = (A - E)⁻¹ * E * A⁻¹ := by
    have : (A - E)⁻¹ * (A - (A - E)) * A⁻¹ = (A - E)⁻¹ - A⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, h3, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
    rw [sub_sub_cancel] at this
    exact this.symm
  refine ⟨hU, ?_, e1, e2⟩
  have h5 : ‖(A - E)⁻¹‖ ≤ N₀ + 1 / 2 * ‖(A - E)⁻¹‖ := by
    have h6 : (A - E)⁻¹ = A⁻¹ + A⁻¹ * E * (A - E)⁻¹ := by rw [← e1, add_sub_cancel]
    calc ‖(A - E)⁻¹‖ = ‖A⁻¹ + A⁻¹ * E * (A - E)⁻¹‖ := by rw [← h6]
      _ ≤ ‖A⁻¹‖ + ‖A⁻¹ * E‖ * ‖(A - E)⁻¹‖ := (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
      _ ≤ _ := add_le_add hG (mul_le_mul_of_nonneg_right hGE (norm_nonneg _))
  linarith

private lemma norm_mul₃_le' (X Y Z : Matrix n n ℂ) {a b c : ℝ} (hX : ‖X‖ ≤ a) (hY : ‖Y‖ ≤ b)
    (hZ : ‖Z‖ ≤ c) : ‖X * Y * Z‖ ≤ a * b * c := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hX
  have hb : 0 ≤ b := (norm_nonneg _).trans hY
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hX hY (norm_nonneg _) ha)) hZ
    (norm_nonneg _) (mul_nonneg ha hb))

/-- (12.3): the difference of the resolvents, alone and between matrices `P`, `Q`. -/
lemma resolvent_diff_bounds (G G' E : Matrix n n ℂ) (e1 : G' - G = G * E * G') (e2 : G' - G = G' * E * G)
    {N₀ N₁ u : ℝ} (hG : ‖G‖ ≤ N₀) (hG' : ‖G'‖ ≤ 2 * N₀) (hE : ‖E‖ ≤ u) (hu : u * N₀ ≤ 1 / 2) :
    ‖G' - G‖ ≤ 2 * N₀ ^ 2 * u ∧
      (∀ P : Matrix n n ℂ, ‖P * G‖ ≤ N₁ → ‖P * (G' - G)‖ ≤ 2 * N₀ * N₁ * u) ∧
      (∀ Q : Matrix n n ℂ, ‖G * Q‖ ≤ N₁ → ‖(G' - G) * Q‖ ≤ 2 * N₀ * N₁ * u) ∧
      (∀ P Q : Matrix n n ℂ, ‖P * G‖ ≤ N₁ → ‖G * Q‖ ≤ N₁ → ‖P * (G' - G) * Q‖ ≤ 2 * N₁ ^ 2 * u) := by
  refine ⟨?_, fun P hP => ?_, fun Q hQ => ?_, fun P Q hP hQ => ?_⟩
  · rw [e1]
    exact (norm_mul₃_le' _ _ _ hG hE hG').trans_eq (by ring)
  · have e : P * (G' - G) = P * G * E * G' := by
      rw [e1]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact (norm_mul₃_le' _ _ _ hP hE hG').trans_eq (by ring)
  · have e : (G' - G) * Q = G' * E * (G * Q) := by
      rw [e2]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact (norm_mul₃_le' _ _ _ hG' hE hQ).trans_eq (by ring)
  · have hN1 : 0 ≤ N₁ := (norm_nonneg _).trans hP
    have hu0 : 0 ≤ u := (norm_nonneg _).trans hE
    have e : P * (G' - G) * Q = P * G * E * (G * Q) + P * G * (E * G' * E) * (G * Q) := by
      have h : G' - G = G * E * G + G * (E * G' * E) * G := by
        have hG'' : G' = G + G' * E * G := by rw [← e2, add_sub_cancel]
        conv_lhs => rw [e1]
        conv_lhs => arg 2; rw [hG'']
        simp only [Matrix.mul_add, Matrix.mul_assoc]
      rw [h]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    have h1 := norm_mul₃_le' _ _ _ hP hE hQ
    have h2 := norm_mul₃_le' _ _ _ hP (norm_mul₃_le' _ _ _ hE hG' hE) hQ
    have h3 : N₁ * (u * (2 * N₀) * u) * N₁ ≤ N₁ * u * N₁ := by
      have : u * (2 * N₀) * u ≤ u := by
        have := mul_le_mul_of_nonneg_left (show 2 * (u * N₀) ≤ 1 by linarith) hu0
        linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hN1) hN1
    rw [e]
    exact (norm_add_le _ _).trans ((add_le_add h1 (h2.trans h3)).trans_eq (by ring))

end Resolvent

section Ends

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- Both ends `‖P_x Y‖`, `‖Y P_x‖` of an orbital matrix are at most `a` at every site. -/
@[expose] def HasEnds (Y : Matrix (σ × Fin M) (σ × Fin M) ℂ) (a : ℝ) : Prop :=
  ∀ x : σ, ‖siteProj M x * Y‖ ≤ a ∧ ‖Y * siteProj M x‖ ≤ a

lemma HasEnds.conjTranspose {Y : Matrix (σ × Fin M) (σ × Fin M) ℂ} {a : ℝ} (h : HasEnds Y a) : HasEnds Yᴴ a := by
  intro x
  have hP : (siteProj M x : Matrix (σ × Fin M) (σ × Fin M) ℂ)ᴴ = siteProj M x := by
    rw [siteProj, Matrix.diagonal_conjTranspose]
    congr 1
    funext p
    rw [Pi.star_apply]
    split_ifs <;> simp
  constructor
  · rw [show siteProj M x * Yᴴ = (Y * siteProj M x)ᴴ by rw [Matrix.conjTranspose_mul, hP],
      Matrix.l2_opNorm_conjTranspose]
    exact (h x).2
  · rw [show Yᴴ * siteProj M x = (siteProj M x * Y)ᴴ by rw [Matrix.conjTranspose_mul, hP],
      Matrix.l2_opNorm_conjTranspose]
    exact (h x).1

/-- The row and column sums of the difference of two two-resolvent matrices: change first the first resolvent, then the second. -/
lemma twoRes_sub_sums (hT : QD.M7bTraceEndsClaim.Stmt) {σ : Type} [Fintype σ] [DecidableEq σ]
    (A A' B B' : Matrix (σ × Fin M) (σ × Fin M) ℂ) {d e : ℝ} (hA : HasEnds (A' - A) d) (hB : HasEnds (B' - B) d)
    (hB' : HasEnds B' e) (hAe : HasEnds A e) :
    (∀ x, ∑ y, ‖(twoRes A' B' - twoRes A B) x y‖ ≤ 2 * (d * e)) ∧
      (∀ y, ∑ x, ‖(twoRes A' B' - twoRes A B) x y‖ ≤ 2 * (d * e)) := by
  have split : ∀ x y, (twoRes A' B' - twoRes A B) x y = twoRes (A' - A) B' x y + twoRes A (B' - B) x y := by
    intro x y
    simp only [twoRes, Matrix.sub_apply]
    rw [← mul_sub, ← mul_add]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have row : ∀ (Y Y' : Matrix (σ × Fin M) (σ × Fin M) ℂ) (a b : ℝ), HasEnds Y a → HasEnds Y' b → ∀ x,
      ∑ y, ‖twoRes Y Y' x y‖ ≤ a * b := by
    intro Y Y' a b hY hY' x
    have h := (hT σ M Y Y').1 x
    exact (h.1.trans h.2).trans (mul_le_mul (hY x).1 (hY' x).2 (norm_nonneg _) ((norm_nonneg _).trans (hY x).1))
  have col : ∀ (Y Y' : Matrix (σ × Fin M) (σ × Fin M) ℂ) (a b : ℝ), HasEnds Y a → HasEnds Y' b → ∀ y,
      ∑ x, ‖twoRes Y Y' x y‖ ≤ a * b := by
    intro Y Y' a b hY hY' y
    have h := (hT σ M Y Y').2 y
    exact (h.1.trans h.2).trans (mul_le_mul (hY y).2 (hY' y).1 (norm_nonneg _) ((norm_nonneg _).trans (hY y).2))
  have hsum : ∀ {ι : Type} (s : Finset ι) (f g h : ι → ℂ), (∀ i, f i = g i + h i) → (∑ i ∈ s, ‖g i‖) ≤ d * e →
      (∑ i ∈ s, ‖h i‖) ≤ e * d → ∑ i ∈ s, ‖f i‖ ≤ 2 * (d * e) := by
    intro ι s f g h hf hg hh
    have : ∑ i ∈ s, ‖f i‖ ≤ ∑ i ∈ s, (‖g i‖ + ‖h i‖) := Finset.sum_le_sum fun i _ => hf i ▸ norm_add_le _ _
    rw [Finset.sum_add_distrib] at this
    linarith
  exact ⟨fun x => hsum _ _ _ _ (fun y => split x y) (row _ _ _ _ hA hB' x) (row _ _ _ _ hAe hB x),
    fun y => hsum _ _ _ _ (fun x => split x y) (col _ _ _ _ hA hB' y) (col _ _ _ _ hAe hB y)⟩

end Ends

section Sums

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Row sums bound the `ℓ^∞` operator norm. -/
lemma norm_mulVec_le_of_row_sum (Z : Matrix n n ℂ) {T : ℝ} (hT : 0 ≤ T) (hrow : ∀ x, ∑ y, ‖Z x y‖ ≤ T) (v : n → ℂ) :
    ‖Z.mulVec v‖ ≤ T * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hT (norm_nonneg _))).2 fun x => ?_
  refine (norm_sum_le _ _).trans ?_
  calc ∑ y, ‖Z x y * v y‖ ≤ ∑ y, ‖Z x y‖ * ‖v‖ := Finset.sum_le_sum fun y _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v y) (norm_nonneg _)
    _ ≤ T * ‖v‖ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hrow x) (norm_nonneg _)

/-- The three norms of the second line of (12.1) from the row and column sums (Schur's test). -/
lemma three_norms_le [Nonempty n] (Z : Matrix n n ℂ) {T : ℝ} (hT : 0 ≤ T) (hrow : ∀ x, ∑ y, ‖Z x y‖ ≤ T)
    (hcol : ∀ y, ∑ x, ‖Z x y‖ ≤ T) : matOpNorm Z + normInfInf Z + normOneOne Z ≤ 3 * T := by
  have h1 : matOpNorm Z ≤ T := QD.Lib.Schur.norm_le_of_row_col_sum Z hT hrow hcol
  have h2 : normInfInf Z ≤ T := Finset.sup'_le _ _ fun x _ => hrow x
  have h3 : normOneOne Z ≤ T := Finset.sup'_le _ _ fun y _ => hcol y
  linarith

end Sums

end QD.Paramchange
