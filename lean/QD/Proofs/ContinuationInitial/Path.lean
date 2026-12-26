module

public import QD.Proofs.ContinuationInitial.Decay
public import QD.Statements.M7.M7aBlockNetsClaim
public import QD.Lib.Approx
public import QD.Lib.SupDist

/-!
# Lemma 11.2: the two path norms

The block increments are small outside a set of small probability (`M7aBlockNetsClaim`), and
Schur's test for blocks gives the two norm bounds.
-/

public section

open MeasureTheory QD.Lib.BlockDecay
open scoped Matrix NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.ContinuationInitial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Schur's test for an orbital matrix of range one with blocks of size at most `a`. -/
lemma norm_le_of_range_one (D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {a : ℝ} (ha : 0 ≤ a)
    (hfar : ∀ x y : Λ, 1 < supDist x.1 y.1 → block D x y = 0) (hle : ∀ x y, ‖block D x y‖ ≤ a) : ‖D‖ ≤ 135 * a := by
  set F : ℕ → ℝ := fun j => if j ≤ 1 then a else 0 with hF
  have hF0 : ∀ j, 0 ≤ F j := fun j => by
    simp only [hF]
    split_ifs
    exacts [ha, le_rfl]
  refine QD.Lib.BlockSchur.norm_le_of_block_le D (fun x y => F (supDist x.1 y.1)) (135 * a)
    (mul_nonneg (by norm_num) ha) (fun x y => hF0 _) (fun x y => ?_) (fun x => ?_) (fun x y => ?_)
  · rw [QD.Lib.SupDist.supDist_comm]
  · have h : ∑ y : Λ, F (supDist x.1 y.1) = ∑ w ∈ Λ, F (supDist w x.1) := by
      rw [← Finset.sum_coe_sort Λ fun w => F (supDist w x.1)]
      exact Finset.sum_congr rfl fun y _ => by rw [QD.Lib.SupDist.supDist_comm]
    obtain ⟨N, hN⟩ := QD.Lib.Shells.sum_radial_le Λ x.1 F hF0
    rw [h]
    refine hN.trans ?_
    have hterm : ∀ j : ℕ, 0 ≤ 27 * (1 + (j : ℝ)) ^ 2 * F j := fun j => mul_nonneg (by positivity) (hF0 j)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right N 2)) fun j _ _ => hterm j).trans ?_
    rw [← Finset.sum_subset (Finset.range_mono (Nat.le_add_left 2 N)) fun j _ hj => ?_]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [hF, zero_le_one, le_refl, ite_true, Nat.cast_zero, Nat.cast_one]
      linarith
    · have h2 : ¬j ≤ 1 := by
        rw [Finset.mem_range] at hj
        omega
      simp only [hF, ite_eq_right h2, mul_zero]
  · simp only [hF]
    split_ifs with h
    · exact hle x y
    · rw [hfar x y (not_le.1 h), norm_zero]

/-- The increments of a Brownian interval have range one. -/
lemma block_increment_eq_zero (S : Matrix Λ Λ ℝ) (c : CubeDirection Λ M → ℂ) (x y : Λ) (h : 1 < supDist x.1 y.1) :
    block (∑ ι, c ι • direction S ι) x y = 0 := by
  ext a b
  change (∑ ι, c ι • direction S ι) (x, a) (y, b) = 0
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun ι _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  refine mul_eq_zero_of_right _ (by_contra fun hne => ?_)
  have h1 := QD.Lib.MatrixNorms.direction_support S ι (x, a) (y, b) hne
  revert h1
  cases ι.root with
  | inl z =>
    rintro ⟨rfl, rfl⟩
    rw [QD.Lib.Walk.supDist_self] at h
    omega
  | inr e =>
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [QD.Lib.SupDist.supDist_comm] at h
      exact absurd (QD.Lib.Approx.supDist_upper_le_one e) (not_le.2 h)
    · exact absurd (QD.Lib.Approx.supDist_upper_le_one e) (not_le.2 h)

/-- The two norms stay below `R²/2` when the initial ones are at most `R` and `2R` and the increment is of range one with blocks
at most `R²/1080`. -/
lemma norms_lt_of_blocks (H H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {R : ℝ} (hR : 9 ≤ R) (hH : ‖H‖ ≤ R)
    (hfar : ∀ x y : Λ, 1 < supDist x.1 y.1 → block (H' - H) x y = 0)
    (hle : ∀ x y, ‖block (H' - H) x y‖ ≤ R ^ 2 / 1080) :
    ‖H'‖ < R ^ 2 / 2 ∧ ‖H' - Matrix.of fun p q : Λ × Fin M => if p.1 = q.1 then H' p q else 0‖ < R ^ 2 / 2 := by
  have hR0 : 0 ≤ R := by linarith
  have hD := norm_le_of_range_one (H' - H) (div_nonneg (sq_nonneg R) (by norm_num)) hfar hle
  have hD' : ‖H' - H‖ ≤ R ^ 2 / 8 := hD.trans (le_of_eq (by ring))
  have h9 : 9 * R ≤ R ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hR hR0
  constructor
  · have h := norm_le_norm_add_norm_sub' H' H
    linarith
  · set B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
      fun Z => Matrix.of fun p q => if p.1 = q.1 then Z p q else 0 with hB
    have hsub : B H' = B H + B (H' - H) := by
      ext p q
      simp only [hB, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply]
      split_ifs
      · ring
      · rw [add_zero]
    have h1 : H' - B H' = (H - B H) + ((H' - H) - B (H' - H)) := by
      rw [hsub]
      abel
    have h2 : ‖B H‖ ≤ R := norm_blockDiagonal_le H hR0 hH
    have h3 : ‖B (H' - H)‖ ≤ R ^ 2 / 8 := norm_blockDiagonal_le _ (by positivity) hD'
    change ‖H' - B H'‖ < R ^ 2 / 2
    rw [h1]
    have h4 := norm_add_le (H - B H) ((H' - H) - B (H' - H))
    have h5 := norm_sub_le H (B H)
    have h6 := norm_sub_le (H' - H) (B (H' - H))
    linarith

/-- The probability that one of the two norms reaches `R²/2` although they start below `R` and `2R`. -/
lemma measure_pathNorm_le {C c : ℝ} (hC : 0 < C) (hc : 0 < c) {n : ℕ} (cf : Cond)
    (hnets : ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
      ∀ (s₀ s₁ : ℝ≥0), s₀ < s₁ →
      ∀ H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, IsBrownianInterval ℱ (walkMatrix cf Λ) W H' s₀ s₁ →
      ∀ a : ℝ, 0 < a → ∀ A : Set Ω, MeasurableSet[ℱ s₀] A →
        P (A ∩ {ω | ∃ s : ℝ≥0, s₀ ≤ s ∧ s ≤ s₁ ∧ ∃ x y : Λ, a < matOpNorm (block (H' s ω - H' s₀ ω) x y)}) ≤
          ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (C * M - c * M * a ^ 2 / ((s₁ : ℝ) - s₀))) * P A)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) {sJ sF : ℝ≥0} (hs : sJ < sF)
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH' : IsBrownianInterval ℱ (walkMatrix cf Λ) W H' sJ sF)
    {J R : ℝ} (hR : 9 ≤ R) (hJ1 : 1 ≤ J) (hJ : 2332800 * C / c ≤ J) (ht : (sF : ℝ) - sJ ≤ (J ^ 2)⁻¹)
    {A : Set Ω} (hA : MeasurableSet[ℱ sJ] A) (E : Set Ω)
    (hE : ∀ ω ∈ E, ‖H' sJ ω‖ ≤ R ∧ ∃ s : ℝ≥0, sJ ≤ s ∧ s ≤ sF ∧
      (R ^ 2 / 2 ≤ ‖H' s ω‖ ∨
        R ^ 2 / 2 ≤ ‖H' s ω - Matrix.of fun p q : Λ × Fin M => if p.1 = q.1 then H' s ω p q else 0‖)) :
    P (A ∩ E) ≤ ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (-(c / 2332800 * M * J ^ 2 * R ^ 4))) * P A := by
  have hR0 : 0 < R := by linarith
  have hJ0 : 0 < J := by linarith
  set a : ℝ := R ^ 2 / 1080 with ha
  have ha0 : 0 < a := div_pos (pow_pos hR0 2) (by norm_num)
  have hsub : A ∩ E ⊆ A ∩ {ω | ∃ s : ℝ≥0, sJ ≤ s ∧ s ≤ sF ∧ ∃ x y : Λ,
      a < matOpNorm (block (H' s ω - H' sJ ω) x y)} := by
    rintro ω ⟨hωA, hωE⟩
    obtain ⟨h0, s, hs1, hs2, hbad⟩ := hE ω hωE
    refine ⟨hωA, s, hs1, hs2, ?_⟩
    by_contra hcon
    push Not at hcon
    have hfar : ∀ x y : Λ, 1 < supDist x.1 y.1 → block (H' s ω - H' sJ ω) x y = 0 := fun x y hxy => by
      rw [hH'.2.2 s hs1 hs2 ω, add_sub_cancel_left]
      exact block_increment_eq_zero _ _ x y hxy
    have h := norms_lt_of_blocks (H' sJ ω) (H' s ω) hR h0 hfar hcon
    rcases hbad with hbad | hbad
    · exact absurd h.1 (not_lt.2 hbad)
    · exact absurd h.2 (not_lt.2 hbad)
  refine (measure_mono hsub).trans ((hnets Ω mΩ P ℱ W hW sJ sF hs H' hH' a ha0 A hA).trans ?_)
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg hC.le (by positivity))
  have ht0 : (0 : ℝ) < (sF : ℝ) - sJ := sub_pos.2 (by exact_mod_cast hs)
  have h1 : c * M * a ^ 2 * J ^ 2 ≤ c * M * a ^ 2 / ((sF : ℝ) - sJ) := by
    rw [le_div_iff₀ ht0, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    have := mul_le_mul_of_nonneg_left ht (sq_nonneg J)
    rwa [mul_inv_cancel₀ (pow_ne_zero 2 hJ0.ne')] at this
  have h2 : 2332800 * C ≤ c * (J ^ 2 * R ^ 4) := by
    rw [div_le_iff₀ hc] at hJ
    have h3 : J ≤ J ^ 2 * R ^ 4 := by
      refine (le_self_pow₀ hJ1 two_ne_zero).trans (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by linarith)))
    linarith [mul_le_mul_of_nonneg_left h3 hc.le]
  have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) M)
  have h5 : c * M * a ^ 2 * J ^ 2 = c * M * J ^ 2 * R ^ 4 / 1166400 := by
    rw [ha]
    ring
  linear_combination h1 + (1 / 2332800 : ℝ) * h4 + h5

end QD.ContinuationInitial
