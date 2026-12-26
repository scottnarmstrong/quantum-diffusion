module

public import QD.Statements.M7.M7aBlockNetsClaim
public import QD.Lib.BlockSchur
public import QD.Lib.Walk
public import QD.Lib.CondHalf
public import QD.Lib.Shells
public import QD.Lib.SupDist
public import QD.Lib.RangeOne
public import QD.Lib.LongRun

/-!
# Library: the norm of the input from the Gaussian block nets

proof of Proposition 12.4 ("the Gaussian bound on fixed block nets ... gives `‖H_{s_J}‖ ≤ C` except with probability
`C n³ exp(-cM)`"), proof of Lemma 14.8 ("Gaussian nets bound all blocks on the two cubes by `C(1+√Θ)`"). The declarations are
moved unchanged from the proof of Proposition 12.4 (`QD.Everylength.matOpNorm_le_of_rangeOne`, `QD.Everylength.norm_input`),
for Lemma 14.8.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.Lib.InputNorm

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A range-one matrix whose blocks have norm at most `K` has norm at most `27 K`. -/
lemma matOpNorm_le_of_rangeOne {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hZ : IsRangeOne Z) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x y, matOpNorm (block Z x y) ≤ K) : matOpNorm Z ≤ 27 * K := by
  set F : Λ → Λ → ℝ := fun x y => if supDist y.1 x.1 ≤ 1 then K else 0 with hF
  have hsymm : ∀ x y, F x y = F y x := by
    intro x y
    simp only [hF, Lib.SupDist.supDist_comm y.1 x.1]
  have hnear : ∀ x y : Λ, ¬ supDist y.1 x.1 ≤ 1 → block Z x y = 0 := by
    intro x y hxy
    have hsum : supDist x.1 y.1 ≤ ∑ i, (x.1 i - y.1 i).natAbs :=
      Finset.sup_le fun i hi => Finset.single_le_sum (f := fun j => (x.1 j - y.1 j).natAbs) (fun _ _ => Nat.zero_le _) hi
    rw [Lib.SupDist.supDist_comm] at hxy
    refine hZ x y (fun h => hxy ?_) fun h => hxy (hsum.trans_eq h)
    rw [h, QD.Lib.Walk.supDist_self]
    exact Nat.zero_le _
  have hrow : ∀ x : Λ, ∑ y, F x y ≤ 27 * K := by
    intro x
    have hcard : (Finset.univ.filter fun y : Λ => supDist y.1 x.1 ≤ 1).card ≤ 27 := by
      have h27 := QD.Lib.Shells.card_box_radius x.1 1
      refine le_trans (Finset.card_le_card_of_injOn (fun y => y.1) (fun y hy => ?_) Subtype.val_injective.injOn)
        h27.le
      exact (QD.Lib.Shells.mem_box_radius y.1 x.1 1).2 (Finset.mem_filter.1 hy).2
    rw [hF, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hK
  refine QD.Lib.BlockSchur.norm_le_of_block_le Z F (27 * K) (by positivity) (fun x y => ?_) hsymm hrow fun x y => ?_
  · simp only [hF]
    split_ifs
    exacts [hK, le_rfl]
  · simp only [hF]
    split_ifs with h
    · exact hb x y
    · rw [hnear x y h, norm_zero]

/-- `M7aBlockNetsClaim` on `[0, s]`: the input has norm at most `27 K` outside an event of probability `C n³ exp(CM - cMK²)`.
-/
theorem norm_input (hN : QD.M7aBlockNetsClaim.Stmt) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ cf : Cond, (∀ x j, 0 ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ s : ℝ≥0, 0 < s → (s : ℝ) ≤ 1 → ∀ K : ℝ, 0 < K →
      P {ω | ¬ matOpNorm (hermitianBM (walkMatrix cf Λ) W s ω : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ≤ 27 * K} ≤
        ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (C * M - c * M * K ^ 2)) := by
  obtain ⟨C, c, hC, hc, h⟩ := hN
  refine ⟨C, c, hC, hc, fun n Λ hΛ cf hcf hdeg M hM Ω mΩ P ℱ W hW s hs hs1 K hK => ?_⟩
  have := hW.1
  have hcf1 : ∀ x j, 0 ≤ cf x j ∧ cf x j ≤ 1 := fun x j =>
    ⟨hcf x j, (QD.Lib.CondHalf.cond_le_half hcf hdeg x j).trans (by norm_num)⟩
  set S := walkMatrix cf Λ with hS
  have hmain := h n Λ hΛ cf hcf1 M hM Ω mΩ P ℱ W hW 0 s hs (fun t ω => hermitianBM S W t ω)
    (QD.Lib.LongRun.isBrownianInterval_hermitianBM hW S 0 s) K hK Set.univ MeasurableSet.univ
  rw [measure_univ, mul_one, Set.univ_inter, NNReal.coe_zero, sub_zero] at hmain
  have h0 : ∀ᵐ ω ∂P, ∀ i, W i 0 ω = 0 :=
    ae_all_iff.2 fun i => (hW.2.1 i).toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hexp : C * (n : ℝ) ^ 3 * Real.exp (C * M - c * M * K ^ 2 / (s : ℝ)) ≤
      C * (n : ℝ) ^ 3 * Real.exp (C * M - c * M * K ^ 2) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (sub_le_sub_left ?_ _)) (by positivity)
    exact le_div_self (by positivity) (NNReal.coe_pos.2 hs) hs1
  refine le_trans (measure_mono_ae ?_) (hmain.trans (ENNReal.ofReal_le_ofReal hexp))
  filter_upwards [h0] with ω hω hbad
  by_contra hnot
  refine hbad (matOpNorm_le_of_rangeOne (QD.Lib.RangeOne.isRangeOne_sum_direction S _) hK.le fun x y => ?_)
  have hzero : hermitianBM S W 0 ω = (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
    unfold hermitianBM
    refine Finset.sum_eq_zero fun ι _ => ?_
    rw [hω, Complex.ofReal_zero, zero_smul]
  refine le_of_not_gt fun hlt => hnot ⟨s, zero_le, le_rfl, x, y, ?_⟩
  rw [hzero, sub_zero]
  exact hlt

end QD.Lib.InputNorm
