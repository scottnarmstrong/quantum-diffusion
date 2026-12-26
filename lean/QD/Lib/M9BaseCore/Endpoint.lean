module

public import QD.Defs.M9.Replacement
public import QD.Defs.M9.Event
public import QD.Lib.MatImPart
public import QD.Lib.ProfileBounds
public import QD.Lib.ImaginaryTools
public import QD.Lib.BulkInterval
public import QD.Lib.BlockNorm
public import QD.Lib.MatrixBasics
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Deterministic steps of Lemma 14.21

The bounded energy, the matrix order from a norm bound, the lower bound on `Im G_{xx}` from
the lower bound at `J_-` and the block change, and the absolute tails from the far blocks.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace QD.Lib.M9BaseCore

open QD.Lib.ImaginaryTools

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- An energy of the enlarged bulk interval of level `0` lies in `[-A, A]`, `A = (6 + max{|a|, |b|})/4`, for large `J_0`. -/
lemma abs_energy_le {a b B Cbulk E : ℝ} {M : ℕ} (hab : a ≤ b) (hm2 : max |a| |b| < 2) (hB : 2 ≤ B) (hC : 0 ≤ Cbulk)
    (hE : E ∈ intervalJ (Set.Icc a b) M B Cbulk 0)
    (hbig : max 1 (1 / min (1 / 2) ((2 - max |a| |b|) / (8 * (Cbulk + 1)))) ≤ Real.exp ((M : ℝ) ^ Numbers.lengthExp)) :
    |E| ≤ (6 + max |a| |b|) / 4 := by
  set m := max |a| |b| with hm
  set J := Real.exp ((M : ℝ) ^ Numbers.lengthExp) with hJ
  set u := min (1 / 2) ((2 - m) / (8 * (Cbulk + 1))) with hu
  have hu0 : 0 < u := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hJ1 : 1 ≤ J := (le_max_left _ _).trans hbig
  have hJ2 : J ^ (-2 : ℝ) ≤ u := by
    have h1 : 1 / u ≤ J := (le_max_right _ _).trans hbig
    have h2 : J ^ (-2 : ℝ) ≤ J⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    refine h2.trans ?_
    rw [one_div] at h1
    have := inv_anti₀ (inv_pos.2 hu0) h1
    rwa [inv_inv] at this
  have hbe := QD.Lib.BulkInterval.bulkEnlargement_le (M := M) (B := B) (Cbulk := Cbulk) hB hC 0
    (hJ2.trans (min_le_left _ _))
  have h := QD.Lib.BulkInterval.abs_le_of_mem_intervalJ (A := m) hab (fun y hy => by
    rw [hm]
    exact abs_le_max_abs_abs hy.1 hy.2) hE
  have h1 : Cbulk * (2 * J ^ (-2 : ℝ)) ≤ (2 - m) / 4 := by
    have h2 := hJ2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h2
    have h3 : 0 ≤ J ^ (-2 : ℝ) := Real.rpow_nonneg (Real.exp_pos _).le _
    linarith
  linarith

/-- A Hermitian matrix of norm at most `b` lies between `-b` and `b`. -/
lemma posSemidef_of_norm_le {m : Type*} [Fintype m] [DecidableEq m] {D : Matrix m m ℂ} (hD : D.IsHermitian) {b : ℝ}
    (h : ‖D‖ ≤ b) : (D + (b : ℂ) • (1 : Matrix m m ℂ)).PosSemidef ∧ ((b : ℂ) • (1 : Matrix m m ℂ) - D).PosSemidef := by
  have hsa : IsSelfAdjoint D := hD
  have hle : algebraMap ℝ (Matrix m m ℂ) ‖D‖ ≤ algebraMap ℝ (Matrix m m ℂ) b := algebraMap_mono _ h
  have e : algebraMap ℝ (Matrix m m ℂ) b = (b : ℂ) • (1 : Matrix m m ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Complex.coe_smul b _).symm
  constructor
  · have h1 := (neg_le_neg hle).trans hsa.neg_algebraMap_norm_le_self
    rw [e, Matrix.le_iff, sub_neg_eq_add] at h1
    exact h1
  · have h1 := hsa.le_algebraMap_norm_self.trans hle
    rwa [e, Matrix.le_iff] at h1

/-- The far blocks of order `q₁` give the absolute tails beyond `J^{1+ρ}` (proof of Lemma 14.21, Lemma 14.20 ). -/
lemma tails_of_far [Nonempty Λ] {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Cpr J Jm ρ B₃ N : ℝ} {n q₁ : ℕ}
    (hΛ : Fintype.card Λ = n ^ 3) (hn : 1 ≤ n) (hC : 1 ≤ Cpr) (hq : 1 ≤ q₁) (hJ : 1 ≤ J) (hJm : 0 ≤ Jm) (hJmJ : Jm ≤ J)
    (hN : 0 ≤ N) (hnJ : (n : ℝ) ≤ J ^ B₃) (hbig : (Cpr * q₁) ^ ((q₁ : ℝ) / 2) ≤ J)
    (hq₁ : 2 * (B₃ * (N + 3) + 26) ≤ ρ * q₁)
    (hfar : ∀ x y, matOpNorm (block G x y) ≤ Jm ^ (25 : ℝ) * profile Cpr q₁ J x.1 y.1) :
    BlockTailsAtMost (J ^ (1 + ρ)) ((n : ℝ) ^ (-N)) G := by
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) < q₁ := by exact_mod_cast hq
  have hCq : 0 < Cpr * q₁ := mul_pos (by linarith) hq0
  set r := J ^ (1 + ρ) with hr
  set t := J ^ (25 : ℝ) * J ^ (1 - ρ * q₁ / 2) with ht
  have ht0 : 0 ≤ t := mul_nonneg (Real.rpow_nonneg hJ0.le _) (Real.rpow_nonneg hJ0.le _)
  have hblock : ∀ x y : Λ, r < (supDist x.1 y.1 : ℝ) → matOpNorm (block G x y) ≤ t := by
    intro x y hxy
    refine (hfar x y).trans (mul_le_mul (Real.rpow_le_rpow hJm hJmJ (by norm_num)) ?_ ?_ (Real.rpow_nonneg hJ0.le _))
    · refine (QD.Lib.ProfileBounds.profile_le (by linarith) hq0.le hJ0.le _ _).trans ?_
      have hbase : J ^ ρ / (Cpr * q₁) ≤ 1 + (supDist x.1 y.1 : ℝ) / (Cpr * q₁ * J) := by
        have h1 : J ^ ρ / (Cpr * q₁) = r / (Cpr * q₁ * J) := by
          rw [hr, Real.rpow_add hJ0, Real.rpow_one, mul_comm J, mul_div_mul_right _ _ hJ0.ne']
        rw [h1]
        exact (div_le_div_of_nonneg_right hxy.le (mul_nonneg hCq.le hJ0.le)).trans (le_add_of_nonneg_left zero_le_one)
      have hpos : 0 < J ^ ρ / (Cpr * q₁) := div_pos (Real.rpow_pos_of_pos hJ0 _) hCq
      refine (Real.rpow_le_rpow_of_nonpos hpos hbase (by linarith)).trans ?_
      have e : (J ^ ρ / (Cpr * q₁)) ^ (-((q₁ : ℝ) / 2)) =
          (Cpr * q₁) ^ ((q₁ : ℝ) / 2) * J ^ (-(ρ * q₁ / 2)) := by
        rw [Real.div_rpow (Real.rpow_nonneg hJ0.le _) hCq.le, ← Real.rpow_mul hJ0.le, Real.rpow_neg hCq.le, div_inv_eq_mul,
          mul_comm]
        congr 2
        ring
      rw [e, sub_eq_add_neg, Real.rpow_add hJ0, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hJ0.le _)
    · exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (add_nonneg zero_le_one
        (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hCq.le hJ0.le))) _)
  have hfin : (n : ℝ) ^ 3 * t ≤ (n : ℝ) ^ (-N) := by
    have h1 : (n : ℝ) ^ (N + 3) ≤ J ^ (B₃ * (N + 3)) := by
      rw [Real.rpow_mul hJ0.le]
      exact Real.rpow_le_rpow hn0.le hnJ (by linarith)
    have h2 : (n : ℝ) ^ (N + 3) * t ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right h1 ht0).trans ?_
      rw [ht, ← Real.rpow_add hJ0, ← Real.rpow_add hJ0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hJ (by linarith)
    have e : (n : ℝ) ^ (N + 3) = (n : ℝ) ^ N * (n : ℝ) ^ 3 := by
      rw [Real.rpow_add hn0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e, mul_assoc] at h2
    rw [Real.rpow_neg hn0.le, ← one_div, le_div_iff₀' (Real.rpow_pos_of_pos hn0 _)]
    exact h2
  have hsum : ∀ (F : Finset Λ) (f : Λ → ℝ), (∀ y ∈ F, f y ≤ t) → ∑ y ∈ F, f y ≤ (n : ℝ) ^ (-N) := by
    intro F f hf
    refine (Finset.sum_le_card_nsmul F f t hf).trans (le_trans ?_ hfin)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ ht0
    have := F.card_le_univ
    rw [hΛ] at this
    exact_mod_cast this
  exact ⟨ciSup_le fun x => hsum _ _ fun y hy => hblock x y (Finset.mem_filter.1 hy).2,
    ciSup_le fun y => hsum _ _ fun x hx => hblock x y (Finset.mem_filter.1 hx).2⟩

/-- The crude bounds `R⁻¹ ⪯ Im G_{xx} ⪯ R` at `J_0` from the lower bound at `J_-` and the block change. -/
lemma imPart_bounds {G Gm : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {R Rm b : ℝ} (x : Λ) (hG : ‖block G x x‖ ≤ R)
    (hlow : (matImPart (block Gm x x) - ((Rm⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef)
    (hdiff : ‖block (G - Gm) x x‖ ≤ b) (hR : R⁻¹ ≤ Rm⁻¹ - b) :
    (matImPart (block G x x) - ((R⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
      (((R : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart (block G x x)).PosSemidef := by
  constructor
  · have hD : ‖matImPart (block G x x) - matImPart (block Gm x x)‖ ≤ b := by
      have e : matImPart (block G x x) - matImPart (block Gm x x) = matImPart (block (G - Gm) x x) := by
        have e1 : block (G - Gm) x x = block G x x - block Gm x x := rfl
        rw [e1, matImPart, matImPart, matImPart, Matrix.conjTranspose_sub, ← smul_sub]
        congr 1
        abel
      rw [e]
      exact (QD.Lib.MatImPart.norm_matImPart_le _).trans hdiff
    have h1 := (posSemidef_of_norm_le ((isHermitian_matImPart _).sub (isHermitian_matImPart _)) hD).1
    have h2 : (((Rm⁻¹ - b - R⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := by
      have h0 : (0 : ℂ) ≤ ((Rm⁻¹ - b - R⁻¹ : ℝ) : ℂ) := by
        exact_mod_cast (by linarith : (0 : ℝ) ≤ Rm⁻¹ - b - R⁻¹)
      exact Matrix.PosSemidef.one.smul h0
    have h3 := (h1.add hlow).add h2
    convert h3 using 1
    push_cast
    module
  · exact (posSemidef_of_norm_le (isHermitian_matImPart _)
      ((QD.Lib.MatImPart.norm_matImPart_le _).trans hG)).2

end QD.Lib.M9BaseCore
