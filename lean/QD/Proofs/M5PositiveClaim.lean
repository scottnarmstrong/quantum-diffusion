module

public import QD.Statements.M5.M5PositiveClaim
public import QD.Statements.M5.Products
public import QD.Statements.M5.M5ImaginaryClaim
public import QD.Lib.PosProducts
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Proof of `QD.M5PositiveClaim.Stmt` (`M5PositiveClaim`)

§9.2. The first assertion of Proposition 9.3 is applied to `Y` and to `-𝒦`. For (9.11)
the product of the first `q - 1` eigenvalues of `Γ` is at most `ς(Γ)`, and each later one is at most `λ_q(Γ)`.
-/

public section

open scoped Matrix ComplexOrder

namespace QD.M5PositiveClaim

open QD.Lib.PosProducts

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

theorem proof : QD.Products.Stmt → QD.M5ImaginaryClaim.Stmt → QD.M5PositiveClaim.Stmt := by
  intro hP hIm ι _ _ H hH z hz I
  obtain ⟨-, -, -, -, hpos, hImY, -⟩ := hIm.1 ι H hH z hz I
  have hprod := hP.2 ι H hH z hz I
  have hΓdef : compressionGamma H z I = -matImPart (compressionInverse H z I) := rfl
  set Y := compressedResolvent H z I
  set K := compressionInverse H z I
  set Γ := compressionGamma H z I
  have hΓ : Γ.PosSemidef := by
    have h1 : (((z.im : ℝ) : ℂ) • (1 : Matrix I I ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by exact_mod_cast hz.le)
    simpa using hpos.add h1
  have hY : varsigma (matImPart Y) ≤ varsigma Y := by
    refine hP.1 I Y ?_
    rw [hImY]
    exact hΓ.conjTranspose_mul_mul_same Y
  have hneg : matImPart (-K) = Γ := by
    rw [hΓdef]
    simp only [matImPart, Matrix.conjTranspose_neg]
    module
  have hΓK : varsigma Γ ≤ varsigma K := by
    have h := hP.1 I (-K) (hneg ▸ hΓ)
    rw [hneg] at h
    refine h.trans_eq ?_
    simp only [varsigma, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  refine ⟨hY, hΓK, fun q k hq hqk hk => ?_⟩
  have hcard : Fintype.card I = I.card := Fintype.card_coe I
  have hfirst : ∏ j ∈ Finset.Ico 1 q, eigDesc Γ j ≤ varsigma K := by
    have h := prod_eigDesc_le_varsigma hΓ (m := q - 1) (by omega)
    rw [← Finset.Ico_add_one_right_eq_Icc, Nat.sub_add_cancel hq] at h
    exact h.trans hΓK
  have hrest : ∏ j ∈ Finset.Ico q (k + 1), eigDesc Γ j ≤ eigDesc Γ q ^ (k - q + 1) := by
    have h : ∏ j ∈ Finset.Ico q (k + 1), eigDesc Γ j ≤ ∏ _j ∈ Finset.Ico q (k + 1), eigDesc Γ q := by
      refine Finset.prod_le_prod₀ (fun j hj => ?_) fun j hj => ?_
      all_goals
        have hj' := Finset.mem_Ico.1 hj
        have h2 := eigDesc_nonneg_antitone hΓ hq hj'.1 (by omega)
      exacts [h2.1, h2.2]
    rwa [Finset.prod_const, Nat.card_Ico, show k + 1 - q = k - q + 1 by omega] at h
  have hsplit : ∏ j ∈ Finset.Icc 1 k, eigDesc Γ j ≤ varsigma K * eigDesc Γ q ^ (k - q + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.prod_Ico_consecutive (eigDesc Γ) hq (by omega : q ≤ k + 1)]
    refine mul_le_mul hfirst hrest (Finset.prod_nonneg fun j hj => ?_) ((Finset.prod_nonneg fun j hj => ?_).trans hfirst)
    · have hj' := Finset.mem_Ico.1 hj
      exact (eigDesc_nonneg_antitone hΓ (i := j) (by omega) le_rfl (by omega)).1
    · have hj' := Finset.mem_Ico.1 hj
      exact (eigDesc_nonneg_antitone hΓ (i := j) hj'.1 le_rfl (by omega)).1
  rw [mul_assoc]
  exact (hprod k (hq.trans hqk) hk).trans (mul_le_mul_of_nonneg_left hsplit (sq_nonneg _))

end QD.M5PositiveClaim
