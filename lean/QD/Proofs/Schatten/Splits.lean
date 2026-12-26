module

public import QD.Proofs.Schatten.Bracket
public import QD.Lib.OrbDisplace

/-!
# The noise of a weighted displaced resolvent, split by the product rule

Steps 1 and 3 of the proof of Lemma 8.18: the weighted noise `P W^{1/2} (-(A U_ι A))^{(k)} W^{1/2} P'`
is a combination of the splits `P W^{1/2} A^{(k₁)} U_ι^{(k₂)} A^{(k₃)} W^{1/2} P'` with the coefficients `c(k₁, k₂, k₃)`, and its row
and column concatenation norms are at most the corresponding combinations of the one-split bounds.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QD.Schatten

open QD.Lib.SchattenNorm

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {ι : Type} [Fintype ι]

/-- The splits `k₁ + k₂ + k₃ = k`, enumerated by `(k₁, k₂)` with `k₁ ≤ k`, `k₂ ≤ k - k₁`. -/
def splits (k : Fin 3 → ℕ) : Finset (Σ _ : Fin 3 → ℕ, Fin 3 → ℕ) :=
  (Finset.Iic k).sigma fun j₁ => Finset.Iic (k - j₁)

/-- One split of the weighted noise. -/
noncomputable def spl (Ql Qr : Finset (Fin 3 → ℤ)) (Wf : Λ → ℝ) (γ : ℕ → ℝ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (U : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (j₁ j₂ j₃ : Fin 3 → ℕ) (i : ι) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  orbProjSet M Ql * whalf Wf * orbDisplaceNorm γ j₁ A * orbDisplaceNorm γ j₂ (U i) * orbDisplaceNorm γ j₃ A * whalf Wf *
    orbProjSet M Qr

/-- The weighted displaced matrix `W^{1/2} A^{(j)} W^{1/2}`. -/
noncomputable def wdisp (Wf : Λ → ℝ) (γ : ℕ → ℝ) (j : Fin 3 → ℕ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  whalf Wf * orbDisplaceNorm γ j A * whalf Wf

omit [Fintype ι] in
lemma noise_expand {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (k : Fin 3 → ℕ) (Ql Qr : Finset (Fin 3 → ℤ)) (Wf : Λ → ℝ)
    (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (U : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (i : ι) :
    orbProjSet M Ql * wdisp Wf γ k (-(A * U i * A)) * orbProjSet M Qr =
      ∑ x ∈ splits k, ((-splitCoeff γ x.1 x.2 (k - x.1 - x.2) : ℝ) : ℂ) • spl Ql Qr Wf γ A U x.1 x.2 (k - x.1 - x.2) i := by
  rw [wdisp, QD.Lib.OrbDisplace.orbDisplaceNorm_neg, QD.Lib.orbDisplaceNorm_mul_mul hγ, splits, Finset.sum_sigma]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Finset.sum_neg_distrib, spl, Complex.ofReal_neg, neg_smul, Matrix.mul_assoc]

lemma splitCoeff_nonneg' {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (x : Σ _ : Fin 3 → ℕ, Fin 3 → ℕ) (k : Fin 3 → ℕ) :
    0 ≤ splitCoeff γ x.1 x.2 (k - x.1 - x.2) :=
  QD.Lib.splitCoeff_nonneg hγ _ _ _

lemma mem_splits {k : Fin 3 → ℕ} {x : Σ _ : Fin 3 → ℕ, Fin 3 → ℕ} : x ∈ splits k ↔ x.1 ≤ k ∧ x.2 ≤ k - x.1 := by
  simp [splits, Finset.mem_sigma]

lemma twoRes_conjTranspose_re_swap (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    (twoRes Aᴴ Aᴴᴴ y x).re = (twoRes A Aᴴ x y).re := by
  rw [QD.Lib.Resolvent.twoRes_conjTranspose, QD.Lib.Resolvent.twoRes_conjTranspose, Complex.ofReal_re,
    Complex.ofReal_re, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [conjTranspose_apply, norm_star]

variable [DecidableEq ι]

/-- **Row norm of the weighted noise** (proof of Lemma 8.18). -/
lemma rnorm_noise_le (hSI : QD.SchattenInequalities.Stmt) {q : ℝ} (hq : 1 ≤ q) (S : Matrix Λ Λ ℝ)
    (hS : ∀ x y, 0 ≤ S x y) (Wf img : Λ → ℝ) (hW : ∀ x, 0 ≤ Wf x) (hWf : ∀ x, Wf x = ∑ y, S x y * img y)
    {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) {C : ℝ} (hC : 0 ≤ C)
    (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (U : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hbr : ∀ j : Fin 3 → ℕ, ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (((C * (γ (multiIndexAbs j) ^ 2)⁻¹ : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) -
        ∑ i, orbDisplaceNorm γ j (U i) * Z * (orbDisplaceNorm γ j (U i))ᴴ).PosSemidef)
    (k : Fin 3 → ℕ) (w : (Fin 3 → ℕ) → ℝ) (hw0 : ∀ j, 0 ≤ w j)
    (hwj : ∀ j, j ≤ k → ∀ y, ∑ x, Wf x * (((displacementMonomial j (x.1 - y.1) : ℝ)) ^ 2 / γ (multiIndexAbs j) ^ 2) *
      (twoRes A Aᴴ y x).re ≤ w j * img y)
    (Ql Qr : Finset (Fin 3 → ℤ)) :
    rnorm q (fun i => orbProjSet M Ql * wdisp Wf γ k (-(A * U i * A)) * orbProjSet M Qr) ≤
      ∑ x ∈ splits k, splitCoeff γ x.1 x.2 (k - x.1 - x.2) *
        (√(C * (γ (multiIndexAbs x.2) ^ 2)⁻¹ * w (k - x.1 - x.2)) *
          schattenNorm (2 * q) (orbProjSet M Ql * wdisp Wf γ x.1 A)) := by
  simp only [noise_expand hγ]
  refine (rnorm_sum_le hSI hq _ _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (splitCoeff_nonneg' hγ x k)]
  refine mul_le_mul_of_nonneg_left ?_ (splitCoeff_nonneg' hγ x k)
  have hγ2 : 0 ≤ C * (γ (multiIndexAbs x.2) ^ 2)⁻¹ := by positivity
  have e : spl Ql Qr Wf γ A U x.1 x.2 (k - x.1 - x.2) = fun i =>
      (orbProjSet M Ql * whalf Wf * orbDisplaceNorm γ x.1 A) * orbDisplaceNorm γ x.2 (U i) *
        (orbDisplaceNorm γ (k - x.1 - x.2) A * whalf Wf * orbProjSet M Qr) := by
    funext i
    simp only [spl, Matrix.mul_assoc]
  have hw : ∀ z, ∑ y, S z y * rST (orbDisplaceNorm γ (k - x.1 - x.2) A * whalf Wf * orbProjSet M Qr) y ≤
      w (k - x.1 - x.2) * Wf z := by
    intro z
    rw [hWf z, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have h1 := rST_right_le γ (k - x.1 - x.2) A Wf hW Qr y
    have h2 := hwj (k - x.1 - x.2) (tsub_le_self.trans tsub_le_self) y
    calc S z y * rST _ y ≤ S z y * (w (k - x.1 - x.2) * img y) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (hS z y)
      _ = w (k - x.1 - x.2) * (S z y * img y) := by ring
  rw [e]
  refine (rnorm_split_le S Wf hW (fun i => orbDisplaceNorm γ x.2 (U i)) hγ2 (hw0 _) (by linarith) _ _
    (hbr x.2) hw).trans_eq ?_
  simp only [wdisp, Matrix.mul_assoc]

/-- **Column norm of the weighted noise** (proof of Lemma 8.18). -/
lemma cnorm_noise_le (hSI : QD.SchattenInequalities.Stmt) {q : ℝ} (hq : 1 ≤ q) (S : Matrix Λ Λ ℝ)
    (hS : ∀ x y, 0 ≤ S x y) (Wf img : Λ → ℝ) (hW : ∀ x, 0 ≤ Wf x) (hWf : ∀ x, Wf x = ∑ y, S x y * img y)
    {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) {C : ℝ} (hC : 0 ≤ C)
    (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (U : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hbr : ∀ j : Fin 3 → ℕ, ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (((C * (γ (multiIndexAbs j) ^ 2)⁻¹ : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) -
        ∑ i, (orbDisplaceNorm γ j (U i))ᴴ * Z * orbDisplaceNorm γ j (U i)).PosSemidef)
    (k : Fin 3 → ℕ) (w : (Fin 3 → ℕ) → ℝ) (hw0 : ∀ j, 0 ≤ w j)
    (hwj : ∀ j, j ≤ k → ∀ y, ∑ x, Wf x * (((displacementMonomial j (x.1 - y.1) : ℝ)) ^ 2 / γ (multiIndexAbs j) ^ 2) *
      (twoRes A Aᴴ x y).re ≤ w j * img y)
    (Ql Qr : Finset (Fin 3 → ℤ)) :
    cnorm q (fun i => orbProjSet M Ql * wdisp Wf γ k (-(A * U i * A)) * orbProjSet M Qr) ≤
      ∑ x ∈ splits k, splitCoeff γ x.1 x.2 (k - x.1 - x.2) *
        (√(C * (γ (multiIndexAbs x.2) ^ 2)⁻¹ * w x.1) *
          schattenNorm (2 * q) (wdisp Wf γ (k - x.1 - x.2) A * orbProjSet M Qr)) := by
  simp only [noise_expand hγ]
  refine (cnorm_sum_le hSI hq _ _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (splitCoeff_nonneg' hγ x k)]
  refine mul_le_mul_of_nonneg_left ?_ (splitCoeff_nonneg' hγ x k)
  have hγ2 : 0 ≤ C * (γ (multiIndexAbs x.2) ^ 2)⁻¹ := by positivity
  have e : spl Ql Qr Wf γ A U x.1 x.2 (k - x.1 - x.2) = fun i =>
      (orbProjSet M Ql * whalf Wf * orbDisplaceNorm γ x.1 A) * orbDisplaceNorm γ x.2 (U i) *
        (orbDisplaceNorm γ (k - x.1 - x.2) A * whalf Wf * orbProjSet M Qr) := by
    funext i
    simp only [spl, Matrix.mul_assoc]
  have hw : ∀ z, ∑ y, S z y * rST (orbProjSet M Ql * whalf Wf * orbDisplaceNorm γ x.1 A)ᴴ y ≤ w x.1 * Wf z := by
    intro z
    rw [hWf z, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have h1 := rST_left_le γ x.1 A Wf hW Ql y
    have h2 := hwj x.1 (mem_splits.1 hx).1 y
    calc S z y * rST _ y ≤ S z y * (w x.1 * img y) := mul_le_mul_of_nonneg_left (h1.trans h2) (hS z y)
      _ = w x.1 * (S z y * img y) := by ring
  rw [e]
  refine (cnorm_split_le S Wf hW (fun i => orbDisplaceNorm γ x.2 (U i)) hγ2 (hw0 _) (by linarith) _ _
    (hbr x.2) hw).trans_eq ?_
  simp only [wdisp, Matrix.mul_assoc]

end QD.Schatten
