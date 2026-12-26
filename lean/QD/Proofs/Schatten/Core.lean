module

public import QD.Proofs.Schatten.Cases
public import QD.Proofs.Schatten.Mart

/-!
# The forcing and the martingale coefficients of the weighted noise, with the cut (Steps 1-4)

The row and the column concatenation norms of the weighted noise `P Φ_k(-(A U_ι A)) P' + (far part)` are bounded by the leading
pure split, the small splits, the mixed splits and the far part (proof of Lemma 8.18); the martingale coefficients by the sum of
the
splits in amplitude.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QD.Schatten

open QD.Lib.SchattenNorm

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The bounds of the factors `‖P Φ_j‖` (or `‖Φ_j P'‖`) used in Step 3. -/
def NFacts (N : (Fin 3 → ℕ) → ℝ) (k : Fin 3 → ℕ) (q : ℕ) (Nt N0 Nall Nmix : ℝ) : Prop :=
  N k ≤ Nt ∧ N 0 ≤ N0 ∧ (∀ j, j ≤ k → N j ≤ Nall) ∧ (∀ j, j ≤ k → multiIndexAbs j < q → N j ≤ Nmix)

/-- The bound of Step 3. -/
noncomputable def stepE (C Wt Wr Wh h Nt N0 Nall Nmix : ℝ) (q : ℕ) (γ : ℕ → ℝ) (k : Fin 3 → ℕ) : ℝ :=
  √(C * Wt) * Nt + ((√(C * (h ^ 2)⁻¹ * Wr) * Nall + √(C * Wh) * N0 +
    (if multiIndexAbs k ≤ q then √(C * Wt) * Nmix else 0)) * threeS γ k +
    (if multiIndexAbs k ≤ q then 0 else √(C * Wr) * Nall) * threeM γ k)

/-- **The forcing** (Steps 1-3): both concatenation norms of the weighted noise. -/
lemma forcing_core (hSI : QD.SchattenInequalities.Stmt) {qr : ℝ} (hq : 1 ≤ qr) (S : Matrix Λ Λ ℝ)
    (hS : ∀ x y, 0 ≤ S x y) (Wf img : Λ → ℝ) (hW : ∀ x, 0 ≤ Wf x) (hWf : ∀ x, Wf x = ∑ y, S x y * img y)
    {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hγ0 : γ 0 = 1) {h : ℝ} (hh : 0 < h) (hγh : ∀ n, 1 ≤ n → h ≤ γ n)
    {C : ℝ} (hC : 0 ≤ C) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (U : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hbr : ∀ j : Fin 3 → ℕ, ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (((C * (γ (multiIndexAbs j) ^ 2)⁻¹ : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) -
        ∑ i, orbDisplaceNorm γ j (U i) * Z * (orbDisplaceNorm γ j (U i))ᴴ).PosSemidef ∧
      (((C * (γ (multiIndexAbs j) ^ 2)⁻¹ : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) -
        ∑ i, (orbDisplaceNorm γ j (U i))ᴴ * Z * orbDisplaceNorm γ j (U i)).PosSemidef)
    {k : Fin 3 → ℕ} (hk : k ≠ 0) (w : (Fin 3 → ℕ) → ℝ) (hw0 : ∀ j, 0 ≤ w j)
    (hwr : ∀ j, j ≤ k → ∀ y, ∑ x, Wf x * (((displacementMonomial j (x.1 - y.1) : ℝ)) ^ 2 / γ (multiIndexAbs j) ^ 2) *
      (twoRes A Aᴴ y x).re ≤ w j * img y)
    (hwc : ∀ j, j ≤ k → ∀ y, ∑ x, Wf x * (((displacementMonomial j (x.1 - y.1) : ℝ)) ^ 2 / γ (multiIndexAbs j) ^ 2) *
      (twoRes A Aᴴ x y).re ≤ w j * img y)
    {Wt Wr Wh : ℝ} {q : ℕ} (hWt : ∀ j, w j ≤ Wt) (hWr : ∀ j, w j ≤ Wr) (hWh : ∀ j, q ≤ multiIndexAbs j → w j ≤ Wh)
    (hkq : q ≤ multiIndexAbs k) (Ql Qr : Finset (Fin 3 → ℤ)) {Nt N0 Nall Nmix : ℝ}
    (hNl : NFacts (fun j => schattenNorm (2 * qr) (orbProjSet M Ql * wdisp Wf γ j A)) k q Nt N0 Nall Nmix)
    (hNr : NFacts (fun j => schattenNorm (2 * qr) (wdisp Wf γ j A * orbProjSet M Qr)) k q Nt N0 Nall Nmix)
    (Far : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {τ : ℝ} (hFr : rnorm qr Far ≤ τ) (hFc : cnorm qr Far ≤ τ) :
    rnorm qr (fun i => orbProjSet M Ql * wdisp Wf γ k (-(A * U i * A)) * orbProjSet M Qr + Far i) ≤
        stepE C Wt Wr Wh h Nt N0 Nall Nmix q γ k + τ ∧
      cnorm qr (fun i => orbProjSet M Ql * wdisp Wf γ k (-(A * U i * A)) * orbProjSet M Qr + Far i) ≤
        stepE C Wt Wr Wh h Nt N0 Nall Nmix q γ k + τ := by
  obtain ⟨hl1, hl2, hl3, hl4⟩ := hNl
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hNr
  constructor
  · refine (rnorm_add_le hSI hq _ _).trans (add_le_add ?_ hFr)
    refine (rnorm_noise_le hSI hq S hS Wf img hW hWf hγ hC A U (fun j Z hZ => (hbr j Z hZ).1) k w hw0 hwr Ql Qr).trans ?_
    exact row_sum_le (w := w) (N := fun j => schattenNorm (2 * qr) (orbProjSet M Ql * wdisp Wf γ j A)) hγ hγ0 hh hγh hC
      hw0 (fun j => schattenNorm_nonneg _ _) hWt hWr hWh hk hkq hl1 hl2 hl3 hl4
  · refine (cnorm_add_le hSI hq _ _).trans (add_le_add ?_ hFc)
    refine (cnorm_noise_le hSI hq S hS Wf img hW hWf hγ hC A U (fun j Z hZ => (hbr j Z hZ).2) k w hw0 hwc Ql Qr).trans ?_
    exact col_sum_le (w := w) (N := fun j => schattenNorm (2 * qr) (wdisp Wf γ j A * orbProjSet M Qr)) hγ hγ0 hh hγh hC
      hw0 (fun j => schattenNorm_nonneg _ _) hWt hWr hWh hk hkq hr1 hr2 hr3 hr4

end QD.Schatten
