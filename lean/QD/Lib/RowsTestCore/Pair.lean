module

public import QD.Defs.M13.RowsEvent
public import QD.Lib.UpperExists
public import QD.Lib.UpperUniqueHermitian
public import QD.Lib.Walk
public import QD.Defs.M2.ItoIntegral

/-!
# Lemma 18.6: the quantities of one prescribed pair with fixed inputs and test (proof of Lemma 18.6)

For two resolvent paths `G₂, G₁` (functions of the time), fixed inputs `ψ₂, ψ₁`, the sampled test `f_r` and the start `s_b` of
the last interval: the row `Y`, the matrix `X`, the continuation `X̄₁` of `X_{s_b}` to time one, the adapted test `f̃_s`
(18.13), the drift of `Y_s f̃_s` in (18.15) (before the cancellation), its variance density, and the difference
`Y₁ f_r - Y_{s_b} f̃_{s_b} - ∫ drift` that is the martingale part. `upSel` selects the upper solution (it exists for a Hermitian
input, `QD.Lib.UpperExists.upper_exists`, and is unique).
-/

@[expose] public section

open scoped Matrix NNReal

namespace QD.Lib.RowsTestCore

open QD.M13 (rowPair signedRes)

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The upper solution at `(t, z)` for the input `H`, when one exists (it does for a Hermitian input, `Im z > 0`, `t ∈ [0, 1]`). -/
noncomputable def upSel (S : Matrix Λ Λ ℝ) (t : ℝ) (z : ℂ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Λ → ℂ :=
  open Classical in if h : ∃ g, IsUpperSolution H S t z g then h.choose else 0

/-- The upper solution selected for a Hermitian input. -/
lemma upSel_spec (hM : 0 < M) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ}
    (hz : 0 < z.im) : IsUpperSolution H (walkMatrix c Λ) t z (upSel (walkMatrix c Λ) t z H) := by
  have hS := QD.Lib.Walk.walkMatrix_nonneg (Λ := Λ) hc hdeg
  obtain ⟨g, hg, him⟩ := QD.Lib.UpperExists.upper_exists hM hH hS
    (QD.Lib.UpperUniqueHermitian.wardFacts_of_hermitian hM hH _) ht0 ht1 z hz
  have hex : ∃ g, IsUpperSolution H (walkMatrix c Λ) t z g := ⟨g, hz, hg, him⟩
  unfold upSel
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

/-- The selected upper solution is every upper solution. -/
lemma upSel_eq (hM : 0 < M) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ}
    {g : Λ → ℂ} (hg : IsUpperSolution H (walkMatrix c Λ) t z g) : upSel (walkMatrix c Λ) t z H = g :=
  QD.Lib.UpperUniqueHermitian.upperSolution_unique hM hH hc hdeg ht0 ht1 (upSel_spec hM hc hdeg hH ht0 ht1 hg.1) hg

/-- The signed resolvent of the path `Hs` at the selected upper solution. -/
noncomputable def rawG (S : Matrix Λ Λ ℝ) (Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z : ℂ) (up : Bool) (t : ℝ≥0) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  signedRes up (shiftedResolvent (Hs t) S t z (upSel S t z (Hs t)))

/-- The fixed data of one prescribed pair: the walk, the inputs, the sampled test and the start `s_b` of the last interval. -/
structure Pair (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) where
  /-- The walk `S`. -/
  S : Matrix Λ Λ ℝ
  /-- The input `ψ₂` (left). -/
  ψ₂ : Λ × Fin M → ℂ
  /-- The input `ψ₁` (right). -/
  ψ₁ : Λ × Fin M → ℂ
  /-- The sampled test `f_r`. -/
  fr : Λ → ℂ
  /-- The start `s_b` of the last interval. -/
  sb : ℝ≥0

namespace Pair

variable (D : Pair Λ M) (G₂ G₁ : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)

/-- The row `Y_t`. -/
def Y (t : ℝ≥0) : Λ → ℂ := rowVector (G₂ t) (G₁ t) D.ψ₂ D.ψ₁

/-- The continuation `X̄₁` of `X_{s_b}` to time one. -/
noncomputable def Xb : Matrix Λ Λ ℂ := continuation D.S (1 - D.sb) (twoRes (G₂ D.sb) (G₁ D.sb))

/-- The vector `S X̄₁ f_r`. -/
noncomputable def bvec : Λ → ℂ := cplx D.S *ᵥ (D.Xb G₂ G₁ *ᵥ D.fr)

/-- The adapted test `f̃_t = f_r + (1 - t) S X̄₁ f_r` (18.13). -/
noncomputable def ft (t : ℝ≥0) : Λ → ℂ := adaptedTest D.S (1 - t) (D.Xb G₂ G₁) D.fr

/-- The drift of `Y_t f̃_t`: `(Y S X + Y^d) f̃ - Y S X̄₁ f_r`. -/
noncomputable def drift (t : ℝ≥0) : ℂ :=
  rowPair (D.Y G₂ G₁ t ᵥ* cplx D.S ᵥ* twoRes (G₂ t) (G₁ t)) (D.ft G₂ G₁ t) +
    rowPair (rowDrift D.S t (G₂ t) (G₁ t) D.ψ₂ D.ψ₁) (D.ft G₂ G₁ t) - rowPair (D.Y G₂ G₁ t) (D.bvec G₂ G₁)

/-- The variance density `∑_ι |Y^m_ι f̃|²`. -/
noncomputable def var (t : ℝ≥0) : ℝ :=
  ∑ ι : CubeDirection Λ M, ‖rowPair (rowNoise D.S t (G₂ t) (G₁ t) D.ψ₂ D.ψ₁ ι) (D.ft G₂ G₁ t)‖ ^ 2

/-- The martingale part `Y₁ f_r - Y_{s_b} f̃_{s_b} - ∫_{s_b}^1 drift`. -/
noncomputable def mart : ℂ :=
  rowPair (D.Y G₂ G₁ 1) D.fr - rowPair (D.Y G₂ G₁ D.sb) (D.ft G₂ G₁ D.sb) - timeIntegral (fun s => D.drift G₂ G₁ s) D.sb 1

end Pair

end QD.Lib.RowsTestCore
