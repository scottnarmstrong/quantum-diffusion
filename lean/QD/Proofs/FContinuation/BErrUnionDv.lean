module

public import QD.Proofs.FContinuation.BStep2Tail
public import QD.Lib.CellAverage
public import QD.Proofs.FContinuation.BErrUnionIn

/-!
# Proposition 11.5, part (b): the trace bound `dv` from clause (a)

Source: ("This also bounds the change of the trace in the maximum norm") and ("Its relative change is
at most `C‖𝒬(v_{s₂} - v_{s₁})‖_∞`"). On the good event of part (a) every diagonal block of `G` changes by at most `d` between
`s₁` and `s₂`; the trace field is the normalized trace of the diagonal block (`|g(s₂) - g(s₁)| ≤ ‖block (G s₂ - G s₁) x x‖`,
`norm_siteTrace_le`), so `v = (g(z₁) - conj g(z₂))/(2i)` changes by at most `d` at every site (`norm_traceGap_sub_le`), and the
cell average `𝒬` keeps the maximum norm (`QD.Lib.FContinuationShared.norm_cellAverage_mulVec_apply_le`): `hq` of `bErr_of_step2` with `dv = d` (`hq_of_blocks`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.FContinuation

open QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The normalized trace at a site is at most the norm of the diagonal block. -/
lemma norm_siteTrace_le (hM : 0 < M) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    ‖siteTrace Z x‖ ≤ matOpNorm (block Z x x) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hb : ∀ a : Fin M, ‖Z (x, a) (x, a)‖ ≤ matOpNorm (block Z x x) := fun a => QD.Lib.Walk.norm_entry_le_norm (block Z x x) a a
  rw [siteTrace, norm_mul, norm_inv, Complex.norm_natCast]
  calc (M : ℝ)⁻¹ * ‖∑ a : Fin M, Z (x, a) (x, a)‖ ≤ (M : ℝ)⁻¹ * ∑ _a : Fin M, matOpNorm (block Z x x) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => hb a)) (by positivity)
    _ = matOpNorm (block Z x x) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- The change of `v = (g₁ - conj g₂)/(2i)` at a site is at most the larger change of the two traces. -/
lemma norm_traceGap_sub_le {a₁ b₁ a₂ b₂ : ℂ} {d : ℝ} (h₁ : ‖a₂ - a₁‖ ≤ d) (h₂ : ‖b₂ - b₁‖ ≤ d) :
    ‖(a₂ - conj b₂) / (2 * Complex.I) - (a₁ - conj b₁) / (2 * Complex.I)‖ ≤ d := by
  have e : (a₂ - conj b₂) / (2 * Complex.I) - (a₁ - conj b₁) / (2 * Complex.I) =
      ((a₂ - a₁) - conj (b₂ - b₁)) / (2 * Complex.I) := by
    rw [map_sub]
    ring
  rw [e]
  refine (norm_div_two_I_le _ _).trans ?_
  rw [Complex.norm_conj]
  linarith

/-- **The trace bound `dv`** from the change of the diagonal blocks (clause (a)): for trace fields that are the site traces of
`G` at `s₁` and `s₂`. -/
lemma hq_of_blocks (hM : 0 < M) (𝒢 : Finpartition Λ) {G₁ G₂ G₁' G₂' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g₁ g₂ g₁' g₂' : Λ → ℂ} {d : ℝ} (e₁ : ∀ x, g₁ x = siteTrace G₁ x) (e₂ : ∀ x, g₂ x = siteTrace G₂ x)
    (e₁' : ∀ x, g₁' x = siteTrace G₁' x) (e₂' : ∀ x, g₂' x = siteTrace G₂' x)
    (h₁ : ∀ x, matOpNorm (block (G₁' - G₁) x x) ≤ d) (h₂ : ∀ x, matOpNorm (block (G₂' - G₂) x x) ≤ d) (x : Λ) :
    ‖(cellAverage 𝒢 *ᵥ fun y => traceGap g₁' (fun y => conj (g₂' y)) y - traceGap g₁ (fun y => conj (g₂ y)) y) x‖ ≤
      d := by
  refine QD.Lib.FContinuationShared.norm_cellAverage_mulVec_apply_le 𝒢 (fun y => ?_) x
  have hs : ∀ (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (a b : Λ → ℂ), (∀ x, a x = siteTrace A x) →
      (∀ x, b x = siteTrace B x) → (∀ x, matOpNorm (block (B - A) x x) ≤ d) → ‖b y - a y‖ ≤ d := by
    intro A B a b ea eb hd
    have e : b y - a y = siteTrace (B - A) y := by
      rw [ea, eb, siteTrace, siteTrace, siteTrace, ← mul_sub, ← Finset.sum_sub_distrib]
      rfl
    rw [e]
    exact (norm_siteTrace_le hM _ y).trans (hd y)
  exact norm_traceGap_sub_le (hs _ _ _ _ e₁ e₁' h₁) (hs _ _ _ _ e₂ e₂' h₂)

end QD.FContinuation
