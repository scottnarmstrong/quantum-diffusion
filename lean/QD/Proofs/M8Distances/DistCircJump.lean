module

public import QD.Proofs.M8Distances.DistJump
public import QD.Proofs.M8Distances.RelDeriv
public import QD.Statements.M1.M1Sums
public import QD.Lib.FContinuationShared
public import QD.Lib.OrbSiteFacts

/-!
# Lemma 13.8: the jump of the distance from the walk, term by term (proof of Lemma 13.8)

"The diagonal removed in centering has relative change at most `C‖∂g‖_∞` by the second bound in (5.29). Integrate the
derivative and use (13.18) for the uncorrected terms. … Thus both distances change by at most `ℓ_in^{-700}`."

* `distOpp_jump_of_terms`: the distance from a fixed reference grows by at most `e₁ + e₂ + e₃ + e₄`, the bounds of the trace
  term, the two-resolvent term, the relative change of `C°` and that of the diagonal (`distOpp_jump_le`,
  `relNorm_centredC_sub_le`).
* `relNorm_diag_jump_le`: the diagonal term is `≤ C‖𝒬(v' - v)‖ ≤ Cδ` when `|v'ₓ - vₓ| ≤ δ` (last clause of `QD.M1Sums.Stmt`,
  both data Ward pairs).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator

namespace QD.M8Distances

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **The jump of the distance from the walk from bounds on its four terms.** -/
lemma distOpp_jump_of_terms (S : Matrix σ σ ℝ) (𝒬 : Matrix σ σ ℂ) (τ : ℝ) (Δ vs : ℂ) (v v' w : σ → ℂ)
    (X X' K : Matrix σ σ ℂ) {e₁ e₂ e₃ e₄ : ℝ} (h₂0 : 0 ≤ e₂) (h₃0 : 0 ≤ e₃) (h₄0 : 0 ≤ e₄)
    (h₁ : ‖Matrix.diagonal (fun x => v' x - v x) * 𝒬‖ ≤ e₁) (h₂ : (τ + ‖Δ‖) * ‖X' - X‖ ≤ e₂)
    (h₃ : relNorm (energyForm S τ ‖Δ‖)
      (centredCirc S τ Δ vs X' (transformT 𝒬 τ Δ vs v') - centredCirc S τ Δ vs X (transformT 𝒬 τ Δ vs v)) ≤
        ENNReal.ofReal e₃)
    (h₄ : relNorm (energyForm S τ ‖Δ‖)
      ((centredC S τ X' (transformT 𝒬 τ Δ vs v') - centredCirc S τ Δ vs X' (transformT 𝒬 τ Δ vs v')) -
        (centredC S τ X (transformT 𝒬 τ Δ vs v) - centredCirc S τ Δ vs X (transformT 𝒬 τ Δ vs v))) ≤
        ENNReal.ofReal e₄) :
    distOpp S 𝒬 τ Δ vs v' X' w K ≤ distOpp S 𝒬 τ Δ vs v X w K + ENNReal.ofReal (e₁ + e₂ + e₃ + e₄) := by
  have h₁0 : 0 ≤ e₁ := (norm_nonneg _).trans h₁
  refine (distOpp_jump_le S 𝒬 τ Δ vs v v' w X X' K).trans (add_le_add le_rfl ?_)
  have hc := (relNorm_centredC_sub_le (energyForm S τ ‖Δ‖) S τ Δ vs X X' (transformT 𝒬 τ Δ vs v)
    (transformT 𝒬 τ Δ vs v')).trans (add_le_add h₃ h₄)
  rw [ENNReal.ofReal_add (by linarith) h₄0, ENNReal.ofReal_add (by linarith) h₃0, ENNReal.ofReal_add h₁0 h₂0,
    add_assoc (ENNReal.ofReal e₁ + ENNReal.ofReal e₂)]
  exact add_le_add (add_le_add (ENNReal.ofReal_le_ofReal h₁) (ENNReal.ofReal_le_ofReal h₂)) hc

/-- **The diagonal term of the jump** (proof of Lemma 13.8, last clause of Lemma 5.8): for Ward pairs `(v, X)`, `(v', X')` of
the
conjugate pair at `z`, `‖Δdiag‖_{τ,|Δ|} ≤ C‖𝒬(v' - v)‖ ≤ Cδ` when `|v'ₓ - vₓ| ≤ δ`. -/
theorem relNorm_diag_jump_le (hSums : QD.M1Sums.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Λ : Finset (Fin 3 → ℤ)), IsBox Λ → ∀ c : Cond, (∀ x j, cstar ≤ c x j) →
    (∀ x, c.degree x ≤ 1 / 2) → ∀ (𝒢 : Finpartition Λ) (z : ℂ), z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let Δ := specGap z (conj z)
    let vs := vStarPair (scStieltjes z) (scStieltjes (conj z))
    ∀ (v v' : Λ → ℂ) (X X' : Matrix Λ Λ ℂ), WardPair S (1 - t) Δ v X → WardPair S (1 - t) Δ v' X' →
    ∀ δ : ℝ, 0 ≤ δ → (∀ x, ‖v' x - v x‖ ≤ δ) →
      relNorm (energyForm S (1 - t) ‖Δ‖)
        ((centredC S (1 - t) X' (transformT 𝒬 (1 - t) Δ vs v') - centredCirc S (1 - t) Δ vs X' (transformT 𝒬 (1 - t) Δ vs v')) -
          (centredC S (1 - t) X (transformT 𝒬 (1 - t) Δ vs v) - centredCirc S (1 - t) Δ vs X (transformT 𝒬 (1 - t) Δ vs v))) ≤
        ENNReal.ofReal (C * δ) := by
  obtain ⟨C, hC, h⟩ := hSums cstar hc0 hc1 a b ha hab hb
  refine ⟨C, hC, fun Λ hΛ c hc hdeg 𝒢 z hre him him1 t ht0 ht1 => ?_⟩
  intro S 𝒬 Δ vs v v' X X' hW hW' δ hδ0 hδ
  have h2 := h Λ hΛ c hc hdeg 𝒢 z.re z.re z.im hre hre him.le him1 t ht0 ht1
  have hz1 : (⟨z.re, z.im⟩ : ℂ) = z := Complex.eta z
  have hz2 : (⟨z.re, -z.im⟩ : ℂ) = conj z := Complex.ext (by simp) (by simp)
  dsimp only at h2
  simp only [him, ↓reduceIte] at h2
  rw [hz1, hz2] at h2
  have hpos : 0 < ‖specGap z (conj z)‖ + (1 - t) := by
    rw [QD.Lib.OrbSiteFacts.specGap_conj_self, Complex.norm_real, Real.norm_eq_abs, abs_of_pos him]
    linarith
  have h3 := ((h2 hpos v' X' hW').2 v X hW).2.2
  refine h3.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC.le))
  exact (pi_norm_le_iff_of_nonneg hδ0).2 fun x =>
    QD.Lib.FContinuationShared.norm_cellAverage_mulVec_apply_le 𝒢 (w := v' - v) (fun y => hδ y) x

end QD.M8Distances
