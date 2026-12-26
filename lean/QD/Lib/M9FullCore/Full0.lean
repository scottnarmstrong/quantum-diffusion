module

public import QD.Lib.M9FullCore.Tiled
public import QD.Lib.M9FullCore.Loc

/-!
# Lemma 14.20: the weighted errors of the cube from row agreement with subcubes

proof of Lemma 14.20 (step 2): near every site the rows of the cube's resolvent agree with those of a subcube
(Lemma 6.17), and the reference kernels agree (their series in `S`); the subcube's weighted error, truncated at the radius
`r`, is at most its full weighted error plus its far part, bounded by its block tails. `QD.Lib.M9FullCore.norm_wt_twoRes_le` then bounds
the cube's weighted error.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Lib.M9FullCore

variable {Λ₁ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma norm_block_le_mul_siteProj (A : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) (w y : Λ₁) :
    ‖block A w y‖ ≤ ‖A * siteProj M y‖ := by
  rw [← norm_block_conjTranspose]
  refine (norm_block_le_siteProj_mul Aᴴ y w).trans (le_of_eq ?_)
  rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hP : (siteProj M y)ᴴ = siteProj M y := by
    rw [siteProj, Matrix.diagonal_conjTranspose]
    congr 1
    funext p
    by_cases hp : p.1 = y <;> simp [hp]
  rw [hP]

lemma norm_sg {n : Type*} [Fintype n] [DecidableEq n] (σ : Bool) (G : Matrix n n ℂ) : ‖sg σ G‖ = ‖G‖ := by
  cases σ
  · exact Matrix.l2_opNorm_conjTranspose G
  · rfl

/-- **The weighted error of the cube** from row agreement with subcubes near every site. -/
theorem norm_wt_full_le (hM : 1 ≤ M) (a : Fin 3 → ℤ) {L : ℕ} (hL : 0 < L) {r : ℝ} (hrL : r ≤ L)
    (ω : (Fin 3 → ℤ) → ℂ) {Wt : ℝ} (hWt0 : 0 ≤ Wt) (hWt : ∀ y w : Fin 3 → ℤ, ‖ω (y - w)‖ ≤ Wt) (σ : Bool)
    (G₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) (K₁ : Matrix Λ₁ Λ₁ ℂ) {e₀ η ηK tl₁ tl₂ kf Gb : ℝ} (he₀ : 0 ≤ e₀)
    (hη : 0 ≤ η) (hηK : 0 ≤ ηK) (htl₁0 : 0 ≤ tl₁) (htl₂0 : 0 ≤ tl₂) (hkf : 0 ≤ kf) (hGb : 0 ≤ Gb)
    (htl₁ : BlockTailsAtMost r tl₁ G₁) (hK₁ : ∀ y w : Λ₁, r < (supDist y.1 w.1 : ℝ) → ‖K₁ y w‖ ≤ kf)
    (hloc : ∀ x : Λ₁, ∃ (Λ₂ : Finset (Fin 3 → ℤ)) (h : Λ₂ ⊆ Λ₁) (G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ)
      (K₂ : Matrix Λ₂ Λ₂ ℂ), ‖wt ω (twoRes G₂ (sg σ G₂) - K₂)‖ ≤ e₀ ∧ BlockTailsAtMost r tl₂ G₂ ∧
      (∀ y w : Λ₂, r < (supDist y.1 w.1 : ℝ) → ‖K₂ y w‖ ≤ kf) ∧ ‖G₂‖ ≤ Gb ∧
      ∀ y : Λ₁, (supDist y.1 x.1 : ℝ) ≤ L →
        ‖siteProj M y * (G₁ - extendByZero G₂)‖ ≤ η ∧ ‖(G₁ - extendByZero G₂) * siteProj M y‖ ≤ η ∧
        ∀ w : Λ₁, (supDist y.1 w.1 : ℝ) ≤ r → ‖K₁ y w - ext h K₂ y w‖ ≤ ηK) :
    ‖wt ω (twoRes G₁ (sg σ G₁) - K₁)‖ ≤
      √27 * ((e₀ + Wt * (Gb * tl₂ + Λ₁.card * kf)) + Λ₁.card * (Wt * (η * (2 * ‖G₁‖ + η) + ηK))) +
        Wt * (‖G₁‖ * tl₁ + Λ₁.card * kf) := by
  have hB : 0 ≤ Wt * (‖G₁‖ * tl₁ + Λ₁.card * kf) := by positivity
  obtain ⟨hrow, hcol⟩ := far_wt_le hM ω hWt0 (fun y w => hWt y.1 w.1) G₁ (sg σ G₁) K₁ r hkf htl₁ hK₁
  rw [norm_sg] at hrow hcol
  refine norm_wt_twoRes_le hM a hL hrL ω hWt0 (fun y w => hWt y.1 w.1) σ G₁ K₁ (by positivity) hη hηK hB hrow hcol
    fun x => ?_
  obtain ⟨Λ₂, h, G₂, K₂, he, htl₂, hK₂, hG₂, hagr⟩ := hloc x
  refine ⟨Λ₂, h, G₂, K₂, ?_, fun y w hy hyw => ⟨?_, ?_, (hagr y hy).2.2 w hyw⟩⟩
  · obtain ⟨hrow₂, hcol₂⟩ := far_wt_le hM ω hWt0 (fun y w => hWt y.1 w.1) G₂ (sg σ G₂) K₂ r hkf htl₂ hK₂
    rw [norm_sg] at hrow₂ hcol₂
    have hcard : (Λ₂.card : ℝ) ≤ Λ₁.card := by exact_mod_cast Finset.card_le_card h
    have hfar : Wt * (‖G₂‖ * tl₂ + Λ₂.card * kf) ≤ Wt * (Gb * tl₂ + Λ₁.card * kf) := by gcongr
    have hdiff := norm_sub_trunc_le r (wt ω (twoRes G₂ (sg σ G₂) - K₂)) (by positivity)
      (fun y => (hrow₂ y).trans hfar) fun w => (hcol₂ w).trans hfar
    have := norm_sub_le (wt ω (twoRes G₂ (sg σ G₂) - K₂))
      (wt ω (twoRes G₂ (sg σ G₂) - K₂) - trunc r (wt ω (twoRes G₂ (sg σ G₂) - K₂)))
    rw [sub_sub_cancel] at this
    linarith
  · exact (norm_block_le_siteProj_mul _ y w).trans (hagr y hy).1
  · exact (norm_block_le_mul_siteProj _ w y).trans (hagr y hy).2.1

end QD.Lib.M9FullCore
