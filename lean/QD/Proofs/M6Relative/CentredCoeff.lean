module

public import QD.Lib.TimeBounds
public import QD.Lib.ModDirection
public import QD.Lib.ContinuationMap

/-!
# Lemma 10.7, Step 1: (10.29) for `C°_{τ'}` over a box, from (10.20) (proof of Lemma 10.7)

"For `T` it follows from the first line of (10.20), since its variations are diagonal and `τ'/(η + τ' Im m) ≤ C`. In
(10.27) and (10.28) every occurrence of `𝒴` has a factor `τ' ≤ h₀⁻²`. All undifferentiated factors are bounded."

At one time `t ≤ s' ≤ 1` with the datum `X⁺ = 𝒳(G, G^*)` near `K` (`‖K‖ ≤ H`, `‖X⁺ - K‖ ≤ εH`, `(s' - t)H ≤ 3/4`,
`(1 - s')H ≤ 1`) and `‖v - v_*‖ ≤ ε`, the bounds of `M6EntriesClaim` for `G` (per-site sums of the squared trace coefficients
`≤ Q_b²`, of the root trace drifts `≤ d₁`) and over the roots of a box `𝒮` (`√𝒱` of the pair noise `≤ σ₂`, the summed pair
drift `≤ d₂`) bound the noise and the summed drift of `C°_{τ'}` over `𝒮` (`circ_box_bounds`, by `QD.Lib.TimeBounds.time_bounds`).
The trace bounds pass from `G` to `G^*` (`onRoots_traceCoeff_sq_le`, `norm_traceDriftOn_le`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.TransformLine QD.Lib.Coeff QD.Lib.TimeBounds

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The squared trace coefficients over the roots of `𝒮`, for `G` or `G^*`, from the bound over all directions for `G`. -/
lemma onRoots_traceCoeff_sq_le (S : Matrix Λ Λ ℝ) {t c₁ : ℝ} (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (𝒮 : Finset (Root Λ)) (hv : ∀ x, ∑ ι : CubeDirection Λ M, ‖traceCoeff S t G (direction S ι) x‖ ^ 2 ≤ c₁)
    {G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hG₂ : G₂ = G ∨ G₂ = Gᴴ) (x : Λ) :
    ∑ ι, ‖onRoots 𝒮 (fun ι => traceCoeff S t G₂ (direction S ι)) ι x‖ ^ 2 ≤ c₁ := by
  have heq : ∀ ι : CubeDirection Λ M, ‖traceCoeff S t G₂ (direction S ι) x‖ = ‖traceCoeff S t G (direction S ι) x‖ := by
    intro ι
    rcases hG₂ with rfl | rfl
    · rfl
    · rw [QD.Lib.traceCoeff_conjTranspose S t G _ (QD.Lib.Direction.isHermitian_direction S ι).eq, Pi.star_apply, norm_star]
  refine le_trans (Finset.sum_le_sum fun ι _ => ?_) (hv x)
  unfold onRoots
  split_ifs
  · rw [heq ι]
  · simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

/-- The trace drift over the roots of `𝒮`, for `G` or `G^*`, from the bound of the root trace drifts of `G`. -/
lemma norm_traceDriftOn_le (S : Matrix Λ Λ ℝ) {t d₁ : ℝ} (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (𝒮 : Finset (Root Λ))
    (hvd : ∀ x, ∑ r : Root Λ, ‖rootTraceDrift S t G r x‖ ≤ d₁) {G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hG₂ : G₂ = G ∨ G₂ = Gᴴ) (x : Λ) : ‖M3.traceDriftOn S t G₂ 𝒮 x‖ ≤ d₁ := by
  have heq : ∀ r : Root Λ, ‖rootTraceDrift S t G₂ r x‖ = ‖rootTraceDrift S t G r x‖ := by
    intro r
    rcases hG₂ with rfl | rfl
    · rfl
    · rw [QD.Lib.ContinuationMap.rootTraceDrift_conjTranspose S t G r, Pi.star_apply, norm_star]
  rw [← Lib.ResidualAlgebra.sum_rootTraceDrift, Finset.sum_apply]
  refine (norm_sum_le _ _).trans (le_trans ?_ (hvd x))
  simp only [heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ 𝒮) fun _ _ _ => norm_nonneg _

/-- **(10.29) for `C°_{τ'}` over a box** at one time, from the bounds of (10.20). -/
lemma circ_box_bounds {S Q₀ : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (hSn : ‖cplx S‖ ≤ 1) (hQ0 : ∀ x y, 0 ≤ Q₀ x y) (hQrow : ∀ x, ∑ y, Q₀ x y = 1) (hQn : ‖cplx Q₀‖ ≤ 1)
    (hQt : (cplx Q₀)ᵀ = cplx Q₀) {t s' H ε c : ℝ} (hts : t ≤ s') (hs1 : s' ≤ 1) (hH : 0 ≤ H)
    (hδH : (s' - t) * H ≤ 3 / 4) (hτH : (1 - s') * H ≤ 1) (hε : ε ≤ 1 / 256) (hc : 0 < c) (hεc : ε ≤ c)
    {Δ vStar : ℂ} (hΔ : 0 ≤ Δ.re) (hv : c ≤ vStar.re) (hv1 : ‖vStar‖ ≤ 1)
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {K : Matrix Λ Λ ℂ} (hK : ‖K‖ ≤ H) (hX : ‖twoRes G Gᴴ - K‖ ≤ ε * H)
    (hdist : ‖Matrix.diagonal (fun x => traceGap (siteTraces G) (siteTraces Gᴴ) x - vStar) * cplx Q₀‖ ≤ ε)
    {𝒮 : Finset (Root Λ)} {Qb d₁ σ₂ d₂ : ℝ} (hQb : 0 ≤ Qb)
    (htr : ∀ x, ∑ ι : CubeDirection Λ M, ‖traceCoeff S t G (direction S ι) x‖ ^ 2 ≤ Qb ^ 2)
    (hd₁ : 0 ≤ d₁) (hvd : ∀ x, ∑ r : Root Λ, ‖rootTraceDrift S t G r x‖ ≤ d₁)
    (hN : √(familyVariance (fun ι : CubeDirection Λ M => if ι.root ∈ 𝒮 then pairNoise S t G Gᴴ ι else 0)) ≤ σ₂)
    (hD : ‖∑ r ∈ 𝒮, pairRootDrift S t G Gᴴ r‖ ≤ d₂) :
    cnorm (onRoots 𝒮 (M7.centredCircNoise S (cplx Q₀) Δ vStar t s' G Gᴴ)) ≤
        4 * (301 + c⁻¹) ^ 2 * (c⁻¹ * Qb + (1 - s') * (64 * σ₂)) ∧
      ‖∑ b ∈ 𝒮, M7.centredCircRootDrift S (cplx Q₀) Δ vStar t s' G Gᴴ b‖ ≤
        4 * (301 + c⁻¹) ^ 2 * (c⁻¹ * d₁ + (1 - s') * (64 * (d₂ + (s' - t) * (8 * σ₂ ^ 2)))) +
          3 * (301 + c⁻¹) * (c⁻¹ * Qb + (1 - s') * (64 * σ₂)) ^ 2 := by
  have hc1 : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  have hτ0 : 0 ≤ 1 - s' := sub_nonneg.2 hs1
  have hδ0 : 0 ≤ s' - t := sub_nonneg.2 hts
  have hN' : cnorm (onRoots 𝒮 (pairNoise S t G Gᴴ)) ≤ σ₂ := by
    classical
    rw [cnorm_eq, ← QD.Lib.FamilyVariance.sqrt_familyVariance]
    exact hN
  have hσ₂ : 0 ≤ σ₂ := (cnorm_nonneg _).trans hN'
  have hres : ‖M3.residualDrift S t G Gᴴ 𝒮‖ ≤ d₂ := by
    rw [← Lib.ResidualAlgebra.sum_pairRootDrift S hS0 hsymm t G Gᴴ 𝒮]
    exact hD
  have hd₂ : 0 ≤ d₂ := (norm_nonneg _).trans hD
  have hσa : 0 ≤ (1 - s') * (64 * σ₂) := by positivity
  have hσb : 0 ≤ c⁻¹ * Qb := mul_nonneg hc1 hQb
  have hδa : 0 ≤ (1 - s') * (64 * (d₂ + (s' - t) * (8 * σ₂ ^ 2))) := by positivity
  have hδb : 0 ≤ c⁻¹ * d₁ := mul_nonneg hc1 hd₁
  obtain ⟨-, -, h⟩ := time_bounds hS0 hsymm hSn hQ0 hQrow hQn hQt hts hs1 hH hδH hτH hε hc hεc hΔ hv hv1 hK hX hdist
    (β := 301 + c⁻¹) (by linarith) (by linarith) hN' hres hQb (onRoots_traceCoeff_sq_le S G 𝒮 htr (Or.inl rfl))
    (onRoots_traceCoeff_sq_le S G 𝒮 htr (Or.inr rfl)) hd₁ (norm_traceDriftOn_le S G 𝒮 hvd (Or.inl rfl))
    (norm_traceDriftOn_le S G 𝒮 hvd (Or.inr rfl)) (le_add_of_nonneg_right hσa) (le_add_of_nonneg_left hσb)
    (le_add_of_nonneg_right hδa) (le_add_of_nonneg_left hδb)
  exact h

end QD.M6Relative
