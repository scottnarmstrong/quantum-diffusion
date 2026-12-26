module

public import QD.Proofs.M8Distances.MeshDist
public import QD.Proofs.M8Distances.Mesh
public import QD.Proofs.M8Distances.CDelta
public import QD.Lib.Approx

/-!
# Lemma 13.8: one step of the polynomial mesh of horizons

"Take the next point of a deterministic polynomial mesh for the horizon of each comparison. The continuation at fixed data has
derivative `𝒴S𝒴` in the horizon … The trace transform and its derivative have polynomial bounds since `η_j^{-1} ≤ ℓ²`, and the
inverse energy has norm at most `1 + ℓ²`. Thus a sufficiently fine polynomial mesh leaves an error below `ℓ_in^{-100}` in the
distance, including the variation of the relative norm by spectral calculus."

`distOpp_mesh_step`: a bound `ε` on the distance from the walk at the mesh horizon `τ₁ = 1 - s'` gives at the earlier horizon
`τ₂ = 1 - t ≥ τ₁` (`τ₂ - τ₁ ≤ δ`) the bound `κε + 2(τ₂ + a)bδ + 28b³δ(a + τ₂)/a`, `κ = (a + τ₂)/(a + τ₁)`, `a = |Δ|`, when all
two-resolvent matrices and trace transforms involved have norm `≤ b` and change by `≤ bδ` between the horizons. This is
`distOpp_mesh_le_norm` with `norm_centredC_sub_le_two`; the changes of the continued matrices are `norm_continuation_sub_le`.
-/

@[expose] public section

open scoped Matrix ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace QD.M8Distances

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma norm_one_sub_le {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {X : Matrix n n ℂ}
    {b : ℝ} (hb : 1 ≤ b) (hX : ‖X‖ ≤ b) : ‖1 - (τ : ℂ) • (X * cplx S)‖ ≤ 2 * b := by
  have h1 := QD.Lib.Approx.norm_one_le (n := n)
  have h2 : ‖(τ : ℂ) • (X * cplx S)‖ ≤ b := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0]
    have h3 : ‖X * cplx S‖ ≤ b := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg X, norm_nonneg (cplx S)])
    nlinarith [norm_nonneg (X * cplx S)]
  linarith [norm_sub_le (1 : Matrix n n ℂ) ((τ : ℂ) • (X * cplx S))]

/-- The change of `C_τ` between two horizons from bounds on its factors: `≤ 14b³δ`. -/
lemma norm_centredC_mesh_le {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1) {τ₁ τ₂ : ℝ} (h0 : 0 ≤ τ₁) (h₁₂ : τ₁ ≤ τ₂) (h₂ : τ₂ ≤ 1)
    {X₁ X₂ T₁ T₂ : Matrix n n ℂ} {b δ : ℝ} (hb : 1 ≤ b) (hδ : 0 ≤ δ) (hτ : τ₂ - τ₁ ≤ δ) (hX₁ : ‖X₁‖ ≤ b)
    (hX₂ : ‖X₂‖ ≤ b) (hT₁ : ‖T₁‖ ≤ b) (hT₂ : ‖T₂‖ ≤ b) (hdX : ‖X₂ - X₁‖ ≤ b * δ) (hdT : ‖T₂ - T₁‖ ≤ b * δ) :
    ‖centredC S τ₂ X₂ T₂ - centredC S τ₁ X₁ T₁‖ ≤ 14 * b ^ 3 * δ := by
  have hb0 : 0 ≤ b := by linarith
  have hA₂ := norm_one_sub_le hS (h0.trans h₁₂) h₂ hb hX₂
  have hA₁ := norm_one_sub_le hS h0 (h₁₂.trans h₂) hb hX₁
  have hS₁ : ‖transformS S T₁‖ ≤ 3 * b := (norm_transformS_le hS T₁).trans (by linarith)
  have hτX : ‖(τ₂ : ℂ) • X₂ - (τ₁ : ℂ) • X₁‖ ≤ 2 * b * δ := by
    have e : (τ₂ : ℂ) • X₂ - (τ₁ : ℂ) • X₁ = (τ₂ : ℂ) • (X₂ - X₁) + ((τ₂ - τ₁ : ℝ) : ℂ) • X₁ := by
      rw [smul_sub, Complex.ofReal_sub, sub_smul]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (h0.trans h₁₂),
      Real.norm_of_nonneg (by linarith)]
    have k1 : τ₂ * ‖X₂ - X₁‖ ≤ b * δ := by nlinarith [norm_nonneg (X₂ - X₁)]
    have k2 : (τ₂ - τ₁) * ‖X₁‖ ≤ δ * b := mul_le_mul hτ hX₁ (norm_nonneg _) hδ
    linarith
  refine (norm_centredC_sub_le_two S τ₁ τ₂ X₁ X₂ T₁ T₂).trans ?_
  have hbδ : 0 ≤ b * δ := mul_nonneg hb0 hδ
  have t1 : ‖cplx S‖ * ‖T₂ - T₁‖ * ‖1 - (τ₂ : ℂ) • (X₂ * cplx S)‖ * ‖T₂‖ ≤ 1 * (b * δ) * (2 * b) * b :=
    mul_le_mul (mul_le_mul (mul_le_mul hS hdT (norm_nonneg _) zero_le_one) hA₂ (norm_nonneg _) (by positivity)) hT₂
      (norm_nonneg _) (by positivity)
  have t2 : ‖transformS S T₁‖ * (‖(τ₂ : ℂ) • X₂ - (τ₁ : ℂ) • X₁‖ * ‖cplx S‖) * ‖T₂‖ ≤ 3 * b * (2 * b * δ * 1) * b :=
    mul_le_mul (mul_le_mul hS₁ (mul_le_mul hτX hS (norm_nonneg _) (by positivity)) (by positivity) (by positivity))
      hT₂ (norm_nonneg _) (by positivity)
  have t3 : ‖transformS S T₁‖ * ‖1 - (τ₁ : ℂ) • (X₁ * cplx S)‖ * ‖T₂ - T₁‖ ≤ 3 * b * (2 * b) * (b * δ) :=
    mul_le_mul (mul_le_mul hS₁ hA₁ (norm_nonneg _) (by positivity)) hdT (norm_nonneg _) (by positivity)
  nlinarith

/-- **One step of the polynomial mesh** for the distance from the walk. -/
theorem distOpp_mesh_step {S : Matrix n n ℝ} (hL : (1 - cplx S).PosSemidef) (hS : ‖cplx S‖ ≤ 1) {τ₁ τ₂ : ℝ} {Δ vs : ℂ}
    (h0 : 0 ≤ τ₁) (hΔ : 0 < ‖Δ‖) (h₁₂ : τ₁ ≤ τ₂) (h₂ : τ₂ ≤ 1) (𝒬 : Matrix n n ℂ) (v v' : n → ℂ)
    (X₁ X₂ X₁' X₂' : Matrix n n ℂ) {b δ ε : ℝ} (hb : 1 ≤ b) (hδ : 0 ≤ δ) (hτ : τ₂ - τ₁ ≤ δ)
    (hX : ‖X₁‖ ≤ b ∧ ‖X₂‖ ≤ b ∧ ‖X₁'‖ ≤ b ∧ ‖X₂'‖ ≤ b)
    (hT : ‖transformT 𝒬 τ₁ Δ vs v‖ ≤ b ∧ ‖transformT 𝒬 τ₂ Δ vs v‖ ≤ b ∧ ‖transformT 𝒬 τ₁ Δ vs v'‖ ≤ b ∧
      ‖transformT 𝒬 τ₂ Δ vs v'‖ ≤ b)
    (hdX : ‖X₂ - X₁‖ ≤ b * δ ∧ ‖X₂' - X₁'‖ ≤ b * δ)
    (hdT : ‖transformT 𝒬 τ₂ Δ vs v - transformT 𝒬 τ₁ Δ vs v‖ ≤ b * δ ∧
      ‖transformT 𝒬 τ₂ Δ vs v' - transformT 𝒬 τ₁ Δ vs v'‖ ≤ b * δ)
    (hε0 : 0 ≤ ε) (hε : distOpp S 𝒬 τ₁ Δ vs v X₁ v' X₁' ≤ ENNReal.ofReal ε) :
    distOpp S 𝒬 τ₂ Δ vs v X₂ v' X₂' ≤
      ENNReal.ofReal ((‖Δ‖ + τ₂) / (‖Δ‖ + τ₁) * ε + 2 * (τ₂ + ‖Δ‖) * b * δ +
        28 * b ^ 3 * δ * ((‖Δ‖ + τ₂) / ‖Δ‖)) := by
  obtain ⟨hX₁, hX₂, hX₁', hX₂'⟩ := hX
  obtain ⟨hT₁, hT₂, hT₁', hT₂'⟩ := hT
  have hb0 : 0 ≤ b := by linarith
  have hκ : 0 ≤ (‖Δ‖ + τ₂) / (‖Δ‖ + τ₁) := div_nonneg (by linarith) (by linarith)
  have hq : 0 ≤ (‖Δ‖ + τ₂) / ‖Δ‖ := div_nonneg (by linarith) hΔ.le
  have hC := norm_centredC_mesh_le hS h0 h₁₂ h₂ hb hδ hτ hX₁ hX₂ hT₁ hT₂ hdX.1 hdT.1
  have hC' := norm_centredC_mesh_le hS h0 h₁₂ h₂ hb hδ hτ hX₁' hX₂' hT₁' hT₂' hdX.2 hdT.2
  have hCC : ‖(centredC S τ₂ X₂ (transformT 𝒬 τ₂ Δ vs v) - centredC S τ₁ X₁ (transformT 𝒬 τ₁ Δ vs v)) -
      (centredC S τ₂ X₂' (transformT 𝒬 τ₂ Δ vs v') - centredC S τ₁ X₁' (transformT 𝒬 τ₁ Δ vs v'))‖ ≤
      28 * b ^ 3 * δ := by
    refine (norm_sub_le _ _).trans ?_
    linarith
  refine (distOpp_mesh_le_norm hL h0 hΔ h₁₂ 𝒬 v v' X₁ X₂ X₁' X₂').trans ?_
  have hd1 : (τ₂ + ‖Δ‖) * (‖X₂ - X₁‖ + ‖X₂' - X₁'‖) ≤ 2 * (τ₂ + ‖Δ‖) * b * δ := by
    have : 0 ≤ τ₂ + ‖Δ‖ := by linarith
    nlinarith [hdX.1, hdX.2]
  have hd2 : ‖(centredC S τ₂ X₂ (transformT 𝒬 τ₂ Δ vs v) - centredC S τ₁ X₁ (transformT 𝒬 τ₁ Δ vs v)) -
      (centredC S τ₂ X₂' (transformT 𝒬 τ₂ Δ vs v') - centredC S τ₁ X₁' (transformT 𝒬 τ₁ Δ vs v'))‖ *
        ((‖Δ‖ + τ₂) / ‖Δ‖) ≤ 28 * b ^ 3 * δ * ((‖Δ‖ + τ₂) / ‖Δ‖) := mul_le_mul_of_nonneg_right hCC hq
  have hεκ : ENNReal.ofReal ((‖Δ‖ + τ₂) / (‖Δ‖ + τ₁)) * distOpp S 𝒬 τ₁ Δ vs v X₁ v' X₁' ≤
      ENNReal.ofReal ((‖Δ‖ + τ₂) / (‖Δ‖ + τ₁) * ε) := by
    rw [ENNReal.ofReal_mul hκ]
    exact mul_le_mul' le_rfl hε
  have e3 : 0 ≤ 28 * b ^ 3 * δ * ((‖Δ‖ + τ₂) / ‖Δ‖) := by positivity
  have e2 : 0 ≤ 2 * (τ₂ + ‖Δ‖) * b * δ := by have : 0 ≤ τ₂ + ‖Δ‖ := by linarith
                                             positivity
  calc _ ≤ ENNReal.ofReal ((‖Δ‖ + τ₂) / (‖Δ‖ + τ₁) * ε) + ENNReal.ofReal (2 * (τ₂ + ‖Δ‖) * b * δ) +
        ENNReal.ofReal (28 * b ^ 3 * δ * ((‖Δ‖ + τ₂) / ‖Δ‖)) :=
        add_le_add (add_le_add hεκ (ENNReal.ofReal_le_ofReal hd1)) (ENNReal.ofReal_le_ofReal hd2)
    _ = _ := by rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg hκ hε0) e2) e3, ENNReal.ofReal_add (mul_nonneg hκ hε0) e2]

end QD.M8Distances
