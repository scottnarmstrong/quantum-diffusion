module

public import QD.Proofs.Tails.StepOnePt
public import QD.Proofs.Tails.StepOneNum

/-!
# Proposition 20.1, Step 1: the deterministic part

The admissible parameters `(E, δ, t)` of one profile, their mesh coordinates, the sum over an annulus at a parameter, the
interpolation from a mesh point (proof of Proposition 20.1), and the vanishing of everything for the zero profile.
-/

@[expose] public section

open scoped ContDiff

namespace QD.Tails

variable {M : ℕ}

/-- The admissible parameters `(E, δ, t)` of a profile at scale `r`, with the a priori bound on `E`. -/
def admSet (margin : ℝ) (χ : ℝ → ℝ) (Lb T r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | IsAdmissibleCenter margin χ p.1 p.2.1 ∧ r ^ (-2 : ℝ) ≤ p.2.1 ∧ p.2.1 ≤ 1 ∧ |p.2.2| ≤ T ∧ |p.1| ≤ 2 + Lb}

/-- The coordinates of a parameter. -/
def coords (p : ℝ × ℝ × ℝ) : Fin 3 → ℝ :=
  ![p.1, p.2.1, p.2.2]

lemma coords_bound {p : ℝ × ℝ × ℝ} {B : ℝ} (h1 : |p.1| ≤ B) (h2 : |p.2.1| ≤ B) (h3 : |p.2.2| ≤ B) (i : Fin 3) :
    |coords p i| ≤ B := by
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

lemma coords_close {h : ℝ} (hh : 0 < h) {p q : ℝ × ℝ × ℝ} (e : meshIdx h (coords p) = meshIdx h (coords q)) :
    |p.1 - q.1| < h ∧ |p.2.1 - q.2.1| < h ∧ |p.2.2 - q.2.2| < h :=
  ⟨abs_sub_lt_of_meshIdx_eq hh e 0, abs_sub_lt_of_meshIdx_eq hh e 1, abs_sub_lt_of_meshIdx_eq hh e 2⟩

/-- The sum over the annulus `j` of the column at the parameter `p`. -/
noncomputable def shellSum (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (χ : ℝ → ℝ) (r ε : ℝ) (x₀ : Site) (j : ℕ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  ∑' x, shellPart (colSq (colOp Φ χ p.1 p.2.1 r p.2.2) x₀) (distTo x₀) (r ^ (1 + ε)) j x

/-- An admissible centre of a nonzero profile is bounded. -/
lemma abs_le_of_adm {χ : ℝ → ℝ} {Lb margin E δ : ℝ} (hsupp : tsupport χ ⊆ Set.Icc (-Lb) Lb)
    {θ : ℝ} (hθ : χ θ ≠ 0) (hadm : IsAdmissibleCenter margin χ E δ) (hm : 0 ≤ margin) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    |E| ≤ 2 + Lb := by
  have hθs : θ ∈ tsupport χ := subset_tsupport _ hθ
  have hθL := hsupp hθs
  have h := hadm θ hθs 0 (by simpa using hm)
  rw [add_zero] at h
  have h1 : |δ * θ| ≤ Lb := by
    rw [abs_mul, abs_of_nonneg hδ0]
    calc δ * |θ| ≤ 1 * Lb := mul_le_mul hδ1 (abs_le.2 hθL) (abs_nonneg _) zero_le_one
      _ = Lb := one_mul Lb
  have h2 := abs_le.1 h1
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- For the zero profile the column operator vanishes. -/
lemma colOp_zero (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) {A : Hil M →ₗ.[ℂ] Hil M}
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : UnboundedSpectral.IsBorelCalculus A Φ) {χ : ℝ → ℝ} (hz : ∀ θ, χ θ = 0)
    (E δ r t : ℝ) : colOp Φ χ E δ r t = 0 := by
  have e : filterFn χ E δ = 0 := by
    funext s
    simp [filterFn, hz]
  rw [colOp, e, calc_zero hAlg hΦ, ContinuousLinearMap.comp_zero]

lemma colSq_zero (x₀ x : Site) : colSq (0 : Hil M →L[ℂ] Hil M) x₀ x = 0 := by
  rw [colSq, QD.Lib.ColumnParseval.hsNorm_siteBlock_sq]
  simp

/-- **Interpolation from a mesh point** (proof of Proposition 20.1). -/
lemma shellSum_interp (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) {A : Hil M →ₗ.[ℂ] Hil M}
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : UnboundedSpectral.IsBorelCalculus A Φ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {Lb K₀ K₁ margin T r ε c X h : ℝ} (hK₀ : ∀ θ, |χ θ| ≤ K₀)
    (hK₁ : ∀ θ, |iteratedDeriv 1 χ θ| ≤ K₁) (hsupp : tsupport χ ⊆ Set.Icc (-Lb) Lb) (hK₁0 : 0 ≤ K₁)
    (hLb : 0 ≤ Lb) (hm : 0 ≤ margin) (hr : 0 < r) (hc : 0 ≤ c) (hX : 0 ≤ X) (hhr : h ≤ (r ^ 2)⁻¹)
    (x₀ : Site) (j : ℕ) {p p' : ℝ × ℝ × ℝ} (hp : p ∈ admSet margin χ Lb T r) (hp' : p' ∈ admSet margin χ Lb T r)
    (hclose : |p.1 - p'.1| < h ∧ |p.2.1 - p'.2.1| < h ∧ |p.2.2 - p'.2.2| < h)
    (hs' : shellSum Φ χ r ε x₀ j p' ≤ c / 8 * p'.2.1 * X)
    (hnum : 2 * M * ((K₁ * (Lb + 1) + 2 * K₀) * r ^ 2 * h) ^ 2 ≤ c / 2 * p.2.1 * X) :
    shellSum Φ χ r ε x₀ j p ≤ c * p.2.1 * X := by
  obtain ⟨_, hρ, _, _, _⟩ := hp
  obtain ⟨hadm', hρ', _, _, _⟩ := hp'
  obtain ⟨hcE, hcδ, hct⟩ := hclose
  have hρ0 : 0 < r ^ (-2 : ℝ) := by positivity
  have hρinv : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
    rw [Real.rpow_neg hr.le]
    norm_cast
  have hlip := profile_lipschitz hχ hK₁
  have hnorm := norm_colOp_sub_le hAlg hΦ hχ.continuous hK₀ hlip hsupp hK₁0 hLb hm (E := p.1) (r := r) (t := p.2.2)
    (t' := p'.2.2) hρ0 hρ hρ' hadm'
  have hK₀0 : 0 ≤ K₀ := (abs_nonneg _).trans (hK₀ 0)
  have hdiff : ‖colOp Φ χ p.1 p.2.1 r p.2.2 - colOp Φ χ p'.1 p'.2.1 r p'.2.2‖ ≤ (K₁ * (Lb + 1) + 2 * K₀) * r ^ 2 * h := by
    refine hnorm.trans ?_
    rw [hρinv, div_inv_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2)]
    have h1 : Lb * |p.2.1 - p'.2.1| + |p.1 - p'.1| ≤ (Lb + 1) * h := by nlinarith
    have h2 : K₁ * (Lb * |p.2.1 - p'.2.1| + |p.1 - p'.1|) * r ^ 2 ≤ K₁ * ((Lb + 1) * h) * r ^ 2 := by gcongr
    have h3 : 2 * K₀ * (r ^ 2 * |p.2.2 - p'.2.2|) ≤ 2 * K₀ * (r ^ 2 * h) := by gcongr
    nlinarith
  have hδ' : p'.2.1 ≤ 2 * p.2.1 := by
    have : p'.2.1 - p.2.1 < h := by rw [abs_sub_comm] at hcδ; exact (abs_lt.1 hcδ).2
    rw [hρinv] at hρ
    linarith
  have htwo := tsum_shellPart_le_two (colOp Φ χ p.1 p.2.1 r p.2.2) (colOp Φ χ p'.1 p'.2.1 r p'.2.2) x₀ (distTo x₀)
    (r ^ (1 + ε)) j
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
  unfold shellSum at hs' ⊢
  have hMc : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  calc ∑' x, shellPart (colSq (colOp Φ χ p.1 p.2.1 r p.2.2) x₀) (distTo x₀) (r ^ (1 + ε)) j x
      ≤ 2 * (c / 8 * p'.2.1 * X) + 2 * (M * ((K₁ * (Lb + 1) + 2 * K₀) * r ^ 2 * h) ^ 2) := by
        refine htwo.trans (add_le_add (by linarith) ?_)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hMc) (by norm_num)
    _ ≤ c * p.2.1 * X := by
        have : c / 8 * p'.2.1 * X ≤ c / 8 * (2 * p.2.1) * X := by gcongr
        nlinarith

end QD.Tails
