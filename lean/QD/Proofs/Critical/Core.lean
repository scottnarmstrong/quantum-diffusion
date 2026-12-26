module

public import QD.Proofs.Critical.Blocks
public import QD.Lib.FilterExpansion
public import QD.Lib.SiteNorm

/-!
# Proposition 22.2, Steps 2–3 for one realization: `⟨φ_t, f_r φ_t⟩` is the main term up to `ε Z_H`

proof of Proposition 22.2: with `φ_t = e^{-ir²tH}∑_k F_k(H) w_k` (Step 2), the blocks of Proposition 21.4 and
`δ∑_k|w_k|² ≤ r^{β/10⁶} Z_H` (Corollary 19.5),
`|⟨φ_t, f_r φ_t⟩ - (δ/2π²)∫ ⟨T(ω), Y₀T(ω)⟩ (e^{|t-ω/(r²δ)|∇·𝒟∇}f)(x₀/r) dω| ≤ ε Z_H`.
-/

@[expose] public section

open MeasureTheory Filter Real UnboundedSpectral
open scoped Matrix InnerProductSpace ComplexConjugate ContDiff ComplexOrder

namespace QD.Critical

open QD.Lib.BlockForm QD.Lib.SpreadPlancherel QD.Lib.FilterExpansion

variable {M : ℕ} {H : Mat M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {x₀ : Site} {l : ℕ} {E δ : ℝ} {χ : ℝ → ℝ}

/-- The site multiplier `f_r`. -/
noncomputable def testOp (M : ℕ) (r : ℝ) (f : R3 → ℝ) : Hil M →L[ℂ] Hil M :=
  siteMultiplier M fun z => ((sampleScaled r f z : ℝ) : ℂ)

/-- The weight `ω ↦ (e^{|t-ω/(r²δ)|∇·D∇}f)(x₀/r)` of the main term. -/
noncomputable def heatWeight (D : Matrix (Fin 3) (Fin 3) ℝ) (f : R3 → ℝ) (r δ t : ℝ) (x₀ : Site) (s : ℝ) : ℝ :=
  heatFlow D f |t - s / (r ^ 2 * δ)| (r⁻¹ • Site.toE x₀)

/-- The main term `(δ/2π²)∫ Re⟨T(ω), Y₀T(ω)⟩ h(ω) dω`. -/
noncomputable def mainTerm (H : Mat M) (x₀ : Site) (l : ℕ) (E δ : ℝ) (ψ : Hil M) (χ : ℝ → ℝ)
    (Y₀ : Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ) (h : ℝ → ℝ) : ℝ :=
  δ / (2 * π ^ 2) * ∫ s, (star (spreadTransform H x₀ l E δ ψ χ s) ⬝ᵥ (Y₀ *ᵥ spreadTransform H x₀ l E δ ψ χ s)).re * h s

lemma mem_shellBall_self (x₀ : Site) (l : ℕ) : x₀ ∈ shellBall x₀ (l + 1) :=
  QD.Lib.L1Shells.mem_shellBall.2 (by simp [Site.norm1]; omega)

/-- The per-realization hypotheses supplied by Proposition 21.4, for one test `f`. -/
def NarrowBlocks (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (x₀ : Site) (l : ℕ) (E δ : ℝ) (χ : ℝ → ℝ)
    (D : Matrix (Fin 3) (Fin 3) ℝ) (f : R3 → ℝ) (r t e : ℝ) : Prop :=
  ∀ k ∈ Finset.range (l + 2), ∀ k' ∈ Finset.range (l + 2), ∀ x y : shellBall x₀ (l + 1),
    Integrable (narrowIntegrand (monomialProfile k χ) (monomialProfile k' χ) D f r δ t x) ∧
    ∃ Bxy Byx : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ E x y Bxy ∧ IsBoundaryBlock Φ E y x Byx ∧
      matOpNorm (siteBlock M (sandwich Φ (monomialProfile k χ) (monomialProfile k' χ) E δ (r ^ 2 * t) (testOp M r f)) x y -
        (((δ / (2 * π ^ 2) : ℝ) : ℂ) * ∫ s, narrowIntegrand (monomialProfile k χ) (monomialProfile k' χ) D f r δ t x s) •
          ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ))) ≤ δ * e

/-- **Steps 2–3 for one realization.** -/
theorem inner_test_close (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus (hamOp H).closure Φ)
    (hH : IsShellSetting H) {j₁ j₂ : ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) (hδ : 0 < δ) (h₁ : j₁ ≤ E - δ) (h₂ : E + δ ≤ j₂) {ψ : Hil M}
    (hψ : IsLocalPreparation M l x₀ ψ)
    (hdec : 1 ≤ l → ψ = extendCubeVec (∑ k ∈ Finset.range (l + 2),
        ((δ⁻¹ : ℂ) • (matCompress H (shellBall x₀ (2 * l + 2)) (shellBall x₀ (2 * l + 2)) - (E : ℂ) • 1)) ^ k *ᵥ
          restrictToCube (shellBall x₀ (2 * l + 2)) (extendCubeVec (shellCoeff H x₀ l E δ ψ k))))
    {Y₀ : Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ}
    (hY₀ : IsImBoundaryMatrix Φ E (shellBall x₀ (l + 1)) Y₀) (hYpsd : Y₀.PosSemidef) {K : ℝ}
    (hK : ∀ p q, ‖Y₀ p q‖ ≤ K) (hK0 : 0 ≤ K) {ρ : ℝ}
    (hW : δ * ∑ k ∈ Finset.range (l + 2), vecNorm2 (spreadCoeff H x₀ l E δ ψ k) ^ 2 ≤ ρ * filterMass Φ χ E δ ψ)
    (D : Matrix (Fin 3) (Fin 3) ℝ) {f : R3 → ℝ} (hf : Measurable f) (hf1 : ∀ u, |f u| ≤ 1) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ u v, |f u - f v| ≤ L * ‖u - v‖) {A : ℝ}
    (hA : ∀ k ∈ Finset.range (l + 2), ∀ k' ∈ Finset.range (l + 2),
      ∫ s, ‖fourierR (fun θ => (monomialProfile k χ θ : ℂ)) s‖ * ‖fourierR (fun θ => (monomialProfile k' χ θ : ℂ)) s‖ ≤ A)
    {r t e : ℝ} (hr : 0 < r) (he : 0 ≤ e) (hN : NarrowBlocks Φ x₀ l E δ χ D f r t e) :
    ‖⟪filteredState Φ χ E δ r t ψ, testOp M r f (filteredState Φ χ E δ r t ψ)⟫_ℂ -
        (mainTerm H x₀ l E δ ψ χ Y₀ (heatWeight D f r δ t x₀) : ℂ)‖ ≤
      (e + A * L * (l + 1) * K / (2 * π ^ 2 * r)) * Fintype.card (shellBall x₀ (l + 1) × Fin M) * (l + 2) * ρ *
        filterMass Φ χ E δ ψ := by
  classical
  set S := shellBall x₀ (l + 1)
  set w := spreadCoeff H x₀ l E δ ψ
  set n := l + 2
  set Fk : ℕ → ℝ → ℝ := fun k => monomialProfile k χ
  set T : ℕ → ℕ → Hil M →L[ℂ] Hil M := fun k k' => sandwich Φ (Fk k) (Fk k') E δ (r ^ 2 * t) (testOp M r f)
  set cf : ℕ → ℕ → Site → ℂ := fun k k' x =>
    ((δ / (2 * π ^ 2) : ℝ) : ℂ) * ∫ s, narrowIntegrand (Fk k) (Fk k') D f r δ t x s
  obtain ⟨B, hB, rfl⟩ := hY₀
  set Y₀ := imBoundaryMatrix B
  -- the contDiff and boundedness of the profiles
  have hFk : ∀ k, Continuous (Fk k) := fun k => (contDiff_monomial hχ k).continuous
  have hFb : ∀ k, ∃ C : ℝ, ∀ s, ‖filterFn (Fk k) E δ s‖ ≤ C := fun k => by
    obtain ⟨C, hC⟩ := (hasCompactSupport_monomial hc k).exists_bound_of_continuous (hFk k)
    exact ⟨C, fun s => by rw [filterFn, Complex.norm_real]; exact hC _⟩
  -- Step 2 and the block expansion
  have hexp : ⟪filteredState Φ χ E δ r t ψ, testOp M r f (filteredState Φ χ E δ r t ψ)⟫_ℂ =
      ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, star (w k) ⬝ᵥ (blockMat S (T k k') *ᵥ w k') := by
    rw [filteredState, filter_eq_sum hAlg hΦ hH hχ.continuous hsupp hδ h₁ h₂ hψ hdec,
      inner_evol_sum hAlg hΦ (Finset.range n) Fk hFk hFb]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    exact inner_extend_blockMat _ _ _
  -- the three matrices
  set L1 : ℕ → ℕ → Matrix (S × Fin M) (S × Fin M) ℂ := fun k k' p q => cf k k' p.1 * Y₀ p q
  set L0 : ℕ → ℕ → Matrix (S × Fin M) (S × Fin M) ℂ := fun k k' => cf k k' x₀ • Y₀
  set Wn := ∑ k ∈ Finset.range n, vecNorm2 (w k) ^ 2
  set cV : ℝ := (Fintype.card (S × Fin M) : ℝ)
  have hW0 : 0 ≤ Wn := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hcV : 0 ≤ cV := Nat.cast_nonneg _
  -- error 1: Proposition 21.4
  have herr1 : ‖∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, star (w k) ⬝ᵥ (blockMat S (T k k') *ᵥ w k') -
      ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, star (w k) ⬝ᵥ (L1 k k' *ᵥ w k')‖ ≤ δ * e * cV * n * Wn := by
    refine sum_quad_close n w _ _ (mul_nonneg hδ.le he) fun k hk k' hk' p q => ?_
    exact entry_close (T k k') (cf k k') B hB (fun x y => (hN k hk k' hk' x y).2) p q
  -- error 2: moving the site to `x₀`
  set e₂ : ℝ := δ / (2 * π ^ 2) * (A * (L * ((l + 1) / r))) * K
  have hA0 : 0 ≤ A := (integral_nonneg fun s => mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans
    (hA 0 (Finset.mem_range.2 (by omega)) 0 (Finset.mem_range.2 (by omega)))
  have he₂ : 0 ≤ e₂ := by positivity
  have herr2 : ‖∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, star (w k) ⬝ᵥ (L1 k k' *ᵥ w k') -
      ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, star (w k) ⬝ᵥ (L0 k k' *ᵥ w k')‖ ≤ e₂ * cV * n * Wn := by
    refine sum_quad_close n w _ _ he₂ fun k hk k' hk' p q => ?_
    have hx₀ : x₀ ∈ S := mem_shellBall_self x₀ l
    have hint := fun x => (hN k hk k' hk' x x).1
    have hAint : Integrable fun s => ‖fourierR (fun θ => (Fk k θ : ℂ)) s‖ * ‖fourierR (fun θ => (Fk k' θ : ℂ)) s‖ := by
      have := (integrable_conj_mul hχ hc k k' (h := fun _ => 1) aestronglyMeasurable_const (C := 1)
        (fun _ => by simp)).norm
      refine this.congr (Eventually.of_forall fun s => ?_)
      simp only [mul_one, norm_mul, Complex.norm_conj]
      rfl
    have hmove := norm_integral_narrow_sub_le (Fk k) (Fk k') D hf hf1 hL r δ t p.1 x₀ (hint p.1) (hint ⟨x₀, hx₀⟩) hAint
    have hd : ‖r⁻¹ • Site.toE p.1 - r⁻¹ • Site.toE x₀‖ ≤ (l + 1) / r := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ((QD.Lib.SiteNorm.dist_toE_le _ _).trans ?_) hr.le
      have := QD.Lib.L1Shells.mem_shellBall.1 p.1.2
      exact_mod_cast this
    have hcdiff : ‖cf k k' p.1 - cf k k' x₀‖ ≤ δ / (2 * π ^ 2) * (A * (L * ((l + 1) / r))) := by
      simp only [cf]
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (hmove.trans ?_) (by positivity)
      exact mul_le_mul (hA k hk k' hk') (mul_le_mul_of_nonneg_left hd hL0) (by positivity)
        ((integral_nonneg fun s => mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hA k hk k' hk'))
    change ‖cf k k' p.1 * Y₀ p q - cf k k' x₀ * Y₀ p q‖ ≤ e₂
    rw [← sub_mul, norm_mul]
    exact mul_le_mul hcdiff (hK p q) (norm_nonneg _) (by positivity)
  -- the main term
  have hmain : ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, star (w k) ⬝ᵥ (L0 k k' *ᵥ w k') =
      (mainTerm H x₀ l E δ ψ χ Y₀ (heatWeight D f r δ t x₀) : ℂ) := by
    have hh : AEStronglyMeasurable (heatWeight D f r δ t x₀) volume :=
      (QD.Lib.HeatFlowGauss.measurable_heatFlow_comp D hf _
        (continuous_const.sub (continuous_id.div_const _)).abs).aestronglyMeasurable
    have hsl := sum_leading hχ hc n w hYpsd hh (C := 1) (fun s => QD.Lib.HeatFlowBasics.abs_heatFlow_le D hf1 _ _)
    rw [mainTerm, Complex.ofReal_mul, ← spreadTransform_eq] at *
    rw [← hsl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    have hint : (∫ s, narrowIntegrand (Fk k) (Fk k') D f r δ t x₀ s) =
        ∫ s, (starRingEnd ℂ) (QD.Lib.FourierProfile.fhat (monomialProfile k χ) s) *
          QD.Lib.FourierProfile.fhat (monomialProfile k' χ) s * ((heatWeight D f r δ t x₀ s : ℝ) : ℂ) := rfl
    simp only [L0, cf, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hint]
    ring
  rw [hexp, ← hmain]
  have hn : (n : ℝ) = (l : ℝ) + 2 := by simp [n]
  have hc0 : 0 ≤ (e + A * L * (l + 1) * K / (2 * π ^ 2 * r)) * cV * n := by positivity
  calc _ ≤ δ * e * cV * n * Wn + e₂ * cV * n * Wn := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add herr1 herr2)
    _ = (e + A * L * (l + 1) * K / (2 * π ^ 2 * r)) * cV * n * (δ * Wn) := by
        simp only [e₂]
        field_simp
    _ ≤ (e + A * L * (l + 1) * K / (2 * π ^ 2 * r)) * cV * n * (ρ * filterMass Φ χ E δ ψ) :=
        mul_le_mul_of_nonneg_left hW hc0
    _ = _ := by rw [hn]; ring

end QD.Critical
