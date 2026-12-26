module

public import QD.Statements.M11.PDecay
public import QD.Lib.DMIdentifyShared
public import QD.Lib.CoeffLimitTools

/-!
# `DMIdentifyClaim`: `ρ_J ∫ f₂ ū_J → ρ ∫ f₂ ū`

proof of Proposition 17.2. From Proposition 16.2 with `k = 0` and `ρ = 1`: the solution map `U` (unique solutions), the bound
`|∂_t U(b + td)(x)| ≤ C Λ^N ‖d‖` gives `|U(b₁)(x) - U(b₀)(x)| ≤ C Λ_max^N ‖b₁ - b₀‖` along a segment of positive definite matrices
(mean value theorem), and `Λ` stays bounded near the limit `a/ρ` (continuity of the norm and of the inverse).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff Matrix

namespace QD.DMIdentifyClaim

open QD.Lib.DMIdentifyShared

variable {K : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℂ} {ζ : ℂ}

/-- The constant part of the parameter `Λ` of Proposition 16.2 at `ρ = 1`. -/
noncomputable def lamConst (K : ℝ) (ζ : ℂ) : ℝ :=
  1 + K + (1 + ‖ζ‖ + ζ.re⁻¹) + (1 + 1⁻¹)

/-- **The solution map and its Lipschitz bound along segments** of symmetric positive definite matrices, from
Proposition 16.2
(`k = 0`, `ρ = 1`): uniqueness, and the derivative bound with the mean value theorem. -/
lemma exists_solutionMap (hPD : QD.PDecay.Stmt) (hK : 0 ≤ K) (hf : IsTestFunctionWithin K f) :
    ∃ (C₀ : ℝ) (N₀ : ℕ) (U : Matrix (Fin 3) (Fin 3) ℝ → ℂ → EuclideanSpace ℝ (Fin 3) → ℂ),
      (∀ (a' : Matrix (Fin 3) (Fin 3) ℝ) (ζ : ℂ), a'.IsSymm → a'.PosDef → 0 < ζ.re →
        ∀ u, IsDecayingSolution a' 1 ζ f u ↔ u = U a' ζ) ∧
      ∀ ζ : ℂ, 0 < ζ.re → ∀ (b₀ b₁ : Matrix (Fin 3) (Fin 3) ℝ), b₀.IsSymm → b₁.IsSymm → b₀.PosDef → b₁.PosDef →
        ∀ Q : ℝ, (∀ t ∈ Icc (0 : ℝ) 1, matOpNorm (b₀ + t • (b₁ - b₀)) + matOpNorm (b₀ + t • (b₁ - b₀))⁻¹ ≤ Q) →
        ∀ x, ‖U b₁ ζ x - U b₀ ζ x‖ ≤ |C₀| * (lamConst K ζ + Q) ^ N₀ * matOpNorm (b₁ - b₀) := by
  obtain ⟨C₀, N₀, h0⟩ := hPD 0
  classical
  set U : Matrix (Fin 3) (Fin 3) ℝ → ℂ → EuclideanSpace ℝ (Fin 3) → ℂ := fun a' ζ' =>
    if h : a'.IsSymm ∧ a'.PosDef ∧ 0 < ζ'.re then ((h0 a' 1 K h.1 h.2.1 one_pos f hf).1 ζ' h.2.2).exists.choose
    else 0 with hUdef
  have hU : ∀ (a' : Matrix (Fin 3) (Fin 3) ℝ) (ζ : ℂ), a'.IsSymm → a'.PosDef → 0 < ζ.re →
      IsDecayingSolution a' 1 ζ f (U a' ζ) := by
    intro a' ζ' h1 h2 h3
    have h : a'.IsSymm ∧ a'.PosDef ∧ 0 < ζ'.re := ⟨h1, h2, h3⟩
    simp only [hUdef, h, and_self, ↓reduceDIte]
    exact ((h0 a' 1 K h.1 h.2.1 one_pos f hf).1 ζ' h.2.2).exists.choose_spec
  refine ⟨C₀, N₀, U, fun a' ζ' h1 h2 h3 u => ⟨fun hu =>
    ((h0 a' 1 K h1 h2 one_pos f hf).1 ζ' h3).unique hu (hU a' ζ' h1 h2 h3), fun e => e ▸ hU a' ζ' h1 h2 h3⟩, ?_⟩
  intro ζ hζ b₀ b₁ hs₀ hs₁ hp₀ hp₁ Q hQ x
  set d := b₁ - b₀ with hd
  have hds : d.IsSymm := hs₁.sub hs₀
  set φ : ℝ → ℂ := fun t => U (b₀ + t • d) ζ x with hφ
  set φ' : ℝ → ℂ := fun t => deriv (fun s : ℝ => U ((b₀ + t • d) + s • d) ζ x) 0 with hφ'
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (b₀ + t • d).IsSymm ∧ (b₀ + t • d).PosDef := fun t ht =>
    ⟨hs₀.add (hds.smul t), posDef_segment hp₀ hp₁ ht⟩
  have key : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t ∧
      ‖φ' t‖ ≤ |C₀| * (lamConst K ζ + Q) ^ N₀ * matOpNorm d := by
    intro t ht
    obtain ⟨hst, hpt⟩ := hseg t ht
    obtain ⟨-, h2⟩ := (h0 (b₀ + t • d) 1 K hst hpt one_pos f hf).2 U hU
    obtain ⟨-, hdiff, hbd⟩ := h2 ζ hζ
    have hdx := (hdiff d hds).1 x
    simp only [iteratedDeriv_zero] at hdx
    have hb := (hbd 0 (Nat.zero_le 4) x).2 d hds
    simp only [iteratedDeriv_zero, norm_iteratedFDeriv_zero] at hb
    refine ⟨?_, ?_⟩
    · have h1 : HasDerivAt (fun s : ℝ => U ((b₀ + t • d) + (s - t) • d) ζ x) (φ' t) t := by
        have h0' : HasDerivAt (fun s : ℝ => U ((b₀ + t • d) + s • d) ζ x) (φ' t) (t - t) := by
          rw [sub_self]
          exact hdx.hasDerivAt
        exact h0'.comp_sub_const t t
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp only [hφ]
      congr 1
      rw [add_assoc, ← add_smul, add_sub_cancel]
    · have hx1 : (1 + ‖x‖) ^ (-10 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith [norm_nonneg x]) (by norm_num)
      have hΛ0 : 0 ≤ 1 + K + (1 + ‖ζ‖ + ζ.re⁻¹) + (1 + 1⁻¹) +
          (matOpNorm (b₀ + t • d) + matOpNorm (b₀ + t • d)⁻¹) := by
        have := inv_pos.2 hζ
        have := matOpNorm_nonneg (b₀ + t • d)
        have := matOpNorm_nonneg (b₀ + t • d)⁻¹
        have := norm_nonneg ζ
        norm_num
        linarith
      have hΛ : 1 + K + (1 + ‖ζ‖ + ζ.re⁻¹) + (1 + 1⁻¹) +
          (matOpNorm (b₀ + t • d) + matOpNorm (b₀ + t • d)⁻¹) ≤ lamConst K ζ + Q := by
        unfold lamConst
        linarith [hQ t ht]
      have hp := pow_le_pow_left₀ hΛ0 hΛ N₀
      have hdn := matOpNorm_nonneg d
      have hQ0 : 0 ≤ Q := (add_nonneg (matOpNorm_nonneg _) (matOpNorm_nonneg _)).trans (hQ 0 ⟨le_rfl, zero_le_one⟩)
      have hL0 : 0 ≤ lamConst K ζ := by
        unfold lamConst
        have := inv_pos.2 hζ
        have := norm_nonneg ζ
        norm_num
        linarith
      refine hb.trans ?_
      calc C₀ * (1 + K + (1 + ‖ζ‖ + ζ.re⁻¹) + (1 + 1⁻¹) +
            (matOpNorm (b₀ + t • d) + matOpNorm (b₀ + t • d)⁻¹)) ^ N₀ * matOpNorm d * (1 + ‖x‖) ^ (-10 : ℤ)
          ≤ |C₀| * (lamConst K ζ + Q) ^ N₀ * matOpNorm d * 1 := by
            have hpos : 0 ≤ (1 + ‖x‖) ^ (-10 : ℤ) := zpow_nonneg (by linarith [norm_nonneg x]) _
            refine mul_le_mul ?_ hx1 hpos
              (mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (add_nonneg hL0 hQ0) _)) hdn)
            refine mul_le_mul_of_nonneg_right ?_ hdn
            exact mul_le_mul (le_abs_self _) hp (pow_nonneg hΛ0 _) (abs_nonneg _)
        _ = _ := mul_one _
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := φ) (f' := φ')
    (fun t ht => (key t ht).1.hasDerivWithinAt) (fun t ht => (key t (Ico_subset_Icc_self ht)).2)
  simp only [hφ, one_smul, zero_smul, add_zero, hd, add_sub_cancel] at h
  exact h

/-- **`ρ_J ∫ f₂ ū_J → ρ ∫ f₂ ū`** when `(a_J, ρ_J) → (a, ρ)` with symmetric positive definite `a_J`, `a` and positive `ρ_J`, `ρ`
(proof of Proposition 17.2, "the multipliers converge … dominated convergence"). -/
theorem tendsto_mass_integral (hPD : QD.PDecay.Stmt) (hK : 0 ≤ K) (hf : IsTestFunctionWithin K f)
    {f₂ : EuclideanSpace ℝ (Fin 3) → ℂ} (hf₂ : Continuous f₂) (hs₂ : HasCompactSupport f₂) (hζ : 0 < ζ.re)
    {A : ℕ → Matrix (Fin 3) (Fin 3) ℝ} {ρs : ℕ → ℝ} {a : Matrix (Fin 3) (Fin 3) ℝ} {ρ : ℝ}
    (hA : Tendsto A atTop (𝓝 a)) (hρ : Tendsto ρs atTop (𝓝 ρ))
    (hAj : ∀ j, (A j).IsSymm ∧ (A j).PosDef ∧ 0 < ρs j) (ha : a.IsSymm ∧ a.PosDef ∧ 0 < ρ)
    {ub : ℕ → EuclideanSpace ℝ (Fin 3) → ℂ} (hub : ∀ j, IsDecayingSolution (A j) (ρs j) ζ f (ub j))
    {u : EuclideanSpace ℝ (Fin 3) → ℂ} (hu : IsDecayingSolution a ρ ζ f u) :
    Tendsto (fun j => (ρs j : ℂ) * ∫ x, f₂ x * ub j x) atTop (𝓝 ((ρ : ℂ) * ∫ x, f₂ x * u x)) := by
  obtain ⟨C₀, N₀, U, hUu, hL⟩ := exists_solutionMap hPD hK hf
  set B : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun j => (ρs j)⁻¹ • A j with hB
  set b := ρ⁻¹ • a with hb
  have hBs : ∀ j, (B j).IsSymm := fun j => (hAj j).1.smul _
  have hBp : ∀ j, (B j).PosDef := fun j => (hAj j).2.1.smul (inv_pos.2 (hAj j).2.2)
  have hbs : b.IsSymm := ha.1.smul _
  have hbp : b.PosDef := ha.2.1.smul (inv_pos.2 ha.2.2)
  have hBb : Tendsto B atTop (𝓝 b) := (hρ.inv₀ ha.2.2.ne').smul hA
  have eub : ∀ j, ub j = U (B j) ζ := fun j =>
    (hUu _ ζ (hBs j) (hBp j) hζ _).1 (isDecayingSolution_normalize (hAj j).2.2.ne' (hub j))
  have eu : u = U b ζ := (hUu _ ζ hbs hbp hζ _).1 (isDecayingSolution_normalize ha.2.2.ne' hu)
  set g : Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun a' => matOpNorm a' + matOpNorm a'⁻¹ with hg
  have hgc : ContinuousAt g b := by
    refine QD.Lib.CoeffLimitTools.continuous_matOpNorm'.continuousAt.add
      (QD.Lib.CoeffLimitTools.continuous_matOpNorm'.continuousAt.comp ?_)
    refine continuousAt_matrix_inv b ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hbp.det_pos.ne'
  have hD : Tendsto (fun j => B j - b) atTop (𝓝 0) := by
    simpa only [sub_self] using hBb.sub_const b
  have h0 : Tendsto (fun p : ℕ × ℝ => p.2 • (B p.1 - b)) (atTop ×ˢ Filter.principal (Icc 0 1)) (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => ?_
    have hDik : Tendsto (fun j => (B j - b) i k) atTop (𝓝 0) := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hD i) k
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    have hfst : Tendsto (fun p : ℕ × ℝ => ‖(B p.1 - b) i k‖) (atTop ×ˢ Filter.principal (Icc 0 1)) (𝓝 0) := by
      have := (hDik.comp (tendsto_fst (f := (atTop : Filter ℕ)) (g := Filter.principal (Icc (0 : ℝ) 1)))).norm
      rw [norm_zero] at this
      exact this
    refine squeeze_zero_norm' ?_ hfst
    refine eventually_prod_principal_iff.2 (Eventually.of_forall fun j t ht => ?_)
    rw [norm_mul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hseg : Tendsto (fun p : ℕ × ℝ => b + p.2 • (B p.1 - b)) (atTop ×ˢ Filter.principal (Icc 0 1)) (𝓝 b) := by
    simpa only [add_zero] using h0.const_add b
  have hev : ∀ᶠ j in atTop, ∀ t ∈ Icc (0 : ℝ) 1, g (b + t • (B j - b)) ≤ g b + 1 := by
    have := hseg.eventually (hgc.eventually (gt_mem_nhds (lt_add_one (g b))))
    exact (eventually_prod_principal_iff.1 this).mono fun j hj t ht => (hj t ht).le
  have hm : Tendsto (fun j => matOpNorm (B j - b)) atTop (𝓝 0) := by
    have := (QD.Lib.CoeffLimitTools.continuous_matOpNorm'.tendsto 0).comp hD
    have e : matOpNorm (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by simp [matOpNorm]
    rw [e] at this
    exact this
  have hcont : ∀ v : EuclideanSpace ℝ (Fin 3) → ℂ, Continuous v → Integrable (fun x => f₂ x * v x) :=
    fun v hv => (hf₂.mul hv).integrable_of_hasCompactSupport hs₂.mul_right
  set L := |C₀| * (lamConst K ζ + (g b + 1)) ^ N₀ with hLdef
  have hint : Tendsto (fun j => ∫ x, f₂ x * ub j x) atTop (𝓝 (∫ x, f₂ x * u x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun j => (∫ x, ‖f₂ x‖) * (L * matOpNorm (B j - b))) atTop (𝓝 0) := by
      simpa using (hm.const_mul L).const_mul (∫ x, ‖f₂ x‖)
    refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) (hev.mono fun j hj => ?_) hlim
    rw [← integral_sub (hcont _ (hub j).1.continuous) (hcont _ hu.1.continuous), ← integral_mul_const]
    refine norm_integral_le_of_norm_le ((hf₂.norm.integrable_of_hasCompactSupport hs₂.norm).mul_const
      (L * matOpNorm (B j - b))) (Eventually.of_forall fun x => ?_)
    rw [← mul_sub, norm_mul, eub j, eu]
    exact mul_le_mul_of_nonneg_left (hL ζ hζ b (B j) hbs (hBs j) hbp (hBp j) (g b + 1) hj x) (norm_nonneg _)
  exact ((Complex.continuous_ofReal.tendsto ρ).comp hρ).mul hint

end QD.DMIdentifyClaim
