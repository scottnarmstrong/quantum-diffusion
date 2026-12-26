module

public import QD.Proofs.Blocks.Step2
public import QD.Proofs.Blocks.Masses
public import QD.Lib.HeatFlowBasics

/-!
# Proposition 21.1, step 2 assembled at one energy

From the three clauses of Proposition 21.4 (tests `1`, `ζ_ρ cos(q_k·)`, `ζ_ρ sin(q_k·)`), the
masses `‖f((H-λ)/δ')ψᵢ‖² ≤ K_m δ'`, and a bound `ε_F` of the far part:
`|⟪φ₁, m_q φ₂⟫ - (δ' s_F/(2π²)) e^{iq·u - |t| q·𝒟q} Z| ≤ ε_F + hρK_mδ' + 2δ'ε_N + (δ'/(2π²)) E_I |Z|` with
`|Z| ≤ (2π²/s_F)(K_m + ε_N)`, `Z = u*[Im G]_{xy}v`.
-/

@[expose] public section

open MeasureTheory Complex QD.Lib.DiagonalResolvent UnboundedSpectral QD.Lib.DMGood QD.Lib.LorentzPhase
open scoped InnerProductSpace ComplexConjugate Matrix RealInnerProductSpace

namespace QD.Blocks

variable {M : ℕ} {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

/-- A block bound gives a form bound. -/
lemma form_of_block {S B : Matrix (Fin M) (Fin M) ℂ} {k : ℂ} {ε : ℝ} (h : matOpNorm (S - k • B) ≤ ε)
    (u v : EuclideanSpace ℂ (Fin M)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖star u.ofLp ⬝ᵥ (S *ᵥ v.ofLp) - k * (star u.ofLp ⬝ᵥ (B *ᵥ v.ofLp))‖ ≤ ε := by
  have e : star u.ofLp ⬝ᵥ (S *ᵥ v.ofLp) - k * (star u.ofLp ⬝ᵥ (B *ᵥ v.ofLp)) =
      star u.ofLp ⬝ᵥ ((S - k • B) *ᵥ v.ofLp) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [e]
  have := bilin_le_matOpNorm (S - k • B) u v
  rw [hu, hv, mul_one, mul_one] at this
  exact this.trans h

lemma integral_gNar_one (D : Matrix (Fin 3) (Fin 3) ℝ) (t rr : ℝ) (u : R3) :
    ∫ s, gNar D (fun _ => (1 : ℝ)) t rr u s = (sF : ℂ) := by
  unfold gNar sF
  rw [← integral_complex_ofReal]
  congr 1
  ext s
  rw [QD.Lib.HeatFlowBasics.heatFlow_one, star_mul_self_eq]
  push_cast
  ring

/-- **Step 2 at one energy.** -/
lemma step2_at (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) {lam d r t T ρ h Km εN εF : ℝ}
    (hd : 0 < d) (hρ : 0 < ρ) (hh : 0 < h) (hrr : 1 ≤ r ^ 2 * d) (ht : |t| ≤ T)
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : GoodDM D) {q qk : R3} (hq : ‖q - qk‖ ≤ h) {x y : Site}
    (hux : ‖r⁻¹ • Site.toE x‖ ≤ ρ / 4) (u v : EuclideanSpace ℂ (Fin M)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {B : Matrix (Fin M) (Fin M) ℂ}
    (hN : ∀ f ∈ [(fun _ => (1 : ℝ)), cosTest zeta ρ qk, sinTest zeta ρ qk],
      Integrable (gNar D f t (r ^ 2 * d) (r⁻¹ • Site.toE x)) ∧
      matOpNorm (siteBlock M (Φ (filterFn window lam d) ∘L evol Φ (-(r ^ 2 * t)) ∘L
          siteMultiplier M (fun z => ((sampleScaled r f z : ℝ) : ℂ)) ∘L evol Φ (r ^ 2 * t) ∘L
            Φ (filterFn window lam d)) x y -
        (((d / (2 * Real.pi ^ 2) : ℝ) : ℂ) * ∫ s, gNar D f t (r ^ 2 * d) (r⁻¹ • Site.toE x) s) • B) ≤ d * εN)
    (hm₁ : ‖Φ (filterFn window lam d) (vecAt x u.ofLp)‖ ^ 2 ≤ Km * d)
    (hm₂ : ‖Φ (filterFn window lam d) (vecAt y v.ofLp)‖ ^ 2 ≤ Km * d)
    (hfar : ‖⟪evol Φ (r ^ 2 * t) (Φ (filterFn window lam d) (vecAt x u.ofLp)),
      siteMultiplier M (fun z => ((1 - zs ρ r z : ℝ) : ℂ) * es q r z)
        (evol Φ (r ^ 2 * t) (Φ (filterFn window lam d) (vecAt y v.ofLp)))⟫_ℂ‖ ≤ εF) :
    let Z := star u.ofLp ⬝ᵥ (B *ᵥ v.ofLp)
    ‖Z‖ ≤ 2 * Real.pi ^ 2 / sF * (Km + εN) ∧
    ‖⟪evol Φ (r ^ 2 * t) (Φ (filterFn window lam d) (vecAt x u.ofLp)),
        phaseMultiplier M q r (evol Φ (r ^ 2 * t) (Φ (filterFn window lam d) (vecAt y v.ofLp)))⟫_ℂ -
      ((d / (2 * Real.pi ^ 2) : ℝ) : ℂ) * (sF : ℂ) * eChar D q t (r⁻¹ • Site.toE x) * Z‖ ≤
      εF + h * ρ * (Km * d) + 2 * (d * εN) +
        d / (2 * Real.pi ^ 2) * (288 * (T * sF + sF1) / ρ ^ 2 + 3 * ‖qk‖ ^ 2 * sF1 / (r ^ 2 * d) +
          sF * (‖qk - q‖ * ‖r⁻¹ • Site.toE x‖ + T * (3 * ‖qk - q‖ * ‖qk + q‖))) * ‖Z‖ := by
  intro Z
  have hwc : Continuous window := continuous_window
  have hwb : ∀ θ, |window θ| ≤ 1 := fun θ => by
    rw [abs_of_nonneg (window_nonneg θ)]
    exact window_le_one θ
  set φ₁ := evol Φ (r ^ 2 * t) (Φ (filterFn window lam d) (vecAt x u.ofLp))
  set φ₂ := evol Φ (r ^ 2 * t) (Φ (filterFn window lam d) (vecAt y v.ofLp))
  -- the forms of the three narrow clauses
  have hform : ∀ f ∈ [(fun _ => (1 : ℝ)), cosTest zeta ρ qk, sinTest zeta ρ qk],
      ‖⟪φ₁, siteMultiplier M (fun z => ((sampleScaled r f z : ℝ) : ℂ)) φ₂⟫_ℂ -
        ((d / (2 * Real.pi ^ 2) : ℝ) : ℂ) * (∫ s, gNar D f t (r ^ 2 * d) (r⁻¹ • Site.toE x) s) * Z‖ ≤ d * εN := by
    intro f hf
    have h1 := form_of_block (hN f hf).2 u v hu hv
    rw [bilin_siteBlock, inner_sandwich_eq hAlg hΦ hwc hwb] at h1
    exact h1
  have hn₁ : ‖φ₁‖ ≤ ‖Φ (filterFn window lam d) (vecAt x u.ofLp)‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_evol_le hAlg hΦ _))
  have hn₂ : ‖φ₂‖ ≤ ‖Φ (filterFn window lam d) (vecAt y v.ofLp)‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_evol_le hAlg hΦ _))
  have hprod : ‖φ₁‖ * ‖φ₂‖ ≤ Km * d := by
    have a1 := mul_le_mul hn₁ hn₂ (norm_nonneg _) (norm_nonneg _)
    nlinarith [sq_nonneg (‖Φ (filterFn window lam d) (vecAt x u.ofLp)‖ -
      ‖Φ (filterFn window lam d) (vecAt y v.ofLp)‖)]
  -- the constant test bounds `Z`
  have hZ : ‖Z‖ ≤ 2 * Real.pi ^ 2 / sF * (Km + εN) := by
    have h1 := hform _ (List.mem_cons_self ..)
    rw [mult_one_eq, ContinuousLinearMap.id_apply, integral_gNar_one] at h1
    refine Z_bound hd integral_fhat_sq_pos ?_ ((norm_inner_le_norm _ _).trans hprod)
    push_cast at h1 ⊢
    exact h1
  refine ⟨hZ, ?_⟩
  -- the pieces
  have hc := hform _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hs := hform _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hint_c := (hN _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
  have hint_s := (hN _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).1
  have hI := norm_integral_heat_sub_le hD hρ hux hrr ht q qk hint_c hint_s
  have hsplit : ⟪φ₁, phaseMultiplier M q r φ₂⟫_ℂ =
      ⟪φ₁, siteMultiplier M (fun z => ((1 - zs ρ r z : ℝ) : ℂ) * es q r z) φ₂⟫_ℂ +
        ⟪φ₁, siteMultiplier M (fun z => (zs ρ r z : ℂ) * es q r z) φ₂⟫_ℂ := by
    rw [phase_split ρ r q, add_apply, one_smul, inner_add_right]
  have hin : ‖⟪φ₁, siteMultiplier M (fun z => (zs ρ r z : ℂ) * es q r z) φ₂⟫_ℂ -
      (⟪φ₁, siteMultiplier M (fun z => ((sampleScaled r (cosTest zeta ρ qk) z : ℝ) : ℂ)) φ₂⟫_ℂ +
        I * ⟪φ₁, siteMultiplier M (fun z => ((sampleScaled r (sinTest zeta ρ qk) z : ℝ) : ℂ)) φ₂⟫_ℂ)‖ ≤
      h * ρ * (Km * d) := by
    have e : ⟪φ₁, siteMultiplier M (fun z => ((sampleScaled r (cosTest zeta ρ qk) z : ℝ) : ℂ)) φ₂⟫_ℂ +
        I * ⟪φ₁, siteMultiplier M (fun z => ((sampleScaled r (sinTest zeta ρ qk) z : ℝ) : ℂ)) φ₂⟫_ℂ =
        ⟪φ₁, siteMultiplier M (fun z => (zs ρ r z : ℂ) * es qk r z) φ₂⟫_ℂ := by
      rw [near_mesh_eq, add_apply, smul_apply, inner_add_right,
        inner_smul_right]
    rw [e, ← inner_sub_right]
    refine (norm_inner_le_norm _ _).trans ?_
    have := norm_near_sub_le (M := M) (r := r) hρ hh hq φ₂
    calc ‖φ₁‖ * ‖_‖ ≤ ‖φ₁‖ * (h * ρ * ‖φ₂‖) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = h * ρ * (‖φ₁‖ * ‖φ₂‖) := by ring
      _ ≤ h * ρ * (Km * d) := mul_le_mul_of_nonneg_left hprod (by positivity)
  exact combo_bound hsplit hin hc hs hI hd.le |>.trans (by linarith [hfar])

end QD.Blocks
