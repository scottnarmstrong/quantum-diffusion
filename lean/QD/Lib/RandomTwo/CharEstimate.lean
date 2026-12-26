module

public import QD.Lib.RandomTwo.StepOne
public import QD.Lib.RandomTwo.StepTwo
public import QD.Lib.RandomTwo.Sandwich
public import QD.Lib.RandomTwo.Multiplicity
public import QD.Defs.M13.Solution
public import QD.Lib.Walk

/-!
# (4.4) for one sample, from the estimate of Proposition 3.7

proof of Theorem 1 (Steps 1 and 2 of clause (ii)). For one sample on which the estimate of
Proposition 3.7 holds for all large integers `r`, and every `ψ = F(H)ψ`:
`⟪e^{-ir²tH}ψ, 𝗆_q e^{-ir²tH}ψ⟫ - ⟪ψ, e^{-|t| q·D(H) q} ψ⟫ → 0` as `r → ∞`, uniformly for `|t| ≤ 1`, `‖q‖ ≤ Q`. The integral
of Proposition 3.7 is identified with `⟪e_{x,o}, F(H)² e^{-|t|q·D(H)q} e_{y,o'}⟫` by Stone's formula (`inner_eq_integral`).
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Lib.RandomTwo

variable {M : ℕ}

/-- `s ↦ e^{-|t| qᵗD(s)q}`. -/
noncomputable def heatFn (D : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (q : R3) (s : ℝ) : ℂ :=
  (Real.exp (-(|t| * quadForm (D s) q)) : ℂ)

/-- `s ↦ F(s)² e^{-|t| qᵗD(s)q}`, the weight of the integral of Proposition 3.7. -/
noncomputable def heatFnF (F : ℝ → ℝ) (D : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (q : R3) (s : ℝ) : ℂ :=
  ((F s ^ 2 * Real.exp (-(|t| * quadForm (D s) q)) : ℝ) : ℂ)

theorem measurable_quadForm {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hD : Measurable D) (q : R3) :
    Measurable fun s => quadForm (D s) q := by
  unfold quadForm
  simp only [dotProduct, Matrix.mulVec]
  have h : ∀ i j : Fin 3, Measurable fun s => D s i j := fun i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hD)
  fun_prop

theorem measurable_heatFn {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hD : Measurable D) (t : ℝ) (q : R3) :
    Measurable (heatFn D t q) :=
  Complex.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_quadForm hD q).const_mul |t|).neg)

theorem norm_heatFn_le {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hD : ∀ s q, 0 ≤ quadForm (D s) q) (t : ℝ) (q : R3) (s : ℝ) :
    ‖heatFn D t q s‖ ≤ 1 := by
  rw [heatFn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg (abs_nonneg t) (hD s q)

theorem heatFnF_eq (F : ℝ → ℝ) (D : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (q : R3) :
    heatFnF F D t q = (fun s => (F s : ℂ)) * heatFn D t q * fun s => (F s : ℂ) := by
  funext s
  simp only [heatFnF, heatFn, Pi.mul_apply]
  push_cast
  ring

/-- A bounded Borel function of norm at most one gives an operator of norm at most one. -/
theorem norm_calc_le (hAlg : BorelCalculusAlgebra.Stmt) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {T : E →ₗ.[ℂ] E} {Φ : (ℝ → ℂ) → E →L[ℂ] E} (hΦ : IsBorelCalculus T Φ) {f : ℝ → ℂ}
    (hf : Measurable f) (hb : ∀ s, ‖f s‖ ≤ 1) : ‖Φ f‖ ≤ 1 :=
  ((hAlg E T Φ hΦ).2 f f hf ⟨1, hb⟩ hf ⟨1, hb⟩).2.2.2.2 1 hb

theorem measurable_realC {F : ℝ → ℝ} (hF : Measurable F) : Measurable fun s => (F s : ℂ) :=
  Complex.measurable_ofReal.comp hF

theorem norm_realC_le {F : ℝ → ℝ} (hF1 : ∀ s, |F s| ≤ 1) (s : ℝ) : ‖(F s : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hF1 s

/-- The integral of Proposition 3.7 is a matrix entry of `F(H)² e^{-|t|q·D(H)q}` (Stone's formula).
-/
theorem inner_heatFnF (hStone : StoneFormula.Stmt) (hMeas : BorelCalculusMeasures.Stmt)
    {T : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus T Φ)
    {F : ℝ → ℝ} (hFm : Measurable F) (hF1 : ∀ s, |F s| ≤ 1) {a' b' : ℝ} (hFs : tsupport F ⊆ Set.Icc a' b')
    {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hDm : Measurable D) (hD : ∀ s q, 0 ≤ quadForm (D s) q)
    {G0 : Site → Site → ℝ → Matrix (Fin M) (Fin M) ℂ}
    (hG : ∀ x y : Site, TendstoUniformlyOn
      (fun (η : ℝ) (E : ℝ) => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y) (G0 x y) (𝓝[>] 0)
      (Set.Icc a' b'))
    (t : ℝ) (q : R3) (x y : Site) (o o' : Fin M) :
    ⟪basisVec x o, Φ (heatFnF F D t q) (basisVec y o')⟫_ℂ = (Real.pi : ℂ)⁻¹ * ∫ s in tsupport F,
      ((F s ^ 2 * Real.exp (-(|t| * quadForm (D s) q)) : ℝ) : ℂ) *
        ((2 * Complex.I)⁻¹ * (G0 x y s o o' - star (G0 y x s o' o))) := by
  have hm : Measurable (heatFnF F D t q) := by
    rw [heatFnF_eq]
    exact ((measurable_realC hFm).mul (measurable_heatFn hDm t q)).mul (measurable_realC hFm)
  have hb : ∀ s, ‖heatFnF F D t q s‖ ≤ 1 := fun s => by
    rw [heatFnF_eq, Pi.mul_apply, Pi.mul_apply, norm_mul, norm_mul]
    have h1 := norm_realC_le hF1 s
    have h2 := norm_heatFn_le hD t q s
    calc ‖(F s : ℂ)‖ * ‖heatFn D t q s‖ * ‖(F s : ℂ)‖ ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  have h0 : ∀ s, s ∉ tsupport F → heatFnF F D t q s = 0 := fun s hs => by
    rw [heatFnF, image_eq_zero_of_notMem_tsupport hs]
    simp
  have h := inner_eq_integral hStone hMeas hΦ hG (x, o) (y, o') hm ⟨1, hb⟩ fun s hs => h0 s fun h => hs (hFs h)
  change ⟪basisVec x o, Φ (heatFnF F D t q) (basisVec y o')⟫_ℂ = _ at h
  rw [h, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hFs fun s hs => by
    rw [h0 s hs.2, zero_mul], ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [dens, heatFnF]
  ring

/-- The operator `F(H) e^{i r²t H} 𝗆_q e^{-i r²t H} F(H)` of Proposition 3.7. -/
noncomputable def evolOp (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (F : ℝ → ℝ) (r t : ℝ) (q : R3) : Hil M →L[ℂ] Hil M :=
  (Φ fun s => (F s : ℂ)) * evol Φ (-(r ^ 2 * t)) * phaseMultiplier M q r * evol Φ (r ^ 2 * t) * Φ fun s => (F s : ℂ)

/-- `⟪u, F(H)² e^{-|t|q·D(H)q} u⟫ = ⟪F(H)u, e^{-|t|q·D(H)q} F(H)u⟫`. -/
theorem inner_heatFnF_eq (hAlg : BorelCalculusAlgebra.Stmt) {T : Hil M →ₗ.[ℂ] Hil M}
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus T Φ) {F : ℝ → ℝ} (hFm : Measurable F)
    (hF1 : ∀ s, |F s| ≤ 1) {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hDm : Measurable D) (hD : ∀ s q, 0 ≤ quadForm (D s) q)
    (t : ℝ) (q : R3) (u : Hil M) :
    ⟪u, Φ (heatFnF F D t q) u⟫_ℂ = ⟪(Φ fun s => (F s : ℂ)) u, Φ (heatFn D t q) ((Φ fun s => (F s : ℂ)) u)⟫_ℂ := by
  have hf := measurable_realC hFm
  have hfb : ∃ C : ℝ, ∀ s, ‖(F s : ℂ)‖ ≤ C := ⟨1, norm_realC_le hF1⟩
  have hh := measurable_heatFn hDm t q
  have hhb : ∃ C : ℝ, ∀ s, ‖heatFn D t q s‖ ≤ C := ⟨1, norm_heatFn_le hD t q⟩
  have hfh : ∃ C : ℝ, ∀ s, ‖((fun s => (F s : ℂ)) * heatFn D t q) s‖ ≤ C := ⟨1, fun s => by
    rw [Pi.mul_apply, norm_mul]
    have h1 := norm_realC_le hF1 s
    have h2 := norm_heatFn_le hD t q s
    calc ‖(F s : ℂ)‖ * ‖heatFn D t q s‖ ≤ 1 * 1 := by gcongr
      _ = 1 := by norm_num⟩
  have hA := hAlg _ T Φ hΦ
  rw [heatFnF_eq, (hA.2 _ _ (hf.mul hh) hfh hf hfb).2.2.1, (hA.2 _ _ hf hfb hh hhb).2.2.1]
  have hadj := adjoint_real hAlg hΦ hFm ⟨1, hF1⟩
  change ⟪u, (Φ fun s => (F s : ℂ)) (Φ (heatFn D t q) ((Φ fun s => (F s : ℂ)) u))⟫_ℂ = _
  rw [← hadj, ContinuousLinearMap.adjoint_inner_right, hadj]

/-- **(4.4) for one sample** (proof of Theorem 1): on a sample where the estimate of Proposition 3.7 holds for all large
integers `r`, for every `ψ = F(H)ψ`, `⟪e^{-ir²tH}ψ, 𝗆_q e^{-ir²tH}ψ⟫ - ⟪ψ, e^{-|t|q·D(H)q}ψ⟫ → 0`, uniformly for `|t| ≤ 1`,
`‖q‖ ≤ Q`. -/
theorem tendsto_char (hAlg : BorelCalculusAlgebra.Stmt) (hStone : StoneFormula.Stmt) (hMeas : BorelCalculusMeasures.Stmt)
    {T : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus T Φ)
    {F : ℝ → ℝ} (hFm : Measurable F) (hF1 : ∀ s, |F s| ≤ 1) {a' b' : ℝ} (hFs : tsupport F ⊆ Set.Icc a' b')
    {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hDm : Measurable D) (hD : ∀ s q, 0 ≤ quadForm (D s) q)
    {G0 : Site → Site → ℝ → Matrix (Fin M) (Fin M) ℂ}
    (hG : ∀ x y : Site, TendstoUniformlyOn
      (fun (η : ℝ) (E : ℝ) => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y) (G0 x y) (𝓝[>] 0)
      (Set.Icc a' b'))
    (hm : ∀ (q : R3) (r : ℝ), ‖phaseMultiplier M q r‖ ≤ 1) {b c K : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hEv : ∀ᶠ r : ℕ in atTop, ∀ t : ℝ, |t| ≤ 1 → ∀ q : R3, ‖q‖ ≤ (r : ℝ) ^ b → ∀ x y : Site,
      Site.norm x ≤ r → Site.norm y ≤ r →
      matOpNorm (siteBlock M (evolOp Φ F r t q) x y -
          (Complex.exp (Complex.I * (inner ℝ q ((r : ℝ)⁻¹ • Site.toE x) : ℂ)) / (Real.pi : ℂ)) •
            Matrix.of fun o o' => ∫ s in tsupport F, ((F s ^ 2 * Real.exp (-(|t| * quadForm (D s) q)) : ℝ) : ℂ) *
              ((2 * Complex.I)⁻¹ * (G0 x y s o o' - star (G0 y x s o' o)))) ≤ K * (r : ℝ) ^ (-c))
    {ψ : Hil M} (hψ : (Φ fun s => (F s : ℂ)) ψ = ψ) (Q : ℝ) :
    Tendsto (fun k : ℕ × (ℝ × R3) => ⟪evol Φ ((k.1 : ℝ) ^ 2 * k.2.1) ψ,
        phaseMultiplier M k.2.2 k.1 (evol Φ ((k.1 : ℝ) ^ 2 * k.2.1) ψ)⟫_ℂ - ⟪ψ, Φ (heatFn D k.2.1 k.2.2) ψ⟫_ℂ)
      (scaleFilter Q) (𝓝 0) := by
  have hP : ‖Φ fun s => (F s : ℂ)‖ ≤ 1 := norm_calc_le hAlg hΦ (measurable_realC hFm) (norm_realC_le hF1)
  have est : ∀ ε > 0, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ t : ℝ, ∀ q : R3, |t| ≤ 1 → ‖q‖ ≤ Q →
      ∀ x y : Site, Site.norm x ≤ r → Site.norm y ≤ r → ∀ o o' : Fin M,
        ‖⟪basisVec x o, evolOp Φ F r t q (basisVec y o')⟫_ℂ -
          Complex.exp (Complex.I * (inner ℝ q ((r : ℝ)⁻¹ • Site.toE x) : ℂ)) *
            ⟪basisVec x o, Φ (heatFnF F D t q) (basisVec y o')⟫_ℂ‖ ≤ ε := by
    intro ε hε
    have h1 : ∀ᶠ r : ℕ in atTop, Q ≤ (r : ℝ) ^ b :=
      ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop Q
    have h2 : ∀ᶠ r : ℕ in atTop, K * (r : ℝ) ^ (-c) ≤ ε := by
      have : Tendsto (fun r : ℕ => K * (r : ℝ) ^ (-c)) atTop (𝓝 (K * 0)) :=
        ((tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop).const_mul K
      rw [mul_zero] at this
      exact this.eventually (Iic_mem_nhds hε)
    obtain ⟨r₀, hr₀⟩ := (hEv.and (h1.and h2)).exists_forall_of_atTop
    refine ⟨r₀, fun r hr t q ht hq x y hx hy o o' => ?_⟩
    obtain ⟨hE, hQ, hK⟩ := hr₀ r hr
    have hmat := hE t ht q (hq.trans hQ) x y hx hy
    refine le_trans ?_ (hmat.trans hK)
    rw [matOpNorm, ← Matrix.cstar_norm_def]
    refine le_trans (le_of_eq ?_) (QD.Lib.Walk.norm_entry_le_norm _ o o')
    congr 1
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, siteBlock, smul_eq_mul]
    rw [inner_heatFnF hStone hMeas hΦ hFm hF1 hFs hDm hD hG t q x y o o']
    ring
  have hent := tendsto_entries (A := fun k => evolOp Φ F k.1 k.2.1 k.2.2)
    (W := fun p => Φ (heatFnF F D p.1 p.2)) (fun p => norm_calc_le hAlg hΦ
      (by rw [heatFnF_eq]; exact ((measurable_realC hFm).mul (measurable_heatFn hDm _ _)).mul (measurable_realC hFm))
      fun s => by
        rw [heatFnF_eq, Pi.mul_apply, Pi.mul_apply, norm_mul, norm_mul]
        have h1 := norm_realC_le hF1 s
        have h2 := norm_heatFn_le hD p.1 p.2 s
        calc ‖(F s : ℂ)‖ * ‖heatFn D p.1 p.2 s‖ * ‖(F s : ℂ)‖ ≤ 1 * 1 * 1 := by gcongr
          _ = 1 := by norm_num) est
  have key : ∀ u ∈ (finSupp M : Set (Hil M)), Tendsto (fun k : ℕ × (ℝ × R3) =>
      ⟪evol Φ ((k.1 : ℝ) ^ 2 * k.2.1) ((Φ fun s => (F s : ℂ)) u), phaseMultiplier M k.2.2 k.1
        (evol Φ ((k.1 : ℝ) ^ 2 * k.2.1) ((Φ fun s => (F s : ℂ)) u))⟫_ℂ -
      ⟪(Φ fun s => (F s : ℂ)) u, Φ (heatFn D k.2.1 k.2.2) ((Φ fun s => (F s : ℂ)) u)⟫_ℂ) (scaleFilter Q) (𝓝 0) := by
    intro u hu
    have hu' : u ∈ finSupp M := hu
    have h1 : Tendsto (fun k : ℕ × (ℝ × R3) => ⟪u, evolOp Φ F k.1 k.2.1 k.2.2 u⟫_ℂ -
        ⟪u, Φ (heatFnF F D k.2.1 k.2.2) u⟫_ℂ) (scaleFilter Q) (𝓝 0) := by
      refine tendsto_inner_of_entries (fun i j => ?_) hu'
      exact hent i j
    refine h1.congr fun k => ?_
    rw [evolOp, inner_sandwich hAlg hΦ hFm ⟨1, hF1⟩, inner_heatFnF_eq hAlg hΦ hFm hF1 hDm hD]
  exact tendsto_of_dense (QD.Lib.LatticeSelfAdjoint.dense_finSupp M) hP
    (U := fun k : ℕ × (ℝ × R3) => evol Φ ((k.1 : ℝ) ^ 2 * k.2.1))
    (K := fun k : ℕ × (ℝ × R3) => phaseMultiplier M k.2.2 k.1)
    (W := fun k : ℕ × (ℝ × R3) => Φ (heatFn D k.2.1 k.2.2))
    (fun _ => norm_calc_le hAlg hΦ (measurable_expPhase _) (norm_expPhase_le _)) (fun _ => hm _ _)
    (fun _ => norm_calc_le hAlg hΦ (measurable_heatFn hDm _ _) (norm_heatFn_le hD _ _)) key hψ

end QD.Lib.RandomTwo
