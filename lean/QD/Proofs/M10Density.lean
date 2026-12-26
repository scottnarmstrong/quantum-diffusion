module

public import QD.Statements.M10.M10Density
public import QD.Statements.M10.PBoundary
public import QD.Statements.M10.PCut
public import QD.Statements.M10.BoundaryAsClaim
public import UnboundedSpectral.Statements.BorelCalculusAlgebra
public import UnboundedSpectral.Statements.BorelCalculusConvergence
public import UnboundedSpectral.Statements.BorelCalculusExists
public import UnboundedSpectral.Statements.BorelCalculusMeasures
public import UnboundedSpectral.Statements.BorelCalculusUnique
public import UnboundedSpectral.Statements.PurelyACCriterion
public import UnboundedSpectral.Statements.SelfAdjointResolvent
public import UnboundedSpectral.Statements.SpectralMeasureExists
public import UnboundedSpectral.Statements.SpectralMeasureUnique
public import UnboundedSpectral.Statements.StieltjesInversion
public import UnboundedSpectral.Statements.StoneFormula
public import QD.Defs.Model.Examples
public import QD.Lib.ParamsExist

/-!
# Proof of Lemma 15.6 (spectral measures in the bulk)  

The event is that of `BoundaryAsClaim`: every block `G_xy(E+iη)` converges uniformly on `I'`, so `⟨ψ, G(E+iη)φ⟩` does for all
finitely supported `ψ, φ` (`exists_uniform`). The spectral theorem writes `⟨ψ, G(z)ψ⟩` as the Stieltjes transform of `μ_ψ`, and
Stieltjes inversion (the paper's approximate identity) gives the density on `I` (`density_of`). `P_x F(H) P_y` follows by
polarization of the diagonal identity (`diagonal_formula`, `block_formula`), and positivity of the finite compressions from the
positivity of the densities (`posSemidef_of`).

The paper's last consequence of (15.11), that the spectral projections of null sets vanish, is not a clause of the
statement. Proposition 15.2, Proposition 15.1 and the spectral inputs other than `BorelCalculusMeasures` and `StieltjesInversion`
are not used.
-/

public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped NNReal ENNReal ComplexOrder ComplexConjugate InnerProductSpace

namespace QD.M10Density

variable {M : ℕ}

/-- `⟨ψ, (H - E - iη)⁻¹ φ⟩`, read through the calculus `Φ`. -/
noncomputable def green (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (ψ φ : Hil M) (η E : ℝ) : ℂ :=
  ⟪ψ, Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹) φ⟫_ℂ

/-- The boundary value of `⟨ψ, G φ⟩` exists uniformly on `I`, with a continuous limit. -/
def Uniform (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (I : Set ℝ) (ψ φ : Hil M) : Prop :=
  ∃ g : ℝ → ℂ, ContinuousOn g I ∧ TendstoUniformlyOn (green Φ ψ φ) g (𝓝[>] 0) I

variable {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {I : Set ℝ}

lemma uniform_zero_left (φ : Hil M) : Uniform Φ I 0 φ := by
  refine ⟨fun _ => 0, continuousOn_const, fun u hu => Eventually.of_forall fun η E _ => ?_⟩
  simpa only [green, inner_zero_left] using refl_mem_uniformity hu

lemma uniform_zero_right (ψ : Hil M) : Uniform Φ I ψ 0 := by
  refine ⟨fun _ => 0, continuousOn_const, fun u hu => Eventually.of_forall fun η E _ => ?_⟩
  simpa only [green, map_zero, inner_zero_right] using refl_mem_uniformity hu

lemma Uniform.add_left {ψ₁ ψ₂ φ : Hil M} (h₁ : Uniform Φ I ψ₁ φ) (h₂ : Uniform Φ I ψ₂ φ) : Uniform Φ I (ψ₁ + ψ₂) φ := by
  obtain ⟨g₁, c₁, u₁⟩ := h₁
  obtain ⟨g₂, c₂, u₂⟩ := h₂
  refine ⟨g₁ + g₂, c₁.add c₂, (u₁.add u₂).congr (Eventually.of_forall fun η E _ => ?_)⟩
  simp only [green, inner_add_left, Pi.add_apply]

lemma Uniform.add_right {ψ φ₁ φ₂ : Hil M} (h₁ : Uniform Φ I ψ φ₁) (h₂ : Uniform Φ I ψ φ₂) : Uniform Φ I ψ (φ₁ + φ₂) := by
  obtain ⟨g₁, c₁, u₁⟩ := h₁
  obtain ⟨g₂, c₂, u₂⟩ := h₂
  refine ⟨g₁ + g₂, c₁.add c₂, (u₁.add u₂).congr (Eventually.of_forall fun η E _ => ?_)⟩
  simp only [green, map_add, inner_add_right, Pi.add_apply]

lemma Uniform.const_mul {ψ φ ψ' φ' : Hil M} (h : Uniform Φ I ψ φ) (c : ℂ)
    (he : ∀ η E, green Φ ψ' φ' η E = c * green Φ ψ φ η E) : Uniform Φ I ψ' φ' := by
  obtain ⟨g, hc, hu⟩ := h
  refine ⟨fun E => c * g E, continuousOn_const.mul hc,
    ((uniformContinuous_const_smul c).comp_tendstoUniformlyOn hu).congr (Eventually.of_forall fun η E _ => ?_)⟩
  simp only [Function.comp_apply, smul_eq_mul, he]

/-- A finitely supported vector is a finite combination of the site orbitals. -/
lemma exists_sum_basisVec {v : Hil M} (hv : v ∈ finSupp M) :
    ∃ S : Finset (Site × Fin M), v = ∑ a ∈ S, v a • basisVec a.1 a.2 := by
  have hf : (Function.support (v : Site × Fin M → ℂ)).Finite := hv
  refine ⟨hf.toFinset, (lp.hasSum_single (by norm_num) v).unique ?_⟩
  have e : ∀ a : Site × Fin M, lp.single 2 a (v a) = v a • basisVec a.1 a.2 := fun a => by
    rw [basisVec, ← lp.single_smul, smul_eq_mul, mul_one]
  simp only [e]
  refine hasSum_sum_of_ne_finset_zero fun a ha => ?_
  have h0 : v a = 0 := by simpa using ha
  rw [h0, zero_smul]

/-- Uniform boundary values of the blocks give those of `⟨ψ, G φ⟩` for finitely supported `ψ, φ`. -/
lemma exists_uniform
    (hb : ∀ a b : Site × Fin M, Uniform Φ I (basisVec a.1 a.2) (basisVec b.1 b.2))
    {ψ φ : Hil M} (hψ : ψ ∈ finSupp M) (hφ : φ ∈ finSupp M) : Uniform Φ I ψ φ := by
  obtain ⟨S, hS⟩ := exists_sum_basisVec hψ
  obtain ⟨T, hT⟩ := exists_sum_basisVec hφ
  have hr : ∀ a : Site × Fin M, Uniform Φ I (basisVec a.1 a.2) φ := by
    intro a
    rw [hT]
    refine Finset.sum_induction _ (fun w => Uniform Φ I (basisVec a.1 a.2) w) (fun _ _ => Uniform.add_right)
      (uniform_zero_right _) fun b _ => ?_
    exact (hb a b).const_mul (φ b) fun η E => by simp only [green, map_smul, inner_smul_right]
  rw [hS]
  refine Finset.sum_induction _ (fun w => Uniform Φ I w φ) (fun _ _ => Uniform.add_left)
    (uniform_zero_left _) fun a _ => ?_
  exact (hr a).const_mul (conj (ψ a)) fun η E => by simp only [green, inner_smul_left]

/-- The spectral theorem at a non-real point: `⟨ψ, G(z) ψ⟩` is the Stieltjes transform of the spectral measure of `ψ`. -/
lemma green_eq_transform (hM : UnboundedSpectral.BorelCalculusMeasures.Stmt) {A : Hil M →ₗ.[ℂ] Hil M}
    (hΦ : IsBorelCalculus A Φ) {ψ : Hil M} {μ : Measure ℝ} (hμ : IsSpectralMeasure A ψ μ) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    green Φ ψ ψ η E = ∫ s, ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹ ∂μ := by
  have hz : ((E : ℂ) + (η : ℂ) * Complex.I).im ≠ 0 := by simpa using hη.ne'
  obtain ⟨h, heq⟩ := ((hM (Hil M) A Φ hΦ).1 _ hz).1 ψ
  exact (hμ.2 _ hz ⟨_, h⟩ heq).symm

/-- **The density** (proof of Lemma 15.6): from the uniform boundary value `g` of `⟨ψ, G ψ⟩` on `[a, b]`, the spectral
measure of
`ψ` on `[a', b']` has the continuous density `Im g / π`. -/
lemma density_of (hM : UnboundedSpectral.BorelCalculusMeasures.Stmt) (hSI : UnboundedSpectral.StieltjesInversion.Stmt)
    {A : Hil M →ₗ.[ℂ] Hil M} (hΦ : IsBorelCalculus A Φ) {a b a' b' : ℝ} (hsub : Set.Icc a' b' ⊆ Set.Icc a b)
    {ψ : Hil M} {g : ℝ → ℂ} (hg : TendstoUniformlyOn (green Φ ψ ψ) g (𝓝[>] 0) (Set.Icc a b))
    {μ : Measure ℝ} (hμ : IsSpectralMeasure A ψ μ) :
    ContinuousOn (fun E => (g E).im / Real.pi) (Set.Icc a' b') ∧ (∀ E ∈ Set.Icc a' b', 0 ≤ (g E).im / Real.pi) ∧
      μ.restrict (Set.Icc a' b') =
        (volume.restrict (Set.Icc a' b')).withDensity fun E => ENNReal.ofReal ((g E).im / Real.pi) := by
  have : IsFiniteMeasure μ := hμ.1
  refine hSI μ a' b' _ ?_
  have hu : UniformContinuous fun w : ℂ => w.im / Real.pi := by
    simpa only [Function.comp_def, Complex.imCLM_apply, smul_eq_mul, div_eq_inv_mul] using
      (uniformContinuous_const_smul Real.pi⁻¹).comp Complex.imCLM.uniformContinuous
  refine (hu.comp_tendstoUniformlyOn (hg.mono hsub)).congr ?_
  filter_upwards [self_mem_nhdsWithin] with η hη E _
  simp only [Function.comp_apply, green_eq_transform hM hΦ hμ E hη]

/-- `⟨ψ, F(H) ψ⟩ = ∫_I F π⁻¹ Im g` for bounded Borel `F` supported in `I = [a', b']`. -/
lemma diagonal_formula (hM : UnboundedSpectral.BorelCalculusMeasures.Stmt) (hSI : UnboundedSpectral.StieltjesInversion.Stmt)
    {A : Hil M →ₗ.[ℂ] Hil M} (hΦ : IsBorelCalculus A Φ) {a b a' b' : ℝ} (hsub : Set.Icc a' b' ⊆ Set.Icc a b)
    {ψ : Hil M} {g : ℝ → ℂ} (hg : TendstoUniformlyOn (green Φ ψ ψ) g (𝓝[>] 0) (Set.Icc a b))
    {F : ℝ → ℂ} (hFm : Measurable F) (hFb : ∃ K : ℝ, ∀ s, ‖F s‖ ≤ K) (hF0 : ∀ s ∉ Set.Icc a' b', F s = 0) :
    ⟪ψ, Φ F ψ⟫_ℂ = ∫ E in Set.Icc a' b', F E * (((g E).im / Real.pi : ℝ) : ℂ) := by
  obtain ⟨μ, hμ, hf⟩ := hΦ.2 ψ
  obtain ⟨hc, h0, hr⟩ := density_of hM hSI hΦ hsub hg hμ
  have hae : AEMeasurable (fun E => ENNReal.ofReal ((g E).im / Real.pi)) (volume.restrict (Set.Icc a' b')) :=
    (hc.aemeasurable measurableSet_Icc).ennreal_ofReal
  rw [hf F hFm hFb, ← setIntegral_eq_integral_of_forall_compl_eq_zero hF0, hr,
    integral_withDensity_eq_integral_toReal_smul₀ hae (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Icc fun E hE => ?_
  simp only [ENNReal.toReal_ofReal (h0 E hE), Complex.real_smul, mul_comm]

/-- **Polarization** (proof of Lemma 15.6): `⟨e, F(H) f⟩ = π⁻¹ ∫_I F (Bef - conj Bfe)/(2i)`, where the `B`'s are the boundary
values of
`⟨·, G ·⟩` on the orbitals `e, f`. -/
lemma block_formula (hM : UnboundedSpectral.BorelCalculusMeasures.Stmt) (hSI : UnboundedSpectral.StieltjesInversion.Stmt)
    {A : Hil M →ₗ.[ℂ] Hil M} (hΦ : IsBorelCalculus A Φ) {a b a' b' : ℝ} (hsub : Set.Icc a' b' ⊆ Set.Icc a b)
    {e f : Hil M} (he : e ∈ finSupp M) (hf : f ∈ finSupp M)
    (hunif : ∀ ψ ∈ finSupp M, ∀ φ ∈ finSupp M, Uniform Φ (Set.Icc a b) ψ φ)
    {F : ℝ → ℂ} (hFm : Measurable F) (hFb : ∃ K : ℝ, ∀ s, ‖F s‖ ≤ K) (hF0 : ∀ s ∉ Set.Icc a' b', F s = 0)
    {Bef Bfe : ℝ → ℂ} (hBef : ∀ E ∈ Set.Icc a' b', Tendsto (fun η => green Φ e f η E) (𝓝[>] 0) (𝓝 (Bef E)))
    (hBfe : ∀ E ∈ Set.Icc a' b', Tendsto (fun η => green Φ f e η E) (𝓝[>] 0) (𝓝 (Bfe E))) :
    IntegrableOn (fun E => F E * ((2 * Complex.I)⁻¹ * (Bef E - conj (Bfe E)))) (Set.Icc a' b') ∧
      ⟪e, Φ F f⟫_ℂ = ((Real.pi⁻¹ : ℝ) : ℂ) *
        ∫ E in Set.Icc a' b', F E * ((2 * Complex.I)⁻¹ * (Bef E - conj (Bfe E))) := by
  obtain ⟨gee, cee, uee⟩ := hunif e he e he
  obtain ⟨gef, cef, uef⟩ := hunif e he f hf
  obtain ⟨gfe, cfe, ufe⟩ := hunif f hf e he
  obtain ⟨gff, cff, uff⟩ := hunif f hf f hf
  let k : (ℝ → ℂ) → (ℝ → ℂ) → ℝ → ℂ := fun p q E => (2 * Complex.I)⁻¹ * (p E - conj (q E))
  have hint : ∀ p q : ℝ → ℂ, ContinuousOn p (Set.Icc a b) → ContinuousOn q (Set.Icc a b) →
      IntegrableOn (fun E => F E * k p q E) (Set.Icc a' b') := by
    intro p q hp hq
    have hk : ContinuousOn (k p q) (Set.Icc a b) :=
      continuousOn_const.mul (hp.sub (Complex.continuous_conj.comp_continuousOn hq))
    obtain ⟨K, hK⟩ := hFb
    exact Integrable.bdd_mul (hk.mono hsub).integrableOn_Icc hFm.aestronglyMeasurable (Eventually.of_forall hK)
  have hmemef : ∀ E ∈ Set.Icc a' b', Bef E = gef E := fun E hE =>
    tendsto_nhds_unique (hBef E hE) (uef.tendsto_at (hsub hE))
  have hmemfe : ∀ E ∈ Set.Icc a' b', Bfe E = gfe E := fun E hE =>
    tendsto_nhds_unique (hBfe E hE) (ufe.tendsto_at (hsub hE))
  have hcongr : Set.EqOn (fun E => F E * k gef gfe E) (fun E => F E * k Bef Bfe E) (Set.Icc a' b') := fun E hE => by
    simp only [k, hmemef E hE, hmemfe E hE]
  refine ⟨(hint gef gfe cef cfe).congr_fun hcongr measurableSet_Icc, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Icc hcongr]
  let R : (ℝ → ℂ) → (ℝ → ℂ) → ℂ := fun p q => ∫ E in Set.Icc a' b', F E * k p q E
  have hquad : ∀ c : ℂ, ⟪e, Φ F e⟫_ℂ + c * ⟪e, Φ F f⟫_ℂ + conj c * ⟪f, Φ F e⟫_ℂ + conj c * c * ⟪f, Φ F f⟫_ℂ =
      ((Real.pi⁻¹ : ℝ) : ℂ) * (R gee gee + c * R gef gfe + conj c * R gfe gef + conj c * c * R gff gff) := by
    intro c
    have hψ : e + c • f ∈ finSupp M := add_mem he (Submodule.smul_mem _ c hf)
    obtain ⟨g, -, ug⟩ := hunif _ hψ _ hψ
    have hexp : ∀ T : Hil M →L[ℂ] Hil M, ⟪e + c • f, T (e + c • f)⟫_ℂ =
        ⟪e, T e⟫_ℂ + c * ⟪e, T f⟫_ℂ + conj c * ⟪f, T e⟫_ℂ + conj c * c * ⟪f, T f⟫_ℂ := by
      intro T
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
      ring
    have hg : ∀ E ∈ Set.Icc a' b', g E = gee E + c * gef E + conj c * gfe E + conj c * c * gff E := by
      intro E hE
      have hE' := hsub hE
      refine tendsto_nhds_unique (ug.tendsto_at hE') ?_
      refine ((((uee.tendsto_at hE').add ((uef.tendsto_at hE').const_mul c)).add
        ((ufe.tendsto_at hE').const_mul (conj c))).add ((uff.tendsto_at hE').const_mul (conj c * c))).congr fun η => ?_
      exact (hexp _).symm
    have hsum : ∀ E ∈ Set.Icc a' b', F E * (((g E).im / Real.pi : ℝ) : ℂ) =
        ((Real.pi⁻¹ : ℝ) : ℂ) * (F E * k gee gee E + c * (F E * k gef gfe E) + conj c * (F E * k gfe gef E) +
          conj c * c * (F E * k gff gff E)) := by
      intro E hE
      have him : (((g E).im : ℝ) : ℂ) = k g g E := by
        simp only [k, Complex.sub_conj]
        push_cast
        field_simp
      rw [div_eq_inv_mul, Complex.ofReal_mul, him]
      simp only [k, hg E hE, map_add, map_mul, Complex.conj_conj]
      ring
    rw [← hexp, diagonal_formula hM hSI hΦ hsub ug hFm hFb hF0, setIntegral_congr_fun measurableSet_Icc hsum,
      integral_const_mul]
    have i₁ : IntegrableOn (fun E => F E * k gee gee E) (Set.Icc a' b') := hint gee gee cee cee
    have i₂ : IntegrableOn (fun E => c * (F E * k gef gfe E)) (Set.Icc a' b') := (hint gef gfe cef cfe).const_mul c
    have i₃ : IntegrableOn (fun E => conj c * (F E * k gfe gef E)) (Set.Icc a' b') :=
      (hint gfe gef cfe cef).const_mul (conj c)
    have i₄ : IntegrableOn (fun E => conj c * c * (F E * k gff gff E)) (Set.Icc a' b') :=
      (hint gff gff cff cff).const_mul (conj c * c)
    have i₁₂ : IntegrableOn (fun E => F E * k gee gee E + c * (F E * k gef gfe E)) (Set.Icc a' b') := i₁.add i₂
    have i₁₃ : IntegrableOn (fun E => F E * k gee gee E + c * (F E * k gef gfe E) + conj c * (F E * k gfe gef E))
        (Set.Icc a' b') := i₁₂.add i₃
    rw [integral_add i₁₃ i₄, integral_add i₁₂ i₃, integral_add i₁ i₂, integral_const_mul, integral_const_mul,
      integral_const_mul]
  have h0 := hquad 0
  have h1 := hquad 1
  have hI := hquad Complex.I
  have hee : ⟪e, Φ F e⟫_ℂ = ((Real.pi⁻¹ : ℝ) : ℂ) * R gee gee := by simpa using h0
  have hff : ⟪f, Φ F f⟫_ℂ = ((Real.pi⁻¹ : ℝ) : ℂ) * R gff gff := by
    obtain ⟨g, -, ug⟩ := hunif f hf f hf
    have hgg : Set.EqOn (fun E => F E * (((g E).im / Real.pi : ℝ) : ℂ))
        (fun E => ((Real.pi⁻¹ : ℝ) : ℂ) * (F E * k gff gff E)) (Set.Icc a' b') := by
      intro E hE
      have hgE : g E = gff E := tendsto_nhds_unique (ug.tendsto_at (hsub hE)) (uff.tendsto_at (hsub hE))
      have him : (((gff E).im : ℝ) : ℂ) = k gff gff E := by
        simp only [k, Complex.sub_conj]
        push_cast
        field_simp
      dsimp only
      rw [hgE, div_eq_inv_mul, Complex.ofReal_mul, him]
      ring
    rw [diagonal_formula hM hSI hΦ hsub ug hFm hFb hF0, setIntegral_congr_fun measurableSet_Icc hgg, integral_const_mul]
  simp only [map_one, one_mul] at h1
  simp only [Complex.conj_I] at hI
  change _ = _ * R gef gfe
  linear_combination (1 / 2 : ℂ) * h1 - (Complex.I / 2) * hI - ((1 - Complex.I) / 2) * hee - ((1 - Complex.I) / 2) * hff +
    ((⟪e, Φ F f⟫_ℂ - ⟪f, Φ F e⟫_ℂ - ((Real.pi⁻¹ : ℝ) : ℂ) * (R gef gfe - R gfe gef)) / 2 +
      Complex.I * (((Real.pi⁻¹ : ℝ) : ℂ) * R gff gff - ⟪f, Φ F f⟫_ℂ) / 2) * Complex.I_sq

/-- **Positivity passes to every finite compression** (proof of Lemma 15.6). -/
lemma posSemidef_of (hM : UnboundedSpectral.BorelCalculusMeasures.Stmt) (hSI : UnboundedSpectral.StieltjesInversion.Stmt)
    {A : Hil M →ₗ.[ℂ] Hil M} (hΦ : IsBorelCalculus A Φ) {a b a' b' : ℝ} (hsub : Set.Icc a' b' ⊆ Set.Icc a b)
    (hunif : ∀ ψ ∈ finSupp M, ∀ φ ∈ finSupp M, Uniform Φ (Set.Icc a b) ψ φ) {E : ℝ} (hE : E ∈ Set.Icc a' b')
    (S : Finset Site) (P : Matrix (S × Fin M) (S × Fin M) ℂ) (hP : IsImBoundaryMatrix Φ E S P) : P.PosSemidef := by
  obtain ⟨B, hB, rfl⟩ := hP
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun p q => ?_) fun v => ?_
  · simp only [imBoundaryMatrix, Complex.star_def, map_mul, map_sub, map_inv₀, Complex.conj_conj, map_ofNat,
      Complex.conj_I]
    ring
  let e : S × Fin M → Hil M := fun p => basisVec p.1.1 p.2
  let ψ : Hil M := ∑ p, v p • e p
  have hψ : ψ ∈ finSupp M := Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (QD.ModelExamples.basisVec_mem_finSupp _ _)
  let h : ℂ := ∑ p, ∑ q, conj (v p) * v q * B p.1 q.1 p.2 q.2
  have hblock : ∀ p q : S × Fin M, Tendsto (fun η => green Φ (e p) (e q) η E) (𝓝[>] 0) (𝓝 (B p.1 q.1 p.2 q.2)) :=
    fun p q => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hB p.1 q.1) p.2) q.2
  have hlim : Tendsto (fun η => green Φ ψ ψ η E) (𝓝[>] 0) (𝓝 h) := by
    have hexp : ∀ η : ℝ, ∑ p, ∑ q, conj (v p) * v q * green Φ (e p) (e q) η E = green Φ ψ ψ η E := by
      intro η
      simp only [green, ψ, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    exact (tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ => (hblock p q).const_mul _).congr hexp
  obtain ⟨g, -, ug⟩ := hunif ψ hψ ψ hψ
  obtain ⟨μ, hμ, -⟩ := hΦ.2 ψ
  have hpos := (density_of hM hSI hΦ hsub ug hμ).2.1 E hE
  rw [tendsto_nhds_unique (ug.tendsto_at (hsub hE)) hlim] at hpos
  have him : 0 ≤ h.im := by
    simpa [div_mul_cancel₀ _ Real.pi_ne_zero] using mul_nonneg hpos Real.pi_pos.le
  have hconj : conj h = ∑ p, ∑ q, conj (v p) * v q * conj (B q.1 p.1 q.2 p.2) := by
    simp only [h, map_sum, map_mul, Complex.conj_conj]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hform : star v ⬝ᵥ (imBoundaryMatrix B).mulVec v = (2 * Complex.I)⁻¹ * (h - conj h) := by
    rw [hconj]
    simp only [h, dotProduct, Matrix.mulVec, imBoundaryMatrix, Pi.star_apply, Complex.star_def, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hreal : (2 * Complex.I)⁻¹ * (h - conj h) = (h.im : ℂ) := by
    rw [Complex.sub_conj]
    push_cast
    field_simp
  rw [hform, hreal]
  exact Complex.zero_le_real.2 him

theorem proof : QD.PBoundary.Stmt → QD.PCut.Stmt → QD.BoundaryAsClaim.Stmt → UnboundedSpectral.BorelCalculusAlgebra.Stmt →
    UnboundedSpectral.BorelCalculusConvergence.Stmt → UnboundedSpectral.BorelCalculusExists.Stmt →
    UnboundedSpectral.BorelCalculusMeasures.Stmt → UnboundedSpectral.BorelCalculusUnique.Stmt →
    UnboundedSpectral.PurelyACCriterion.Stmt → UnboundedSpectral.SelfAdjointResolvent.Stmt →
    UnboundedSpectral.SpectralMeasureExists.Stmt → UnboundedSpectral.SpectralMeasureUnique.Stmt →
    UnboundedSpectral.StieltjesInversion.Stmt → UnboundedSpectral.StoneFormula.Stmt → QD.M10Density.Stmt := by
  intro _ _ hBA _ _ _ hM _ _ _ _ _ hSI _ cstar hc0 hc12 a a' b' b ha haa hab hbb hb
  obtain ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, hBA⟩ :=
    hBA cstar hc0 hc12 a b ha (haa.le.trans (hab.trans hbb.le)) hb
  obtain ⟨p, hp, hk₁, hk₂, hk₃, hk₄, hpν, hpγ, Cemp, hCemp, hq, hqm, hm⟩ :=
    QD.Lib.ParamsExist.exists_admissible ν₀max γ₂max hν hγ Cemp₀ qStar₀ m₀
  obtain ⟨_, M₀, hBA⟩ := hBA p hp hk₁ hk₂ hk₃ hk₄ hpν hpγ Cemp hCemp hq hqm hm
  refine ⟨M₀, fun M hM₀ cf hcf hdeg Ω mΩ P ℱ W hW => ?_⟩
  filter_upwards [hBA M hM₀ cf hcf hdeg Ω mΩ P ℱ W hW] with ω hω Φ hΦ
  intro I
  have hsub : I ⊆ Set.Icc a b := Set.Icc_subset_Icc haa.le hbb.le
  have hbasis : ∀ x y : Site × Fin M, Uniform Φ (Set.Icc a b) (basisVec x.1 x.2) (basisVec y.1 y.2) := by
    intro x y
    obtain ⟨Bf, hc, hu⟩ := (hω Φ hΦ).1 x.1 y.1
    have hentry : UniformContinuous fun T : Matrix (Fin M) (Fin M) ℂ => T x.2 y.2 :=
      (Pi.uniformContinuous_proj (fun _ : Fin M => ℂ) y.2).comp
        (Pi.uniformContinuous_proj (fun _ : Fin M => Fin M → ℂ) x.2)
    exact ⟨fun E => Bf E x.2 y.2, hentry.continuous.comp_continuousOn hc, hentry.comp_tendstoUniformlyOn hu⟩
  have hunif : ∀ ψ ∈ finSupp M, ∀ φ ∈ finSupp M, Uniform Φ (Set.Icc a b) ψ φ :=
    fun ψ hψ φ hφ => exists_uniform hbasis hψ hφ
  refine ⟨fun ψ hψ => ?_, fun x y E hE => ?_, fun F hFm hFb hF0 Bf hBf x y => ?_,
    fun E hE S A hA => posSemidef_of hM hSI hΦ hsub hunif hE S A hA⟩
  · obtain ⟨g, -, ug⟩ := hunif ψ hψ ψ hψ
    obtain ⟨μ₀, hμ₀, -⟩ := hΦ.2 ψ
    refine ⟨fun E => (g E).im / Real.pi, (density_of hM hSI hΦ hsub ug hμ₀).1, fun E hE => ?_, fun μ hμ => ?_⟩
    · simpa only [green, Function.comp_apply, div_eq_inv_mul] using
        ((Complex.continuous_im.tendsto _).comp (ug.tendsto_at (hsub hE))).const_mul Real.pi⁻¹
    · exact (density_of hM hSI hΦ hsub ug (((hM (Hil M) _ Φ hΦ).2.2.1 ψ μ).1 hμ)).2.2
  · obtain ⟨Bf, -, hu⟩ := (hω Φ hΦ).1 x y
    exact ⟨Bf E, hu.tendsto_at (hsub hE)⟩
  · intro integrand o o'
    have hentry : ∀ (x y : Site) (o o' : Fin M), ∀ E ∈ I,
        Tendsto (fun η => green Φ (basisVec x o) (basisVec y o') η E) (𝓝[>] 0) (𝓝 (Bf x y E o o')) :=
      fun x y o o' E hE => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hBf x y E hE) o) o'
    exact block_formula hM hSI hΦ hsub (QD.ModelExamples.basisVec_mem_finSupp x o) (QD.ModelExamples.basisVec_mem_finSupp y o') hunif hFm hFb hF0
      (hentry x y o o') (hentry y x o' o)

end QD.M10Density
