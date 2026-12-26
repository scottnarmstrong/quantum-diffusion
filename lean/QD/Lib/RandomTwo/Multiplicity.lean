module

public import QD.Lib.RandomTwo.Spectrum
public import UnboundedSpectral.Statements.StoneFormula
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Clause (i) of Theorem 2: infinite multiplicity (rank form)

proof of Theorem 1: by polarization of (4.2) (`StoneFormula` with the resolvent family
`G(z) = Φ((s - z)⁻¹)`), the spectral densities over the site basis are `π⁻¹ [Im G]_{ij}(s + i0)`; on the `kM` orbitals of the
`k` sites of Proposition 3.4 (iii) this matrix is positive definite, so its rank is `kM ≥ k`, for almost every `s` and
every choice of densities (densities are unique almost everywhere).
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped ENNReal ComplexOrder ComplexConjugate InnerProductSpace

namespace QD.Lib.RandomTwo

variable {M : ℕ}

/-- The density `π⁻¹ [Im G]_{ij}(s + i0)` of the complex spectral measure `⟪e_i, 1_·(H) e_j⟫` on the site basis. -/
noncomputable def dens (G0 : Site → Site → ℝ → Matrix (Fin M) (Fin M) ℂ) (i j : Site × Fin M) (s : ℝ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ((2 * Complex.I)⁻¹ * (G0 i.1 j.1 s i.2 j.2 - star (G0 j.1 i.1 s j.2 i.2)))

/-- An entry of a uniformly convergent family of matrices converges uniformly. -/
theorem tendstoUniformlyOn_entry {l : Filter ℝ} {s : Set ℝ} {F : ℝ → ℝ → Matrix (Fin M) (Fin M) ℂ}
    {f : ℝ → Matrix (Fin M) (Fin M) ℂ} (h : TendstoUniformlyOn F f l s) (o o' : Fin M) :
    TendstoUniformlyOn (fun η E => F η E o o') (fun E => f E o o') l s :=
  ((Matrix.uniformContinuous (Fin M) (Fin M) ℂ).1 uniformContinuous_id o o').comp_tendstoUniformlyOn h

/-- `(F₁ - conj F₂)/(2i)` converges uniformly when `F₁, F₂` do. -/
theorem tendstoUniformlyOn_imPart {l : Filter ℝ} {s : Set ℝ} {F₁ F₂ : ℝ → ℝ → ℂ} {f₁ f₂ : ℝ → ℂ}
    (h₁ : TendstoUniformlyOn F₁ f₁ l s) (h₂ : TendstoUniformlyOn F₂ f₂ l s) :
    TendstoUniformlyOn (fun η E => (F₁ η E - conj (F₂ η E)) / (2 * Complex.I))
      (fun E => (f₁ E - conj (f₂ E)) / (2 * Complex.I)) l s := by
  rw [Metric.tendstoUniformlyOn_iff] at *
  intro ε hε
  filter_upwards [h₁ ε hε, h₂ ε hε] with η e₁ e₂ E hE
  have d₁ := e₁ E hE
  have d₂ := e₂ E hE
  rw [dist_eq_norm] at d₁ d₂ ⊢
  have e : (f₁ E - conj (f₂ E)) / (2 * Complex.I) - (F₁ η E - conj (F₂ η E)) / (2 * Complex.I) =
      ((f₁ E - F₁ η E) - conj (f₂ E - F₂ η E)) / (2 * Complex.I) := by
    rw [map_sub]
    ring
  have h2 : ‖(2 : ℂ) * Complex.I‖ = 2 := by simp
  rw [e, norm_div, h2]
  have := norm_sub_le (f₁ E - F₁ η E) (conj (f₂ E - F₂ η E))
  rw [Complex.norm_conj] at this
  linarith

/-- Polarized (4.2) (proof of Theorem 1), by `StoneFormula`: `⟪e_i, F(H) e_j⟫ = ∫_{[a,b]} F(s) π⁻¹ [Im G]_{ij}(s + i0) ds`
for bounded Borel `F` vanishing off `[a, b]`, where the boundary values converge uniformly on `[a, b]`. -/
theorem inner_eq_integral (hStone : StoneFormula.Stmt) (hMeas : BorelCalculusMeasures.Stmt)
    {T : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus T Φ) {a b : ℝ}
    {G0 : Site → Site → ℝ → Matrix (Fin M) (Fin M) ℂ}
    (hG : ∀ x y : Site, TendstoUniformlyOn
      (fun (η : ℝ) (E : ℝ) => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y) (G0 x y) (𝓝[>] 0)
      (Set.Icc a b))
    (i j : Site × Fin M) {F : ℝ → ℂ} (hFm : Measurable F) (hFb : ∃ C : ℝ, ∀ s, ‖F s‖ ≤ C)
    (hF0 : ∀ s, s ∉ Set.Icc a b → F s = 0) :
    ⟪siteBasis M i, Φ F (siteBasis M j)⟫_ℂ = ∫ s in Set.Icc a b, F s * dens G0 i j s := by
  set G : ℂ → Hil M →L[ℂ] Hil M := fun z => Φ fun s => ((s : ℂ) - z)⁻¹
  have hGf : IsResolventFamily T G := fun z hz => (hMeas _ T Φ hΦ).1 z hz
  set L : ℝ → ℂ := fun E => (G0 i.1 j.1 E i.2 j.2 - conj (G0 j.1 i.1 E j.2 i.2)) / (2 * Complex.I)
  have hu : TendstoUniformlyOn
      (fun (η : ℝ) (x : ℝ) => (⟪siteBasis M i, G ((x : ℂ) + (η : ℂ) * Complex.I) (siteBasis M j)⟫_ℂ -
        starRingEnd ℂ ⟪siteBasis M j, G ((x : ℂ) + (η : ℂ) * Complex.I) (siteBasis M i)⟫_ℂ) / (2 * Complex.I))
      L (𝓝[>] 0) (Set.Icc a b) :=
    tendstoUniformlyOn_imPart (tendstoUniformlyOn_entry (hG i.1 j.1) i.2 j.2)
      (tendstoUniformlyOn_entry (hG j.1 i.1) j.2 i.2)
  rw [hStone _ T Φ hΦ G hGf _ _ a b L hu F hFm hFb hF0, ← integral_const_mul]
  congr 1
  funext s
  simp only [dens, L, div_eq_inv_mul]
  have e1 : star (G0 j.1 i.1 s j.2 i.2) = conj (G0 j.1 i.1 s j.2 i.2) := rfl
  rw [e1]
  ring

/-- The case `F = 1_B`, `B ⊆ [a, b]` Borel: `⟪e_i, 1_B(H) e_j⟫ = ∫_B π⁻¹ [Im G]_{ij}(s + i0) ds`. -/
theorem inner_indicator_eq (hStone : StoneFormula.Stmt) (hMeas : BorelCalculusMeasures.Stmt)
    {T : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus T Φ) {a b : ℝ}
    {G0 : Site → Site → ℝ → Matrix (Fin M) (Fin M) ℂ}
    (hG : ∀ x y : Site, TendstoUniformlyOn
      (fun (η : ℝ) (E : ℝ) => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y) (G0 x y) (𝓝[>] 0)
      (Set.Icc a b))
    (i j : Site × Fin M) {B : Set ℝ} (hB : B ⊆ Set.Icc a b) (hBm : MeasurableSet B) :
    ⟪siteBasis M i, Φ (B.indicator 1) (siteBasis M j)⟫_ℂ = ∫ s in B, dens G0 i j s := by
  have hbdd : ∃ C : ℝ, ∀ s, ‖B.indicator (1 : ℝ → ℂ) s‖ ≤ C :=
    ⟨1, fun s => by by_cases hs : s ∈ B <;> simp [hs]⟩
  rw [inner_eq_integral hStone hMeas hΦ hG i j (F := B.indicator 1) (measurable_one.indicator hBm) hbdd
    fun s hs => Set.indicator_of_notMem (fun h => hs (hB h)) _]
  have e : ∀ s, B.indicator (1 : ℝ → ℂ) s * dens G0 i j s = B.indicator (dens G0 i j) s := by
    intro s
    by_cases hs : s ∈ B <;> simp [hs]
  simp_rw [e]
  rw [setIntegral_indicator hBm, Set.inter_eq_right.2 hB]

theorem continuousOn_dens {a b : ℝ} {G0 : Site → Site → ℝ → Matrix (Fin M) (Fin M) ℂ}
    (hc : ∀ x y : Site, ContinuousOn (G0 x y) (Set.Icc a b)) (i j : Site × Fin M) :
    ContinuousOn (dens G0 i j) (Set.Icc a b) := by
  have e₁ := (continuous_id.matrix_elem i.2 j.2).comp_continuousOn (hc i.1 j.1)
  have e₂ := continuous_star.comp_continuousOn ((continuous_id.matrix_elem j.2 i.2).comp_continuousOn (hc j.1 i.1))
  exact continuousOn_const.mul (continuousOn_const.mul (e₁.sub e₂))

/-- The orbitals at the sites of `S`, as a subtype of a `Finset`, are `S × Fin M`. -/
def orbitalEquiv (S : Finset Site) : (S ×ˢ (Finset.univ : Finset (Fin M)) : Finset (Site × Fin M)) ≃ S × Fin M where
  toFun i := (⟨i.1.1, (Finset.mem_product.1 i.2).1⟩, i.1.2)
  invFun p := ⟨(p.1.1, p.2), Finset.mem_product.2 ⟨p.1.2, Finset.mem_univ _⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Densities of the spectral measures on `I` are unique almost everywhere. -/
theorem dens_ae_eq {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {I : Set ℝ} (hI : MeasurableSet I)
    {ρ ρ' : Site × Fin M → Site × Fin M → ℝ → ℂ} (hρ : IsSpectralDensityOn Φ (siteBasis M) I ρ)
    (hρ' : IsSpectralDensityOn Φ (siteBasis M) I ρ') (i j : Site × Fin M) :
    ρ' i j =ᵐ[volume.restrict I] ρ i j := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ _ => (hρ' i j).1.integrable.restrict)
    (fun s _ _ => (hρ i j).1.integrable.restrict) fun s hs _ => ?_
  rw [Measure.restrict_restrict hs, ← (hρ' i j).2 _ Set.inter_subset_right (hs.inter hI),
    ← (hρ i j).2 _ Set.inter_subset_right (hs.inter hI)]

/-- **Clause (i), infinite multiplicity** (proof of Theorem 1), in the rank form of `HasInfiniteMultiplicityAE`,
from the boundary values on `[a', b'] ⊇ [a, b]` (uniform limit, continuous) and positivity of `[Im G]` on `k` sites. -/
theorem hasInfiniteMultiplicityAE (hStone : StoneFormula.Stmt) (hMeas : BorelCalculusMeasures.Stmt) (hM : 1 ≤ M)
    {T : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus T Φ) {a b a' b' : ℝ}
    (ha : a' ≤ a) (hb : b ≤ b') {G0 : Site → Site → ℝ → Matrix (Fin M) (Fin M) ℂ}
    (hG : ∀ x y : Site,
      TendstoUniformlyOn (fun (η : ℝ) (E : ℝ) => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y)
        (G0 x y) (𝓝[>] 0) (Set.Icc a' b') ∧
      ContinuousOn (G0 x y) (Set.Icc a' b'))
    (hk : ∀ k : ℕ, ∃ S : Finset Site, S.card = k ∧
      ∀ E ∈ Set.Icc a' b', (imBoundaryMatrix fun x y : S => G0 x.1 y.1 E).PosDef) :
    HasInfiniteMultiplicityAE Φ (siteBasis M) (Set.Icc a b) := by
  have hsub : Set.Icc a b ⊆ Set.Icc a' b' := Set.Icc_subset_Icc ha hb
  have hd : IsSpectralDensityOn Φ (siteBasis M) (Set.Icc a b) (dens G0) := fun i j =>
    ⟨(continuousOn_dens (fun x y => (hG x y).2.mono hsub) i j).integrableOn_Icc,
      fun B hB hBm => inner_indicator_eq hStone hMeas hΦ (fun x y => (hG x y).1.mono hsub) i j hB hBm⟩
  refine ⟨⟨_, hd⟩, fun ρ hρ => ?_⟩
  have hall : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), ∀ i j, ρ i j s = dens G0 i j s := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact dens_ae_eq measurableSet_Icc hd hρ i
  filter_upwards [hall, ae_restrict_mem measurableSet_Icc] with s hs hsI k
  obtain ⟨S, hS, hpd⟩ := hk k
  refine ⟨S ×ˢ Finset.univ, ?_⟩
  have hP := (hpd s (hsub hsI)).smul (inv_pos.2 Real.pi_pos)
  have e : (Matrix.of fun i j : (S ×ˢ (Finset.univ : Finset (Fin M)) : Finset (Site × Fin M)) => ρ i j s) =
      ((Real.pi⁻¹ : ℝ) • imBoundaryMatrix fun x y : S => G0 x.1 y.1 s).submatrix (orbitalEquiv S) (orbitalEquiv S) := by
    ext i j
    rw [Matrix.of_apply, hs]
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_inv, dens, imBoundaryMatrix,
      orbitalEquiv, Equiv.coe_fn_mk]
  rw [e, Matrix.rank_submatrix, Matrix.rank_of_isUnit _ hP.isUnit, Fintype.card_prod, Fintype.card_coe, hS,
    Fintype.card_fin]
  exact Nat.le_mul_of_pos_right k hM

end QD.Lib.RandomTwo
