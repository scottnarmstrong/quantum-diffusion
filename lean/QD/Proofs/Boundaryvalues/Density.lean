module

public import QD.Defs.Setting.Boundary
public import QD.Lib.ResolventFnBound
public import UnboundedSpectral.Statements.BorelCalculusMeasures
public import UnboundedSpectral.Statements.StieltjesInversion
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# Proposition 3.4 (ii): the spectral density from uniform boundary values

For a finitely supported `ψ` and a spectral measure `μ` of the
calculus, `π⁻¹ Im ∫ (s - E - iη)⁻¹ dμ(s) = π⁻¹ Im⟪ψ, G(E+iη)ψ⟫` (`UnboundedSpectral.BorelCalculusMeasures`) is a finite
combination of the
entries `G_xy(E+iη)`, so it converges uniformly on `[a, b]` to `π⁻¹ Im⟨ψ, G(E+i0)ψ⟩` when the blocks do; Stieltjes inversion
(`UnboundedSpectral.StieltjesInversion`) gives `μ_ψ(dE) = π⁻¹ Im⟨ψ, G(E+i0)ψ⟩ dE` on `[a, b]`, with a nonnegative density.
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped ComplexConjugate InnerProductSpace

namespace QD.Boundaryvalues

variable {M : ℕ}

/-- A finite sum of uniformly convergent families converges uniformly. -/
theorem tendstoUniformlyOn_finsetSum {ι : Type*} {l : Filter ℝ} {T : Set ℝ} (s : Finset ι) {F : ι → ℝ → ℝ → ℂ}
    {f : ι → ℝ → ℂ} (h : ∀ i ∈ s, TendstoUniformlyOn (F i) (f i) l T) :
    TendstoUniformlyOn (fun η E => ∑ i ∈ s, F i η E) (fun E => ∑ i ∈ s, f i E) l T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (0 : ℂ)) (f := l)).tendstoUniformlyOn_const T
  | insert i s hi ih =>
    have h1 := (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    exact h1

/-- `⟨ψ, G(E+i0)ψ⟩ = ∑ conj ψ_p G_pq(E+i0) ψ_q`, from blocks `G0`. -/
noncomputable def qForm (G0 : Site → Site → ℝ → Matrix (Fin M) (Fin M) ℂ) (ψ : Hil M) (E : ℝ) : ℂ :=
  ∑' p : (Site × Fin M) × (Site × Fin M), conj (ψ p.1) * G0 p.1.1 p.2.1 E p.1.2 p.2.2 * ψ p.2

lemma qForm_eq {G0 : Site → Site → ℝ → Matrix (Fin M) (Fin M) ℂ} {ψ : Hil M} {S : Finset (Site × Fin M)}
    (hS : ∀ a, a ∉ S → ψ a = 0) (E : ℝ) :
    qForm G0 ψ E = ∑ i ∈ S, ∑ j ∈ S, conj (ψ i) * ψ j * G0 i.1 j.1 E i.2 j.2 := by
  have hz : ∀ p ∉ S ×ˢ S, conj (ψ p.1) * G0 p.1.1 p.2.1 E p.1.2 p.2.2 * ψ p.2 = 0 := by
    intro p hp
    rcases not_and_or.1 (fun k => hp (Finset.mem_product.2 k)) with k | k
    · simp [hS _ k]
    · simp [hS _ k]
  rw [qForm, tsum_eq_sum hz, Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **(ii), the spectral density**, from entrywise uniform boundary values on `[a, b]`. -/
theorem density (hBCM : BorelCalculusMeasures.Stmt) (hSI : StieltjesInversion.Stmt) {A : Hil M →ₗ.[ℂ] Hil M}
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus A Φ) {a b : ℝ}
    {G0 : Site → Site → ℝ → Matrix (Fin M) (Fin M) ℂ}
    (hG : ∀ (x y : Site) (o o' : Fin M), TendstoUniformlyOn
      (fun (η : ℝ) (E : ℝ) => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y o o')
      (fun E => G0 x y E o o') (𝓝[>] 0) (Set.Icc a b))
    {ψ : Hil M} (hψ : ψ ∈ finSupp M) {μ : Measure ℝ} (hμ : IsSpectralMeasureOfCalculus Φ ψ μ) :
    (∀ E ∈ Set.Icc a b, 0 ≤ (qForm G0 ψ E).im) ∧
      μ.restrict (Set.Icc a b) =
        (volume.restrict (Set.Icc a b)).withDensity fun E => ENNReal.ofReal (Real.pi⁻¹ * (qForm G0 ψ E).im) := by
  set S : Finset (Site × Fin M) := Set.Finite.toFinset hψ with hSdef
  have hS : ∀ a, a ∉ S → ψ a = 0 := fun a ha => by
    by_contra k
    exact ha ((Set.Finite.mem_toFinset hψ).2 k)
  -- the vector as a finite combination of the basis vectors
  have hdec : ψ = ∑ i ∈ S, ψ i • basisVec i.1 i.2 := by
    refine lp.ext (funext fun c => ?_)
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, basisVec, lp.single_apply, smul_eq_mul]
    by_cases hc : c ∈ S
    · rw [Finset.sum_eq_single_of_mem c hc fun d _ hd => by simp [Ne.symm hd]]
      simp
    · rw [hS c hc, Finset.sum_eq_zero fun d hd => by
        simp only [Pi.single_apply]
        split_ifs with k
        · exact absurd (k ▸ hd) hc
        · simp]
  have hexp : ∀ T : Hil M →L[ℂ] Hil M, ⟪ψ, T ψ⟫_ℂ =
      ∑ i ∈ S, ∑ j ∈ S, conj (ψ i) * ψ j * ⟪basisVec i.1 i.2, T (basisVec j.1 j.2)⟫_ℂ := by
    intro T
    conv_lhs => rw [hdec]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hall := hBCM (Hil M) A Φ hΦ
  have hsm : IsSpectralMeasure A ψ μ := (hall.2.2.1 ψ μ).1 hμ
  have : IsFiniteMeasure μ := hsm.1
  have hint : ∀ η : ℝ, 0 < η → ∀ E : ℝ, ∫ s, ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹ ∂μ =
      ∑ i ∈ S, ∑ j ∈ S, conj (ψ i) * ψ j *
        latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) i.1 j.1 i.2 j.2 := by
    intro η hη E
    have hm : Measurable fun s : ℝ => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹ := by fun_prop
    rw [← (hall.2.2.2 _ hm ⟨η⁻¹, QD.Lib.ResolventFnBound.norm_res_le E hη⟩ ψ μ hsm).1, hexp]
    rfl
  have hU : TendstoUniformlyOn
      (fun (η : ℝ) (E : ℝ) => ∑ i ∈ S, ∑ j ∈ S, conj (ψ i) * ψ j *
        latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) i.1 j.1 i.2 j.2)
      (fun E => qForm G0 ψ E) (𝓝[>] 0) (Set.Icc a b) := by
    simp only [qForm_eq hS]
    refine tendstoUniformlyOn_finsetSum S fun i _ => tendstoUniformlyOn_finsetSum S fun j _ => ?_
    exact (uniformContinuous_const_smul (conj (ψ i) * ψ j)).comp_tendstoUniformlyOn (hG i.1 j.1 i.2 j.2)
  have hL : UniformContinuous fun z : ℂ => Real.pi⁻¹ * z.im :=
    ((Real.pi⁻¹ : ℝ) • Complex.imCLM).uniformContinuous
  have hconv : TendstoUniformlyOn
      (fun (η : ℝ) (x : ℝ) => (∫ s, ((s : ℂ) - ((x : ℂ) + (η : ℂ) * Complex.I))⁻¹ ∂μ).im / Real.pi)
      (fun E => Real.pi⁻¹ * (qForm G0 ψ E).im) (𝓝[>] 0) (Set.Icc a b) := by
    refine (hL.comp_tendstoUniformlyOn hU).congr ?_
    filter_upwards [self_mem_nhdsWithin] with η hη E _
    simp only [Function.comp_apply]
    rw [hint η hη E, div_eq_inv_mul]
  obtain ⟨-, hpos, hden⟩ := hSI μ a b _ hconv
  exact ⟨fun E hE => (mul_nonneg_iff_of_pos_left (inv_pos.2 Real.pi_pos)).1 (hpos E hE), hden⟩

end QD.Boundaryvalues
