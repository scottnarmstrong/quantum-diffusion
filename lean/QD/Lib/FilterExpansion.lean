module

public import QD.Lib.ShellExpansion
public import QD.Lib.CalcEvol
public import QD.Lib.CalcAdjoint
public import QD.Lib.BlockForm
public import QD.Defs.M16.Spread
public import QD.Defs.M11.Response

/-!
# Library: the filtered state as a sum over shells and the block expansion

proof of Proposition 22.2 ("By Proposition 19.3(a) … `φ_t = ∑_k e^{-ir²tH} F_k(H) w_k`") and  
(`⟨φ_t, f_r φ_t⟩ = ∑_{k,k'} ∑_{x,y} ⟨P_x w_k, (F_k(H) e^{ir²tH} f_r e^{-ir²tH} F_{k'}(H))_{xy} P_y w_{k'}⟩`).
-/

@[expose] public section

open MeasureTheory UnboundedSpectral
open scoped Matrix InnerProductSpace ComplexConjugate

namespace QD.Lib.FilterExpansion

variable {M : ℕ} {H : Mat M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {x₀ : Site} {l : ℕ} {E δ : ℝ} {χ : ℝ → ℝ}

/-- `F_k = θ^k χ(θ)` at `θ = (s - E)/δ`. -/
lemma filterFn_monomial (k : ℕ) :
    filterFn (monomialProfile k χ) E δ = fun s => filterFn χ E δ s * (((s - E) / δ : ℝ) : ℂ) ^ k := by
  funext s
  simp only [filterFn, monomialProfile]
  push_cast
  ring

lemma filterFn_monomial_zero : filterFn (monomialProfile 0 χ) E δ = filterFn χ E δ := by
  funext s
  simp [filterFn, monomialProfile]

lemma window_filterFn {j₁ j₂ : ℝ} (hχ : Continuous χ) (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) (hδ : 0 < δ)
    (h₁ : j₁ ≤ E - δ) (h₂ : E + δ ≤ j₂) : QD.Lib.WindowCalc.Window j₁ j₂ (filterFn χ E δ) := by
  have hcpt : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport χ).trans (hsupp.trans Set.Ioo_subset_Icc_self))
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuous hχ
  refine ⟨⟨by unfold filterFn; fun_prop, C, fun s => ?_⟩, fun s hs => ?_⟩
  · rw [filterFn, Complex.norm_real]
    exact hC _
  · rw [filterFn, Complex.ofReal_eq_zero]
    refine image_eq_zero_of_notMem_tsupport fun hmem => hs ?_
    obtain ⟨h1, h2⟩ := hsupp hmem
    rw [lt_div_iff₀ hδ] at h1
    rw [div_lt_iff₀ hδ] at h2
    constructor <;> linarith

/-- **Step 2**: `χ((H - E)/δ)ψ = ∑_k F_k(H) w_k` with the coefficients of Definition 22.1. For `l ≥ 1` this is Proposition
19.3(a) through
`QD.Lib.ShellExpansion.calc_expansion`; for `l = 0`, `w₀ = ψ`. -/
theorem filter_eq_sum (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus (hamOp H).closure Φ)
    (hH : IsShellSetting H) {j₁ j₂ : ℝ} (hχ : Continuous χ) (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) (hδ : 0 < δ)
    (h₁ : j₁ ≤ E - δ) (h₂ : E + δ ≤ j₂) {ψ : Hil M} (hψ : IsLocalPreparation M l x₀ ψ)
    (hdec : 1 ≤ l → ψ = extendCubeVec (∑ k ∈ Finset.range (l + 2),
        ((δ⁻¹ : ℂ) • (matCompress H (shellBall x₀ (2 * l + 2)) (shellBall x₀ (2 * l + 2)) - (E : ℂ) • 1)) ^ k *ᵥ
          restrictToCube (shellBall x₀ (2 * l + 2)) (extendCubeVec (shellCoeff H x₀ l E δ ψ k)))) :
    Φ (filterFn χ E δ) ψ = ∑ k ∈ Finset.range (l + 2),
      Φ (filterFn (monomialProfile k χ) E δ) (extendCubeVec (spreadCoeff H x₀ l E δ ψ k)) := by
  rcases Nat.eq_zero_or_pos l with hl | hl
  · subst hl
    have hsupp' : ∀ a : Site × Fin M, ψ a ≠ 0 → a.1 ∈ shellBall x₀ (0 + 1) := fun a ha =>
      QD.Lib.L1Shells.mem_shellBall.2 ((hψ.2 a ha).trans (by norm_num))
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [spreadCoeff, ↓reduceIte, one_ne_zero]
    rw [QD.Lib.CubeVec.ext_restrict hsupp', filterFn_monomial_zero]
    have h0 : extendCubeVec (0 : shellBall x₀ (0 + 1) × Fin M → ℂ) = 0 := by
      simp [extendCubeVec]
    rw [h0, map_zero, add_zero]
  · rw [QD.Lib.ShellExpansion.calc_expansion hAlg hΦ hH (window_filterFn hχ hsupp hδ h₁ h₂) _ (hdec hl)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [filterFn_monomial k]
    simp only [spreadCoeff, Nat.pos_iff_ne_zero.1 hl, ↓reduceIte]

/-- The operator `F_k(H) e^{ir²tH} G e^{-ir²tH} F_{k'}(H)` of Proposition 21.4. -/
noncomputable def sandwich (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (χ₁ χ₂ : ℝ → ℝ) (E δ s : ℝ) (G : Hil M →L[ℂ] Hil M) :
    Hil M →L[ℂ] Hil M :=
  Φ (filterFn χ₁ E δ) ∘L evol Φ (-s) ∘L G ∘L evol Φ s ∘L Φ (filterFn χ₂ E δ)

lemma adjoint_filterFn (hΦ : IsBorelCalculus (hamOp H).closure Φ) (hχ : Continuous χ)
    (hb : ∃ C : ℝ, ∀ s, ‖filterFn χ E δ s‖ ≤ C) :
    ContinuousLinearMap.adjoint (Φ (filterFn χ E δ)) = Φ (filterFn χ E δ) := by
  rw [QD.Lib.CalcAdjoint.adjoint_calc hΦ (by unfold filterFn; fun_prop) hb]
  congr 1
  funext s
  simp [filterFn]

/-- **Step 3**: `⟨φ, G φ⟩ = ∑_{k,k'} ⟨w_k, (F_k e^{ir²tH} G e^{-ir²tH} F_{k'})w_{k'}⟩` for `φ = e^{-ir²tH}∑_k F_k w_k`. -/
theorem inner_evol_sum (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus (hamOp H).closure Φ)
    {ι : Type*} (I : Finset ι) (χk : ι → ℝ → ℝ) (hχk : ∀ k, Continuous (χk k))
    (hb : ∀ k, ∃ C : ℝ, ∀ s, ‖filterFn (χk k) E δ s‖ ≤ C) (u : ι → Hil M) (s : ℝ) (G : Hil M →L[ℂ] Hil M) :
    ⟪evol Φ s (∑ k ∈ I, Φ (filterFn (χk k) E δ) (u k)), G (evol Φ s (∑ k ∈ I, Φ (filterFn (χk k) E δ) (u k)))⟫_ℂ =
      ∑ k ∈ I, ∑ k' ∈ I, ⟪u k, sandwich Φ (χk k) (χk k') E δ s G (u k')⟫_ℂ := by
  simp only [map_sum, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [← ContinuousLinearMap.adjoint_inner_right (evol Φ s), QD.Lib.CalcEvol.adjoint_evol hAlg hΦ,
    ← ContinuousLinearMap.adjoint_inner_right (Φ (filterFn (χk k) E δ)), adjoint_filterFn hΦ (hχk k) (hb k)]
  rfl

end QD.Lib.FilterExpansion
