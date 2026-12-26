module

public import QD.Defs.Setting.Boundary
public import UnboundedSpectral.Defs.Calculus

/-!
# Positivity of the boundary matrix `[Im G](E+i0)`

Proposition 3.4: the matrix `[Im G](E+i0)` restricted to a finite set of sites
(`QD.IsImBoundaryMatrix`) is positive semidefinite, for every Borel calculus of every operator on `Hil M`. It is the limit of
`Im G(E+iη)`, whose quadratic form at `v` is `Im ⟪u, (A - E - iη)⁻¹ u⟫ ≥ 0` with `u = ∑ v_p e_p`. Used by Lemma 22.4.
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace QD.Lib.BoundaryPositive

variable {M : ℕ} {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {E : ℝ}

/-- `Im ⟪u, (A - E - iη)⁻¹ u⟫ ≥ 0` for `η > 0`. -/
lemma im_inner_resolvent_nonneg (hΦ : IsBorelCalculus A Φ) (E : ℝ) {η : ℝ} (hη : 0 < η) (u : Hil M) :
    0 ≤ (⟪u, Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹) u⟫_ℂ).im := by
  obtain ⟨μ, hμ, hf⟩ := hΦ.2 u
  have : IsFiniteMeasure μ := hμ.1
  have hb : ∀ s : ℝ, ‖((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹‖ ≤ η⁻¹ := by
    intro s
    rw [norm_inv]
    refine inv_anti₀ hη ?_
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp [abs_of_pos hη]
  have hm : Measurable fun s : ℝ => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹ := by fun_prop
  have hint : Integrable (fun s : ℝ => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹) μ :=
    Integrable.of_bound hm.aestronglyMeasurable η⁻¹ (ae_of_all _ hb)
  rw [hf _ hm ⟨η⁻¹, hb⟩, ← RCLike.im_to_complex, ← integral_im hint]
  refine integral_nonneg fun s => ?_
  change 0 ≤ (((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹).im
  rw [Complex.inv_im]
  refine div_nonneg ?_ (Complex.normSq_nonneg _)
  simpa using hη.le

/-- **`[Im G](E+i0)` on a finite set of sites is positive semidefinite.** -/
lemma posSemidef_of_isImBoundaryMatrix (hΦ : IsBorelCalculus A Φ) {S : Finset Site}
    {P : Matrix (S × Fin M) (S × Fin M) ℂ} (hP : IsImBoundaryMatrix Φ E S P) : P.PosSemidef := by
  obtain ⟨B, hB, rfl⟩ := hP
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun p q => ?_) fun v => ?_
  · simp only [imBoundaryMatrix, Complex.star_def, map_mul, map_sub, map_inv₀, Complex.conj_conj, map_ofNat,
      Complex.conj_I]
    ring
  set u : Hil M := ∑ p : S × Fin M, v p • basisVec p.1.1 p.2 with hu
  set h : ℂ := ∑ p : S × Fin M, ∑ q : S × Fin M, conj (v p) * v q * B p.1 q.1 p.2 q.2 with hh
  have hlim : Tendsto (fun η : ℝ => ⟪u, Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹) u⟫_ℂ)
      (𝓝[>] 0) (𝓝 h) := by
    have hexp : ∀ T : Hil M →L[ℂ] Hil M, ⟪u, T u⟫_ℂ =
        ∑ p : S × Fin M, ∑ q : S × Fin M, conj (v p) * v q * ⟪basisVec p.1.1 p.2, T (basisVec q.1.1 q.2)⟫_ℂ := by
      intro T
      simp only [hu, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    simp only [hexp, hh]
    refine tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ => Tendsto.const_mul _ ?_
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hB p.1 q.1) p.2) q.2
  have him : 0 ≤ h.im :=
    ge_of_tendsto ((Complex.continuous_im.tendsto h).comp hlim)
      (eventually_nhdsWithin_of_forall fun η hη => im_inner_resolvent_nonneg hΦ E hη u)
  have hconj : conj h = ∑ p : S × Fin M, ∑ q : S × Fin M, conj (v p) * v q * conj (B q.1 p.1 q.2 p.2) := by
    simp only [hh, map_sum, map_mul, Complex.conj_conj]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hform : star v ⬝ᵥ (imBoundaryMatrix B).mulVec v = (2 * Complex.I)⁻¹ * (h - conj h) := by
    rw [hconj, hh]
    simp only [dotProduct, Matrix.mulVec, imBoundaryMatrix, Pi.star_apply, Complex.star_def, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hreal : (2 * Complex.I)⁻¹ * (h - conj h) = (h.im : ℂ) := by
    rw [Complex.sub_conj]
    push_cast
    field_simp
  rw [hform, hreal]
  exact Complex.zero_le_real.2 him

end QD.Lib.BoundaryPositive
