module

public import UnboundedSpectral.Defs.Calculus

/-!
# Library: the Borel calculus at `(s - z)⁻¹` inverts `A - z` on the domain

proof of Proposition 19.3 (the functional calculus of `H` applied to vectors of its domain). For a Borel calculus `Φ` of `A`
and every non-real `z`, `Φ((s - z)⁻¹) (A - z) v = v` for `v ∈ dom A`. The proof uses only the resolvent characterization of the
spectral measures, polarization and self-adjointness: no property of `Φ` beyond `IsBorelCalculus`.
-/

public section

open MeasureTheory Complex UnboundedSpectral
open scoped InnerProductSpace ComplexConjugate

namespace QD.Lib.CalcResolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E}

/-- `(s - z)⁻¹(A) (A - z) v = v` for `v` in the domain and non-real `z`. -/
lemma calculus_sub (hΦ : IsBorelCalculus A Φ) {z : ℂ} (hz : z.im ≠ 0) (v : A.domain) :
    Φ (fun s => ((s : ℂ) - z)⁻¹) (A v - z • (v : E)) = v := by
  set R : E →L[ℂ] E := Φ fun s => ((s : ℂ) - z)⁻¹ with hR
  set T : A.domain →ₗ[ℂ] E := A.toFun - z • A.domain.subtype with hT
  set B : A.domain →ₗ[ℂ] E := (R : E →ₗ[ℂ] E) ∘ₗ T - A.domain.subtype with hB
  have hm : Measurable fun s : ℝ => ((s : ℂ) - z)⁻¹ := (Complex.measurable_ofReal.sub_const _).inv
  have hb : ∀ s : ℝ, ‖((s : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
    intro s
    rw [norm_inv]
    refine inv_anti₀ (abs_pos.2 hz) (le_trans ?_ (Complex.abs_im_le_norm _))
    simp
  have h0 : ∀ w : A.domain, ⟪T w, B w⟫_ℂ = 0 := by
    intro w
    obtain ⟨μ, hμ, hint⟩ := hΦ.2 (T w)
    have h1 : ⟪T w, R (T w)⟫_ℂ = ⟪T w, (w : E)⟫_ℂ := by
      rw [hint _ hm ⟨_, hb⟩]
      exact hμ.2 z hz w rfl
    change ⟪T w, R (T w) - (w : E)⟫_ℂ = 0
    rw [inner_sub_right, h1, sub_self]
  have hpol : ∀ u w : A.domain, ⟪T u, B w⟫_ℂ = 0 := by
    intro u w
    have h1 := h0 (u + w)
    have h2 := h0 (u + I • w)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h0 u, h0 w,
      Complex.conj_I, mul_zero, add_zero, zero_add] at h1 h2
    linear_combination (1 / 2 : ℂ) * h1 - (I / 2 : ℂ) * h2 +
      ((⟪T u, B w⟫_ℂ - ⟪T w, B u⟫_ℂ) / 2) * Complex.I_sq
  have hsa : A.adjoint = A := hΦ.1
  have hsym : A.IsFormalAdjoint A := by
    have h := LinearPMap.adjoint_isFormalAdjoint (T := A) hΦ.1.dense_domain
    rwa [hsa] at h
  have hB0 : ∀ w : A.domain, B w = 0 := by
    intro w
    set y : E := B w with hy
    have hT' : ∀ u : A.domain, ⟪y, A u⟫_ℂ = ⟪conj z • y, (u : E)⟫_ℂ := by
      intro u
      have h : ⟪y, T u⟫_ℂ = 0 := inner_eq_zero_symm.1 (hpol u w)
      change ⟪y, A u - z • (u : E)⟫_ℂ = 0 at h
      rw [inner_sub_right, inner_smul_right, sub_eq_zero] at h
      rw [h, inner_smul_left, Complex.conj_conj]
    have hmem : y ∈ A.domain := by
      have h : y ∈ A.adjoint.domain := LinearPMap.mem_adjoint_domain_of_exists y ⟨_, fun u => (hT' u).symm⟩
      rwa [hsa] at h
    have h1 : ⟪y, A ⟨y, hmem⟩⟫_ℂ = ⟪conj z • y, y⟫_ℂ := hT' ⟨y, hmem⟩
    have h2 : ⟪A ⟨y, hmem⟩, y⟫_ℂ = ⟪y, A ⟨y, hmem⟩⟫_ℂ := hsym ⟨y, hmem⟩ ⟨y, hmem⟩
    have h3 : conj ⟪conj z • y, y⟫_ℂ = ⟪conj z • y, y⟫_ℂ := by
      rw [← h1, inner_conj_symm, h2]
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K] at h3
    simp only [map_mul, map_pow, Complex.conj_conj, Complex.coe_algebraMap, Complex.conj_ofReal] at h3
    have h4 : (conj z - z) * ((‖y‖ : ℝ) : ℂ) ^ 2 = 0 := by rw [sub_mul, h3, sub_self]
    have hne : conj z - z ≠ 0 := sub_ne_zero.2 fun k => hz (Complex.conj_eq_iff_im.1 k)
    have h5 : ((‖y‖ : ℝ) : ℂ) ^ 2 = 0 := (mul_eq_zero.1 h4).resolve_left hne
    exact norm_eq_zero.1 (Complex.ofReal_eq_zero.1 (eq_zero_of_pow_eq_zero h5))
  have h := hB0 v
  change R (A v - z • (v : E)) - (v : E) = 0 at h
  exact sub_eq_zero.1 h

end QD.Lib.CalcResolvent
