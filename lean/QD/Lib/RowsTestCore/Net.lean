module

public import QD.Lib.RowsTestCore.Unit
public import QD.Lib.SphereNet

/-!
# Lemma 18.6, Step 3: from the nets to all inputs

"The difference between the two sides without the error is sesquilinear. Approximating one input at a time bounds its supremum on
the two spheres by the net maximum plus `1/8` of that supremum." Here with deterministic `1/4`-nets of the Euclidean unit sphere of
`ℂ^M` (`QD.Lib.SphereNet`): a bound `β` of the form `⟨w, B w'⟩` on the net gives `|⟨v, B v'⟩| ≤ 2β ‖v‖ ‖v'‖` for all `v, v'`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.Lib.RowsTestCore

variable {M : ℕ}

lemma inner_toEuclideanCLM (B : Matrix (Fin M) (Fin M) ℂ) (u u' : EuclideanSpace ℂ (Fin M)) :
    inner ℂ u (Matrix.toEuclideanCLM (𝕜 := ℂ) B u') = star u.ofLp ⬝ᵥ (B *ᵥ u'.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, dotProduct_comm]

/-- **The net bound**: a bound `β` of the form on a `1/4`-net gives `2β ‖v‖ ‖v'‖` for all inputs. -/
lemma form_le_of_net {N : Finset (EuclideanSpace ℂ (Fin M))} (hN : QD.IsSphereNet M (1 / 4) N)
    (B : Matrix (Fin M) (Fin M) ℂ) {β : ℝ} (hβ : 0 ≤ β)
    (hnet : ∀ w ∈ N, ∀ w' ∈ N, ‖star w.ofLp ⬝ᵥ (B *ᵥ w'.ofLp)‖ ≤ β) (v v' : Fin M → ℂ) :
    ‖star v ⬝ᵥ (B *ᵥ v')‖ ≤ 2 * β * (√(∑ o, ‖v o‖ ^ 2) * √(∑ o, ‖v' o‖ ^ 2)) := by
  set L := Matrix.toEuclideanCLM (𝕜 := ℂ) B with hL
  have hsup : (⨆ w : N, ⨆ w' : N, ‖inner ℂ w.1 (L w'.1)‖) ≤ β :=
    Real.iSup_le (fun w => Real.iSup_le (fun w' => by
      rw [hL, inner_toEuclideanCLM]
      exact hnet w.1 w.2 w'.1 w'.2) hβ) hβ
  have hunit : ∀ u u' : EuclideanSpace ℂ (Fin M), ‖u‖ = 1 → ‖u'‖ = 1 → ‖inner ℂ u (L u')‖ ≤ 2 * β := by
    intro u u' hu hu'
    refine (QD.Lib.SphereNet.form_le_net (by norm_num) hN L u u' hu hu').trans ?_
    norm_num
    linarith
  have hall : ∀ x y : EuclideanSpace ℂ (Fin M), ‖inner ℂ x (L y)‖ ≤ 2 * β * (‖x‖ * ‖y‖) := by
    intro x y
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    have h := hunit (((‖x‖⁻¹ : ℝ) : ℂ) • x) (((‖y‖⁻¹ : ℝ) : ℂ) • y)
      (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hx0.le), inv_mul_cancel₀ hx0.ne'])
      (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hy0.le), inv_mul_cancel₀ hy0.ne'])
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hx0.le), Real.norm_of_nonneg (inv_nonneg.2 hy0.le)] at h
    have e : ‖inner ℂ x (L y)‖ = ‖x‖ * ‖y‖ * (‖x‖⁻¹ * (‖y‖⁻¹ * ‖inner ℂ x (L y)‖)) := by
      field_simp
    rw [e]
    nlinarith [mul_pos hx0 hy0]
  have h := hall (WithLp.toLp 2 v) (WithLp.toLp 2 v')
  rw [hL, inner_toEuclideanCLM] at h
  simpa only [EuclideanSpace.norm_eq] using h

end QD.Lib.RowsTestCore
