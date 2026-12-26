module

public import QD.Proofs.M6Rows.Kernel
public import QD.Lib.ContinuationInverses
public import QD.Lib.TwoResNonneg
public import QD.Lib.MomentKernel

/-!
# Lemma 10.11: facts at one time

* `norm_twoRes_eq`, `norm_eq_re`: `X⁺ = 𝒳(G, G^*)` and `K⁺` have real nonnegative entries, so their absolute values are their
  real parts (proof of Lemma 10.11, "Both `X⁺_u` and `X̄_u` are nonnegative entrywise").
* `specGap_mk_neg`: at the pair `(z, z̄)`, `Δ = η`.
* `msc_pack`: the semicircle value in the bulk: `|m| ≤ 1`, `|m|²(1 + η) ≤ 1`, `Im m ≥ c₀ > 0` and `λ = |m|⁻² = 1 + η / Im m`.
* `walkKernel_ward`: the reference Ward equation `K_t (η + (1 - t) Im m) 𝟙 = Im m 𝟙`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M6Rows

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma norm_twoRes_eq (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    ‖twoRes G Gᴴ x y‖ = (twoRes G Gᴴ x y).re := by
  rw [QD.Lib.Resolvent.twoRes_conjTranspose, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg]
  positivity

lemma norm_eq_re {w : ℂ} (h0 : w.im = 0) (h1 : 0 ≤ w.re) : ‖w‖ = w.re := by
  have e : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [h0])
  rw [e, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg h1]

lemma specGap_mk_neg (E η : ℝ) : specGap ⟨E, η⟩ ⟨E, -η⟩ = (η : ℂ) := by
  unfold specGap
  rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  ring

/-- The semicircle value in the bulk. -/
lemma msc_pack {A E η : ℝ} (hA : A < 2) (hE : |E| ≤ A) (hη : 0 ≤ η) (hη1 : η ≤ 1) {m : ℂ}
    (hm : m = if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) :
    ‖m‖ ≤ 1 ∧ ‖m‖ ^ 2 * (1 + η) ≤ 1 ∧ √((4 - A ^ 2) / 64) ≤ m.im ∧ 0 < m.im ∧ m ≠ 0 ∧
      walkLambda m (conj m) = ((1 + η / m.im : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := QD.Lib.ContinuationInverses.msc_facts hA hE hη hη1 hm
  obtain ⟨hroot, hsign, hm0, hpos⟩ := QD.Lib.Semicircle.param_root (hE.trans_lt hA) hη true ⟨E, η⟩ m
    (by simp) (by simpa using hm)
  have habs : |(⟨E, η⟩ : ℂ).im| ≤ 1 := by
    change |η| ≤ 1
    rw [abs_of_nonneg hη]
    exact hη1
  obtain ⟨-, hl, -⟩ := QD.Lib.Semicircle.root_bounds (A := A) hroot hE hA habs hsign hm0
  have him : 0 < m.im := by simpa using hpos
  have hne : m ≠ 0 := fun h => by simp [h] at him
  refine ⟨h1, h2, h3, him, hne, ?_⟩
  rw [QD.Lib.Moment.walkLambda_conj, hl]
  change (((1 + |η| / |m.im|) : ℝ) : ℂ) = _
  rw [abs_of_nonneg hη, abs_of_pos him]

/-- The reference Ward equation. -/
lemma walkKernel_ward (S : Matrix Λ Λ ℝ) (hS : cplx S *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) {t η : ℝ} {m : ℂ}
    (him : 0 < m.im) (hlam : walkLambda m (conj m) = ((1 + η / m.im : ℝ) : ℂ)) (hκ : 0 < η + (1 - t) * m.im)
    (h : IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • cplx S)) :
    walkKernel S t m (conj m) *ᵥ (fun _ => (η : ℂ) + ((1 - t : ℝ) : ℂ) * (m.im : ℂ)) = fun _ => (m.im : ℂ) := by
  have e : walkLambda m (conj m) - t = (((η + (1 - t) * m.im) / m.im : ℝ) : ℂ) := by
    have hm' : ((m.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast him.ne'
    rw [hlam]
    push_cast
    field_simp
    ring
  have hne : walkLambda m (conj m) - t ≠ 0 := by
    rw [e]
    exact_mod_cast (div_pos hκ him).ne'
  rw [walkKernel_mulVec_const S hS t m (conj m) h hne, e]
  funext x
  have hc : ((η + (1 - t) * m.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have hm : ((m.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast him.ne'
  push_cast at hc ⊢
  field_simp

end QD.M6Rows
