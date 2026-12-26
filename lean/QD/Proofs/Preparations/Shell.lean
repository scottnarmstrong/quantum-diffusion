module

public import QD.Defs.M14.Shells
public import QD.Lib.LatticeNoise

/-!
# Proposition 3.8: the realizations are almost surely in the setting of Definition 19.1

proof of Proposition 3.8 applies Lemma 22.4 to the realization `H`, which needs the setting of Definition 19.1:
  Hermitian, `H_xy = 0` for `|x - y|₁ > 1`, essentially self-adjoint. Every matrix
`hamOfNoise M c g` is Hermitian with nearest-neighbour entries (the standard deviation `√(c_xy/M)` vanishes off the bonds), so
under (H) the realization is almost surely such a matrix; essential self-adjointness is the first clause of the almost sure
Borel calculus of the closure.
-/

@[expose] public section

open MeasureTheory

namespace QD.Preparations

variable {M : ℕ}

/-- The Hermitian nearest-neighbour matrices. -/
def IsHermNN (h : Mat M) : Prop :=
  (∀ a b, h a b = star (h b a)) ∧ ∀ a b : Site × Fin M, 1 < Site.norm1 (a.1 - b.1) → h a b = 0

lemma measurableSet_isHermNN : MeasurableSet {h : Mat M | IsHermNN h} := by
  have hent : ∀ a b : Site × Fin M, Measurable fun h : Mat M => h a b := fun a b =>
    (measurable_pi_apply b).comp (measurable_pi_apply a)
  have e : {h : Mat M | IsHermNN h} =
      (⋂ a, ⋂ b, {h : Mat M | h a b = star (h b a)}) ∩
        ⋂ a : Site × Fin M, ⋂ b : Site × Fin M, ⋂ _ : 1 < Site.norm1 (a.1 - b.1), {h : Mat M | h a b = 0} := by
    ext h
    simp [IsHermNN]
  rw [e]
  refine MeasurableSet.inter (MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_)
    (MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => ?_)
  · exact measurableSet_eq_fun (hent a b) (continuous_star.measurable.comp (hent b a))
  · exact measurableSet_eq_fun (hent a b) measurable_const

lemma norm1_coordVec (j : Fin 3) : Site.norm1 (coordVec j) = 1 := by
  unfold Site.norm1
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [coordVec, hi]) fun hj => absurd (Finset.mem_univ _) hj]
  simp [coordVec]

lemma norm1_neg (x : Site) : Site.norm1 (-x) = Site.norm1 x := by
  unfold Site.norm1
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.neg_apply, abs_neg]

/-- Every matrix built from a noise is Hermitian with nearest-neighbour entries. -/
lemma isHermNN_hamOfNoise (c : Cond) (g : (Site × Fin M) × (Site × Fin M) → ℝ) : IsHermNN (hamOfNoise M c g) := by
  refine ⟨fun a b => (QD.Lib.LatticeNoise.hamOfNoise_conj c g a b).symm, fun a b hab => ?_⟩
  have hne : a.1 ≠ b.1 := by
    intro h
    rw [h, sub_self] at hab
    simp [Site.norm1] at hab
  have hbond : c.bond a.1 b.1 = 0 := by
    unfold Cond.bond
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : b.1 ≠ a.1 + coordVec j := by
      intro h
      rw [h, sub_add_cancel_left, norm1_neg, norm1_coordVec] at hab
      exact lt_irrefl _ hab
    have h2 : a.1 ≠ b.1 + coordVec j := by
      intro h
      rw [h, add_sub_cancel_left, norm1_coordVec] at hab
      exact lt_irrefl _ hab
    simp [h1, h2]
  have hsd : entrySd M c a b = 0 := by
    simp [entrySd, walk, hne, hbond]
  simp [hamOfNoise, hsd]

/-- Under (H), the realization is almost surely Hermitian with nearest-neighbour entries. -/
lemma ae_isHermNN {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {cf : Ω → Cond} {H : Ω → Mat M}
    (hH : IsConditionalHamiltonian M P cf H) : ∀ᵐ w ∂P, IsHermNN (H w) := by
  have hS := measurableSet_isHermNN (M := M)
  have hlaw : ∀ c : Cond, hamLaw M c {h : Mat M | IsHermNN h}ᶜ = 0 := by
    intro c
    unfold hamLaw
    have hm : Measurable (hamOfNoise M c) := by
      refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
      unfold hamOfNoise
      fun_prop
    rw [Measure.map_apply hm hS.compl]
    have : hamOfNoise M c ⁻¹' {h : Mat M | IsHermNN h}ᶜ = ∅ := by
      ext g
      simp [isHermNN_hamOfNoise c g]
    rw [this, measure_empty]
  have h0 : P (H ⁻¹' {h : Mat M | IsHermNN h}ᶜ) = 0 := by
    have := hH.2.2 Set.univ {h : Mat M | IsHermNN h}ᶜ MeasurableSet.univ hS.compl
    rw [Set.preimage_univ, Set.univ_inter] at this
    rw [this]
    simp [hlaw]
  rw [ae_iff]
  exact h0

/-- **The setting of Definition 19.1 holds almost surely.** -/
theorem ae_isShellSetting {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {cf : Ω → Cond} {H : Ω → Mat M}
    (hH : IsConditionalHamiltonian M P cf H) {Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : ∀ᵐ w ∂P, UnboundedSpectral.IsBorelCalculus (hamOp (H w)).closure (Φ w)) :
    ∀ᵐ w ∂P, IsShellSetting (H w) := by
  filter_upwards [ae_isHermNN hH, hΦ] with w h1 h2
  exact ⟨h1.1, h1.2, h2.1⟩

end QD.Preparations
