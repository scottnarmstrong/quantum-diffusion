module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Lemma 13.12: the multiplicity bound `(m')^m` for regular solutions

A system of `N` polynomial equations of degrees below `d`, perturbed by `ε u_i^d`, has at
most `d^N` solutions, since modulo the perturbed equations every monomial reduces to monomials with exponents below `d`. Regular
real solutions persist under a small perturbation at distinct points.
-/

public section

open MvPolynomial Filter Topology

namespace QD.M8Jacobian

variable {N d : ℕ}

/-- The perturbed system `R_i(u) + ε u_i^d = 0` has at most `d^N` solutions. -/
lemma card_le_pow_of_zeros (R : Fin N → MvPolynomial (Fin N) ℂ) (hR : ∀ i, (R i).totalDegree < d) {ε : ℂ} (hε : ε ≠ 0)
    (Z : Finset (Fin N → ℂ)) (hZ : ∀ z ∈ Z, ∀ i, eval z (R i) + ε * z i ^ d = 0) : Z.card ≤ d ^ N := by
  classical
  let mon : (Fin N → ℕ) → (Z → ℂ) := fun α z => ∏ i, z.1 i ^ α i
  set V := Submodule.span ℂ (Set.range fun α : Fin N → Fin d => mon fun i => (α i : ℕ)) with hV
  have hmon : ∀ n, ∀ α : Fin N → ℕ, ∑ i, α i = n → mon α ∈ V := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro α hα
      by_cases h : ∀ i, α i < d
      · exact Submodule.subset_span ⟨fun i => ⟨α i, h i⟩, rfl⟩
      push Not at h
      obtain ⟨i, hi⟩ := h
      set β := Function.update α i (α i - d) with hβ
      have hαβ : ∀ j, α j = β j + if j = i then d else 0 := by
        intro j
        rcases eq_or_ne j i with rfl | hj
        · simp only [hβ, Function.update_self, ite_true]
          omega
        · simp [hβ, hj]
      have heq : mon α = ∑ m ∈ (R i).support, (-((R i).coeff m) / ε) • mon (fun j => β j + m j) := by
        funext z
        have h1 : z.1 i ^ d = -(eval z.1 (R i)) / ε := by
          rw [eq_div_iff hε]
          linear_combination hZ z.1 z.2 i
        have h2 : mon α z = mon β z * z.1 i ^ d := by
          have : ∀ j, z.1 j ^ α j = z.1 j ^ β j * if j = i then z.1 j ^ d else 1 := by
            intro j
            conv_lhs => rw [hαβ j, pow_add]
            split_ifs <;> simp
          simp only [mon, this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
        rw [h2, h1, eval_eq', Finset.sum_apply, ← Finset.sum_neg_distrib, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, mon, pow_add, Finset.prod_mul_distrib]
        ring
      rw [heq]
      refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (ih _ ?_ _ rfl)
      have hm' : ∑ j, m j < d := by
        have h := le_totalDegree hm
        rw [Finsupp.sum_fintype _ _ fun _ => rfl] at h
        exact lt_of_le_of_lt h (hR i)
      have hsum : ∑ j, α j = ∑ j, β j + d := by
        simp only [hαβ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.sum_add_distrib]
      omega
  have heval : ∀ p : MvPolynomial (Fin N) ℂ, (fun z : Z => eval z.1 p) ∈ V := by
    intro p
    have : (fun z : Z => eval z.1 p) = ∑ m ∈ p.support, p.coeff m • mon (fun j => m j) := by
      funext z
      rw [eval_eq', Finset.sum_apply]
      rfl
    rw [this]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hmon _ _ rfl)
  have hsingle : ∀ z0 : Z, Pi.single z0 (1 : ℂ) ∈ V := by
    intro z0
    have hj : ∀ w : (Z.erase z0.1), ∃ j, w.1 j ≠ z0.1 j := fun w => Function.ne_iff.1 (Finset.ne_of_mem_erase w.2)
    choose j hj using hj
    set p : MvPolynomial (Fin N) ℂ :=
      ∏ w : (Z.erase z0.1), C ((z0.1 (j w) - w.1 (j w))⁻¹) * (X (j w) - C (w.1 (j w))) with hp
    have : Pi.single z0 (1 : ℂ) = fun z : Z => eval z.1 p := by
      funext z
      simp only [hp, map_prod, map_mul, map_sub, eval_C, eval_X]
      rcases eq_or_ne z z0 with rfl | h
      · rw [Pi.single_eq_same, Finset.prod_eq_one]
        intro w _
        exact inv_mul_cancel₀ (sub_ne_zero.2 (hj w).symm)
      · rw [Pi.single_eq_of_ne h, eq_comm, Finset.prod_eq_zero_iff]
        refine ⟨⟨z.1, Finset.mem_erase.2 ⟨fun e => h (Subtype.ext e), z.2⟩⟩, Finset.mem_univ _, ?_⟩
        rw [sub_self, mul_zero]
    rw [this]
    exact heval p
  have htop : V = ⊤ := by
    refine eq_top_iff.2 fun f _ => ?_
    rw [pi_eq_sum_univ' f]
    exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (hsingle z)
  have h1 : Module.finrank ℂ V ≤ Fintype.card (Fin N → Fin d) := finrank_range_le_card _
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at h1
  exact h1

/-- Regular solutions of `g = 0` persist, at distinct points, for some small nonzero perturbation `g + ε u^d = 0`. -/
lemma exists_perturbed_zeros (g : (Fin N → ℝ) → Fin N → ℝ) (d : ℕ) (Z : Finset (Fin N → ℝ))
    (hg : ∀ z ∈ Z, g z = 0 ∧ ∃ g' : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ),
      HasStrictFDerivAt g (g' : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) z) :
    ∃ ε : ℝ, ε ≠ 0 ∧ ∃ φ : (Fin N → ℝ) → (Fin N → ℝ), Set.InjOn φ Z ∧
      ∀ z ∈ Z, ∀ i, g (φ z) i + ε * φ z i ^ d = 0 := by
  classical
  obtain ⟨U, hU, hdisj⟩ := Z.finite_toSet.t2_separation
  set pw : (Fin N → ℝ) → (Fin N → ℝ) := fun u i => u i ^ d with hpw
  set Ψ : (Fin N → ℝ) × ℝ → (Fin N → ℝ) × ℝ := fun p => (g p.1 + p.2 • pw p.1, p.2) with hΨ
  have key : ∀ z ∈ Z, ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ u ∈ U z, g u + ε • pw u = 0 := by
    intro z hz
    obtain ⟨hz0, g', hg'⟩ := hg z hz
    have hpw' : HasStrictFDerivAt pw (fderiv ℝ pw z) z := by
      have : ContDiff ℝ 1 pw := contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ i).pow d
      exact this.contDiffAt.hasStrictFDerivAt one_ne_zero
    let f₁ : (Fin N → ℝ) × ℝ →L[ℝ] (Fin N → ℝ) × ℝ :=
      ((g' : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)).comp (ContinuousLinearMap.fst ℝ _ _) +
        (ContinuousLinearMap.snd ℝ _ _).smulRight (pw z)).prod (ContinuousLinearMap.snd ℝ _ _)
    let f₂ : (Fin N → ℝ) × ℝ →L[ℝ] (Fin N → ℝ) × ℝ :=
      ((g'.symm : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)).comp (ContinuousLinearMap.fst ℝ _ _ -
        (ContinuousLinearMap.snd ℝ _ _).smulRight (pw z))).prod (ContinuousLinearMap.snd ℝ _ _)
    let E := ContinuousLinearEquiv.equivOfInverse f₁ f₂
      (fun p => by
        refine Prod.ext ?_ rfl
        simp [f₁, f₂])
      (fun p => by
        refine Prod.ext ?_ rfl
        simp [f₁, f₂])
    have h1 : HasStrictFDerivAt (fun p : (Fin N → ℝ) × ℝ => g p.1) ((g' : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)).comp
        (ContinuousLinearMap.fst ℝ _ _)) (z, 0) :=
      HasStrictFDerivAt.comp (g := g) (f := Prod.fst) (z, 0) hg' hasStrictFDerivAt_fst
    have h2 : HasStrictFDerivAt (fun p : (Fin N → ℝ) × ℝ => pw p.1) ((fderiv ℝ pw z).comp
        (ContinuousLinearMap.fst ℝ _ _)) (z, 0) :=
      HasStrictFDerivAt.comp (g := pw) (f := Prod.fst) (z, 0) hpw' hasStrictFDerivAt_fst
    have h3 : HasStrictFDerivAt Ψ (E : (Fin N → ℝ) × ℝ →L[ℝ] (Fin N → ℝ) × ℝ) (z, 0) := by
      refine ((h1.add (hasStrictFDerivAt_snd.smul h2)).prodMk hasStrictFDerivAt_snd).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun p => Prod.ext ?_ rfl
      simp [E, f₁]
    have h4 := h3.map_nhds_eq_of_equiv
    have h5 : Ψ (z, 0) = (0, 0) := by simp [hΨ, hz0]
    rw [h5] at h4
    have h6 : Ψ '' (U z ×ˢ Set.univ) ∈ 𝓝 ((0 : Fin N → ℝ), (0 : ℝ)) := by
      rw [← h4]
      exact image_mem_map (prod_mem_nhds ((hU z).2.mem_nhds (hU z).1) univ_mem)
    have h7 : Tendsto (fun ε : ℝ => ((0 : Fin N → ℝ), ε)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    filter_upwards [h7 h6] with ε hε
    obtain ⟨⟨u, e⟩, hu, he⟩ := hε
    obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
    simp only [hΨ] at he1 he2
    subst he2
    exact ⟨u, hu.1, he1⟩
  have h := (Finset.eventually_all Z).2 key
  obtain ⟨ε, hε, hε0⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  choose! φ hφU hφ using hε
  refine ⟨ε, hε0, φ, fun a ha b hb hab => ?_, fun z hz i => ?_⟩
  · by_contra hne
    exact Set.disjoint_left.1 (hdisj ha hb hne) (hφU a ha) (hab ▸ hφU b hb)
  · have := congrFun (hφ z hz) i
    simpa [hpw] using this

/-- The number of regular real solutions of `N` polynomial equations of degrees below `d` is at most `d^N`. -/
lemma card_le_of_regular_zeros (R : Fin N → MvPolynomial (Fin N) ℂ) (hR : ∀ i, (R i).totalDegree < d)
    (him : ∀ (u : Fin N → ℝ) i, (eval (fun k => (u k : ℂ)) (R i)).im = 0) (Z : Finset (Fin N → ℝ))
    (hZ : ∀ z ∈ Z, (∀ i, eval (fun k => (z k : ℂ)) (R i) = 0) ∧ ∃ g' : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ),
      HasStrictFDerivAt (fun u i => (eval (fun k => (u k : ℂ)) (R i)).re) (g' : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) z) :
    Z.card ≤ d ^ N := by
  classical
  obtain ⟨ε, hε, φ, hinj, hφ⟩ := exists_perturbed_zeros (fun u i => (eval (fun k => (u k : ℂ)) (R i)).re) d Z
    fun z hz => ⟨funext fun i => by rw [(hZ z hz).1 i, Complex.zero_re, Pi.zero_apply], (hZ z hz).2⟩
  set ψ : (Fin N → ℝ) → (Fin N → ℂ) := fun z k => (φ z k : ℂ) with hψ
  have hψinj : Set.InjOn ψ Z := fun a ha b hb hab =>
    hinj ha hb (funext fun k => Complex.ofReal_injective (congrFun hab k))
  rw [← Finset.card_image_of_injOn hψinj]
  refine card_le_pow_of_zeros R hR (ε := (ε : ℂ)) (by exact_mod_cast hε) _ fun w hw i => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
  have h1 := hφ z hz i
  have h2 : eval (ψ z) (R i) = ((eval (ψ z) (R i)).re : ℂ) := Complex.ext rfl (him (φ z) i)
  have h3 := congrArg Complex.ofReal h1
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_zero] at h3
  rw [h2]
  exact h3

end QD.M8Jacobian
