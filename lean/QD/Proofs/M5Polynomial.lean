module

public import QD.Statements.M5.M5Polynomial
public import QD.Statements.M5.M5Groups
public import QD.Statements.Background.HermiteOrthogonality
public import QD.Proofs.M5Polynomial.Minors
public import QD.Proofs.M5Polynomial.Hermite
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Proof of Lemma 9.7 (linear combinations of minors)

The entries of the block are linear in independent standard real Gaussians; grouping a variable with the smaller of its two
orbitals gives degree at most two per group, so Lemma 9.6 reduces the inverse moment to a lower bound for the `L²` norm. That
norm dominates `∑ ι! |u_ι|²` of the top-degree coefficients (Hermite orthogonality), which is unitarily invariant; the rows of the
given minor may be permuted within each site.
-/

public section

open MeasureTheory ProbabilityTheory MvPolynomial
open scoped Matrix ENNReal

namespace QD.M5Polynomial

/-- The entrywise unitary mixing `x_{ab} ↦ ((1+i) x_{ab} + (1-i) x_{ba})/2`. -/
noncomputable def mixU {ι : Type*} [DecidableEq ι] (p q : ι × ι) : ℂ :=
  (if q = p then (1 + Complex.I) / 2 else 0) + (if q = p.swap then (1 - Complex.I) / 2 else 0)

theorem sum_mixU_mul {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] (f : ℂ →+* R)
    (y : ι × ι → R) (p : ι × ι) :
    ∑ q, f (mixU p q) * y q = f ((1 + Complex.I) / 2) * y p + f ((1 - Complex.I) / 2) * y p.swap := by
  simp only [mixU, map_add, add_mul, Finset.sum_add_distrib, apply_ite f, map_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem mixU_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι × ι → ℂ) :
    ∑ j, ‖∑ i, mixU i j * c i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  have h1 : ∀ j : ι × ι, ∑ i, mixU i j * c i =
      (1 + Complex.I) / 2 * c j + (1 - Complex.I) / 2 * c j.swap := by
    intro j
    have h : ∀ i, mixU i j = mixU j i := by
      intro i
      have h2 : (j = i.swap) = (i = j.swap) := propext
        ⟨fun h => by rw [h, Prod.swap_swap], fun h => by rw [h, Prod.swap_swap]⟩
      have h3 : (j = i) = (i = j) := propext eq_comm
      simp only [mixU, h2, h3]
    simp only [h]
    exact sum_mixU_mul (RingHom.id ℂ) c j
  have h2 : ∀ a b : ℂ, ‖(1 + Complex.I) / 2 * a + (1 - Complex.I) / 2 * b‖ ^ 2 =
      (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 + (b * (starRingEnd ℂ) a - a * (starRingEnd ℂ) b).im / 2 := by
    intro a b
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.sub_re, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    ring
  have hsw : ∀ f : ι × ι → ℝ, ∑ j : ι × ι, f j.swap = ∑ j, f j := fun f =>
    Equiv.sum_comp (Equiv.prodComm ι ι) f
  have h3 : ∑ j : ι × ι, (c j.swap * (starRingEnd ℂ) (c j) - c j * (starRingEnd ℂ) (c j.swap)).im = 0 := by
    simp only [Complex.sub_im, Finset.sum_sub_distrib]
    rw [sub_eq_zero, ← hsw fun j => (c j * (starRingEnd ℂ) (c j.swap)).im]
    simp only [Prod.swap_swap]
  simp only [h1, h2]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib, h3,
    hsw fun j => ‖c j‖ ^ 2]
  ring

/-- Restricting independent identically distributed variables along an injection. -/
theorem measurePreserving_comp_injective {α β : Type*} [Fintype α] [Fintype β] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (f : α → β) (hf : Function.Injective f) :
    MeasurePreserving (fun g : β → ℝ => g ∘ f) (Measure.pi fun _ : β => ν) (Measure.pi fun _ : α => ν) := by
  classical
  have hm : Measurable fun g : β → ℝ => g ∘ f := Measurable.of_eval fun a => measurable_pi_apply (f a)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  have hpre : (fun g : β → ℝ => g ∘ f) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Function.extend f s fun _ => Set.univ) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
    constructor
    · intro h b
      by_cases hb : ∃ a, f a = b
      · obtain ⟨a, rfl⟩ := hb
        rw [hf.extend_apply]
        exact h a
      · rw [Function.extend_apply' _ _ _ hb]
        exact Set.mem_univ _
    · intro h a
      have := h (f a)
      rwa [hf.extend_apply] at this
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  refine (Fintype.prod_of_injective f hf (fun a => ν (s a)) _ (fun b hb => ?_) fun a => ?_).symm
  · rw [Function.extend_apply' _ _ _ (by simpa using hb), measure_univ]
  · rw [hf.extend_apply]

/-- **Lemma 9.7**. -/
theorem proof : QD.M5Groups.Stmt → QD.HermiteOrthogonality.Stmt → QD.M5Polynomial.Stmt := by
  intro hG hH cg Cg C₀ hcg _ hC₀ _
  obtain ⟨Ca, hCa, hgroups⟩ := hG (1 / 4) (by norm_num) (by norm_num)
  set A : ℝ := 1 + 2 * C₀ + |Real.log cg| with hA
  have hA1 : 1 ≤ A := by
    have := abs_nonneg (Real.log cg)
    linarith
  refine ⟨A + |Real.log Ca|, by have := abs_nonneg (Real.log Ca); linarith, 1, ?_⟩
  intro M hM σ _ _ G _ _ μ hμ Ω k N r c w P hyp F
  obtain ⟨I, J, β, hβ, hcoef⟩ := hyp
  obtain ⟨v, _, hvd, hve, _, rfl⟩ := hμ
  set n := M * Ω.card with hn
  have hcard : Fintype.card (orbitalsOf M Ω) = n := card_orbitals M Ω
  set sd : orbitalsOf M Ω × orbitalsOf M Ω → ℝ := fun p => √(v p.1.1.1 p.2.1.1) with hsd
  set L : orbitalsOf M Ω × orbitalsOf M Ω → MvPolynomial (orbitalsOf M Ω × orbitalsOf M Ω) ℂ :=
    fun p => ∑ q, C (mixU p q) * X q with hL
  set a : orbitalsOf M Ω × orbitalsOf M Ω → MvPolynomial (orbitalsOf M Ω × orbitalsOf M Ω) ℂ :=
    fun p => C (F p.1 p.2) with ha
  set b : orbitalsOf M Ω × orbitalsOf M Ω → MvPolynomial (orbitalsOf M Ω × orbitalsOf M Ω) ℂ :=
    fun p => C (sd p : ℂ) * L p with hb
  set Q := aeval (fun p => a p + b p) P with hQdef
  set R := aeval b P with hRdef
  -- degrees
  have hPhom : P.IsHomogeneous k := isHomogeneous_minors r c w
  have hLhom : ∀ p, (L p).IsHomogeneous 1 := fun p =>
    IsHomogeneous.sum _ _ _ fun q _ => isHomogeneous_C_mul_X (mixU p q) q
  have hbhom : ∀ p, (b p).IsHomogeneous 1 := fun p => (hLhom p).C_mul _
  have hRhom : R.IsHomogeneous k := by
    have h := IsHomogeneous.eval₂ (f := (C : ℂ →+* MvPolynomial (orbitalsOf M Ω × orbitalsOf M Ω) ℂ)) (g := b) hPhom
      (fun z => isHomogeneous_C _ z) hbhom
    rwa [one_mul] at h
  have htop := top_agree a b (fun p => totalDegree_C _) (fun p => (hbhom p).totalDegree_le) hPhom
  have hRQ : ∀ α ∈ R.support, α.degree = k ∧ R.coeff α = Q.coeff α := by
    intro α hα
    have h1 : α.degree = k := by
      rw [Finsupp.degree_eq_weight_one]
      exact hRhom (mem_support_iff.1 hα)
    exact ⟨h1, (htop.2 α h1.ge).symm⟩
  have hL2 := fnorm_top_le hH Q R k htop.1 hRQ
  -- the permuted monomials
  set D := aeval (fun p => C (sd p : ℂ) * X p) P with hDdef
  have hDhom : D.IsHomogeneous k := by
    have h := IsHomogeneous.eval₂ (f := (C : ℂ →+* MvPolynomial (orbitalsOf M Ω × orbitalsOf M Ω) ℂ))
      (g := fun p => C (sd p : ℂ) * X p) hPhom (fun z => isHomogeneous_C _ z)
      (fun p => isHomogeneous_C_mul_X _ p)
    rwa [one_mul] at h
  have hRD : fnorm R = fnorm D := by
    have h : aeval L D = R := by
      have h1 := comp_aeval (R := ℂ) (f := fun p => C (sd p : ℂ) * X p) (aeval L)
      have h2 := AlgHom.congr_fun h1 P
      rw [AlgHom.comp_apply] at h2
      rw [hDdef, h2, hRdef]
      congr 2
      funext p
      rw [map_mul, aeval_C, aeval_X, algebraMap_eq]
    rw [← h]
    exact fnorm_aeval_unitary mixU mixU_unitary k D hDhom
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hlow : Real.exp (-(A * n)) ≤ fnorm D := by
    have h := fnorm_lower (C₀ := C₀) G hcg hM0 hvd hve r c w hPhom I J β hβ
      (by rw [mono_def, Nat.cast_mul]; exact hcoef) rfl
    rw [← hA] at h
    exact h
  have hfR : Real.exp (-(A * n)) ≤ ∫ x, ‖eval (fun i => (x i : ℂ)) Q‖ ^ 2
      ∂stdGaussianVec (orbitalsOf M Ω × orbitalsOf M Ω) := hlow.trans (hRD ▸ hL2.2)
  -- the norm
  have hgpn : ENNReal.ofReal (Real.exp (-(A * n))) ^ (1 / 2 : ℝ) ≤ gaussPolyNorm Q := by
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have h : ∫⁻ x, ‖eval (fun i => (x i : ℂ)) Q‖ₑ ^ (2 : ℝ) ∂stdGaussianVec (orbitalsOf M Ω × orbitalsOf M Ω) =
        ENNReal.ofReal (∫ x, ‖eval (fun i => (x i : ℂ)) Q‖ ^ 2
          ∂stdGaussianVec (orbitalsOf M Ω × orbitalsOf M Ω)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hL2.1 (ae_of_all _ fun x => sq_nonneg _)]
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
    rw [h]
    exact ENNReal.ofReal_le_ofReal hfR
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul] at hgpn
  have hQ0 : Q ≠ 0 := by
    intro h0
    have h1 : ∫ x, ‖eval (fun i => (x i : ℂ)) Q‖ ^ 2
        ∂stdGaussianVec (orbitalsOf M Ω × orbitalsOf M Ω) = 0 := by simp [h0]
    rw [h1] at hfR
    exact (Real.exp_pos _).not_ge hfR
  -- transfer to the standard Gaussian vector
  have htransfer : ∀ f : ℂ → ℝ≥0∞, Measurable f →
      ∫⁻ H, f (eval (fun ab => (compress H (orbitalsOf M Ω) + F) ab.1 ab.2) P)
          ∂gaussMatLaw (fun a b : σ × Fin M => √(v a.1 b.1)) =
        ∫⁻ x, f (eval (fun i => (x i : ℂ)) Q) ∂stdGaussianVec (orbitalsOf M Ω × orbitalsOf M Ω) := by
    intro f hf
    have hΦ : Measurable fun H : Matrix (σ × Fin M) (σ × Fin M) ℂ =>
        f (eval (fun ab => (compress H (orbitalsOf M Ω) + F) ab.1 ab.2) P) := by
      refine hf.comp ((MvPolynomial.continuous_eval P).measurable.comp (Measurable.of_eval fun ab => ?_))
      refine Measurable.add_const ?_ _
      exact Measurable.eval (a := ab.2.1) (Measurable.eval (a := ab.1.1) measurable_id)
    have hN : Measurable (gaussMatOfNoise fun a b : σ × Fin M => √(v a.1 b.1)) := by
      refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
      unfold gaussMatOfNoise
      fun_prop
    have hres := measurePreserving_comp_injective (gaussianReal 0 1)
      (fun p : orbitalsOf M Ω × orbitalsOf M Ω => (p.1.1, p.2.1)) (fun p q h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
    have hQm : Measurable fun x : orbitalsOf M Ω × orbitalsOf M Ω → ℝ => f (eval (fun i => (x i : ℂ)) Q) :=
      hf.comp ((MvPolynomial.continuous_eval Q).comp (continuous_pi fun i =>
        Complex.continuous_ofReal.comp (continuous_apply i))).measurable
    rw [gaussMatLaw, lintegral_map hΦ hN, stdGaussianVec, ← hres.lintegral_comp hQm]
    refine lintegral_congr fun g => congrArg f ?_
    set x : orbitalsOf M Ω × orbitalsOf M Ω → ℂ :=
      fun i => (((g ∘ fun p : orbitalsOf M Ω × orbitalsOf M Ω => (p.1.1, p.2.1)) i : ℝ) : ℂ) with hx
    have h2 := AlgHom.congr_fun (comp_aeval (R := ℂ) (f := fun p => a p + b p) (aeval x)) P
    rw [AlgHom.comp_apply, ← hQdef, aeval_eq_eval] at h2
    rw [h2]
    change _ = eval (fun i => eval x (a i + b i)) P
    congr 2
    funext p
    simp only [ha, hb, hL, map_add, map_mul, map_sum, eval_C, eval_X]
    rw [show ∑ q, mixU p q * x q = (1 + Complex.I) / 2 * x p + (1 - Complex.I) / 2 * x p.swap from
      sum_mixU_mul (RingHom.id ℂ) x p]
    simp only [hx, hsd, compress, rectBlock, Matrix.add_apply, Matrix.submatrix_apply, gaussMatOfNoise,
      Function.comp_apply, Prod.fst_swap, Prod.snd_swap, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have hexp : ∀ s t : ℝ, s ≤ t → ENNReal.ofReal (Real.exp s) ≤ ENNReal.ofReal (Real.exp t) := fun s t h =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)
  have hn0 : (0 : ℝ) ≤ (M : ℝ) * Ω.card := by positivity
  have hnR : (n : ℝ) = (M : ℝ) * Ω.card := by rw [hn, Nat.cast_mul]
  constructor
  · rw [htransfer (fun z => ‖z‖ₑ ^ (2 : ℝ)) (measurable_enorm.pow_const _)]
    refine le_trans (hexp _ _ ?_) hgpn
    rw [hnR]
    have h1 := mul_nonneg (abs_nonneg (Real.log Ca)) hn0
    have h2 := mul_nonneg (zero_le_one.trans hA1) hn0
    nlinarith only [h1, h2]
  · rw [htransfer (fun z => ‖z‖ₑ ^ (-(1 / 4 : ℝ))) (measurable_enorm.pow_const _)]
    set e := Fintype.equivFinOfCardEq hcard with he
    have hdeg : HasGroupDegreeAtMost Q (fun p => min (e p.1) (e p.2)) 2 :=
      groupDegree_minors e r c w (fun p => a p + b p) (fun i p hp => by
        refine weightLe_add (weightLe_C _ _ _) (weightLe_C_mul _ ?_)
        rw [hL]
        simp only [sum_mixU_mul (C : ℂ →+* MvPolynomial (orbitalsOf M Ω × orbitalsOf M Ω) ℂ)]
        refine weightLe_add (weightLe_C_mul _ (weightLe_X _ p _ le_rfl))
          (weightLe_C_mul _ (weightLe_X _ p.swap _ (le_of_eq ?_)))
        simp only [Prod.fst_swap, Prod.snd_swap, min_comm])
    refine (hgroups _ n _ Q hQ0 hdeg).2.2.1.trans ?_
    have h1 : gaussPolyNorm Q ^ (-(1 / 4 : ℝ)) ≤ ENNReal.ofReal (Real.exp (A * n / 8)) := by
      refine (ENNReal.rpow_neg _ _).trans_le ?_
      have h2 := ENNReal.rpow_le_rpow hgpn (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul] at h2
      refine (ENNReal.inv_le_inv.2 h2).trans_eq ?_
      rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
      congr 2
      ring
    have h3 : Ca ^ n ≤ Real.exp (|Real.log Ca| * n) := by
      rw [mul_comm, Real.exp_nat_mul]
      refine pow_le_pow_left₀ hCa.le ?_ n
      calc Ca = Real.exp (Real.log Ca) := (Real.exp_log hCa).symm
        _ ≤ Real.exp |Real.log Ca| := Real.exp_le_exp.2 (le_abs_self _)
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal h3) h1).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine hexp _ _ ?_
    rw [hnR]
    have h4 := mul_nonneg (zero_le_one.trans hA1) hn0
    nlinarith only [h4]

end QD.M5Polynomial
