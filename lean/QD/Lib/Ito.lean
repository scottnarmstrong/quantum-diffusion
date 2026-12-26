module

public import QD.Statements.Background.ItoFormula
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Library: tools for the characterized Itô integral

Linear images, almost sure continuity and adaptedness of vector-valued Itô integrals; a strongly progressive version of an
adapted process with almost surely continuous paths (dyadic approximation from below); integration by parts for
`(1 - u) ∫ D`; and the integral of `(1 - s) β`, from Itô's formula (taken as a hypothesis).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace QD.Lib.Ito

section Paths

variable {Ω κ E F : Type*} {mΩ : MeasurableSpace Ω} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

lemma isItoIntegral_linearMap [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {B : κ → ℝ≥0 → Ω → E} {I : ℝ≥0 → Ω → E} (h : IsItoIntegral P ℱ W B I) (L : E →ₗ[ℝ] F) :
    IsItoIntegral P ℱ W (fun i t ω => L (B i t ω)) (fun t ω => L (I t ω)) :=
  fun ℓ => h (ℓ.comp L)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma ae_continuous_of_isItoIntegral {B : κ → ℝ≥0 → Ω → E} {I : ℝ≥0 → Ω → E} (h : IsItoIntegral P ℱ W B I) :
    ∀ᵐ ω ∂P, Continuous fun t => I t ω := by
  let b := Module.finBasis ℝ E
  have hc : ∀ᵐ ω ∂P, ∀ j, Continuous fun t => b.coord j (I t ω) :=
    ae_all_iff.2 fun j => (h (b.coord j)).2.2.2.2.1.1
  filter_upwards [hc] with ω hω
  have hsum : (fun t => I t ω) = fun t => ∑ j, b.coord j (I t ω) • b j :=
    funext fun t => (b.sum_repr (I t ω)).symm
  rw [hsum]
  exact continuous_finsetSum _ fun j _ => (hω j).smul continuous_const

lemma stronglyAdapted_of_isItoIntegral {B : κ → ℝ≥0 → Ω → E} {I : ℝ≥0 → Ω → E} (h : IsItoIntegral P ℱ W B I) :
    StronglyAdapted ℱ I := by
  intro t
  let b := Module.finBasis ℝ E
  have hsum : I t = fun ω => ∑ j, b.coord j (I t ω) • b j := funext fun ω => (b.sum_repr (I t ω)).symm
  rw [hsum]
  exact Finset.stronglyMeasurable_fun_sum _ fun j _ => ((h (b.coord j)).2.2.1 t).smul_const (b j)

/-- An adapted process has a strongly progressive process which equals it on every continuous path. -/
lemma exists_progressive_version {I : ℝ≥0 → Ω → E} (hI : StronglyAdapted ℱ I) :
    ∃ J : ℝ≥0 → Ω → E, IsStronglyProgressive ℱ J ∧ ∀ ω, (Continuous fun t => I t ω) → ∀ t, J t ω = I t ω := by
  borelize E
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let d : ℕ → ℝ≥0 → ℝ≥0 := fun n t => (⌊(t : ℝ) * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n
  have hle : ∀ n t, d n t ≤ t := by
    intro n t
    rw [← NNReal.coe_le_coe]
    simp only [d, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have htend : ∀ t, Tendsto (fun n => d n t) atTop (𝓝 t) := by
    intro t
    rw [← NNReal.tendsto_coe]
    simp only [d, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    exact (tendsto_nat_floor_mul_div_atTop t.coe_nonneg).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine ⟨fun t ω => limUnder atTop fun n => I (d n t) ω, fun i => ?_, fun ω hω t => ?_⟩
  · let : MeasurableSpace Ω := ℱ i
    refine StronglyMeasurable.limUnder fun n => ?_
    let G : ℕ × Ω → E := fun q => if (q.1 : ℝ≥0) / 2 ^ n ≤ i then I ((q.1 : ℝ≥0) / 2 ^ n) q.2 else 0
    have hG : Measurable G := by
      refine measurable_from_prod_countable_right fun k => ?_
      by_cases hk : (k : ℝ≥0) / 2 ^ n ≤ i
      · simp only [G, ite_eq_left hk]
        exact ((hI _).mono (ℱ.mono hk)).measurable
      · simp only [G, ite_eq_right hk]
        exact measurable_const
    have hidx : Measurable fun p : Set.Iic i × Ω => (⌊((p.1 : ℝ≥0) : ℝ) * 2 ^ n⌋₊, p.2) := by
      refine Measurable.prodMk (Nat.measurable_floor.comp ?_) measurable_snd
      exact (measurable_subtype_coe.comp measurable_fst).coe_nnreal_real.mul_const _
    have heq : (fun p : Set.Iic i × Ω => I (d n p.1) p.2) =
        G ∘ fun p : Set.Iic i × Ω => (⌊((p.1 : ℝ≥0) : ℝ) * 2 ^ n⌋₊, p.2) := by
      funext p
      have hp : d n p.1 ≤ i := (hle n p.1).trans p.1.2
      exact (ite_eq_left hp).symm
    rw [heq]
    exact (hG.comp hidx).stronglyMeasurable
  · exact ((hω.tendsto t).comp (htend t)).limUnder_eq

end Paths

section ProductRule

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Integration by parts for `(1 - u) ∫ₐᵘ D`. -/
lemma one_sub_smul_integral {a b : ℝ} {D : ℝ → V} (hD : IntervalIntegrable D volume a b) :
    (1 - b) • ∫ u in a..b, D u = (∫ u in a..b, (1 - u) • D u) - ∫ u in a..b, ∫ r in a..u, D r := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have h1 : IntervalIntegrable (fun u : ℝ => (1 - u) • D u) volume a b :=
    hD.continuousOn_smul (by fun_prop : Continuous fun u : ℝ => 1 - u).continuousOn
  have h2 : IntervalIntegrable (fun u => ∫ r in a..u, D r) volume a b :=
    (intervalIntegral.continuousOn_primitive_interval' hD Set.left_mem_uIcc).intervalIntegrable
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun ℓ => ?_
  let L : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ
  change L _ = 0
  have hd : IntervalIntegrable (fun u => L (D u)) volume a b := ⟨L.integrable_comp hD.1, L.integrable_comp hD.2⟩
  have e1 : L (∫ u in a..b, D u) = ∫ u in a..b, L (D u) := (L.intervalIntegral_comp_comm hD).symm
  have e2 : L (∫ u in a..b, (1 - u) • D u) = ∫ u in a..b, (1 - u) * L (D u) := by
    rw [← L.intervalIntegral_comp_comm h1]
    simp only [map_smul, smul_eq_mul]
  have e3 : L (∫ u in a..b, ∫ r in a..u, D r) = ∫ u in a..b, ∫ r in a..u, L (D r) := by
    rw [← L.intervalIntegral_comp_comm h2]
    refine intervalIntegral.integral_congr fun u hu => ?_
    exact (L.intervalIntegral_comp_comm (hD.mono_set (Set.uIcc_subset_uIcc_left hu))).symm
  have hf : AbsolutelyContinuousOnInterval (fun u : ℝ => 1 - u) a b := by
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := 1) (LipschitzWith.lipschitzOnWith ?_)
    exact LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, dist_sub_left]
  have hG := hd.absolutelyContinuousOnInterval_intervalIntegral (c := a) Set.left_mem_uIcc
  have key := hf.integral_deriv_mul_eq_sub hG
  have hae : ∫ u in a..b, (deriv (fun u : ℝ => 1 - u) u * (∫ r in a..u, L (D r)) +
        (1 - u) * deriv (fun u => ∫ r in a..u, L (D r)) u)
      = ∫ u in a..b, ((1 - u) * L (D u) - ∫ r in a..u, L (D r)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hd.ae_hasDerivAt_integral] with u hu hmem
    rw [(hu (Set.uIoc_subset_uIcc hmem) a Set.left_mem_uIcc).deriv, deriv_const_sub, deriv_id'']
    ring
  have h3 : IntervalIntegrable (fun u => (1 - u) * L (D u)) volume a b :=
    hd.continuousOn_mul (by fun_prop : Continuous fun u : ℝ => 1 - u).continuousOn
  have h4 : IntervalIntegrable (fun u => ∫ r in a..u, L (D r)) volume a b :=
    (intervalIntegral.continuousOn_primitive_interval' hd Set.left_mem_uIcc).intervalIntegrable
  rw [hae, intervalIntegral.integral_sub h3 h4, intervalIntegral.integral_same, mul_zero, sub_zero] at key
  rw [map_sub, map_sub, map_smul, e1, e2, e3, smul_eq_mul, key, sub_self]

variable {Ω κ : Type} {mΩ : MeasurableSpace Ω} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- The product rule with the factor `1 - s`: `∫ (1 - s) β dW = (1 - t) N_t + ∫₀ᵗ N ds`, up to the initial value. -/
lemma exists_itoIntegral_one_sub (hIto : QD.ItoFormula.Stmt) (hW : IsBrownianFamily P ℱ W)
    {β : κ → ℝ≥0 → Ω → V} {N : ℝ≥0 → Ω → V} (hN : IsItoIntegral P ℱ W β N) :
    ∃ C : ℝ≥0 → Ω → V, IsItoIntegral P ℱ W (fun i s ω => (1 - (s : ℝ)) • β i s ω) C ∧
      ∀ᵐ ω ∂P, (Continuous fun t => N t ω) ∧
        ∀ t : ℝ≥0, (1 - (t : ℝ)) • N t ω = N 0 ω + C t ω - timeIntegral (fun s => N s ω) 0 t := by
  obtain ⟨Nv, hprog, hNv⟩ := exists_progressive_version (stronglyAdapted_of_isItoIntegral hN)
  let X : ℝ≥0 → Ω → ℝ × V := fun t ω => ((t : ℝ), Nv t ω)
  have hX : IsStronglyProgressive ℱ X := fun i =>
    ((measurable_subtype_coe.comp measurable_fst).coe_nnreal_real.stronglyMeasurable).prodMk (hprog i)
  let φ : ℝ × V → V := fun p => (1 - p.1) • p.2
  have hφ : ContDiff ℝ 2 φ := (contDiff_const.sub contDiff_fst).smul contDiff_snd
  have hτ : IsStoppingTime ℱ fun _ : Ω => (⊤ : WithTop ℝ≥0) := fun t => by simp
  have hfd : ∀ p h : ℝ × V, fderiv ℝ φ p h = (1 - p.1) • h.2 - h.1 • p.2 := by
    intro p h
    have := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_sub 1).smul (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    have e : fderiv ℝ φ p = (1 - p.1) • ContinuousLinearMap.snd ℝ ℝ V +
        (-ContinuousLinearMap.fst ℝ ℝ V).smulRight p.2 := this.fderiv
    rw [e]
    simp [sub_eq_add_neg]
  have hfd2 : ∀ (p : ℝ × V) (v : V), fderiv ℝ (fderiv ℝ φ) p (0, v) (0, v) = 0 := by
    intro p v
    have hd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
      ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) p
    have h1 := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), v) p)).fderiv
    have h2 : (fun q => fderiv ℝ φ q (0, v)) = fun q : ℝ × V => (1 - q.1) • v := by
      funext q
      simp [hfd]
    have h3 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_sub 1).smul_const v
    rw [h2, h3.fderiv] at h1
    have h4 := DFunLike.congr_fun h1 ((0 : ℝ), v)
    simpa using h4.symm
  have hN' : IsItoIntegral P ℱ W (fun i s ω => ((0 : ℝ), β i s ω)) (fun t ω => ((0 : ℝ), N t ω)) :=
    isItoIntegral_linearMap hN (LinearMap.inr ℝ ℝ V)
  have hcont := ae_continuous_of_isItoIntegral hN
  have hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ t → (t : WithTop ℝ≥0) ≤ ⊤ →
      X t ω = X 0 ω + (((0 : ℝ), N t ω) - ((0 : ℝ), N 0 ω)) +
        timeIntegral (fun _ => ((1 : ℝ), (0 : V))) 0 t ∧ X t ω ∈ Set.univ := by
    filter_upwards [hcont] with ω hω t _ _
    have : CompleteSpace V := FiniteDimensional.complete ℝ V
    refine ⟨?_, Set.mem_univ _⟩
    simp [X, timeIntegral, hNv ω hω]
  obtain ⟨C, hC, hform⟩ := hIto Ω mΩ P ℱ κ W hW (ℝ × V) V Set.univ φ isOpen_univ hφ.contDiffOn 0 _ hτ X _ _
    (fun _ _ => ((1 : ℝ), (0 : V))) hX hN' (ae_of_all _ fun _ _ => intervalIntegrable_const) hdec
  refine ⟨C, ?_, ?_⟩
  · have hint : (fun i (s : ℝ≥0) ω => {ω' : Ω | 0 ≤ s ∧ (s : WithTop ℝ≥0) ≤ ⊤}.indicator
        (fun ω' => fderiv ℝ φ (X s ω') ((0 : ℝ), β i s ω')) ω) = fun i (s : ℝ≥0) ω => (1 - (s : ℝ)) • β i s ω := by
      funext i s ω
      rw [Set.indicator_of_mem (by exact ⟨zero_le, le_top⟩), hfd]
      simp [X]
    rw [hint] at hC
    exact hC
  · filter_upwards [hcont, hform] with ω hω hf
    refine ⟨hω, fun t => ?_⟩
    have h := hf t zero_le le_top
    have hdr : (fun s => fderiv ℝ φ (X s ω) ((1 : ℝ), (0 : V)) +
        (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ φ) (X s ω) ((0 : ℝ), β i s ω) ((0 : ℝ), β i s ω))
        = fun s => -N s ω := by
      funext s
      simp [hfd2, hfd, X, hNv ω hω]
    rw [hdr] at h
    have hneg : timeIntegral (fun s => -N s ω) 0 t = -timeIntegral (fun s => N s ω) 0 t :=
      intervalIntegral.integral_neg
    rw [hneg, ← sub_eq_add_neg] at h
    simpa [φ, X, hNv ω hω] using h

end ProductRule

end QD.Lib.Ito
