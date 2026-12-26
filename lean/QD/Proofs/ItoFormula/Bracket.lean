module

public import QD.Proofs.ItoFormula.Localize
public import QD.Proofs.ItoFormula.Discrete
public import QD.Proofs.ItoFormula.Measurability

/-!
# Families of Itô integrals: brackets and joint localization

Helpers for `QD.ItoFormula.proof` (`ItoFormula`).

`QD.ItoFormula.JointIto P ℱ W b M` says that every linear combination `∑ₐ cₐ Mᵃ` is an Itô integral of `∑ₐ cₐ bᵃ`
(`QD.IsItoIntegralReal`). The quadratic variations `QD.ItoFormula.qv b c` of the combinations give brackets by polarization,
`QD.ItoFormula.brk b a a' = ½ qv(eₐ + eₐ') - ⅛ qv(2eₐ) - ⅛ qv(2eₐ')`, so that `MᵃMᵃ' - brk b a a'` is a linear combination of the
continuous local martingales of the definition. `QD.ItoFormula.localization_joint` localizes everything at once
(`QD.ItoFormula.exists_localization`): the stopped family satisfies `QD.ItoFormula.DiscreteHyp` with bound `n`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace QD.ItoFormula

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {κ : Type*} [Fintype κ]
  {W : κ → ℝ≥0 → Ω → ℝ} {A : Type*} [Fintype A]

/-- Every linear combination of the `M a` is the Itô integral of the same combination of the `b a`. -/
def JointIto (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : κ → ℝ≥0 → Ω → ℝ) (b : A → κ → ℝ≥0 → Ω → ℝ)
    (M : A → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ c : A → ℝ, QD.IsItoIntegralReal P ℱ W (fun i t ω => ∑ x, c x * b x i t ω) (fun t ω => ∑ x, c x * M x t ω)

/-- The quadratic variation of the combination with coefficients `c`. -/
noncomputable def qv (b : A → κ → ℝ≥0 → Ω → ℝ) (c : A → ℝ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  QD.timeIntegral (fun s => ∑ i, (∑ x, c x * b x i s ω) ^ 2) 0 u

variable [DecidableEq A]

/-- The coefficient vector `eₐ + eₐ'`. -/
def cvec (a a' : A) : A → ℝ := Pi.single a 1 + Pi.single a' 1

lemma sum_single_mul (a : A) (x : A → ℝ) : ∑ y, (Pi.single a (1 : ℝ) : A → ℝ) y * x y = x a := by
  simp [Pi.single_apply]

lemma sum_cvec_mul (a a' : A) (x : A → ℝ) : ∑ y, cvec a a' y * x y = x a + x a' := by
  simp only [cvec, Pi.add_apply, add_mul, Finset.sum_add_distrib, sum_single_mul]

/-- The bracket of `M a` and `M a'`, by polarization. -/
noncomputable def brk (b : A → κ → ℝ≥0 → Ω → ℝ) (a a' : A) (u : ℝ≥0) (ω : Ω) : ℝ :=
  qv b (cvec a a') u ω / 2 - qv b (cvec a a) u ω / 8 - qv b (cvec a' a') u ω / 8

omit [DecidableEq A] in
lemma qv_nonneg (b : A → κ → ℝ≥0 → Ω → ℝ) (c : A → ℝ) (u : ℝ≥0) (ω : Ω) : 0 ≤ qv b c u ω :=
  intervalIntegral.integral_nonneg (by simp) fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq A] in
lemma qv_zero (b : A → κ → ℝ≥0 → Ω → ℝ) (c : A → ℝ) (ω : Ω) : qv b c 0 ω = 0 := by
  simp [qv, QD.timeIntegral]

lemma abs_brk_le (b : A → κ → ℝ≥0 → Ω → ℝ) (a a' : A) (u : ℝ≥0) (ω : Ω) {K : ℝ} (h1 : qv b (cvec a a') u ω ≤ K)
    (h2 : qv b (cvec a a) u ω ≤ K) (h3 : qv b (cvec a' a') u ω ≤ K) : |brk b a a' u ω| ≤ K := by
  have := qv_nonneg b (cvec a a') u ω
  have := qv_nonneg b (cvec a a) u ω
  have := qv_nonneg b (cvec a' a') u ω
  rw [brk, abs_le]
  constructor <;> linarith

section

variable {b : A → κ → ℝ≥0 → Ω → ℝ} {M : A → ℝ≥0 → Ω → ℝ}

lemma JointIto.single (hJ : JointIto P ℱ W b M) (a : A) : QD.IsItoIntegralReal P ℱ W (b a) (M a) := by
  have h := hJ (Pi.single a 1)
  simp only [sum_single_mul] at h
  exact h

omit [DecidableEq A] in
lemma JointIto.progressive_qv (hJ : JointIto P ℱ W b M) (c : A → ℝ) :
    IsStronglyProgressive ℱ fun s ω => ∑ i, (∑ x, c x * b x i s ω) ^ 2 := fun u =>
  Finset.stronglyMeasurable_fun_sum _ fun i _ => ((hJ c).1 i u).pow 2

omit [DecidableEq A] in
lemma JointIto.stronglyMeasurable_qv (hJ : JointIto P ℱ W b M) (c : A → ℝ) (u : ℝ≥0) :
    (@StronglyMeasurable _ _ _ (ℱ u)) (qv b c u) :=
  stronglyMeasurable_timeIntegral (hJ.progressive_qv c) u

omit [DecidableEq A] in
lemma JointIto.continuous_qv (hJ : JointIto P ℱ W b M) (c : A → ℝ) :
    ∀ᵐ ω ∂P, Continuous fun u => qv b c u ω := by
  filter_upwards [(hJ c).2.1] with ω hω
  refine continuous_primitive fun T => ?_
  have := IntervalIntegrable.sum (μ := volume) (a := ((0 : ℝ≥0) : ℝ)) (b := (T : ℝ)) Finset.univ
    (f := fun i (s : ℝ) => (∑ x, c x * b x i s.toNNReal ω) ^ 2) fun i _ => by simpa using hω i T
  rw [Finset.sum_fn] at this
  simpa using this

lemma JointIto.continuous_brk (hJ : JointIto P ℱ W b M) :
    ∀ᵐ ω ∂P, ∀ a a', Continuous fun u => brk b a a' u ω := by
  have h : ∀ᵐ ω ∂P, ∀ a a' : A, Continuous fun u => qv b (cvec a a') u ω :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun a' => hJ.continuous_qv (cvec a a')
  filter_upwards [h] with ω hω a a'
  exact (((hω a a').div_const 2).sub ((hω a a).div_const 8)).sub ((hω a' a').div_const 8)

lemma JointIto.stronglyMeasurable_brk (hJ : JointIto P ℱ W b M) (a a' : A) (u : ℝ≥0) :
    (@StronglyMeasurable _ _ _ (ℱ u)) (brk b a a' u) := by
  have e : brk b a a' u = fun ω => (1 / 2) * qv b (cvec a a') u ω - (1 / 8) * qv b (cvec a a) u ω -
      (1 / 8) * qv b (cvec a' a') u ω := by
    funext ω; simp only [brk]; ring
  rw [e]
  exact (((hJ.stronglyMeasurable_qv (cvec a a') u).const_mul _).sub
    ((hJ.stronglyMeasurable_qv (cvec a a) u).const_mul _)).sub ((hJ.stronglyMeasurable_qv (cvec a' a') u).const_mul _)

/-- **Joint localization of a family of Itô integrals.** -/
theorem localization_joint [IsProbabilityMeasure P] (hJ : JointIto P ℱ W b M) {ι' : Type*} [Fintype ι']
    (V : ι' → ℝ≥0 → Ω → ℝ) (av : ι' → ℝ≥0) (hV : ∀ e u, av e ≤ u → Measurable[ℱ u] (V e u))
    (hVc : ∀ e, ∀ᵐ ω ∂P, ContinuousOn (fun u => V e u ω) (Ici (av e))) (τ : Ω → WithTop ℝ≥0)
    (hτ : IsStoppingTime ℱ τ) :
    ∃ R : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime (nullFiltration ℱ P) (R n)) ∧ (∀ n ω, R n ω ≤ τ ω) ∧
      (∀ n : ℕ, DiscreteHyp P (nullFiltration ℱ P) (fun a => stoppedProcess (M a) (R n))
        (fun a a' => stoppedProcess (brk b a a') (R n)) n) ∧
      (∀ᵐ ω ∂P, ∀ n e (u : ℝ≥0), av e ≤ u → (u : WithTop ℝ≥0) ≤ R n ω → V e (av e) ω ≤ n → V e u ω ≤ n) ∧
      (∀ᵐ ω ∂P, ∀ n (a a' : A) (u : ℝ≥0), (u : WithTop ℝ≥0) ≤ R n ω → qv b (cvec a a') u ω ≤ n) ∧
      (∀ᵐ ω ∂P, ∀ u : ℝ≥0, (u : WithTop ℝ≥0) ≤ τ ω → ∀ᶠ n in atTop, (u : WithTop ℝ≥0) ≤ R n ω) := by
  classical
  let L : A ⊕ (A × A) → ℝ≥0 → Ω → ℝ := fun j => match j with
    | Sum.inl a => M a
    | Sum.inr p => fun t ω => (∑ x, cvec p.1 p.2 x * M x t ω) ^ 2 - qv b (cvec p.1 p.2) t ω
  have hL : ∀ j, QD.IsContLocalMartingale P ℱ (L j) := by
    rintro (a | p)
    · exact (hJ.single a).2.2.2.2.1
    · exact (hJ (cvec p.1 p.2)).2.2.2.2.2.1
  let V' : ι' ⊕ (A ⊕ (A × A)) → ℝ≥0 → Ω → ℝ := fun j => match j with
    | Sum.inl e => V e
    | Sum.inr (Sum.inl a) => fun u ω => |M a u ω|
    | Sum.inr (Sum.inr p) => qv b (cvec p.1 p.2)
  let av' : ι' ⊕ (A ⊕ (A × A)) → ℝ≥0 := fun j => match j with
    | Sum.inl e => av e
    | Sum.inr _ => 0
  have hV' : ∀ j u, av' j ≤ u → Measurable[ℱ u] (V' j u) := by
    rintro (e | a | p) u hu
    · exact hV e u hu
    · exact continuous_abs.measurable.comp ((hJ.single a).2.2.1 u).measurable
    · exact (hJ.stronglyMeasurable_qv _ u).measurable
  have hVc' : ∀ j, ∀ᵐ ω ∂P, ContinuousOn (fun u => V' j u ω) (Ici (av' j)) := by
    rintro (e | a | p)
    · exact hVc e
    · filter_upwards [(hJ.single a).2.2.2.2.1.1] with ω hω
      exact hω.abs.continuousOn
    · filter_upwards [hJ.continuous_qv (cvec p.1 p.2)] with ω hω
      exact hω.continuousOn
  obtain ⟨R, hRst, hRτ, hRinc, -, hRle, hRev⟩ := exists_localization L hL V' av' hV' hVc' τ hτ
  have h0 : ∀ᵐ ω ∂P, ∀ a, M a 0 ω = 0 := ae_all_iff.2 fun a => (hJ.single a).2.2.2.1
  have hMc : ∀ᵐ ω ∂P, ∀ a, Continuous fun t => M a t ω :=
    ae_all_iff.2 fun a => (hJ.single a).2.2.2.2.1.1
  have hqv : ∀ᵐ ω ∂P, ∀ n (a a' : A) (u : ℝ≥0), (u : WithTop ℝ≥0) ≤ R n ω → qv b (cvec a a') u ω ≤ n := by
    filter_upwards [hRle] with ω hω n a a' u hu
    exact hω n (Sum.inr (Sum.inr (a, a'))) u zero_le hu (by simp [V', av', qv_zero])
  refine ⟨R, hRst, hRτ, fun n => ?_, ?_, hqv, hRev⟩
  · refine ⟨fun a => hRinc n (Sum.inl a), fun a a' => ?_, fun a u => ?_, fun a a' u => ?_, ?_, ?_⟩
    · have h1 := hRinc n (Sum.inr (a, a'))
      have h2 := hRinc n (Sum.inr (a, a))
      have h3 := hRinc n (Sum.inr (a', a'))
      refine (((h1.const_mul (1 / 2)).sub (h2.const_mul (1 / 8))).sub (h3.const_mul (1 / 8))).congr
        fun u => ae_of_all _ fun ω => ?_
      simp only [L, stoppedProcess_eq_clampTime, sum_cvec_mul, brk]
      ring
    · exact aestronglyMeasurable_stoppedProcess
        (fun t => ((hJ.single a).2.2.1 t).mono (le_nullFiltration t)) (hMc.mono fun ω h => h a) (hRst n) u
    · exact aestronglyMeasurable_stoppedProcess
        (fun t => (hJ.stronglyMeasurable_brk a a' t).mono (le_nullFiltration t))
        (hJ.continuous_brk.mono fun ω h => h a a') (hRst n) u
    · filter_upwards [hRle, h0] with ω hω h0ω a u
      rw [stoppedProcess_eq_clampTime]
      exact hω n (Sum.inr (Sum.inl a)) _ zero_le (coe_clampTime_zero_le u (R n ω)) (by simp [V', av', h0ω a])
    · filter_upwards [hqv] with ω hω a a' u
      rw [stoppedProcess_eq_clampTime]
      have hu := coe_clampTime_zero_le u (R n ω)
      exact abs_brk_le b a a' _ ω (hω n a a' _ hu) (hω n a a _ hu) (hω n a' a' _ hu)
  · filter_upwards [hRle] with ω hω n e u hu1 hu2 h0
    exact hω n (Sum.inl e) u hu1 hu2 h0

end

end QD.ItoFormula
