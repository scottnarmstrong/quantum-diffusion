module

public import QD.Defs.M2.Directions
public import QD.Defs.M2.ItoIntegral
public import QD.Lib.Ito
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Library: tools for Itô calculus against a Brownian family

The Itô integral of a constant integrand is the Brownian motion itself; subfamilies; integrands equal almost surely; and
measurability and integrability facts.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal Matrix

namespace QD.Lib.ItoTools

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ}

lemma brownian_subfamily {κ' : Type*} (hW : IsBrownianFamily P ℱ W) {f : κ' → κ} (hf : Function.Injective f) :
    IsBrownianFamily P ℱ (fun i => W (f i)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hW
  refine ⟨h1, fun i => h2 _, h3.precomp hf, fun i t => h4 _ t, fun t => ?_⟩
  refine indep_of_indep_of_le_left (h5 t) ?_
  have hm : Measurable (fun (p : κ → ℝ≥0 → ℝ) (i : κ') (u : ℝ≥0) => p (f i) u) :=
    Measurable.of_eval fun i => Measurable.of_eval fun u => (measurable_pi_apply u).comp (measurable_pi_apply _)
  have e : (fun ω (i : κ') (u : ℝ≥0) => W (f i) (t + u) ω - W (f i) t ω) =
      (fun (p : κ → ℝ≥0 → ℝ) (i : κ') (u : ℝ≥0) => p (f i) u) ∘ fun ω i u => W i (t + u) ω - W i t ω := rfl
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hm.comap_le

variable [Fintype κ]

/-- A version of `W` with progressive paths. -/
structure Version (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W V : κ → ℝ≥0 → Ω → ℝ) : Prop where
  prog : ∀ i, IsStronglyProgressive ℱ (V i)
  eq : ∀ᵐ ω ∂P, ∀ i, (Continuous fun t => V i t ω) ∧ ∀ t, V i t ω = W i t ω

lemma exists_version (hW : IsBrownianFamily P ℱ W) : ∃ V, Version P ℱ W V := by
  have h : ∀ i, ∃ J : ℝ≥0 → Ω → ℝ, IsStronglyProgressive ℱ J ∧
      ∀ ω, (Continuous fun t => W i t ω) → ∀ t, J t ω = W i t ω := fun i =>
    QD.Lib.Ito.exists_progressive_version fun t => (hW.2.2.2.1 i t).stronglyMeasurable
  choose V hV hVeq using h
  refine ⟨V, hV, ?_⟩
  have hc : ∀ᵐ ω ∂P, ∀ i, Continuous fun t => W i t ω := ae_all_iff.2 fun i => (hW.2.1 i).cont
  filter_upwards [hc] with ω hω i
  have e : (fun t => V i t ω) = fun t => W i t ω := funext (hVeq i ω (hω i))
  exact ⟨e ▸ hω i, hVeq i ω (hω i)⟩

omit [Fintype κ] in
lemma memLp_eval (hW : IsBrownianFamily P ℱ W) (i : κ) (t : ℝ≥0) : MemLp (W i t) 2 P :=
  ((hW.2.1 i).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

omit [Fintype κ] in
/-- The second moments of the increments. -/
lemma integral_incr_mul (hW : IsBrownianFamily P ℱ W) {s t : ℝ≥0} (hst : s ≤ t) (i j : κ) [DecidableEq κ] :
    ∫ ω, (W i t ω - W i s ω) * (W j t ω - W j s ω) ∂P = if i = j then (t : ℝ) - s else 0 := by
  have := hW.1
  have hlaw : ∀ i, HasLaw (W i t - W i s) (gaussianReal 0 (nndist t.1 s.1)) P := fun i =>
    (hW.2.1 i).toIsPreBrownianReal.hasLaw_sub t s
  have hmean : ∀ i, ∫ ω, (W i t ω - W i s ω) ∂P = 0 := fun i => by
    have h := (hlaw i).integral_eq
    rw [integral_id_gaussianReal] at h
    exact h
  have hmem : ∀ i, MemLp (fun ω => W i t ω - W i s ω) 2 P := fun i => (memLp_eval hW i t).sub (memLp_eval hW i s)
  split_ifs with h
  · subst h
    have hv := (hlaw i).variance_eq
    rw [variance_id_gaussianReal] at hv
    rw [variance_of_integral_eq_zero (hlaw i).aemeasurable (hmean i)] at hv
    simp only [Pi.sub_apply] at hv
    simp only [← sq]
    rw [hv, coe_nndist, Real.dist_eq]
    exact abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))
  · have hind : IndepFun (fun ω => W i t ω - W i s ω) (fun ω => W j t ω - W j s ω) P := by
      have hm : Measurable fun p : ℝ≥0 → ℝ => p t - p s := (measurable_pi_apply t).sub (measurable_pi_apply s)
      exact (hW.2.2.1.indepFun h).comp hm hm
    rw [hind.integral_fun_mul_eq_mul_integral (hmem i).aestronglyMeasurable (hmem j).aestronglyMeasurable, hmean i, zero_mul]

/-- The linear combination `∑ aᵢ Wᵢ`. -/
def comb (a : κ → ℝ) (V : κ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := ∑ i, a i * V i t ω

lemma comb_martingales (hW : IsBrownianFamily P ℱ W) {V : κ → ℝ≥0 → Ω → ℝ} (hV : Version P ℱ W V) (a b : κ → ℝ) :
    Martingale (comb a V) ℱ P ∧
      Martingale (fun t ω => comb a V t ω * comb b V t ω - (t : ℝ) * ∑ i, a i * b i) ℱ P := by
  classical
  have := hW.1
  have hae : ∀ t, ∀ a : κ → ℝ, comb a V t =ᵐ[P] comb a W t := fun t a => by
    filter_upwards [hV.eq] with ω hω
    exact Finset.sum_congr rfl fun i _ => by rw [(hω i).2 t]
  have hL2 : ∀ (a : κ → ℝ) t, MemLp (comb a V t) 2 P := fun a t =>
    (memLp_congr_ae (hae t a)).2 (memLp_finsetSum _ fun i _ => (memLp_eval hW i t).const_mul (a i))
  have had : ∀ a : κ → ℝ, StronglyAdapted ℱ (comb a V) := fun a t =>
    Finset.stronglyMeasurable_fun_sum _ fun i _ => ((hV.prog i).stronglyAdapted t).const_mul (a i)
  -- increments
  have incr : ∀ s t : ℝ≥0, s ≤ t →
      (∀ a : κ → ℝ, Integrable (fun ω => comb a V t ω - comb a V s ω) P ∧
        condExp (ℱ s) P (fun ω => comb a V t ω - comb a V s ω) =ᵐ[P] fun _ => 0) ∧
      condExp (ℱ s) P (fun ω => (comb a V t ω - comb a V s ω) * (comb b V t ω - comb b V s ω)) =ᵐ[P]
        fun _ => ((t : ℝ) - s) * ∑ i, a i * b i := by
    intro s t hst
    have hmeas : Measurable fun ω (i : κ) (u : ℝ≥0) => W i (s + u) ω - W i s ω :=
      measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun u =>
        ((hW.2.2.2.1 i (s + u)).mono (ℱ.le _) le_rfl).sub ((hW.2.2.2.1 i s).mono (ℱ.le _) le_rfl)
    obtain ⟨m₁, hm₁⟩ : ∃ m₁, m₁ = MeasurableSpace.comap (fun ω (i : κ) (u : ℝ≥0) => W i (s + u) ω - W i s ω)
      inferInstance := ⟨_, rfl⟩
    have hle : m₁ ≤ mΩ := hm₁ ▸ hmeas.comap_le
    have hind : Indep m₁ (ℱ s) P := hm₁ ▸ hW.2.2.2.2 s
    let D : (κ → ℝ) → Ω → ℝ := fun a ω => ∑ i, a i * (W i t ω - W i s ω)
    have hD : ∀ a, @StronglyMeasurable Ω _ _ m₁ (D a) := by
      intro a
      refine Finset.stronglyMeasurable_fun_sum _ fun i _ => StronglyMeasurable.const_mul ?_ _
      have h : Measurable fun p : κ → ℝ≥0 → ℝ => p i (t - s) :=
        (measurable_pi_apply (t - s)).comp (measurable_pi_apply i)
      rw [hm₁]
      have h' := h.comp (comap_measurable (fun ω i u => W i (s + u) ω - W i s ω))
      have e : (fun p : κ → ℝ≥0 → ℝ => p i (t - s)) ∘ (fun ω i u => W i (s + u) ω - W i s ω) =
          fun ω => W i t ω - W i s ω := by
        funext ω
        simp only [Function.comp_apply, add_tsub_cancel_of_le hst]
      rw [e] at h'
      exact h'.stronglyMeasurable
    have hDae : ∀ a : κ → ℝ, (fun ω => comb a V t ω - comb a V s ω) =ᵐ[P] D a := fun a => by
      filter_upwards [hae t a, hae s a] with ω h1 h2
      rw [h1, h2]
      simp only [comb, D, mul_sub, Finset.sum_sub_distrib]
    have hmem : ∀ i, MemLp (fun ω => W i t ω - W i s ω) 2 P := fun i => (memLp_eval hW i t).sub (memLp_eval hW i s)
    refine ⟨fun a => ⟨((hL2 a t).integrable one_le_two).sub ((hL2 a s).integrable one_le_two), ?_⟩, ?_⟩
    · refine (condExp_congr_ae (hDae a)).trans ((condExp_indep_eq hle (ℱ.le s) (hD a) hind).trans ?_)
      have h0 : ∫ ω, D a ω ∂P = 0 := by
        simp only [D]
        rw [integral_finsetSum _ fun i _ => ((hmem i).integrable one_le_two).const_mul _]
        refine Finset.sum_eq_zero fun i _ => ?_
        have h := ((hW.2.1 i).toIsPreBrownianReal.hasLaw_sub t s).integral_eq
        rw [integral_id_gaussianReal] at h
        simp only [Pi.sub_apply] at h
        rw [integral_const_mul, h, mul_zero]
      rw [h0]
    · have hmul : (fun ω => (comb a V t ω - comb a V s ω) * (comb b V t ω - comb b V s ω)) =ᵐ[P]
          fun ω => D a ω * D b ω := by
        filter_upwards [hDae a, hDae b] with ω h1 h2
        rw [h1, h2]
      refine (condExp_congr_ae hmul).trans ((condExp_indep_eq hle (ℱ.le s) ((hD a).mul (hD b)) hind).trans ?_)
      have h0 : ∫ ω, D a ω * D b ω ∂P = ((t : ℝ) - s) * ∑ i, a i * b i := by
        have e : ∀ ω, D a ω * D b ω =
            ∑ i, ∑ j, a i * b j * ((W i t ω - W i s ω) * (W j t ω - W j s ω)) := fun ω => by
          simp only [D, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have hint : ∀ i j, Integrable (fun ω => a i * b j * ((W i t ω - W i s ω) * (W j t ω - W j s ω))) P :=
          fun i j => ((hmem i).integrable_mul (hmem j)).const_mul _
        simp only [e]
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => hint i j]
        simp only [integral_const_mul, integral_incr_mul hW hst, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        ring
      simp only [Pi.mul_apply]
      rw [h0]
  have hself : ∀ (s : ℝ≥0) (f : Ω → ℝ), @StronglyMeasurable Ω _ _ (ℱ s) f → Integrable f P → condExp (ℱ s) P f =ᵐ[P] f :=
    fun s f hf hi => Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s) hf hi)
  have mart : ∀ a : κ → ℝ, Martingale (comb a V) ℱ P := by
    intro a
    refine ⟨had a, fun s t hst => ?_⟩
    obtain ⟨hi, h0⟩ := (incr s t hst).1 a
    have hs := (hL2 a s).integrable one_le_two
    have e : comb a V t = comb a V s + fun ω => comb a V t ω - comb a V s ω := by
      funext ω
      simp
    rw [e]
    filter_upwards [condExp_add hs hi (ℱ s), hself s _ (had a s) hs, h0] with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, add_zero]
  refine ⟨mart a, fun t => ?_, fun s t hst => ?_⟩
  · exact ((had a t).mul (had b t)).sub stronglyMeasurable_const
  obtain ⟨h1, h2⟩ := incr s t hst
  obtain ⟨hia, h0a⟩ := h1 a
  obtain ⟨hib, h0b⟩ := h1 b
  set c := ∑ i, a i * b i with hc
  set Da : Ω → ℝ := fun ω => comb a V t ω - comb a V s ω with hDa
  set Db : Ω → ℝ := fun ω => comb b V t ω - comb b V s ω with hDb
  set Y : Ω → ℝ := fun ω => comb a V s ω * comb b V s ω - (s : ℝ) * c with hY
  have hYm : @StronglyMeasurable Ω _ _ (ℱ s) Y := ((had a s).mul (had b s)).sub stronglyMeasurable_const
  have hYi : Integrable Y P := ((hL2 a s).integrable_mul (hL2 b s)).sub (integrable_const _)
  have hDa2 : MemLp Da 2 P := (hL2 a t).sub (hL2 a s)
  have hDb2 : MemLp Db 2 P := (hL2 b t).sub (hL2 b s)
  have i1 : Integrable (comb a V s * Db) P := (hL2 a s).integrable_mul hDb2
  have i2 : Integrable (comb b V s * Da) P := (hL2 b s).integrable_mul hDa2
  have i3 : Integrable (Da * Db) P := hDa2.integrable_mul hDb2
  have i4 : Integrable (fun _ : Ω => ((t : ℝ) - s) * c) P := integrable_const _
  have e : (fun ω => comb a V t ω * comb b V t ω - (t : ℝ) * c) =
      ((((Y + comb a V s * Db) + comb b V s * Da) + Da * Db) - fun _ => ((t : ℝ) - s) * c) := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, hY, hDa, hDb]
    ring
  change condExp (ℱ s) P (fun ω => comb a V t ω * comb b V t ω - (t : ℝ) * c) =ᵐ[P] Y
  rw [e]
  have p1 := condExp_mul_of_stronglyMeasurable_left (μ := P) (had a s) i1 (hDb2.integrable one_le_two)
  have p2 := condExp_mul_of_stronglyMeasurable_left (μ := P) (had b s) i2 (hDa2.integrable one_le_two)
  filter_upwards [condExp_sub (((hYi.add i1).add i2).add i3) i4 (ℱ s), condExp_add ((hYi.add i1).add i2) i3 (ℱ s),
    condExp_add (hYi.add i1) i2 (ℱ s), condExp_add hYi i1 (ℱ s), hself s Y hYm hYi, p1, p2, h0a, h0b, h2,
    hself s _ stronglyMeasurable_const i4] with ω q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11
  rw [q1, Pi.sub_apply, q2, Pi.add_apply, q3, Pi.add_apply, q4, Pi.add_apply, q5, q6, q7, Pi.mul_apply,
    Pi.mul_apply, q8, q9, q11]
  change _ + _ * 0 + _ * 0 + condExp (ℱ s) P (fun ω => Da ω * Db ω) ω - _ = _
  rw [q10, mul_zero, mul_zero, add_zero, add_zero]
  ring

/-- `∑ᵢ Wᵢ cᵢ` is the Itô integral of the constant integrand `c`. -/
lemma isItoIntegral_const {E : Type*} [AddCommGroup E] [Module ℝ E] (hW : IsBrownianFamily P ℱ W)
    {V : κ → ℝ≥0 → Ω → ℝ} (hV : Version P ℱ W V) (c : κ → E) :
    IsItoIntegral P ℱ W (fun i _ _ => c i) (fun t ω => ∑ i, V i t ω • c i) := by
  classical
  intro ℓ
  set a : κ → ℝ := fun i => ℓ (c i) with ha
  have hI : (fun (t : ℝ≥0) (ω : Ω) => ℓ (∑ i, V i t ω • c i)) = comb a V := by
    funext t ω
    simp only [map_sum, map_smul, smul_eq_mul, comb, ha, mul_comm]
  rw [hI]
  have mk : ∀ X Y : ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂P, Continuous fun t => X t ω) → (∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) →
      Martingale Y ℱ P → IsContLocalMartingale P ℱ X := fun X Y h1 h2 h3 =>
    ⟨h1, Y, h2, Locally.of_prop h3⟩
  have hcomb : ∀ a : κ → ℝ, ∀ᵐ ω ∂P, Continuous fun t => comb a V t ω := fun a => by
    filter_upwards [hV.eq] with ω hω
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (hω i).1
  have htime : ∀ (r : ℝ) (t : ℝ≥0), timeIntegral (fun _ => r) 0 t = (t : ℝ) * r := by
    intro r t
    simp [timeIntegral]
  have had : StronglyAdapted ℱ (comb a V) := fun t =>
    Finset.stronglyMeasurable_fun_sum _ fun i _ => ((hV.prog i).stronglyAdapted t).const_mul (a i)
  refine ⟨fun i => isStronglyProgressive_const ℱ _, ae_of_all _ fun _ _ _ => intervalIntegrable_const, had, ?_,
    mk _ _ (hcomb a) (ae_of_all _ fun _ _ => rfl) (comb_martingales hW hV a a).1, ?_, fun i => ?_⟩
  · have h0 : ∀ᵐ ω ∂P, ∀ i, W i 0 ω = 0 :=
      ae_all_iff.2 fun i => (hW.2.1 i).toIsPreBrownianReal.eval_zero_ae_eq_zero
    filter_upwards [h0, hV.eq] with ω h1 h2
    exact Finset.sum_eq_zero fun i _ => by rw [(h2 i).2, h1 i, mul_zero]
  · simp only [htime]
    refine mk _ (fun t ω => comb a V t ω * comb a V t ω - (t : ℝ) * ∑ i, a i * a i) ?_
      (ae_of_all _ fun ω t => ?_) (comb_martingales hW hV a a).2
    · filter_upwards [hcomb a] with ω hω
      exact (hω.pow 2).sub (NNReal.continuous_coe.mul continuous_const)
    · simp only [sq, ha]
  · simp only [htime]
    have hb : ∀ (t : ℝ≥0) (ω : Ω), comb (Pi.single i 1) V t ω = V i t ω := fun t ω => by
      simp [comb, Pi.single_apply]
    have hs : ∑ j, a j * (Pi.single i 1 : κ → ℝ) j = a i := by
      simp [Pi.single_apply]
    refine mk _ (fun t ω => comb a V t ω * comb (Pi.single i 1) V t ω - (t : ℝ) * ∑ j, a j * (Pi.single i 1 : κ → ℝ) j)
      ?_ ?_ (comb_martingales hW hV a (Pi.single i 1)).2
    · filter_upwards [hcomb a, (hW.2.1 i).cont] with ω h1 h2
      exact (h1.mul h2).sub (NNReal.continuous_coe.mul continuous_const)
    · filter_upwards [hV.eq] with ω hω t
      rw [hb, hs, (hω i).2 t]

/-- An Itô integral of `B` is one of every progressive integrand which almost surely equals `B`. -/
lemma isItoIntegral_congr {E : Type*} [AddCommGroup E] [Module ℝ E] {B B' : κ → ℝ≥0 → Ω → E} {I : ℝ≥0 → Ω → E}
    (h : IsItoIntegral P ℱ W B I) (hprog : ∀ (ℓ : Module.Dual ℝ E) i, IsStronglyProgressive ℱ (fun t ω => ℓ (B' i t ω)))
    (heq : ∀ᵐ ω ∂P, ∀ i t, B i t ω = B' i t ω) : IsItoIntegral P ℱ W B' I := by
  intro ℓ
  obtain ⟨-, h2, h3, h4, h5, h6, h7⟩ := h ℓ
  have mk : ∀ X X' : ℝ≥0 → Ω → ℝ, IsContLocalMartingale P ℱ X → (∀ᵐ ω ∂P, ∀ t, X' t ω = X t ω) →
      IsContLocalMartingale P ℱ X' := by
    rintro X X' ⟨hc, Y, hY, hm⟩ hX
    refine ⟨?_, Y, ?_, hm⟩
    · filter_upwards [hc, hX] with ω h1 h2
      simpa only [h2] using h1
    · filter_upwards [hY, hX] with ω h1 h2 t
      rw [h2, h1]
  refine ⟨hprog ℓ, ?_, h3, h4, h5, mk _ _ h6 ?_, fun i => mk _ _ (h7 i) ?_⟩
  · filter_upwards [h2, heq] with ω h1 h2 i t
    simpa only [h2] using h1 i t
  · filter_upwards [heq] with ω hω t
    simp only [hω]
  · filter_upwards [heq] with ω hω t
    simp only [hω]

/-! ### Measurability and integrability -/

/-- The determinant of a matrix with measurable entries is measurable. -/
lemma measurable_matdet {α : Type*} [MeasurableSpace α] {n : Type*} [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) : Measurable fun a => (A a).det := by
  simp only [Matrix.det_apply]
  exact Finset.measurable_fun_sum _ fun p _ =>
    (Finset.measurable_fun_prod _ fun i _ => hA (p i) i).const_smul (Equiv.Perm.sign p)

/-- The (nonsingular) inverse of a measurable matrix function is measurable. -/
lemma measurable_matinv {α : Type*} [MeasurableSpace α] {n : Type*} [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : Measurable A) : Measurable fun a => (A a)⁻¹ := by
  have he : ∀ i j, Measurable fun a => A a i j := fun i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)
  have hadj : ∀ i j, Measurable fun a => (A a).adjugate i j := by
    intro i j
    simp only [Matrix.adjugate_apply]
    refine measurable_matdet fun k l => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact measurable_const
    · exact he k l
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  exact (measurable_matdet he).inv.mul (hadj i j)

/-- A continuous family of linear maps applied to an integrable function is integrable. -/
lemma intervalIntegrable_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {L : ℝ → E →L[ℝ] F} {v : ℝ → E}
    (hL : ContinuousOn L (Set.uIcc a b)) (hv : IntervalIntegrable v volume a b) :
    IntervalIntegrable (fun s => L s (v s)) volume a b := by
  let e := Module.finBasis ℝ E
  have h : (fun s => L s (v s)) = fun s => ∑ k, (LinearMap.toContinuousLinearMap (e.coord k)) (v s) • L s (e k) := by
    funext s
    conv_lhs => rw [← e.sum_repr (v s)]
    simp only [map_sum, map_smul]
    rfl
  rw [h]
  have := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) Finset.univ
    (f := fun k s => (LinearMap.toContinuousLinearMap (e.coord k)) (v s) • L s (e k)) fun k _ => by
      have hk : IntervalIntegrable (fun s => (LinearMap.toContinuousLinearMap (e.coord k)) (v s)) volume a b :=
        ⟨(LinearMap.toContinuousLinearMap (e.coord k)).integrable_comp hv.1,
          (LinearMap.toContinuousLinearMap (e.coord k)).integrable_comp hv.2⟩
      exact hk.smul_continuousOn (hL.clm_apply continuousOn_const)
  simpa only [Finset.sum_fn] using this

/-- The set `{s ≤ σ}` is progressively measurable for a stopping time `σ`. -/
lemma measurableSet_le_stoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) (T : ℝ≥0) :
    MeasurableSet[Subtype.instMeasurableSpace.prod (ℱ T)] {p : Set.Iic T × Ω | ((p.1 : ℝ≥0) : WithTop ℝ≥0) ≤ σ p.2} := by
  have hmin : Measurable[ℱ T] fun ω => min (σ ω) (T : WithTop ℝ≥0) := by
    let : MeasurableSpace Ω := ℱ T
    refine measurable_of_Iic fun a => ?_
    by_cases ha : (T : WithTop ℝ≥0) ≤ a
    · have : (fun ω => min (σ ω) (T : WithTop ℝ≥0)) ⁻¹' Set.Iic a = Set.univ :=
        Set.eq_univ_of_forall fun ω => (min_le_right _ _).trans ha
      rw [this]
      exact MeasurableSet.univ
    · push Not at ha
      obtain ⟨a', rfl⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt ha)
      have : (fun ω => min (σ ω) (T : WithTop ℝ≥0)) ⁻¹' Set.Iic (a' : WithTop ℝ≥0) = {ω | σ ω ≤ a'} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, min_le_iff, Set.mem_ofPred_eq, not_le.2 ha, or_false]
      rw [this]
      exact ℱ.mono (WithTop.coe_lt_coe.1 ha).le _ (hσ a')
  let : MeasurableSpace Ω := ℱ T
  have h1 : Measurable fun p : Set.Iic T × Ω => ((p.1 : ℝ≥0) : WithTop ℝ≥0) :=
    WithTop.measurable_coe.comp (measurable_subtype_coe.comp measurable_fst)
  have h2 : Measurable fun p : Set.Iic T × Ω => min (σ p.2) (T : WithTop ℝ≥0) := hmin.comp measurable_snd
  have e : {p : Set.Iic T × Ω | ((p.1 : ℝ≥0) : WithTop ℝ≥0) ≤ σ p.2} =
      {p | ((p.1 : ℝ≥0) : WithTop ℝ≥0) ≤ min (σ p.2) (T : WithTop ℝ≥0)} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => le_min h (WithTop.coe_le_coe.2 p.1.2), fun h => h.trans (min_le_left _ _)⟩
  rw [e]
  exact measurableSet_le h1 h2

end QD.Lib.ItoTools
