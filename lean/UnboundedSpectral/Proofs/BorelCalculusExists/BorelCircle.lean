module

public import UnboundedSpectral.Proofs.BorelCalculusExists.Measure
public import UnboundedSpectral.Proofs.BorelCalculusExists.MonotoneClass
public import UnboundedSpectral.Proofs.BorelCalculusExists.WeakLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The bounded Borel calculus on the spectrum of a normal operator

For every bounded Borel function `h` on `σ(T)` there is a bounded operator `S` with `⟪x, S x⟫ = ∫ h dν x` for every `x`:
the property holds for continuous `h` (`S = h(T)`), is stable under sums and scalar multiples, and under bounded pointwise
limits (dominated convergence and `exists_op_of_tendsto_quadratic`, with `|∫ h dν x| ≤ C ‖x‖²`); the monotone class
theorem gives every bounded Borel `h`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace UnboundedSpectral.BorelCalculusExists

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →L[ℂ] E} (hT : IsStarNormal T)

/-- The class of functions represented by an operator through the spectral measures. -/
def IsRepresented (h : spectrum ℂ T → ℂ) : Prop :=
  ∃ S : E →L[ℂ] E, ∀ x, Integrable h (specMeasure hT x) ∧ ⟪x, S x⟫_ℂ = ∫ w, h w ∂(specMeasure hT x)

lemma isRepresented_continuous (g : spectrum ℂ T → ℂ) (hg : Continuous g) : IsRepresented hT g := by
  refine ⟨cfcHom hT ⟨g, hg⟩, fun x => ⟨hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩⟩
  exact (integral_specMeasure hT x ⟨g, hg⟩).symm

lemma isRepresented_add (f g : spectrum ℂ T → ℂ) (hf : IsRepresented hT f) (hg : IsRepresented hT g) :
    IsRepresented hT (f + g) := by
  obtain ⟨S, hS⟩ := hf
  obtain ⟨R, hR⟩ := hg
  refine ⟨S + R, fun x => ⟨(hS x).1.add (hR x).1, ?_⟩⟩
  rw [add_apply, inner_add_right, (hS x).2, (hR x).2, Pi.add_def,
    integral_add (hS x).1 (hR x).1]

lemma isRepresented_smul (c : ℂ) (f : spectrum ℂ T → ℂ) (hf : IsRepresented hT f) : IsRepresented hT (c • f) := by
  obtain ⟨S, hS⟩ := hf
  refine ⟨c • S, fun x => ⟨(hS x).1.smul c, ?_⟩⟩
  rw [smul_apply, inner_smul_right, (hS x).2, Pi.smul_def, integral_smul, smul_eq_mul]

lemma isRepresented_lim (f : ℕ → spectrum ℂ T → ℂ) (g : spectrum ℂ T → ℂ) (C : ℝ)
    (hf : ∀ n, IsRepresented hT (f n)) (hC : ∀ n w, ‖f n w‖ ≤ C)
    (hlim : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 (g w))) : IsRepresented hT g := by
  choose S hS using hf
  set C' := max C 0
  have hC' : ∀ n w, ‖f n w‖ ≤ C' := fun n w => (hC n w).trans (le_max_left _ _)
  have hgC : ∀ w, ‖g w‖ ≤ C' := fun w =>
    le_of_tendsto ((continuous_norm.tendsto _).comp (hlim w)) (Eventually.of_forall fun n => hC' n w)
  have hgi : ∀ x, Integrable g (specMeasure hT x) := fun x =>
    Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop (fun n => ((hS n x).1).aestronglyMeasurable)
      (ae_of_all _ hlim)) C' (ae_of_all _ hgC)
  obtain ⟨R, hR⟩ := exists_op_of_tendsto_quadratic S (fun x => ∫ w, g w ∂(specMeasure hT x)) (le_max_right C 0)
    (fun n x => by
      rw [(hS n x).2, ← specMeasure_real_univ hT x]
      exact norm_integral_le_of_norm_le_const (ae_of_all _ (hC' n)))
    (fun x => by
      simp_rw [fun n => (hS n x).2]
      exact tendsto_integral_of_dominated_convergence (fun _ => C')
        (fun n => ((hS n x).1).aestronglyMeasurable) (integrable_const C')
        (fun n => ae_of_all _ (hC' n)) (ae_of_all _ hlim))
  exact ⟨R, fun x => ⟨hgi x, hR x⟩⟩

/-- **The bounded Borel calculus on `σ(T)`**: every bounded Borel `h` is represented by an operator. -/
theorem exists_op_integral_specMeasure (h : spectrum ℂ T → ℂ) (hm : Measurable h) (hb : ∃ C, ∀ w, ‖h w‖ ≤ C) :
    ∃ S : E →L[ℂ] E, ∀ x, ⟪x, S x⟫_ℂ = ∫ w, h w ∂(specMeasure hT x) := by
  obtain ⟨S, hS⟩ := monotoneClass_boundedBorel (P := IsRepresented hT)
    (fun g hg _ => isRepresented_continuous hT g hg) (isRepresented_add hT) (isRepresented_smul hT)
    (isRepresented_lim hT) h hm hb
  exact ⟨S, fun x => (hS x).2⟩

end UnboundedSpectral.BorelCalculusExists
