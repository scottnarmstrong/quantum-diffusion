module

public import QD.Defs.M2.ItoIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Changing an Itô integrand at one time (proof of Lemma 13.9)

On a stretch `[c, T]` whose start fails, the stretch is stopped at once, so the stopped integrand lives only at the time `c`.
Its value there does not change the Itô integral (`isItoIntegral_congr_off`): the time integrals in the definition of
`IsItoIntegral` do not see one time. So the integrand can be cut to `c < s`, and then it never depends on the input
substituted at a failed start.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M8Tail

lemma pos_of_mem_uIoc {s : ℝ} {t : ℝ≥0} (h : s ∈ Set.uIoc ((0 : ℝ≥0) : ℝ) t) : 0 < s := by
  rcases Set.mem_uIoc.1 h with h | h
  · simp only [NNReal.coe_zero] at h
    exact h.1
  · exact absurd (h.1.trans_le h.2) (not_lt.2 (by simp))

/-- Two functions of time that agree off one time have the same time integral from `0`. -/
lemma timeIntegral_congr_off {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ≥0 → E} (c : ℝ≥0)
    (h : ∀ s, s ≠ c → f s = g s) (t : ℝ≥0) : timeIntegral f 0 t = timeIntegral g 0 t := by
  unfold timeIntegral
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ (c : ℝ) := by
    simpa using (Set.countable_singleton (c : ℝ)).ae_notMem volume
  filter_upwards [hne] with s hs hmem
  refine h _ fun e => hs ?_
  rw [← e, Real.coe_toNNReal _ (pos_of_mem_uIoc hmem).le]

variable {Ω κ : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- **An Itô integral does not see one time of its integrand**: changing the integrand at the time `c` (for every sample) to
a progressive one leaves the Itô integral. -/
lemma isItoIntegral_congr_off {E : Type*} [AddCommGroup E] [Module ℝ E] {B B' : κ → ℝ≥0 → Ω → E}
    {I : ℝ≥0 → Ω → E} (h : IsItoIntegral P ℱ W B I)
    (hprog : ∀ (ℓ : Module.Dual ℝ E) i, IsStronglyProgressive ℱ (fun t ω => ℓ (B' i t ω))) (c : ℝ≥0)
    (heq : ∀ i t ω, t ≠ c → B i t ω = B' i t ω) : IsItoIntegral P ℱ W B' I := by
  intro ℓ
  obtain ⟨-, h2, h3, h4, h5, h6, h7⟩ := h ℓ
  have hsq : ∀ ω t, timeIntegral (fun s => ∑ i, ℓ (B' i s ω) ^ 2) 0 t =
      timeIntegral (fun s => ∑ i, ℓ (B i s ω) ^ 2) 0 t := fun ω t =>
    timeIntegral_congr_off c (fun s hs => by simp only [heq _ s ω hs]) t
  have hlin : ∀ ω i t, timeIntegral (fun s => ℓ (B' i s ω)) 0 t = timeIntegral (fun s => ℓ (B i s ω)) 0 t :=
    fun ω i t => timeIntegral_congr_off c (fun s hs => by simp only [heq _ s ω hs]) t
  refine ⟨hprog ℓ, ?_, h3, h4, h5, ?_, fun i => ?_⟩
  · filter_upwards [h2] with ω hω i t
    refine (hω i t).congr_ae ?_
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ (c : ℝ) := by
      simpa using (Set.countable_singleton (c : ℝ)).ae_notMem volume
    refine (ae_restrict_iff' (measurableSet_uIoc (a := ((0 : ℝ≥0) : ℝ)) (b := (t : ℝ)))).2 ?_
    filter_upwards [hne] with s hs hmem
    have hsc : s.toNNReal ≠ c := fun e => hs (by rw [← e, Real.coe_toNNReal _ (pos_of_mem_uIoc hmem).le])
    simp only [heq _ _ ω hsc]
  · simp only [hsq]
    exact h6
  · simp only [hlin]
    exact h7 i

/-- A progressive integrand set to `0` at one time is progressive. -/
lemma isStronglyProgressive_off {b : ℝ≥0 → Ω → ℝ} (hb : IsStronglyProgressive ℱ b) (c : ℝ≥0) :
    IsStronglyProgressive ℱ (fun t ω => if t = c then 0 else b t ω) := by
  have hφ : IsStronglyProgressive ℱ (fun t (_ : Ω) => if t = c then (0 : ℝ) else 1) := by
    intro i
    refine Measurable.stronglyMeasurable ?_
    exact Measurable.ite ((measurableSet_singleton c).preimage (measurable_subtype_coe.comp measurable_fst))
      measurable_const measurable_const
  have e : (fun t ω => if t = c then 0 else b t ω) = fun t ω => (if t = c then (0 : ℝ) else 1) * b t ω := by
    funext t ω
    split_ifs <;> simp
  rw [e]
  exact hφ.mul hb

end QD.M8Tail
