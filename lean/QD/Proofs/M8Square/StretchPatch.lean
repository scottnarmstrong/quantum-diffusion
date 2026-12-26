module

public import QD.Proofs.M8Square.StretchExp

/-!
# Lemma 13.10, Step 3 on one stretch, on an event known at its start

Source: ("Thereafter integrate the upper drift of Step 1"): on a stretch `[s_in, s_b]` only the samples
on which the comparison is still running at `s_in` (an event `A ∈ ℱ_{s_in}`) move; the others keep their stopped value.

`stretch_expect_patch`: in the Itô setting of the stretch, for a stopping time `ρ ∈ [s_in, σ]` (the stop of the comparison) and
`A ∈ ℱ_{s_in}`, the stop `ρ' = ρ` on `A`, `s_in` off `A` (`IsStoppingTime.piecewise_of_le`) and `stretch_expect` give
`E[φ(t ∧ ρ); A] ≤ E[φ(s_in); A] + ∫_{s_in}^t a + B ∫_{s_in}^t β` as soon as `E[φ_s; A, s ≤ ρ] ≤ B` on `(s_in, t]`. The samples
off `A` cancel; this is the form summed over the stretches (Step 3 of the paper, with `B = b_*`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Matrix

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {c : Cond} {z : ℂ} {sIn sFin : ℝ≥0}
  {σ : Ω → ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Ω → Λ → ℂ}

/-- The stop `ρ` on `A`, `s_in` off `A`. -/
noncomputable def patchStop (A : Set Ω) (ρ : Ω → ℝ≥0) (sIn : ℝ≥0) (ω : Ω) : ℝ≥0 := by
  classical
  exact if ω ∈ A then ρ ω else sIn

lemma isStoppingTime_patchStop {ρ : Ω → ℝ≥0} (hρ : IsStoppingTime ℱ fun ω => (ρ ω : WithTop ℝ≥0))
    (hsρ : ∀ ω, sIn ≤ ρ ω) {A : Set Ω} (hA : MeasurableSet[ℱ sIn] A) :
    IsStoppingTime ℱ fun ω => (patchStop A ρ sIn ω : WithTop ℝ≥0) := by
  classical
  have h := hρ.piecewise_of_le (isStoppingTime_const ℱ sIn) (fun ω => WithTop.coe_le_coe.2 (hsρ ω)) (fun _ => le_rfl) hA
  convert h using 1
  funext ω
  by_cases hω : ω ∈ A <;> simp [patchStop, Set.piecewise, hω] <;> rfl

lemma patchStop_le {A : Set Ω} {ρ : Ω → ℝ≥0} (hsρ : ∀ ω, sIn ≤ ρ ω) (ω : Ω) : patchStop A ρ sIn ω ≤ ρ ω := by
  classical
  unfold patchStop
  split_ifs
  exacts [le_rfl, hsρ ω]

lemma le_patchStop {A : Set Ω} {ρ : Ω → ℝ≥0} (hsρ : ∀ ω, sIn ≤ ρ ω) (ω : Ω) : sIn ≤ patchStop A ρ sIn ω := by
  classical
  unfold patchStop
  split_ifs
  exacts [hsρ ω, le_rfl]

/-- A measurable function bounded by `K` in absolute value is integrable (probability measure). -/
lemma integrable_of_abs_le [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : Measurable F) {K : ℝ} (hK : ∀ ω, |F ω| ≤ K) :
    Integrable F P :=
  Integrable.of_bound hF.aestronglyMeasurable K (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hK ω))

lemma measurable_min_of_clamp {V : ℝ≥0 → Ω → ℝ} {ρ : Ω → ℝ≥0}
    (hm : Measurable fun p : ℝ≥0 × Ω => V (max sIn (min p.1 (ρ p.2))) p.2) {t : ℝ≥0} (hst : sIn ≤ t)
    (hsρ : ∀ ω, sIn ≤ ρ ω) : Measurable fun ω => V (min t (ρ ω)) ω := by
  have e : (fun ω => V (min t (ρ ω)) ω) = fun ω => V (max sIn (min t (ρ ω))) ω :=
    funext fun ω => by rw [max_eq_right (le_min hst (hsρ ω))]
  rw [e]
  exact hm.comp (measurable_const.prodMk measurable_id)

lemma measurable_start_of_clamp {V : ℝ≥0 → Ω → ℝ} {ρ : Ω → ℝ≥0}
    (hm : Measurable fun p : ℝ≥0 × Ω => V (max sIn (min p.1 (ρ p.2))) p.2) (hsρ : ∀ ω, sIn ≤ ρ ω) :
    Measurable (V sIn) := by
  have e : V sIn = fun ω => V (max sIn (min sIn (ρ ω))) ω := funext fun ω => by rw [min_eq_left (hsρ ω), max_self]
  rw [e]
  exact hm.comp (measurable_const.prodMk measurable_id)

/-- The samples off `A` cancel: from `E V_{t ∧ ρ'} ≤ E V_{s_in} + X` for the patched stop to `E[V_{t ∧ ρ}; A] ≤ E[V_{s_in}; A] + X`. -/
lemma patch_cancel [IsProbabilityMeasure P] {V : ℝ≥0 → Ω → ℝ} {ρ : Ω → ℝ≥0} {A : Set Ω} (hAm : MeasurableSet A)
    {t : ℝ≥0} (hst : sIn ≤ t) {K X : ℝ} (hmt : Measurable fun ω => V (min t (ρ ω)) ω) (hms : Measurable (V sIn))
    (hbt : ∀ ω, |V (min t (ρ ω)) ω| ≤ K) (hbs : ∀ ω, |V sIn ω| ≤ K)
    (key : ∫ ω, V (min t (patchStop A ρ sIn ω)) ω ∂P ≤ ∫ ω, V sIn ω ∂P + X) :
    ∫ ω, A.indicator (fun ω => V (min t (ρ ω)) ω) ω ∂P ≤ ∫ ω, A.indicator (V sIn) ω ∂P + X := by
  classical
  have hit := integrable_of_abs_le (P := P) hmt hbt
  have his := integrable_of_abs_le (P := P) hms hbs
  have e1 : (fun ω => V (min t (patchStop A ρ sIn ω)) ω) =
      fun ω => A.indicator (fun ω => V (min t (ρ ω)) ω) ω + Aᶜ.indicator (V sIn) ω := by
    funext ω
    by_cases hω : ω ∈ A
    · simp [patchStop, hω]
    · simp [patchStop, hω, hst]
  have h1 : ∫ ω, V (min t (patchStop A ρ sIn ω)) ω ∂P =
      ∫ ω, A.indicator (fun ω => V (min t (ρ ω)) ω) ω ∂P + ∫ ω, Aᶜ.indicator (V sIn) ω ∂P := by
    rw [e1]
    exact integral_add (hit.indicator hAm) (his.indicator hAm.compl)
  have h2 : ∫ ω, V sIn ω ∂P = ∫ ω, A.indicator (V sIn) ω ∂P + ∫ ω, Aᶜ.indicator (V sIn) ω ∂P := by
    rw [← integral_add (his.indicator hAm) (his.indicator hAm.compl)]
    exact integral_congr_ae (ae_of_all _ fun ω => (Set.indicator_self_add_compl_apply A _ ω).symm)
  linarith

/-- **The expectation on one stretch on an event known at its start** (see the module docstring). -/
theorem stretch_expect_patch [IsProbabilityMeasure P] (hIto : QD.M2Ito.Stmt) (hFormula : QD.ItoFormula.Stmt)
    (hEx : QD.ItoIntegralExists.Stmt) (hIso : QD.ItoIsometry.Stmt) (hpar : ItoSetup.ItoParams Λ M c z)
    (h : ItoSetup P ℱ W (walkMatrix c Λ) z sIn sFin σ H' g) (f : Λ → ℂ) (cf a₀ : ℝ) {a β : ℝ≥0 → ℝ} {t : ℝ≥0}
    {K Ka Kβ Kn B : ℝ} {ρ : Ω → ℝ≥0} (hρ : IsStoppingTime ℱ fun ω => (ρ ω : WithTop ℝ≥0)) (hsρ : ∀ ω, sIn ≤ ρ ω)
    (hρσ : ∀ ω, ρ ω ≤ σ ω) {A : Set Ω} (hA : MeasurableSet[ℱ sIn] A) (hst : sIn ≤ t)
    (hV : ∀ s ω, sIn ≤ s → s ≤ ρ ω →
      0 ≤ phiPath f cf a₀ (walkMatrix c Λ) z H' g s ω ∧ phiPath f cf a₀ (walkMatrix c Λ) z H' g s ω ≤ K) (hK : 0 ≤ K)
    (ha : Measurable a) (hβ : Measurable β) (haK : ∀ s, sIn ≤ s → s ≤ t → 0 ≤ a s ∧ a s ≤ Ka)
    (hβK : ∀ s, sIn ≤ s → s ≤ t → 0 ≤ β s ∧ β s ≤ Kβ)
    (hD : ∀ ω s, sIn ≤ s → s ≤ ρ ω → driftPath f cf a₀ (walkMatrix c Λ) z H' g s ω ≤
      a s + β s * phiPath f cf a₀ (walkMatrix c Λ) z H' g s ω)
    (hKn : 0 ≤ Kn) (hN : ∀ ω ι s, sIn < s → s ≤ ρ ω → |noisePath f cf a₀ (walkMatrix c Λ) z H' g ι s ω| ≤ Kn)
    (hB : ∀ s, sIn < s → s ≤ t →
      ∫ ω, A.indicator (fun ω => if s ≤ ρ ω then phiPath f cf a₀ (walkMatrix c Λ) z H' g s ω else 0) ω ∂P ≤ B) :
    ∫ ω, A.indicator (fun ω => phiPath f cf a₀ (walkMatrix c Λ) z H' g (min t (ρ ω)) ω) ω ∂P ≤
      ∫ ω, A.indicator (phiPath f cf a₀ (walkMatrix c Λ) z H' g sIn) ω ∂P +
        (timeIntegral a sIn t + B * timeIntegral β sIn t) := by
  classical
  have hρ'ρ := patchStop_le (A := A) hsρ
  have h' := ItoSetup.mono_stop h (isStoppingTime_patchStop hρ hsρ hA) (le_patchStop (A := A) hsρ)
    fun ω => (hρ'ρ ω).trans (hρσ ω)
  have hB' : ∀ s, sIn < s → s ≤ t → ∫ ω, (if s ≤ patchStop A ρ sIn ω then
      phiPath f cf a₀ (walkMatrix c Λ) z H' g s ω else 0) ∂P ≤ B := fun s h1 h2 => by
    refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun ω => ?_)) (hB s h1 h2)
    by_cases hω : ω ∈ A
    · simp only [patchStop, hω, ↓reduceIte, Set.indicator_of_mem]
    · rw [Set.indicator_of_notMem hω]
      simp only [patchStop, hω, ↓reduceIte, not_le.2 h1]
  have key := stretch_expect hIto hFormula hEx hIso hpar h' f cf a₀ hst
    (fun s ω h1 h2 => hV s ω h1 (h2.trans (hρ'ρ ω))) hK ha hβ haK hβK
    (fun ω s h1 h2 => hD ω s h1 (h2.trans (hρ'ρ ω))) hKn (fun ω ι s h1 h2 => hN ω ι s h1 (h2.trans (hρ'ρ ω))) hB'
  rw [add_assoc] at key
  have hm := measurable_phiPath_clamp (ItoSetup.mono_stop h hρ hsρ hρσ) f cf a₀
  refine patch_cancel (V := phiPath f cf a₀ (walkMatrix c Λ) z H' g) (K := K) (ℱ.le sIn _ hA) hst
    (measurable_min_of_clamp hm hst hsρ) (measurable_start_of_clamp hm hsρ) (fun ω => ?_) (fun ω => ?_) key
  · obtain ⟨h0, h1⟩ := hV _ ω (le_min hst (hsρ ω)) (min_le_right _ _)
    rwa [abs_of_nonneg h0]
  · obtain ⟨h0, h1⟩ := hV _ ω le_rfl (hsρ ω)
    rwa [abs_of_nonneg h0]

end QD.M8Square
