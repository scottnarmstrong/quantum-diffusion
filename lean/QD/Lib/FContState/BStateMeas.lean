module

public import QD.Lib.PairIncrement
public import QD.Defs.M7.ContinuationIto

/-!
# `QD.Lib.FContState` (from Proposition 11.5), Step 1: measurability of the state `(v, 𝒴)` and of its noise coefficients

§11.2. The state `QD.M7.contPoint` and its noise coefficients `QD.M7.contPointNoise` are measurable
functions of the time and of the two resolvents (entrywise measurability `QD.Lib.PairIncrement.MeasM`); with the progressivity
of `BStateProg` this makes the integrands of the state progressive.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace QD.Lib.FContState

open QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {α : Type*} [MeasurableSpace α] {S : Matrix Λ Λ ℝ} {s : α → ℝ}
  {G₁ G₂ : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

lemma measurable_traceGap' {f g : α → Λ → ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => traceGap (f a) (g a) :=
  Measurable.of_eval fun x => ((measurable_pi_apply x).comp hf |>.sub ((measurable_pi_apply x).comp hg)).div_const _

lemma measurable_traceCoeff' (hs : Measurable s) (hG : MeasM G₁) (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Measurable fun a => traceCoeff S (s a) (G₁ a) V :=
  (measurable_mulVec (measM_traceSolve S hs hG) (measurable_siteTraces ((hG.mul (measM_const _)).mul hG))).neg

lemma measurable_ofSymm {A : α → Matrix Λ Λ ℂ} (hA : MeasM A) : Measurable fun a => Matrix.of.symm (A a) :=
  Measurable.of_eval fun x => Measurable.of_eval fun y => hA x y

variable (hs : Measurable s) (h₁ : MeasM G₁) (h₂ : MeasM G₂) (s' : ℝ)
include hs h₁ h₂

lemma measM_contFactorLeft' : MeasM fun a => contFactorLeft S (s' - s a) (twoRes (G₁ a) (G₂ a)) :=
  MeasM.inv ((measM_const _).sub (MeasM.smul (Complex.continuous_ofReal.measurable.comp (measurable_const.sub hs))
    ((measM_twoRes h₁ h₂).mul (measM_const _))))

lemma measM_contFactorRight' : MeasM fun a => contFactorRight S (s' - s a) (twoRes (G₁ a) (G₂ a)) :=
  MeasM.inv ((measM_const _).sub (MeasM.smul (Complex.continuous_ofReal.measurable.comp (measurable_const.sub hs))
    ((measM_const _).mul (measM_twoRes h₁ h₂))))

omit h₁ h₂ in
lemma measM_continuation' {X : α → Matrix Λ Λ ℂ} (hX : MeasM X) :
    MeasM fun a => continuation S (s' - s a) (X a) :=
  (MeasM.inv ((measM_const _).sub (MeasM.smul (Complex.continuous_ofReal.measurable.comp (measurable_const.sub hs))
    (hX.mul (measM_const _))))).mul hX

omit s' in
lemma measM_pairNoise' (ι : CubeDirection Λ M) : MeasM fun a => pairNoise S (s a) (G₁ a) (G₂ a) ι :=
  (measM_twoRes (measM_resolventNoise S hs h₁ ι) h₂).add (measM_twoRes h₁ (measM_resolventNoise S hs h₂ ι))

/-- The noise coefficient of `𝒴` is measurable. -/
lemma measM_contNoise' (ι : CubeDirection Λ M) : MeasM fun a => M7.contNoise S (s a) s' (G₁ a) (G₂ a) ι :=
  ((measM_contFactorLeft' hs h₁ h₂ s').mul (measM_pairNoise' hs h₁ h₂ ι)).mul (measM_contFactorRight' hs h₁ h₂ s')

/-- The state `(v, 𝒴)` is measurable. -/
lemma measurable_contPoint' : Measurable fun a => M7.contPoint S (s a) s' (G₁ a) (G₂ a) :=
  (measurable_traceGap' (measurable_siteTraces h₁) (measurable_siteTraces h₂)).prodMk
    (measurable_ofSymm (measM_continuation' hs s' (measM_twoRes h₁ h₂)))

/-- The noise coefficient of the state is measurable. -/
lemma measurable_contPointNoise' (ι : CubeDirection Λ M) :
    Measurable fun a => M7.contPointNoise S (s a) s' (G₁ a) (G₂ a) ι :=
  (measurable_traceGap' (measurable_traceCoeff' hs h₁ _) (measurable_traceCoeff' hs h₂ _)).prodMk
    (measurable_ofSymm (measM_contNoise' hs h₁ h₂ s' ι))

end QD.Lib.FContState
