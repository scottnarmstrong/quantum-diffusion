module

public import QD.Lib.PairIncrement
public import QD.Lib.DriftMeas
public import QD.Defs.M3.Increments

/-!
# `QD.Lib.M8Stretch`: measurability of the coefficients of the pair process

The resolvent `G = G_t(z)` read off a state `(t, H', g)`, and the matrix `X = 𝒳(G, G^*)`, its noise coefficients `X'_ι`, its
drift over all roots and the noise of the damped moment equation, as measurable functions of the state (entries as coordinates).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Matrix

namespace QD.Lib.M8Stretch

open QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

section MeasM

variable {α : Type*} [MeasurableSpace α]

variable (S : Matrix Λ Λ ℝ) {s : α → ℝ} {G G₁ G₂ : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

lemma measM_pairNoise (hs : Measurable s) (hG₁ : MeasM G₁) (hG₂ : MeasM G₂) (ι : CubeDirection Λ M) :
    MeasM fun a => pairNoise S (s a) (G₁ a) (G₂ a) ι :=
  (measM_twoRes (measM_resolventNoise S hs hG₁ ι) hG₂).add (measM_twoRes hG₁ (measM_resolventNoise S hs hG₂ ι))

lemma measM_siteDisplace {A : α → Matrix Λ Λ ℂ} (hA : MeasM A) (k : Fin 3 → ℕ) :
    MeasM fun a => siteDisplace k (A a) :=
  fun x y => measurable_const.mul (hA x y)

/-- Entrywise measurability is measurability of the entries as a plain function. -/
lemma measurable_ofSymm {m n : Type*} {A : α → Matrix m n ℂ} (hA : MeasM A) : Measurable fun a => Matrix.of.symm (A a) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j => hA i j

end MeasM

/-! ### The coefficients as functions of the state -/

/-- The states `(H', g)` of the input and the trace field, the input as a plain function of its entries. -/
abbrev InState (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) : Type :=
  (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ)

/-- The resolvent `G_t(z) = (H' - z - τ diag(S g))⁻¹` at the time and state `p = (t, (H', g))`. -/
noncomputable def resAt (S : Matrix Λ Λ ℝ) (z : ℂ) (p : ℝ≥0 × InState Λ M) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  shiftedResolvent (Matrix.of p.2.1) S p.1 z p.2.2

variable (S : Matrix Λ Λ ℝ) (z : ℂ)

lemma measurable_time_fst : Measurable fun p : ℝ≥0 × InState Λ M => ((p.1 : ℝ≥0) : ℝ) :=
  measurable_fst.coe_nnreal_real

lemma measM_resAt : MeasM fun p : ℝ≥0 × InState Λ M => resAt S z p := by
  refine measM_shiftedResolvent S (fun i j => ?_) measurable_time_fst z measurable_snd.snd
  exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd.fst)

lemma measM_resAt_conj : MeasM fun p : ℝ≥0 × InState Λ M => (resAt S z p)ᴴ :=
  (measM_resAt S z).conjTranspose

/-- `X = 𝒳(G, G^*)` at a state. -/
lemma measurable_pairAt :
    Measurable fun p : ℝ≥0 × InState Λ M => Matrix.of.symm (twoRes (resAt S z p) (resAt S z p)ᴴ) :=
  measurable_ofSymm (measM_twoRes (measM_resAt S z) (measM_resAt_conj S z))

/-- The noise coefficient `X'_ι` of `X = 𝒳(G, G^*)` at a state. -/
lemma measurable_pairNoiseAt (ι : CubeDirection Λ M) :
    Measurable fun p : ℝ≥0 × InState Λ M => Matrix.of.symm (pairNoise S p.1 (resAt S z p) (resAt S z p)ᴴ ι) :=
  measurable_ofSymm (measM_pairNoise S measurable_time_fst (measM_resAt S z) (measM_resAt_conj S z) ι)

/-- The drift of `X = 𝒳(G, G^*)` over all roots at a state. -/
lemma measurable_pairDriftAt :
    Measurable fun p : ℝ≥0 × InState Λ M =>
      Matrix.of.symm (M3.pairDriftOn S p.1 (resAt S z p) (resAt S z p)ᴴ Finset.univ) :=
  measurable_ofSymm (QD.Lib.DriftMeas.measM_pairDriftOn S measurable_time_fst (measM_resAt S z) (measM_resAt_conj S z) _)

/-- The noise of the damped moment equation (7.47) at a state. -/
lemma measurable_dampedNoiseAt (η : ℝ) (i : Fin 3) (ι : CubeDirection Λ M) :
    Measurable fun p : ℝ≥0 × InState Λ M => Matrix.of.symm
      ((((heightLength (1 - p.1) η ^ 202)⁻¹ : ℝ) : ℂ) •
        siteDisplace (Pi.single i 200) (pairNoise S p.1 (resAt S z p) (resAt S z p)ᴴ ι)) := by
  have hc : Measurable fun p : ℝ≥0 × InState Λ M => (((heightLength (1 - p.1) η ^ 202)⁻¹ : ℝ) : ℂ) := by
    refine Complex.continuous_ofReal.measurable.comp (Measurable.inv (Measurable.pow_const ?_ 202))
    exact ((measurable_const.sub measurable_time_fst).add measurable_const).pow_const _
  exact measurable_ofSymm (MeasM.smul hc (measM_siteDisplace (measM_pairNoise S measurable_time_fst (measM_resAt S z)
    (measM_resAt_conj S z) ι) _))

end QD.Lib.M8Stretch
