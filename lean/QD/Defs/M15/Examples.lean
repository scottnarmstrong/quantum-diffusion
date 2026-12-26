module

public import QD.Defs.M15.Upsilon
public import QD.Defs.Observables.Examples

/-!
# Examples for the definitions of `QD.Defs.M15` (§20)

With calculus of the zero operator, `Φ₀ f = f(0) · id` (`QD.ObservablesExamples.zeroCalc`):
* `phaseMultiplier M 0 r = id` (`𝗆_q` at `q = 0`);
* `Υ_0(t) = δ^{-1} |χ(-E/δ)|² · id` for `χ₁ = χ₂ = χ`;
* `U_λ = f(-λ/δ') χ(-E/δ) ψ` and `W_λ = χ((λ - E)/δ) f(-λ/δ') ψ`.
Also: a window `E + δ supp χ ± margin ⊂ (-2, 2)` for every `χ` supported in `[-1, 1]`; `f̂(0) = ∫ f`; `dλ/(δ'∫f²) = dλ` when
`δ' ∫ f² = 1`; `‖0‖²_av = 0` (weak); the cutoff with `ζ ≡ 1` keeps the entries.
-/

@[expose] public section

open MeasureTheory Complex
open scoped InnerProductSpace

namespace QD.M15Examples

open QD.ObservablesExamples

/-- The character at `q = 0` is the identity. -/
example (M : ℕ) (r : ℝ) (v : Hil M) : phaseMultiplier M 0 r v = v := by
  have h : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Site,
      ‖(fun u => cexp (I * (inner ℝ (0 : R3) (r⁻¹ • Site.toE u) : ℂ))) x‖ ≤ C :=
    ⟨1, zero_le_one, fun _ => by simp⟩
  rw [phaseMultiplier, siteMultiplier, dite_eq_left_of_eq_true (eq_true h)]
  ext a
  simp [siteMulLin]

/-- For the zero operator, `Υ_0(t) = δ^{-1} |χ(-E/δ)|² · id`. -/
example (M : ℕ) (χ : ℝ → ℝ) (E δ r t : ℝ) (v : Hil M) :
    upsilonOp (zeroCalc M) χ χ E δ r 0 t v = ((δ : ℂ)⁻¹ * ((χ ((0 - E) / δ)) ^ 2 : ℝ)) • v := by
  have h1 : ∀ w : Hil M, phaseMultiplier M 0 r w = w := by
    intro w
    have h : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Site,
        ‖(fun u => cexp (I * (inner ℝ (0 : R3) (r⁻¹ • Site.toE u) : ℂ))) x‖ ≤ C :=
      ⟨1, zero_le_one, fun _ => by simp⟩
    rw [phaseMultiplier, siteMultiplier, dite_eq_left_of_eq_true (eq_true h)]
    ext a
    simp [siteMulLin]
  have hadj : ContinuousLinearMap.adjoint (zeroCalc M (filterFn χ E δ)) = zeroCalc M (filterFn χ E δ) := by
    rw [zeroCalc, map_smulₛₗ ContinuousLinearMap.adjoint, ContinuousLinearMap.adjoint_id, filterFn,
      Complex.conj_ofReal]
  rw [upsilonOp, hadj]
  simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply, Function.comp_apply, h1,
    evol, zeroCalc, ContinuousLinearMap.id_apply, filterFn, smul_smul]
  congr 1
  push_cast
  simp only [mul_zero, neg_zero, Complex.exp_zero, one_mul]
  ring

/-- Every profile supported in `[-1, 1]` is admissible at `E = 0`, `δ = 1/2`, with margin `1/2`. -/
example (χ : ℝ → ℝ) (hχ : tsupport χ ⊆ Set.Icc (-1) 1) : IsAdmissibleCenter (1 / 2) χ 0 (1 / 2) := by
  intro θ hθ u hu
  obtain ⟨h1, h2⟩ := hχ hθ
  rw [abs_le] at hu
  constructor <;> linarith [hu.1, hu.2]

/-- `ŵ(0) = ∫ w`. -/
example (w : ℝ → ℂ) : fourierR w 0 = ∫ θ, w θ := by
  simp [fourierR]

example (M : ℕ) (χ f : ℝ → ℝ) (E δ δ' r t : ℝ) (ψ : Hil M) (s : ℝ) :
    freezeU (zeroCalc M) χ f E δ δ' r t ψ s = (f ((0 - s) / δ') * χ ((0 - E) / δ)) • ψ := by
  simp [freezeU, evol, zeroCalc, filterFn, smul_smul]

example (M : ℕ) (χ f : ℝ → ℝ) (E δ δ' r t : ℝ) (ψ : Hil M) (s : ℝ) :
    freezeW (zeroCalc M) χ f E δ δ' r t ψ s = χ ((s - E) / δ) • f ((0 - s) / δ') • ψ := by
  simp [freezeW, evol, zeroCalc, filterFn]
  rfl

example (δ' : ℝ) (f : ℝ → ℝ) (h : δ' * ∫ θ, f θ ^ 2 = 1) : freezeMeasure δ' f = volume := by
  simp [freezeMeasure, h]

/-- Weak: the averaged norm of the zero operator. -/
example (M : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) : avNormSq (M := M) P (fun _ => 0) = 0 := by
  simp [avNormSq, siteBlock, hsNorm]

/-- The cutoff with `ζ ≡ 1` keeps the entries `⟨e_a, T e_b⟩`. -/
example (M : ℕ) (R : ℝ) (T : Hil M →L[ℂ] Hil M) (a b : Site × Fin M) :
    distanceCutoffEntry (fun _ => 1) R T a b = ⟪basisVec a.1 a.2, T (basisVec b.1 b.2)⟫_ℂ := by
  simp [distanceCutoffEntry]

end QD.M15Examples
