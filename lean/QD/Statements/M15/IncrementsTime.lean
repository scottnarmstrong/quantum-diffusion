module

public import QD.Defs.M15.Upsilon
public import QD.Defs.Model.Conductance
public import UnboundedSpectral.Defs.Calculus

/-!
# Lemma 20.4 (Spatial tails at a prescribed time): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace QD.IncrementsTime

/-- **Lemma 20.4** (standing text §20.1; proof Lemma 20.4).

Quantifier order: the law, the margin and the profile
bounds (on which the constants may depend ), `k`; `∃ M₀`, `∀ M ≥ M₀`, `∃ C`; then the probability space, the filter `F`
(within the fixed bounds), `u`, `x₀`, `R`. **Reading:** `∀F` could be placed first; the paper lets the constants depend only on
"the fixed margins and profile bounds", so the filter is quantified after `C` with these bounds fixed before.

Clause map (paper clause; Lean form; difference and reason):

* "Assume (C1)–(C3) and (H)": `IsAdmissibleLaw μc cstar Rdep`; `IsProbabilityMeasure P`, `P.map c = μc`,
  `IsConditionalHamiltonian M P c H`; `E` is the integral against `P` (annealed, since stationarity is used, §20); functions of
  `H(ω)` through a Borel calculus `Φf ω`, for `P`-a.e. `ω` (every such family).
* "Let `F` have the fixed bulk margin": `F = filterFn χ E δ` with `0 < δ ≤ 1` (§20.1), `χ` real smooth with
  `tsupport χ ⊆ [-Lb, Lb]`, `|χ^{(i)}| ≤ Kp` for `i ≤ k + 4` (the profile bounds), and `IsAdmissibleCenter margin χ E δ`
  (`E + δ supp χ`, enlarged by the margin, in `(-2,2)`).
* "`u ∈ ℝ` and `T_u = max(|u|, δ^{-1})`": `Tu = max |u| δ⁻¹`.
* "For every integer `k ≥ 0`, all sufficiently large `M`, every site `x₀` and `R ≥ 1`": as above.
* (20.6) "`E M^{-1} ∑_{|x-x₀|>4R} ‖(e^{-iuH}F(H))_{xx₀}‖²_HS ≤ Cδ min{1, √T_u (√T_u/R)^{2k}}`": with `e^{-iuH} =
  evol (Φf ω) u`, blocks `siteBlock`, `hsNorm`, the summand `0` for `|x - x₀| ≤ 4R`. **Added conclusions:** a.e. summability and
  integrability.
* "For `|u| ≤ δ^{-1}`, the operator `(e^{-iuH} - e^{-iuE} Id)F(H)` has norm at most `C|u|δ`": a.e. in `ω`, `‖(evol u -
  e^{-iuE}·1) ∘ F(H)‖ ≤ C|u|δ`; "and satisfies (20.6) with the additional factor `(uδ)²`": the same tail sum for
  this operator, with Added: summability/integrability, bounded by `C δ min{…} (uδ)²`.

Not vacuous: the hypotheses are satisfiable (admissible laws exist; `χ = 0` is allowed and nonzero bumps as well).

Uses: Lemma 20.5 (`‖Φ‖ ≤ Cι_u` and the tail with `ι_u²`), the summed moment bound after the
lemma (§20.1), and the proof of Proposition 20.1.

Words of the paper's proof: Plancherel average over a time window (20.7) by (20.5);
stationarity and `‖Φ₁ΦΦ₂‖_av ≤ b₁b₂‖Φ‖_av` (20.8); distance cutoffs `Φ_{≤R}` bounded by `(2π)^{-3}‖ζ̂‖_{L¹}`;
splitting `e^{-iuH}F(H) = Φ₁Φ₂` at an intermediate time; for `|u| ≤ δ^{-1}`, (20.5) for modulated profiles. -/
def Stmt : Prop :=
  ∀ (μc : Measure Cond) (cstar : ℝ) (Rdep : ℕ), IsAdmissibleLaw μc cstar Rdep →
  ∀ margin Lb Kp : ℝ, 0 < margin →
  ∀ k : ℕ,
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ C : ℝ,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (c : Ω → Cond) (H : Ω → Mat M),
    IsProbabilityMeasure P → P.map c = μc → IsConditionalHamiltonian M P c H →
  ∀ Φf : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M,
    (∀ᵐ w ∂P, UnboundedSpectral.IsBorelCalculus (hamOp (H w)).closure (Φf w)) →
  ∀ (χ : ℝ → ℝ) (E δ : ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Set.Icc (-Lb) Lb →
    (∀ i ≤ k + 4, ∀ θ, |iteratedDeriv i χ θ| ≤ Kp) → 0 < δ → δ ≤ 1 → IsAdmissibleCenter margin χ E δ →
  ∀ (u : ℝ) (x₀ : Site) (R : ℝ), 1 ≤ R →
    let Tu : ℝ := max |u| δ⁻¹
    let mn : ℝ := min 1 (Real.sqrt Tu * (Real.sqrt Tu / R) ^ (2 * k))
    let tail : (Hil M →L[ℂ] Hil M) → Site → ℝ := fun T x =>
      if 4 * R < Site.norm (x - x₀) then hsNorm (siteBlock M T x x₀) ^ 2 else 0
    let T₁ : Ω → Hil M →L[ℂ] Hil M := fun w => evol (Φf w) u ∘L Φf w (filterFn χ E δ)
    let T₂ : Ω → Hil M →L[ℂ] Hil M := fun w =>
      (evol (Φf w) u - Complex.exp (-(Complex.I * (u : ℂ) * (E : ℂ))) • ContinuousLinearMap.id ℂ (Hil M)) ∘L
        Φf w (filterFn χ E δ)
    ((∀ᵐ w ∂P, Summable (tail (T₁ w))) ∧ Integrable (fun w => (M : ℝ)⁻¹ * ∑' x, tail (T₁ w) x) P ∧
      ∫ w, (M : ℝ)⁻¹ * ∑' x, tail (T₁ w) x ∂P ≤ C * δ * mn) ∧
    (|u| ≤ δ⁻¹ →
      (∀ᵐ w ∂P, ‖T₂ w‖ ≤ C * |u| * δ) ∧
      (∀ᵐ w ∂P, Summable (tail (T₂ w))) ∧ Integrable (fun w => (M : ℝ)⁻¹ * ∑' x, tail (T₂ w) x) P ∧
      ∫ w, (M : ℝ)⁻¹ * ∑' x, tail (T₂ w) x ∂P ≤ C * δ * mn * (u * δ) ^ 2)

end QD.IncrementsTime
