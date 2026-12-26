module

public import QD.Defs.M6.Stopping
public import QD.Defs.M2.Directions
public import QD.Defs.M2.ItoIntegral
public import QD.Defs.M1.Walk

/-!
# Lemma 10.6 (the repeated parameter and the forcing): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder

namespace QD.M6Repeated

/-- **Lemma 10.6** (proof §10.4).

Setting of §10 "up to the stopping time" (§10.2; `QD/Defs/M6/Stopping.lean`): conductances `cd` with (C3), the cube `Λ`
of side `n` with `log(n+1) ≤ M^{0.95}`, `S = walkMatrix cd Λ`, `E ∈ I = [a, b']`, `η = 0` or `n^{-2} ≤ η ≤ 1`, `z = E + iη`,
`m = msc(z)` (`QD.scStieltjes`, resp. `QD.mscBoundary E` at `η = 0`), the range `h(s) = heightLength (1 - s) η ≤ min(M^b, An)` of
Proposition 10.1 (`s < 1` at `η = 0`). The constants: `C_pr ≥ C_pr⁰` (walk estimate), the stopping constants `C_H > 0`,
`C_pos, C_mom > 4`,
`C_op > 16`, the working order `q ≥ 10003`; every admissible value is allowed (the paper's choice is one of them).

**Path form.** "Up to the stopping time" along the Brownian path `H_s = hermitianBM S W s` (`QD.IsBrownianFamily`): for any
process `gp` of trace fields, `Live s ω` says that at every `u ≤ s` the time `u` is in the range, `gp u ω` is the upper solution
(resp. the positive branch) with `H_u`, and `QD.M6.StoppingBounds` hold; since the solution is unique (Proposition 5.1), `gp` is then
the solution of the paper on `[0, s]`, and `G_s = shiftedResolvent H_s S s z (gp s)`. "Outside an event of probability at most `ε`"
is `P {ω | ¬ ∀ s, Live s ω → …} ≤ ε` (outer measure).

The exceptional probability "`(n+M)^{C_q}exp(-cM^{0.96})`" of the comparisons (§10.4) with `C_q, c` after all the choices.

Clause map (paper clause; Lean form; difference and reason):

* "Outside an event of probability at most `(n+M)^{C_q}exp(-cM^{0.96})`, up to the stopping time, `|(X⁺⁺_s - K⁺⁺_s)_{xy}| ≤
  C_q M^{-0.52}(1 + log M) f_h(x,y)`" ((10.24)): `X⁺⁺_s = 𝒳(G_s, G_s)`, `K⁺⁺_s = walkKernel S s m m`, `f_h` at `h = h(s)`.
* "On the same event, for both choices of the second resolvent and every two times `s_a ≤ s` up to the stopping time,
  `|(X_s - X_{s_a} - ∫_{s_a}^s X_uSX_u du)_{xy}| ≤ C_q M^{-0.52}(1 + log M) f_h(x,y)`" ((10.25)): `X_u = 𝒳(G_u, G_u)` or
  `𝒳(G_u, G_u^*)`; the integral of each entry is `QD.timeIntegral`; added (rule 3) its integrability on `[s_a, s]`, so the integral is
  not Lean's junk `0`. `h = h(s)` (the later time).

Satisfiable and not vacuous: the bounds are nontrivial; the stopping bounds hold at `s = 0`.

Uses: Lemma 10.11 ((10.25), "On the event of Lemma 10.6"), Proposition 10.1 and Proposition 10.3 ((10.24) improves the
stopping bound on `X⁺⁺`; (10.25) in the entrywise improvement of `X⁺`).

Words of the paper's proof: (10.22) on each entry of the martingale of (10.16) on each doubling interval; (10.20);
`Ξ_s = Id - sm²S`, `d(Ξ_sZΞ_s)`, the linear terms cancel; convolution with the kernels of `Ξ_s⁻¹`. -/
def Stmt : Prop :=
  ∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ A : ℝ, 0 < A →
  ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
  ∀ CH Cpos Cmom Cop : ℝ, 0 < CH → 4 < Cpos → 4 < Cmom → 16 < Cop → ∀ q : ℝ, 10003 ≤ q → ∀ b : ℝ, 0 < b →
  ∃ Cq c : ℝ, 0 < Cq ∧ 0 < c ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
  ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
  ∀ E : ℝ, a ≤ E → E ≤ b' → ∀ η : ℝ, (η = 0 ∨ ((n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ 1)) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ gp : ℝ≥0 → Ω → Λ → ℂ,
    let S := walkMatrix cd Λ
    let z : ℂ := ⟨E, η⟩
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun s ω => hermitianBM S W s ω
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun s ω => shiftedResolvent (H s ω) S s z (gp s ω)
    let h : ℝ≥0 → ℝ := fun s => heightLength (1 - s) η
    let Live : ℝ≥0 → Ω → Prop := fun s ω => ∀ u : ℝ≥0, u ≤ s →
      (u : ℝ) ≤ 1 ∧ (η = 0 → (u : ℝ) < 1) ∧ h u ≤ min ((M : ℝ) ^ b) (A * n) ∧
      (if 0 < η then IsUpperSolution (H u ω) S u z (gp u ω) else IsPositiveBranch (H u ω) S u E (gp u ω)) ∧
      M6.StoppingBounds S Cpr q CH Cpos Cmom Cop u η z m (H u ω) (gp u ω)
    let f : ℝ≥0 → Λ → Λ → ℝ := fun s x y => M6.sqProfile Cpr q (h s) x.1 y.1
    let X : Bool → ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun cj u ω => if cj then twoRes (G u ω) (G u ω)ᴴ else twoRes (G u ω) (G u ω)
    P {ω | ¬ ∀ s : ℝ≥0, Live s ω →
        (∀ x y, ‖(twoRes (G s ω) (G s ω) - walkKernel S s m m) x y‖ ≤
          Cq * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) * f s x y) ∧
        ∀ sa : ℝ≥0, sa ≤ s → ∀ cj : Bool, ∀ x y,
          IntervalIntegrable (fun u : ℝ => (X cj u.toNNReal ω * cplx S * X cj u.toNNReal ω) x y) volume sa s ∧
          ‖(X cj s ω - X cj sa ω) x y - timeIntegral (fun u => (X cj u ω * cplx S * X cj u ω) x y) sa s‖ ≤
            Cq * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) * f s x y} ≤
      ENNReal.ofReal (((n : ℝ) + M) ^ Cq * Real.exp (-(c * (M : ℝ) ^ (0.96 : ℝ))))

end QD.M6Repeated
