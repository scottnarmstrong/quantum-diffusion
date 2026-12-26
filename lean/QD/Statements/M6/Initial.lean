module

public import QD.Defs.M6.Initial
public import QD.Defs.M2.Directions

/-!
# Proposition 10.3 (Initial estimate at the length `M^b`): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.Initial

/-- **Proposition 10.3** (proofs proof of Lemma 10.11).

Setting as in `QD.Short.Stmt` (conductances with (C3), the cube `Λ` of side `n`, `S = walkMatrix c Λ`, `H_s = hermitianBM S W s`,
`I = [a, b']`, the multiple `A` of `n`; `Branch` is the upper solution at `z = E + iη`, `η > 0`, or the positive branch at `E`,
`η = 0`; `G = QD.shiftedResolvent`, `X⁺ = 𝒳(G, G^*)`, `X⁺⁺ = 𝒳(G, G)`, `K⁺ = K_s(z, z̄) = walkKernel S s m m̄`, `K⁺⁺ = walkKernel S s m m`,
`f_h = QD.M6.sqProfile`). The two paragraphs of the proposition are two conjuncts.

**First paragraph.** "The event in Proposition 10.1 on which (10.2) holds can be chosen so that, simultaneously in the same
range of times, `‖H^Λ_s‖ ≤ C`, `(X⁺_s)_{xy} ≤ C f_h(x,y)`, `|(X⁺⁺_s - K⁺⁺_s)_{xy}| ≤ C_q M^{-0.50} f_h(x,y)` ((10.4)).
The displacement errors are at most `M^{-0.47}` and at `η = 0` the relative error is at most `M^{-0.49}`": one event of probability at
least `1 - (n+M)^{-D}` on which, at every time of the range of Proposition 10.1, the solution exists and every solution satisfies (10.2)
and these bounds. `C` (written `C₂`) depends only on `I, c_*, A` (and `C_pr`), before `b, q` ("C" versus "`C_q`"); `f_h` of the
prescribed order `q`. `(X⁺)_{xy}` is real (`M⁻¹‖G_{xy}‖²_HS`), compared through its real part, as in `QD.M6.StoppingBounds`. The
displacement errors are `QD.displacementError (1-s) η i X⁺ K⁺` for the three directions `i`. At `η = 0` the relative error is
`QD.relError S (1-s) T⁰ X⁺` on the singleton grid with `T⁰ = QD.realT`; added (rule 3, as in `QD.M6.StoppingBounds`; the paper proves
it at §10.2 "At `η = 0` the relative error is also defined throughout"): the transfer is defined, `1 + τX⁺(1 - S)` invertible.

**Second paragraph.** "Suppose that `b > 10³/ν₀`, `L₀ = M^b`, `n ≥ L₀^{90}` and `log(n+1) ≤ M^{0.95}`. Take `C_emp` sufficiently large
and `q ≥ max(4, q₀)`. Prescribe one upper parameter with `η = 0` or `n^{-2} ≤ η ≤ L₀^{-10}`, together with its adjoint and repetition.
For sufficiently large `M`, outside an event of probability at most `(n+M)^{-D}`, the initial estimate of Definition 10.2 holds
on the singleton grid at `L₀` with error `CM^{-0.49}`. The bounds in (i) hold with a fixed constant in place of `R`, the excesses in (ii)
vanish and the displacement errors are at most `M^{-0.47}`":
* constants, in the order of the structural parameters: `C_pr` (L0), `0 < ν₀ ≤ 10^{-16}` (item 1; the literal restriction of Definition
  10.2), `b`
  with `b > 10³/ν₀`, then `C_emp` "sufficiently large": `∃ C_emp⁰, ∀ C_emp ≥ C_emp⁰` (item 3; a function of the earlier items — the
  proof, proof of Proposition 10.3, chooses it from the diagonal bounds "independent of the order and the power `b`", so it could even
  precede `ν₀, b`),
  then the order `q₀ ≥ 4` (item 8, Definition 10.2);
  the error constant `C` (`C_err`) and the fixed constant of (i) (`C_fix`) after `b, q₀`; `M₀` after `D`. The internal order `q` of the
  proof is not a parameter of the conclusion.
* "one upper parameter … with its adjoint and repetition": `η > 0`: `M6.IsInitialParams L₀ n [z]` (`n^{-2} ≤ Im z ≤ L₀^{-10}`), conclusion
  `M6.InitialEstimateUpper … L₀ (C_err M^{-0.49}) (singletonGrid Λ) [z] H_{s_J}`; `η = 0`: an energy `E`, `M6.InitialEstimateReal`.
  The real parts lie in `I`. `s_J = timeOf L₀ = 1 - L₀^{-2}`.
* Added: `M6.IsInitialSetup ν₀ L₀ n M` (proved at the proof of Proposition 10.3, "`max(M, log(n+M)) ≤ M^{bν₀} = R`"; Definition 10.2 is
  formulated under it
  and every user, §12, needs it).
* "(i) with a fixed constant in place of `R`, the excesses in (ii) vanish and the displacement errors are at most `M^{-0.47}`": for every
  solution `g` at `s_J` (unique, Proposition 5.1): `QD.CrudeBoundsCore C_pr q₀ L₀ C_fix H G`, `QD.ExcessesAtMost C_emp 0 Q G g` on every
  box
  `Q ⊆ Λ` with sides at least `L₀`, `QD.displacementError (tauOf L₀) η i X⁺ K⁺ ≤ M^{-0.47}`.

Satisfiable and not vacuous: as Proposition 10.1.

Uses: Proposition 12.4, `M7bEveryJ0Claim`, Proposition 5.9, Lemma 14.21 (§14.3), Proposition 13.3 (§13.2),
Lemma 15.5: the second paragraph in this form; the first paragraph (pointwise `X⁺ ≤ Cf`, `‖H‖ ≤ C`) at the proof of Lemma 10.11 and
by `M7bEveryJ0Claim`.

Words of the paper's proof: the stopping-time argument of Proposition 10.1 ((10.23), (10.24), (10.32) and the real chain,
interpolation (6.14) for the displacement errors); `J = L₀`, `J/2 ≤ h(s_J) ≤ J`; Proposition 10.1 with power `b + 1`; (10.3) at a
fixed order for `C_emp`; monotonicity of the profile in length and order; Schur's test for `X⁺⁺`; confidence exponent `D + 2`. -/
def Stmt : Prop :=
  (∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ A : ℝ, 0 < A →
  ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
  ∃ C₂ : ℝ, 0 < C₂ ∧
  ∀ b : ℝ, 0 < b → ∀ q : ℝ, 1 ≤ q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ D : ℝ, 0 < D → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ E : ℝ, a ≤ E → E ≤ b' → ∀ η : ℝ, (η = 0 ∨ ((n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ 1)) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun s ω => hermitianBM S W s ω
    let Branch : ℝ≥0 → Ω → (Λ → ℂ) → Prop := fun s ω g =>
      if 0 < η then IsUpperSolution (H s ω) S s z g else IsPositiveBranch (H s ω) S s E g
    let InRange : ℝ≥0 → Prop := fun s =>
      (s : ℝ) ≤ 1 ∧ (η = 0 → (s : ℝ) < 1) ∧ heightLength (1 - s) η ≤ min ((M : ℝ) ^ b) (A * n)
    let Bounds : ℝ≥0 → Ω → (Λ → ℂ) → Prop := fun s ω g =>
      let G := shiftedResolvent (H s ω) S s z g
      let h := heightLength (1 - s) η
      (∀ x y, matOpNorm (block G x y) ≤ Cq * profile Cpr q h x.1 y.1) ∧
      (∀ x, ‖g x - m‖ ≤ Cq * (M : ℝ) ^ (-0.5 : ℝ)) ∧
      distFromWalk S (cellAverage (M6.singletonGrid Λ)) s z (conj z) m (conj m) g (fun x => conj (g x)) (twoRes G Gᴴ) ≤
        ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ)) ∧
      matOpNorm (H s ω) ≤ C₂ ∧
      (∀ x y, (twoRes G Gᴴ x y).re ≤ C₂ * M6.sqProfile Cpr q h x.1 y.1) ∧
      (∀ x y, ‖(twoRes G G - walkKernel S s m m) x y‖ ≤ Cq * (M : ℝ) ^ (-0.5 : ℝ) * M6.sqProfile Cpr q h x.1 y.1) ∧
      (∀ i : Fin 3, displacementError (1 - s) η i (twoRes G Gᴴ) (walkKernel S s m (conj m)) ≤ (M : ℝ) ^ (-0.47 : ℝ)) ∧
      (η = 0 → IsUnit (1 + ((1 - s : ℝ) : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) ∧
        relError S (1 - s) (realT (cellAverage (M6.singletonGrid Λ)) s E g) (twoRes G Gᴴ) ≤
          ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ)))
    P {ω | ¬ ∀ s : ℝ≥0, InRange s → (∃ g, Branch s ω g) ∧ ∀ g, Branch s ω g → Bounds s ω g} ≤
      ENNReal.ofReal (((n : ℝ) + M) ^ (-D))) ∧
  ∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) → ∀ b : ℝ, 10 ^ (3 : ℕ) / ν₀ < b →
  ∃ Cemp₀ : ℝ, ∀ Cemp : ℝ, Cemp₀ ≤ Cemp →
  ∀ q₀ : ℝ, 4 ≤ q₀ →
  ∃ Cerr Cfix : ℝ, 0 < Cerr ∧ 0 < Cfix ∧ ∀ D : ℝ, 0 < D → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ n : ℕ, ((M : ℝ) ^ b) ^ (90 : ℝ) ≤ n → Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ sJ : ℝ≥0, (sJ : ℝ) = timeOf ((M : ℝ) ^ b) →
    let L₀ : ℝ := (M : ℝ) ^ b
    let S := walkMatrix c Λ
    let H : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => hermitianBM S W sJ ω
    let err : ℝ := Cerr * (M : ℝ) ^ (-0.49 : ℝ)
    (∀ z : ℂ, M6.IsInitialParams L₀ n [z] → z.re ∈ Set.Icc a b' →
      P {ω | ¬ (M6.IsInitialSetup ν₀ L₀ n M ∧ M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ L₀ err (M6.singletonGrid Λ) [z] (H ω) ∧
          ∀ g : Λ → ℂ, IsUpperSolution (H ω) S sJ z g →
            CrudeBoundsCore Cpr q₀ L₀ Cfix (H ω) (shiftedResolvent (H ω) S sJ z g) ∧
            (∀ Q ⊆ Λ, IsBoxWithSidesAtLeast L₀ Q → ExcessesAtMost Cemp 0 Q (shiftedResolvent (H ω) S sJ z g) g) ∧
            ∀ i : Fin 3, displacementError (tauOf L₀) z.im i
                (twoRes (shiftedResolvent (H ω) S sJ z g) (shiftedResolvent (H ω) S sJ z g)ᴴ)
                (walkKernel S sJ (scStieltjes z) (conj (scStieltjes z))) ≤ (M : ℝ) ^ (-0.47 : ℝ))} ≤
        ENNReal.ofReal (((n : ℝ) + M) ^ (-D))) ∧
    ∀ E : ℝ, E ∈ Set.Icc a b' →
      P {ω | ¬ (M6.IsInitialSetup ν₀ L₀ n M ∧ M6.InitialEstimateReal S Cpr ν₀ Cemp q₀ L₀ err (M6.singletonGrid Λ) E (H ω) ∧
          ∀ g : Λ → ℂ, IsPositiveBranch (H ω) S sJ E g →
            CrudeBoundsCore Cpr q₀ L₀ Cfix (H ω) (shiftedResolvent (H ω) S sJ E g) ∧
            (∀ Q ⊆ Λ, IsBoxWithSidesAtLeast L₀ Q → ExcessesAtMost Cemp 0 Q (shiftedResolvent (H ω) S sJ E g) g) ∧
            ∀ i : Fin 3, displacementError (tauOf L₀) 0 i
                (twoRes (shiftedResolvent (H ω) S sJ E g) (shiftedResolvent (H ω) S sJ E g)ᴴ)
                (walkKernel S sJ (mscBoundary E) (conj (mscBoundary E))) ≤ (M : ℝ) ^ (-0.47 : ℝ))} ≤
        ENNReal.ofReal (((n : ℝ) + M) ^ (-D))

end QD.Initial
