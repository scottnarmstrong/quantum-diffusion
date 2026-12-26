module

public import QD.Defs.M14.Exterior
public import QD.Defs.M5.Linear
public import QD.Defs.M10.Coupling
public import QD.Defs.M9.Parameters
public import QD.Defs.M2.Directions

/-!
# Lemma 19.6 (Exterior count): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal

namespace QD.M14Exterior

/-- **Lemma 19.6** (setting §19.2, proof of Lemma 19.7; proof Lemma 19.6).

"For every sufficiently small `ν_e > 0`, with the probability just specified, for every nonempty `𝒜 ⊂ ∂⁺𝖢`,
`#{i : λ_i((Im G^e)_{𝒜𝒜}) ≥ J^{-ν_e}} ≥ (|𝒜| - 1/8)M`, `‖G^e_{∂⁺𝖢 ∂⁺𝖢}‖ ≤ J^{3ν_e}`."

Clause map (paper clause; Lean form; difference and reason):

* The setting of Proposition 19.4 (`QD.Shellbounds.Stmt`): `c_*`; `I'' = [a'', b'']` ("We use the induction on `I''`")
  first, then the prefix of Theorem 3.3 restricted to the items used (as in `QD.Shellbounds.Stmt`), `l`, and
  `I' = [a', b'] ⊂ int I''`.
* "For every sufficiently small `ν_e > 0`": `∃ νe₀ > 0, ∀ ν_e ∈ (0, νe₀]`, before the confidence.
* "the probability just specified" (§19.2): "For every `D' > 0` and every fixed `M ≥ M₀(D')`, each estimate fails with
  probability at most `CJ^{-D'}` for each prescribed energy … with `C` depending on `D'` and the degree. The bounds are uniform in
  `j`": `∀ D' > 0, ∃ M₀ C, ∀ M ≥ M₀` (`C` depends on `D'` and the degree, not on `M`: and
  Proposition 19.4 sums `CL^{2000}` mesh energies uniformly in `M`), then the field, the Brownian family, `j ≥ 1` (Step 1: "For `j ≥ 1`"), one energy `E ∈ I'`,
  one centre `x₀`; `P{failure} ≤ C J^{-D'}`.
* (C3) for a deterministic field and (H): the cube processes `hermitianBM (walkMatrix c Λ') W` of a Brownian family
  (the coupling of (H)).
* `Λ'` "the coupled subcube of side `⌈J^{80}⌉` centered within one site of `x₀`" (`IsCubeCenteredNear`); `z_* = scalarShift J E`;
  `G^e` the inverse after deleting the orbitals of `𝖢` from `H^{Λ'}_{s_J}`, keeping the remaining entries (`deletedResolvent`, as
  documented in `QD.Defs.M14.Exterior`), extended by zero to `ℤ³ × Fin M` to read its blocks (`matCompress`).
* "`#{i : λ_i(…) ≥ J^{-ν_e}} ≥ (|𝒜| - 1/8)M`": `eigCountAtLeast` of the Hermitian compression `(Im G^e)_{𝒜𝒜}`, for every nonempty
  `𝒜 ⊆ ∂⁺𝖢 = shellSet x₀ (l+1)`; the norm bound with `matOpNorm`.

Not vacuous: Brownian families exist; the event is a nontrivial condition on the matrix.

Uses: Lemma 19.7, Lemma 19.8, Lemma 19.9, Proposition 19.4.

Words of the paper's proof: Step 1 Proposition 14.1 with `k_out`, `k_*`, `ν_*`; Step 2 paths, thickened cubes, the set `Ω` and the
minors (Lemma 9.7, Proposition 9.1, Proposition 9.4, Proposition 9.3, `M5MatchingClaim`); outward rays (x.outward-rays); the Gaussian ball
estimate (x.gauss-ball, (19.3)); the norm by removing one or two directions. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a'' b'' : ℝ, -2 < a'' → a'' < b'' → b'' < 2 →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∀ l : ℕ,
  ∀ a' b' : ℝ, a'' < a' → a' ≤ b' → b' < b'' →
  ∃ νe₀ : ℝ, 0 < νe₀ ∧ ∀ νe : ℝ, 0 < νe → νe ≤ νe₀ →
  ∀ D' : ℝ, 0 < D' → ∃ (M₀ : ℕ) (C : ℝ), ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ j : ℕ, 1 ≤ j → ∀ E ∈ Set.Icc a' b', ∀ x₀ : Site,
    let J := lengthJ M p.B j
  ∀ Λ' : Finset Site, IsCubeCenteredNear x₀ ⌈J ^ (80 : ℝ)⌉₊ Λ' →
    let H' : Ω → Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ := fun ω =>
      hermitianBM (walkMatrix c Λ') W (timeOf J).toNNReal ω
    let 𝓑 : Finset (Λ' × Fin M) := orbitalsOf M (Λ'.attach.filter fun x => x.1 ∈ shellBall x₀ l)
    let Ge : Ω → Mat M := fun ω a b => ∑ a' : (𝓑ᶜ : Finset (Λ' × Fin M)), ∑ b' : (𝓑ᶜ : Finset (Λ' × Fin M)),
      if a'.1.1.1 = a.1 ∧ a'.1.2 = a.2 ∧ b'.1.1.1 = b.1 ∧ b'.1.2 = b.2 then
        deletedResolvent (H' ω) (scalarShift J E) 𝓑 a' b' else 0
    P {ω | ¬ ((∀ 𝒜 : Finset Site, 𝒜 ⊆ shellSet x₀ (l + 1) → 𝒜.Nonempty →
          ((𝒜.card : ℝ) - 1 / 8) * M ≤ eigCountAtLeast (matImPart (matCompress (Ge ω) 𝒜 𝒜)) (J ^ (-νe))) ∧
        matOpNorm (matCompress (Ge ω) (shellSet x₀ (l + 1)) (shellSet x₀ (l + 1))) ≤ J ^ (3 * νe))} ≤
      ENNReal.ofReal (C * J ^ (-D'))

end QD.M14Exterior
