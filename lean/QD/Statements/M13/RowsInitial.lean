module

public import QD.Defs.M13.RowsEvent
public import QD.Defs.M13.Level

/-!
# Lemma 18.3 (Comparison of blocks): the exact statement
-/

@[expose] public section

open scoped Matrix NNReal

namespace QD.RowsInitial

/-- **Lemma 18.3** (setting §18.1 ).

"On this event, for each listed upper parameter `z`, at all times reached from `s_J`,
`max_{x,y} ‖(G_s(z) - G_{s_J}(E))_{xy}‖ ≤ C J^{-1/4}`. At `s = s_J` the bound is `J^{-7}`. At this time the positive branch exists
and the same bound holds for every real parameter within `J^{-10}` of `E`."

Clause map (paper clause; Lean form; difference and reason):

* Standing (§18): `c_*`, the compact `I₀ = [a₀, b₀]`; the structural parameters as the prefix of Theorem 3.3 restricted
  to the items used, in its order (`∃ ν₀max γ₂max > 0`, `∃ Cemp₀ qStar₀ m₀`, `∀ p : M9.Params` admissible with the
  conditions of Theorem 3.3, `∀ C_emp ≥ Cemp₀ …`); a bulk interval `I = [a, b]` inside `I₀`.
* "On this event" (x.rows-event, §18.1): the event is the Defs predicate `QD.M13.RowsEvent` :
  for the constants `κ` of the cited statements (`κ.C_emp = C_emp`, `κ.q_* = q_*`, `κ.q₀ = q₀` of `p`, `C_pr ≥ 1`) and the precision
  `μ`, (G1)–(G5) at each prescribed datum, the initial estimate, and the events of Proposition 11.1, Proposition 11.6, Proposition
  11.7. The
  lemma is deterministic: every path `s ↦ H_s` of Hermitian matrices of range one satisfying the event (the Brownian path
  `QD.hermitianBM` is one). Its constants: `∃ C, μ₁ > 0, M₀` after `κ` ("the errors tending to zero as `M` increases", §18.1;
  the precision `μ ≤ μ₁`), then `∀ M ≥ M₀`, the field (C3), the level `j` and `r` with `J^{200} ≤ r < J^{200B}` (`IsLevelOf`), the cube
  `Λ` of side `n = ⌈r⁴⌉` with any grid `𝒢`, `E ∈ I`, the prescribed family `𝓛` of entries (`QD.M13.IsRowsEntry`; it contains the
  real reference `(E, 0, [E])` "Each list contains the real reference `E`") and the comparison times `T_a`.
* "for each listed upper parameter `z`, at all times reached from `s_J`": every entry with `η > 0`, `z ∈ U`, `s_J ≤ s ≤ s_fin`, and
  every stability branch `g` at `(s, z)` (the event asserts that one exists); `G_s(z) = shiftedResolvent (H_s) S s z g`.
* "`G_{s_J}(E)`": at every positive branch at `(s_J, E)`; "At this time the positive branch exists": **Added conclusion**
  `∃ g_E`.
* The two bounds: block operator norms (`matOpNorm ∘ block`) `≤ C J^{-1/4}`, and `≤ J^{-7}` at `s = s_J`.
* "the same bound holds for every real parameter within `J^{-10}` of `E`": for `|E' - E| ≤ J^{-10}` a positive branch at `(s_J, E')`
  exists and every one gives blocks within `J^{-7}`.

Not vacuous: the event is satisfiable (x.rows-event gives it with probability `≥ 1 - C r^{-3}` for the Brownian path); the
conclusion asserts existence of the positive branches.

Uses: Lemma 18.4, Lemma 18.6, Lemma 18.7, Proposition 18.2, and through
the weights `w^z, u^z` (proof of Lemma 18.3, §18.1).

Words of the paper's proof: inverse bound of Proposition 12.1 at `s_J` and `E` by Lemma 14.2 (`< J^{0.001}` on `ℓ^∞`); block and
inverse
bounds from (14.1); Proposition 12.1 at `s_J`; Proposition 11.6 bounds the change of each block at fixed `z` by `J^{-1/4}`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a₀ b₀ : ℝ, -2 < a₀ → a₀ ≤ b₀ → b₀ < 2 →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∀ a b : ℝ, a₀ < a → a ≤ b → b < b₀ →
  ∀ κ : M13.RowsConstants, κ.Cemp = Cemp → (κ.qStar : ℝ) = p.qStar → (κ.q₀ : ℝ) = p.q₀ → 1 ≤ κ.Cpr →
  ∃ (C μ₁ : ℝ) (M₀ : ℕ), 0 < C ∧ 0 < μ₁ ∧
  ∀ μ : ℝ, 0 < μ → μ ≤ μ₁ → ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (j : ℕ) (r : ℝ), IsLevelOf M p.B r j →
  ∀ ν₁ : ℝ, 0 < ν₁ →
  ∀ (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ], IsCubeOfSide Λ ⌈r ^ 4⌉₊ → ∀ 𝒢 : Finpartition Λ,
  ∀ E ∈ Set.Icc a b,
  ∀ (𝓛 : List (ℝ × ℝ × List ℂ)) (Ta : Finset ℝ≥0),
    (E, 0, [(E : ℂ)]) ∈ 𝓛 → (∀ e ∈ 𝓛, M13.IsRowsEntry (lengthJ M p.B j) E r ν₁ ⌈r ^ 4⌉₊ e.1 e.2.1 e.2.2) →
  ∀ Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, (∀ s, (Hs s).IsHermitian ∧ IsRangeOne (Hs s)) →
    M13.RowsEvent p κ μ c M j Λ ⌈r ^ 4⌉₊ 𝒢 𝓛 Ta Hs →
    let J := lengthJ M p.B j
    let S := walkMatrix c Λ
    let sJ : ℝ≥0 := (timeOf J).toNNReal

    let n := ⌈r ^ 4⌉₊
    (∃ gE : Λ → ℂ, IsPositiveBranch (Hs sJ) S sJ E gE) ∧
    ∀ gE : Λ → ℂ, IsPositiveBranch (Hs sJ) S sJ E gE →
    let GE := shiftedResolvent (Hs sJ) S sJ (E : ℂ) gE
    (∀ e ∈ 𝓛, 0 < e.2.1 → ∀ z ∈ e.2.2, ∀ s : ℝ≥0, sJ ≤ s → (s : ℝ) ≤ M7.finalTime n e.2.1 →
      ∀ g : Λ → ℂ, M4.IsStabilityBranch (Hs s) S s z g → ∀ x y : Λ,
        matOpNorm (block (shiftedResolvent (Hs s) S s z g - GE) x y) ≤ C * J ^ (-(1 / 4 : ℝ)) ∧
        (s = sJ → matOpNorm (block (shiftedResolvent (Hs s) S s z g - GE) x y) ≤ J ^ (-7 : ℝ))) ∧
    ∀ E' : ℝ, |E' - E| ≤ J ^ (-10 : ℝ) →
      (∃ g' : Λ → ℂ, IsPositiveBranch (Hs sJ) S sJ E' g') ∧
      ∀ g' : Λ → ℂ, IsPositiveBranch (Hs sJ) S sJ E' g' → ∀ x y : Λ,
        matOpNorm (block (shiftedResolvent (Hs sJ) S sJ (E' : ℂ) g' - GE) x y) ≤ J ^ (-7 : ℝ)

end QD.RowsInitial
