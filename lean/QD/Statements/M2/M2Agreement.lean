module

public import QD.Defs.M2.Localization
public import QD.Defs.M1.Shifted

/-!
# Lemma 6.17 (Agreement in the interior): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.M2Agreement

/-- **Lemma 6.17** (setting §6.9; proof Lemma 6.17).

Clause map (paper clause; Lean form; difference and reason):

* "Let `Λ₂ ⊆ Λ₁` be cubes of sides at most `n ≤ J^{B³}`, with `B ≥ 1` fixed and `J` sufficiently large": `B ≥ 1`;
  `∃ J₀` (depending on `B`) and `J ≥ J₀`; cubes `Λᵢ` of sides `nᵢ ≤ n`, `1 ≤ n ≤ J^{B³}` (real powers); `Λ₂ ⊆ Λ₁`.
* "At `s_J = 1 - J^{-2}` let `G_{Λᵢ}` be the shifted resolvent on `Λᵢ` with Hermitian input `H'ᵢ` of range one and norm at most
  `J`, walk matrix `Sᵢ`, and `z = E + iJ^{-10}` with `|E| ≤ 2`": `Hᵢ` Hermitian, `QD.IsRangeOne Hᵢ` (nearest-neighbour blocks,
  §3.1), `‖Hᵢ‖ ≤ J`; `Sᵢ = QD.walkMatrix cᵢ Λᵢ` for conductance fields `cᵢ` with (C3) (the section's standing assumption;
  two fields are allowed, the uses take one field on two cubes); `z = E + iJ^{-10}`, `|E| ≤ 2` (the bulk interval is not assumed
  here "Except in Section 6.9"); `gᵢ` the solution with `Im gᵢ ≥ 0` at the upper parameter `z` (the branch
  of Proposition 5.1): `QD.IsUpperSolution Hᵢ Sᵢ s_J z gᵢ`; `G_{Λᵢ} = QD.shiftedResolvent Hᵢ Sᵢ s_J z gᵢ`.
* "Let `𝒜 ⊆ Λ₂` be a set on which the entire rows of `H'₁, S₁` are supported in `Λ₂` and agree with those of `H'₂, S₂`": for
  `x ∈ 𝒜` and `y ∈ Λ₁`: if `y ∉ Λ₂` the blocks `(H₁)_{xy}` and entries `(S₁)_{xy}` vanish; if `y ∈ Λ₂` they equal those of
  `H₂`, `S₂`.
* "`Ĝ_{Λ₂}` the extension of `G_{Λ₂}` by zero": `QD.extendByZero`. "`wₓ`": `QD.agreementWeight (g_{Λ₁,x}) (g_{Λ₂,x})` for
  `x ∈ Λ₂`.
* "In the above setting `‖G_{Λᵢ}‖ ≤ J^{10}` and `Im g_{Λᵢ} ≥ cJ^{-30}`": both, for `i = 1, 2`, at every site.
* ((6.35)) "For every `N > 0` and `dist(x, Λ₁ \ 𝒜) > J^{30}`,
  `wₓ ≤ (1 - cJ^{-18}) max_{y ∈ Λ₂, |y-x|_∞ ≤ J^{30}} w_y + C_N n^{-N}`": `x ∈ Λ₂` with `J^{30} < |x - y|_∞` for every
  `y ∈ Λ₁ \ 𝒜`; the maximum as a real `⨆` over the finite nonempty set (it contains `x`).
* ((6.36)) "If `dist(x, Λ₁ \ 𝒜) ≥ 2J^{52}`, then `|g_{Λ₂,x} - g_{Λ₁,x}| + ‖Pₓ(G_{Λ₁} - Ĝ_{Λ₂})‖ +
  ‖(G_{Λ₁} - Ĝ_{Λ₂})Pₓ‖ ≤ C_N n^{-N}`": literally (`Pₓ = QD.siteProj M x`, operator norms `QD.matOpNorm`).
* "The constants depend only on `B` and `N`": `∃ c J₀` after `B`, then `∀ N ∃ C_N`, before all data, `c_*` included (the proof
  uses (C3) only through `0 ≤ S`, `S𝟙 = 𝟙`, `‖S‖ ≤ 1`, not through `c_*`). `J₀` is chosen before `N` (the setting's "`J`
  sufficiently large" precedes "for every `N`"; a dependence of the threshold on `N` is absorbed into `C_N` since `n ≤ J^{B³}`).

Satisfiable and not vacuous: `Λ₁ = Λ₂`, `H₁ = H₂ = 0`, one field, `𝒜 = Λ₂`; the upper solution exists (Proposition 5.1). Every
inverse
read is the true one (`IsUpperSolution` includes invertibility); `wₓ` divides by `√(Im g_{Λ₁,x} Im g_{Λ₂,x}) > 0` by the first
clause.

Uses: Lemma 16.7, Lemma 14.20 (§14.14); §14.2 (`J` large for the lemma). The use needs input norm `≤ J`, `z = E + iJ^{-10}` and
the distance `2J^{52}`, which are as here.

Words of the paper's proof: `-Im G^{-1} ⪰ η`; Ward identity in two orders ((6.37)); compression to the complement and
(6.32) for `Ĝ`, `G_{Λ₁}`; `Ψ = Ĝ^{-1} - G_{Λ₁}^{-1}` diagonal on `𝒜`; Cauchy–Schwarz with the positive imaginary part
giving the factor `1 - cJ^{-18}`; iteration `⌈J^{22}⌉` times; row and column bounds. -/
def Stmt : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∃ c J₀ : ℝ, 0 < c ∧ 0 < J₀ ∧ ∀ N : ℝ, 0 < N → ∃ CN : ℝ, 0 < CN ∧
  ∀ (J : ℝ) (n : ℕ), J₀ ≤ J → 1 ≤ n → (n : ℝ) ≤ J ^ (B ^ 3) →
  ∀ (Λ₁ Λ₂ : Finset (Fin 3 → ℤ)) (hsub : Λ₂ ⊆ Λ₁) (n₁ n₂ : ℕ), IsCubeOfSide Λ₁ n₁ → IsCubeOfSide Λ₂ n₂ →
    n₁ ≤ n → n₂ ≤ n →
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ c₁ c₂ : Cond, (∀ x j, cstar ≤ c₁ x j) → (∀ x, c₁.degree x ≤ 1 / 2) →
    (∀ x j, cstar ≤ c₂ x j) → (∀ x, c₂.degree x ≤ 1 / 2) →
  ∀ (M : ℕ), 1 ≤ M →
  ∀ (H₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) (H₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ),
    H₁.IsHermitian → H₂.IsHermitian → IsRangeOne H₁ → IsRangeOne H₂ → matOpNorm H₁ ≤ J → matOpNorm H₂ ≤ J →
  ∀ (E : ℝ) (g₁ : Λ₁ → ℂ) (g₂ : Λ₂ → ℂ), |E| ≤ 2 →
    let S₁ := walkMatrix c₁ Λ₁
    let S₂ := walkMatrix c₂ Λ₂
    let s : ℝ := 1 - J ^ (-2 : ℝ)
    let z : ℂ := (E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I
    let ι : Λ₂ → Λ₁ := fun x => ⟨x.1, hsub x.2⟩
    IsUpperSolution H₁ S₁ s z g₁ → IsUpperSolution H₂ S₂ s z g₂ →
  ∀ 𝒜 : Finset (Fin 3 → ℤ), 𝒜 ⊆ Λ₂ →
    (∀ x : Λ₂, x.1 ∈ 𝒜 → ∀ y : Λ₁,
      (y.1 ∉ Λ₂ → block H₁ (ι x) y = 0 ∧ S₁ (ι x) y = 0) ∧
      ∀ hy : y.1 ∈ Λ₂, block H₁ (ι x) y = block H₂ x ⟨y.1, hy⟩ ∧ S₁ (ι x) y = S₂ x ⟨y.1, hy⟩) →
    let G₁ := shiftedResolvent H₁ S₁ s z g₁
    let G₂ := shiftedResolvent H₂ S₂ s z g₂
    let w : Λ₂ → ℝ := fun x => agreementWeight (g₁ (ι x)) (g₂ x)
    -- `‖G_{Λᵢ}‖ ≤ J^{10}`, `Im g_{Λᵢ} ≥ cJ^{-30}`
    (matOpNorm G₁ ≤ J ^ (10 : ℝ) ∧ matOpNorm G₂ ≤ J ^ (10 : ℝ) ∧
      (∀ x, c * J ^ (-30 : ℝ) ≤ (g₁ x).im) ∧ ∀ x, c * J ^ (-30 : ℝ) ≤ (g₂ x).im) ∧
    -- (6.35)
    (∀ x : Λ₂, (∀ y ∈ Λ₁, y ∉ 𝒜 → J ^ (30 : ℝ) < supDist x.1 y) →
      w x ≤ (1 - c * J ^ (-18 : ℝ)) * (⨆ y : {y : Λ₂ // (supDist x.1 y.1 : ℝ) ≤ J ^ (30 : ℝ)}, w y.1) +
        CN * (n : ℝ) ^ (-N)) ∧
    -- (6.36)
    ∀ x : Λ₂, (∀ y ∈ Λ₁, y ∉ 𝒜 → 2 * J ^ (52 : ℝ) ≤ supDist x.1 y) →
      ‖g₂ x - g₁ (ι x)‖ + matOpNorm (siteProj M (ι x) * (G₁ - extendByZero G₂)) +
          matOpNorm ((G₁ - extendByZero G₂) * siteProj M (ι x)) ≤ CN * (n : ℝ) ^ (-N)

end QD.M2Agreement
