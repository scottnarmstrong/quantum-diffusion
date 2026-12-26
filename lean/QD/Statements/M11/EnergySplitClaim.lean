module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk
public import QD.Defs.Model.Conductance

/-!
# Claim `EnergySplitClaim` (proof of Lemma 16.5, §16.3, the splits (16.10), (16.12)): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.EnergySplitClaim

/-- **Claim `EnergySplitClaim`**, proof of Lemma 16.5 ("For site fields `v, w` we use the split `u = v + Jw`. By
(5.46) with `Ψ = Id`, (16.10) `τ⟨u, ℰ_τu⟩ = min_{u=v+Jw}{⟨v,(Id-S)v⟩ + ‖w‖²}`") and §16.3 ("With the
split (16.10) for `ℰ_τ`, the quadratic form on real vectors becomes (16.12) `τ⟨u, 𝒞_su⟩ = min_{u=v+Jw}{∑_{x,i}
c_{x,x+e_i}|∂_iv(x)|² + ‖w‖² + J^{-2}⟨u,𝓡u⟩}`, where the sum counts each internal bond once").

Clause map (paper clause; Lean form; difference and reason):

* Setting: a cube `Λ = cube a n`, a field `cf` with (C3), the cube walk `S = walkMatrix cf Λ`, `J ≥ 1`, `τ = J^{-2}`, `ℰ_τ =
  QD.energyForm S τ 0 = (Id - S)(Id - S + τ)^{-1}` (real entries; its real part is used on real vectors).
* (16.10): for every real `u` the minimum over `v` (with `w = (u - v)/J`) is attained and equals `τ⟨u, ℰ_τu⟩`: `∃ v` with
  equality and `≥` for every `v`.
* (16.12): `𝒞_s = ℰ_τ + 𝓡` (`QD.formRemainder`), so (16.12) is (16.10) plus `J^{-2}⟨u,𝓡u⟩` and the identity
  `⟨v,(Id-S)v⟩ = ∑_{internal bonds} c_{x,x+e_i}(∂_iv(x))²` for the cube walk; the claim states the identity (the rest is
  arithmetic with `τ = J^{-2}`).

Satisfiable: every cube and field with (C3).

Uses: Proposition 16.3 (§16.3 and the proof: the minimizing split, the weak equation).

Words of the paper's justification: (5.46) with `Ψ = Id`; the Dirichlet form of the cube walk. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
  ∀ (a : Site) (n : ℕ) (J : ℝ), 1 ≤ J →
    let Λ := cube a n
    let S := walkMatrix cf Λ
    let τ : ℝ := J ^ (-2 : ℤ)
    let ℰ : Matrix Λ Λ ℝ := fun x y => (energyForm S τ 0 x y).re
    let split : (Λ → ℝ) → (Λ → ℝ) → ℝ := fun u v =>
      v ⬝ᵥ ((1 - S) *ᵥ v) + ∑ x, ((u x - v x) / J) ^ 2
    (∀ u : Λ → ℝ, (∃ v, τ * (u ⬝ᵥ (ℰ *ᵥ u)) = split u v) ∧ ∀ v, τ * (u ⬝ᵥ (ℰ *ᵥ u)) ≤ split u v) ∧
    ∀ v : Λ → ℝ, v ⬝ᵥ ((1 - S) *ᵥ v) =
      ∑ x : Λ, ∑ i : Fin 3, if h : x.1 + coordVec i ∈ Λ then cf x.1 i * (v ⟨x.1 + coordVec i, h⟩ - v x) ^ 2 else 0

end QD.EnergySplitClaim
