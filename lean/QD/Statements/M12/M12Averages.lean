module

public import QD.Defs.M9.Parameters
public import QD.Defs.M11.Cube
public import QD.Defs.M12.Coefficients
public import QD.Defs.Setting.Inputs

/-!
# Lemma 17.3 (Change of averages): the exact statement
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M12Averages

/-- **Lemma 17.3** (setting §17, §17.1; proof Lemma 17.3).

Clause map (paper clause; Lean form; difference and reason):

* Parameters, the event and the error bounds: as in `QD.M11Form` (**reading** for DET lemmas on `Good`; `∃ C M₀` after the the
  Theorem 3.3 prefix through L1 item 15),C_D`, but the lemma has no
  probability: it is deterministic on the event, so no `D` occurs). `0 < ν < 10^{-3}` ("sufficiently small with `2ν ≤ ν_h`"
  is not used by this lemma).
* Setting: `J = J_j`, `J^{200} ≤ r ≤ J^{200B}`, `Λ` the cube of side `n = ⌈r⁴⌉` centred within one site of `0`; a pair
  `(z_1, z_2)` of (17.2) with the upper parameter first (§17.1, `QD.IsM12Pair`). "On the event `Good_J` for the datum `(Λ, E,
  𝒢, {z_1, z̄_2})`": `IsDatumAtLevel` and `GoodAtLevel` with `Z = [z_1, z̄_2]`; `g` the positive branch at `E`, `g_1, g_2` the
  upper solutions at `z_1, z̄_2` (unique; `Good` provides them).
* Objects: `G(z_1) = G_{s_J}(z_1)`, `G(z_2) = G_{s_J}(z̄_2)ᴴ` (lower parameter by the adjoint, §3.1), `g(z_2) = conj
  g_2`; `X = 𝒳(G(z_1), G(z_2))`, `v = (g(z_1) - g(z_2))/(2i)`, `Δ = (z_1 - z_2)/(2i)`, `v_* = v_*(E)` real; `T' = QD.transformT 𝒬
  τ Δ v_* v` with the sliding average `𝒬`, `ϖ' = T'ᵗ𝟙`, `α'_τ = QD.alphaTau τ Δ v_*`, `ℱ' = QD.transfer S τ X`, `𝒞' = T'ᵗℱ'T'`;
  `T, ϖ, 𝒞` the real objects of §16 (`QD.slidingComparison`).
* (17.8): `‖T' - T‖ + ‖ϖ' - ϖ‖_∞ ≤ CJ^{-5}` and `‖𝒞' - α'_τ diag(ϖ') - 𝒞‖_τ ≤ CJ^{-3}` (`QD.relNorm (energyForm S τ 0)`).
  Added: `Id + τX(Id - S)` and `Id + τX⁺(Id - S)` are invertible (the paper's `ℱ'`, `ℱ` presuppose it).

Satisfiable: as for `QD.M11Form`.

Uses: Proposition 17.1 (the equation for the continuation `𝒴` with the mass `ϖ'`).

Words of the paper's proof: Proposition 12.1 from `E` to `z_1, z̄_2` (`‖v - Im g(E)‖_∞ ≤ 2J^{-7}`, `‖X - X⁺‖ ≤
J^{-5}`); grid transforms `T_0`, `T̂`; (G2), Jensen; (G6) by a change of variables; (17.9); (G3), Lemma 5.13.
-/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ lo hi : ℝ, -2 < lo → lo ≤ hi → hi < 2 →
  -- L0 (Theorem 3.3 prefix)
  ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
  -- L1 (Theorem 3.3 prefix)
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  let ν₀ := p.ν₀
  let q₀ := p.q₀
  let B := p.B
  let γ₃ := p.γ₃
  -- L1 item 15 (Theorem 3.3 prefix)
  ∃ CG₀ : ℝ, ∀ CG : ℝ, CG₀ ≤ CG →
  ∀ ν : ℝ, 0 < ν → ν < 10 ^ (-3 : ℤ) →
  ∃ (C : ℝ) (M₀ : ℕ), ∀ M : ℕ, M₀ ≤ M →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
  ∀ (j : ℕ) (r : ℝ) (a₀ : Site) (E : ℝ) (z₁ z₂ : ℂ),
    let J := lengthJ M B j
    let n := ⌈r ^ 4⌉₊
    let Λ := cube a₀ n
    J ^ (200 : ℝ) ≤ r → r ≤ J ^ (200 * B) → IsCubeCenteredNear 0 n Λ → IsM12Pair J r ν E z₁ z₂ →
  ∀ 𝒢 : Finpartition Λ, IsDatumAtLevel (Set.Icc lo hi) M B Cbulk j Λ n E 𝒢 [z₁, conj z₂] →
  ∀ a e : ℝ, 0 ≤ a → a ≤ (M : ℝ) ^ (-(0.45 : ℝ)) → 0 ≤ e → e ≤ (M : ℝ) ^ (-(0.41 : ℝ)) →
  ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG cf j E 𝒢 [z₁, conj z₂] a e H' →
    let S := walkMatrix cf Λ
    let τ := tauOf J
    let s := timeOf J
    let vs := vStarReal E
    ∀ g g₁ g₂ : Λ → ℂ, IsPositiveBranch H' S s E g → IsUpperSolution H' S s z₁ g₁ → IsUpperSolution H' S s (conj z₂) g₂ →
      let G := shiftedResolvent H' S s (E : ℂ) g
      let X := twoRes (shiftedResolvent H' S s z₁ g₁) (shiftedResolvent H' S s (conj z₂) g₂)ᴴ
      let v : Λ → ℂ := fun x => (g₁ x - conj (g₂ x)) / (2 * Complex.I)
      let Δ : ℂ := (z₁ - z₂) / (2 * Complex.I)
      let 𝒬 := slidingAverage Λ (ellOf J)
      let T := slidingTransform 𝒬 (massRatio g vs)
      let T' := transformT 𝒬 τ Δ (vs : ℂ) v
      let ϖ := transposeSum T
      let ϖ' := transposeSum T'
      let 𝒞 := slidingComparison S 𝒬 τ vs g G
      let 𝒞' := comparisonC T' (transfer S τ X)
      IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))) ∧ IsUnit (1 + (τ : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) ∧
      matOpNorm (T' - T) + (⨆ x : Λ, ‖ϖ' x - ϖ x‖) ≤ C * J ^ (-5 : ℝ) ∧
      relNorm (energyForm S τ 0) (𝒞' - alphaTau τ Δ (vs : ℂ) • Matrix.diagonal ϖ' - 𝒞) ≤ ENNReal.ofReal (C * J ^ (-3 : ℝ))

end QD.M12Averages
