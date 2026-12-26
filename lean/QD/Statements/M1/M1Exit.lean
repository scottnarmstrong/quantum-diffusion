module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk
public import QD.Defs.M1.Semicircle

/-!
# Lemma 5.17: the exact statement

Proof §5.9.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M1Exit

/-- **Lemma 5.17**.

Setting (§5.2, §5.5, §5.9): `0 < c_* ≤ 1/12`, `Λ` a box, (C3), `S = walkMatrix c Λ`, a grid `𝒢`,
`𝒬 = cellAverage 𝒢`; opposite signs, upper first, `z₁ = E₁ + iη`, `z₂ = E₂ - iη`, `Eᵢ ∈ I = [a, b] ⊂ (-2, 2)`, `η ∈ [0, 1]`,
semicircle values `m₁, m₂`, `Δ = specGap z₁ z₂`, `v_* = vStarPair m₁ m₂`; time `s ∈ [0, 1)`, `τ = 1 - s > 0`; data `(v, X)`;
`T = transformT 𝒬 τ Δ v_* v`, `𝓕 = transfer S τ X`, `𝒞 = comparisonC T 𝓕`, `C_τ = centredC S τ X T`,
`C_{τ,*} = 1 - τK_sS` (`K_s = walkKernel S s m₁ m₂`), `ℰ^Δ_τ = mixedEnergy S τ Δ v_*`, `‖·‖_τ = relNorm (energyForm S τ |Δ|)`.
Constants: `∀ c_* I, ∃ c₀ C`.

Clause map (paper clause; Lean form; difference and reason):
* "Let `τ > 0` and suppose (5.19) holds, the transfer exists and `T` is invertible": `WardPair S τ Δ v X`,
  `IsUnit (1 + τX(1 - S))`, `IsUnit T`.
* (5.57): `C_τ = 𝒞 + (Id - 𝒞T⁻¹)(Id - S)(Id + τX(Id - S))T^{-t}𝒞` (`T^{-t} = (T⁻¹)ᵀ`).
* "If `|Δ| ≤ cτ` and `‖𝒞 - ℰ^Δ_τ‖_τ + ‖T - Id‖ ≤ c`, then `‖C_τ - C_{τ,*}‖_τ ≤ C(‖𝒞 - ℰ^Δ_τ‖_τ + ‖T - Id‖)`"
  ((5.58)).
  Added conclusions (B2), under the same hypotheses: the bound
  `(τ + |Δ|)‖X - K_s‖ ≤ C(‖𝒞 - ℰ^Δ_τ‖_τ + ‖T - Id‖)` and the distance bound
  `dist_τ((v, X), (v_*𝟙, K_s)) ≤ C(‖𝒞 - ℰ^Δ_τ‖_τ + ‖T - Id‖)` (`distOpp S 𝒬 τ Δ v_*`). Step 2 of the proof gives them
  (proof of Lemma 5.17: "`‖[𝓕]‖ ≤ C(‖[𝒞]‖_τ + ‖[T]‖)` … By the first identity in (5.51), the matrix `Ψ` is bounded and
  `‖[Ψ]‖ ≤ C‖[𝓕]‖`", with `Ψ = Id + τX(Id - S)` and `τX = Ψ(Id - 𝓕)`), together with `τ + |Δ| ≤ (1 + c₀)τ` and
  `‖diag(v - v_*𝟙)𝒬‖ = (|Δ + τv_*|/τ)‖T - Id‖`. User: Lemma 14.23 ("that lemma and (14.41) bound the
  distance … The cell root mean square and the normalized operator norm terms have the same bound, since `τ + |Δ| ≍ τ`").
* "For a real conjugate pair with `ε(τ) + ‖T - Id‖ ≤ c`, `dist_τ((v, X), (v_*𝟙, K_s^+)) ≤ C(ε(τ) + ‖T - Id‖)`"
  ((5.59)): a real energy `E ∈ I`, `v > 0` real, `X ≥ 0` real entrywise, `WardPair S τ 0 v X`, transfer defined,
  `T = transformT 𝒬 τ 0 v_*(E) v`, `ε = relError S τ T X`; `dist_τ = distOpp S 𝒬 τ 0 v_*(E)` (at `z₁ = E + i0`, `z₂ = E - i0`:
  `Δ = 0`, `v_* = v_*(E)`), `K_s^+ = walkKernel S s m m̄`, `m = mscBoundary E`. (`T` invertible follows from `‖T - Id‖ ≤ c`.)

Uses: Lemma 14.23, Proposition 12.4, Proposition 11.1 ("At a real parameter
the distance to the reference is bounded by Lemma 5.17").

Not vacuous: the reference `(v_*𝟙, K_s)` satisfies every hypothesis (`T = Id`, transfer `ℰ^Δ_τ`, `MixedReferenceClaim`). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ,
  ∀ s : ℝ, 0 ≤ s → s < 1 →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let τ : ℝ := 1 - s
    -- opposite signs
    (∀ E₁ E₂ η : ℝ, E₁ ∈ Set.Icc a b → E₂ ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
      let z₁ : ℂ := ⟨E₁, η⟩
      let z₂ : ℂ := ⟨E₂, -η⟩
      let m₁ : ℂ := if 0 < η then scStieltjes z₁ else mscBoundary E₁
      let m₂ : ℂ := if 0 < η then scStieltjes z₂ else conj (mscBoundary E₂)
      let Δ : ℂ := specGap z₁ z₂
      let vs : ℂ := vStarPair m₁ m₂
      ∀ (v : Λ → ℂ) (X : Matrix Λ Λ ℂ),
        let T := transformT 𝒬 τ Δ vs v
        let 𝒞 := comparisonC T (transfer S τ X)
        let Cτ := centredC S τ X T
        WardPair S τ Δ v X → IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))) → IsUnit T →
        Cτ = 𝒞 + (1 - 𝒞 * T⁻¹) * (1 - cplx S) * (1 + (τ : ℂ) • (X * (1 - cplx S))) * (T⁻¹)ᵀ * 𝒞 ∧
        (‖Δ‖ ≤ c₀ * τ →
          relNorm (energyForm S τ ‖Δ‖) (𝒞 - mixedEnergy S τ Δ vs) + ENNReal.ofReal (matOpNorm (T - 1)) ≤
            ENNReal.ofReal c₀ →
          relNorm (energyForm S τ ‖Δ‖) (Cτ - (1 - (τ : ℂ) • (walkKernel S s m₁ m₂ * cplx S))) ≤
            ENNReal.ofReal C *
              (relNorm (energyForm S τ ‖Δ‖) (𝒞 - mixedEnergy S τ Δ vs) + ENNReal.ofReal (matOpNorm (T - 1))) ∧
          ENNReal.ofReal ((τ + ‖Δ‖) * matOpNorm (X - walkKernel S s m₁ m₂)) ≤
            ENNReal.ofReal C *
              (relNorm (energyForm S τ ‖Δ‖) (𝒞 - mixedEnergy S τ Δ vs) + ENNReal.ofReal (matOpNorm (T - 1))) ∧
          distOpp S 𝒬 τ Δ vs v X (fun _ => vs) (walkKernel S s m₁ m₂) ≤
            ENNReal.ofReal C *
              (relNorm (energyForm S τ ‖Δ‖) (𝒞 - mixedEnergy S τ Δ vs) + ENNReal.ofReal (matOpNorm (T - 1))))) ∧
    -- a real conjugate pair
    (∀ E : ℝ, E ∈ Set.Icc a b →
      ∀ (v : Λ → ℝ) (X : Matrix Λ Λ ℝ), (∀ x, 0 < v x) → (∀ x y, 0 ≤ X x y) →
        let vs : ℂ := (vStarReal E : ℂ)
        let vc : Λ → ℂ := fun x => (v x : ℂ)
        let T := transformT 𝒬 τ 0 vs vc
        let m : ℂ := mscBoundary E
        WardPair S τ 0 vc (cplx X) → IsUnit (1 + (τ : ℂ) • (cplx X * (1 - cplx S))) →
        relError S τ T (cplx X) + ENNReal.ofReal (matOpNorm (T - 1)) ≤ ENNReal.ofReal c₀ →
        distOpp S 𝒬 τ 0 vs vc (cplx X) (fun _ => vs) (walkKernel S s m (conj m)) ≤
          ENNReal.ofReal C * (relError S τ T (cplx X) + ENNReal.ofReal (matOpNorm (T - 1))))

end QD.M1Exit
