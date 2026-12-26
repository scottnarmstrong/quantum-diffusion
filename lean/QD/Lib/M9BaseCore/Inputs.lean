module

public import QD.Lib.M9BaseCore.Det
public import QD.Statements.M7.Everylength
public import QD.Statements.M7.M7bEveryJ0Claim

/-!
# Proposition 12.4 and `M7bEveryJ0Claim` in the form used by Lemma 14.21

The real estimate on a grid, outside probability `(n+M)^{-D}`, at a length `J ≥ M^b` with
`log(n+1) ≤ M^{0.95}` (used at `J_-`) and at `J = J_0 = exp(M^{0.9})` (`M7bEveryJ0Claim`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate ENNReal NNReal

namespace QD.Lib.M9BaseCore

/-- Proposition 12.4 at a real energy of the symmetric interval `[-A, A]`. -/
lemma good_everylength (hEv : QD.Everylength.Stmt) {cstar A : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) (hA : A < 2)
    (hA0 : 0 ≤ A) :
    ∃ Cpr₀ : ℝ, ∀ Cpr : ℝ, Cpr₀ ≤ Cpr → ∃ Cemp₀ : ℝ, ∀ Cemp : ℝ, Cemp₀ ≤ Cemp → ∃ q₀₀ : ℕ, ∀ q₀ : ℕ, q₀₀ ≤ q₀ →
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) → ∀ b : ℝ, 10 ^ (3 : ℕ) / ν₀ < b → ∀ D : ℝ, 0 < D → ∀ Cg : ℝ, 1 ≤ Cg →
    ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ J : ℝ, 1 ≤ J → (M : ℝ) ^ b ≤ J → ∀ n : ℕ, J ^ (90 : ℝ) ≤ n →
      Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) → ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ E : ℝ, |E| ≤ A → ∀ 𝒢 : Finpartition Λ, (∀ Q ∈ 𝒢.parts, IsBoxWithSidesAtLeast (Cg⁻¹ * J ^ (0.6 : ℝ)) Q) →
      (M3.gridDiameter 𝒢 : ℝ) ≤ Cg * J ^ (0.6 : ℝ) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
      P {ω | ¬ GoodReal (walkMatrix c Λ) Cpr ν₀ Cemp q₀ J ((M : ℝ) ^ (-0.47 : ℝ)) 𝒢 E
          (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω)} ≤ ENNReal.ofReal (((n : ℝ) + M) ^ (-D)) := by
  obtain ⟨Cpr₀, h⟩ := hEv cstar hc0 hc12 (-A) A (by linarith) (by linarith) hA
  refine ⟨Cpr₀, fun Cpr hCpr => ?_⟩
  obtain ⟨Cemp₀, h⟩ := h Cpr hCpr
  refine ⟨Cemp₀, fun Cemp hCemp => ?_⟩
  obtain ⟨q₀₀, h⟩ := h Cemp hCemp
  refine ⟨q₀₀, fun q₀ hq ν₀ hν hν' b hb D hD Cg hCg => ?_⟩
  obtain ⟨M₀, h⟩ := h q₀ hq ν₀ hν hν' b hb D hD Cg hCg
  refine ⟨M₀, fun M hM J hJ1 hJ n hn hlog Λ hΛ c hc hdeg E hE 𝒢 h𝒢 hd Ω mΩ P ℱ W hW => ?_⟩
  have hs : (((timeOf J).toNNReal : ℝ≥0) : ℝ) = timeOf J :=
    Real.coe_toNNReal _ (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)))
  have h1 := (h M hM J hJ n hn hlog Λ hΛ c hc hdeg Ω mΩ P ℱ W hW _ hs).2 E (abs_le.1 hE) 𝒢 h𝒢 hd
  dsimp only at h1
  simp only [hs, Complex.ofReal_im] at h1
  exact h1

/-- `M7bEveryJ0Claim`: the same at `J = exp(M^{0.9})`, for `J^{90} ≤ n ≤ J^{B³}`. -/
lemma good_everyJ0 (hJ0 : QD.M7bEveryJ0Claim.Stmt) {cstar A : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) (hA : A < 2)
    (hA0 : 0 ≤ A) :
    ∃ Cpr₀ : ℝ, ∀ Cpr : ℝ, Cpr₀ ≤ Cpr → ∃ Cemp₀ : ℝ, ∀ Cemp : ℝ, Cemp₀ ≤ Cemp → ∃ q₀₀ : ℕ, ∀ q₀ : ℕ, q₀₀ ≤ q₀ →
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) → ∀ B : ℝ, 1 ≤ B → ∀ D : ℝ, 0 < D → ∀ Cg : ℝ, 1 ≤ Cg →
    ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ J : ℝ, J = Real.exp ((M : ℝ) ^ (0.9 : ℝ)) → 1 ≤ J → ∀ n : ℕ, J ^ (90 : ℝ) ≤ n →
      (n : ℝ) ≤ J ^ (B ^ 3) → ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ E : ℝ, |E| ≤ A → ∀ 𝒢 : Finpartition Λ, (∀ Q ∈ 𝒢.parts, IsBoxWithSidesAtLeast (Cg⁻¹ * J ^ (0.6 : ℝ)) Q) →
      (M3.gridDiameter 𝒢 : ℝ) ≤ Cg * J ^ (0.6 : ℝ) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
      P {ω | ¬ GoodReal (walkMatrix c Λ) Cpr ν₀ Cemp q₀ J ((M : ℝ) ^ (-0.47 : ℝ)) 𝒢 E
          (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω)} ≤ ENNReal.ofReal (((n : ℝ) + M) ^ (-D)) := by
  obtain ⟨Cpr₀, h⟩ := hJ0 cstar hc0 hc12 (-A) A (by linarith) (by linarith) hA
  refine ⟨Cpr₀, fun Cpr hCpr => ?_⟩
  obtain ⟨Cemp₀, h⟩ := h Cpr hCpr
  refine ⟨Cemp₀, fun Cemp hCemp => ?_⟩
  obtain ⟨q₀₀, h⟩ := h Cemp hCemp
  refine ⟨q₀₀, fun q₀ hq ν₀ hν hν' B hB D hD Cg hCg => ?_⟩
  obtain ⟨M₀, h⟩ := h q₀ hq ν₀ hν hν' B hB D hD Cg hCg
  refine ⟨M₀, fun M hM J hJ hJ1 n hn hnB Λ hΛ c hc hdeg E hE 𝒢 h𝒢 hd Ω mΩ P ℱ W hW => ?_⟩
  have hs : (((timeOf J).toNNReal : ℝ≥0) : ℝ) = timeOf J :=
    Real.coe_toNNReal _ (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)))
  have h1 := (h M hM J hJ n hn hnB Λ hΛ c hc hdeg Ω mΩ P ℱ W hW _ hs).2 E (abs_le.1 hE) 𝒢 h𝒢 hd
  dsimp only at h1
  simp only [hs, Complex.ofReal_im] at h1
  exact h1

end QD.Lib.M9BaseCore
