module

public import QD.Proofs.RowsEvolution.Local
public import QD.Proofs.RowsEvolution.Arith
public import QD.Proofs.RowsEvolution.Large
public import QD.Defs.M13.RowsEvent

/-!
# The bounds (18.9) at a prescribed pair (proof of Lemma 18.5)

`ParamFacts`: the facts at one upper parameter `z` that the event of §18 provides (`event_facts`): the upper solution `g₀` at
`s_J` with the crude bounds, the branch `g` at `s`, the block change, the distances, the invertibility and the tests.
`entry_bounds`: for two such parameters with the conditions on `J`, `‖Y^d‖₁ ≤ C h^{3.7}` and
`∑_ι |Y^m_ι u|² ≤ C h^{2.8}` (`local_data`, `sum_norm_rowDrift_le_of`, `sum_norm_rowNoise_pair_sq_le` at `θ = h^{-1/2}`,
`drift_arith`, `noise_arith`, `powers_le`), with `C` depending on `K = max(C_d, 1)` and the constants of the cited statements.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.RowsEvolution

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The facts at one upper parameter `z` (from the event of §18). -/
structure ParamFacts (a₀ b₀ : ℝ) (S : Matrix Λ Λ ℝ) (J ν₀ ε η s : ℝ) (𝒬 : Matrix Λ Λ ℂ)
    (H₀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ g : Λ → ℂ) (z : ℂ) (Cpr q₀ : ℝ) (n : ℕ) (qStar : ℕ) (Cd : ℝ)
    (further : List (ℕ × ℝ)) : Prop where
  im : z.im = η
  re : z.re ∈ Set.Icc a₀ b₀
  up : IsUpperSolution H₀ S (timeOf J) z g₀
  br : M4.IsStabilityBranch H' S s z g
  crude : CrudeBoundsCore Cpr q₀ J (J ^ ν₀) H₀ (shiftedResolvent H₀ S (timeOf J) z g₀)
  blk : ∀ x y, matOpNorm (block (shiftedResolvent H' S s z g - shiftedResolvent H₀ S (timeOf J) z g₀) x y) ≤
    J ^ (-(1 / 4 : ℝ))
  dS : distSame (1 - s) η (twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g))
    (walkKernel S s (scStieltjes z) (scStieltjes z)) ≤ ε
  dW : distFromWalk S 𝒬 s z (conj z) (scStieltjes z) (scStieltjes (conj z)) g (fun x => conj (g x))
    (twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g)ᴴ) < ENNReal.ofReal 3
  unit : IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g) * cplx S))
  tests : M4.ContinuationTests 1 S g₀ (shiftedResolvent H₀ S (timeOf J) z g₀) (shiftedResolvent H' S s z g) n J η s
    (timeOf J) 1 qStar Cd further

lemma signedRes_mem (up : Bool) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    M13.signedRes up G ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := by
  cases up
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **The bounds at a prescribed pair.** -/
theorem entry_bounds (hBr : QD.M2Bracket.Stmt) (hRk : QD.RowsRankClaim.Stmt) (hDr : QD.M4DriftClaim.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a₀ b₀ : ℝ} (ha : -2 < a₀) (hab : a₀ ≤ b₀) (hb : b₀ < 2) :
    ∃ Kb Kn C' L₀ ε₂₀ : ℝ, 0 ≤ Kb ∧ 0 ≤ Kn ∧ 0 < C' ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 → ∀ J : ℝ, L₀ ≤ J → ∀ ε : ℝ, 0 < ε → ε ≤ ε₂₀ → ε ≤ 1 / 4 →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), 1 ≤ n → IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ M : ℕ, 1 ≤ M →
    ∀ η s : ℝ, 0 < η → η ≤ 1 → timeOf J ≤ s → s ≤ 1 →
    ∀ (Cpr q₀ Cd : ℝ) (qStar : ℕ) (further : List (ℕ × ℝ)) (𝒬 : Matrix Λ Λ ℂ)
      (H₀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H₀.IsHermitian → H'.IsHermitian → 0 ≤ Cpr → 0 ≤ q₀ →
      2 ≤ J ^ ν₀ → J ^ (-(1 / 4 : ℝ)) ≤ ((J ^ ν₀) ^ 2)⁻¹ / 10 → 1024 / (4 - (max (-a₀) b₀) ^ 2) ≤ J →
      Real.log ((n : ℝ) + M) ≤ J ^ ν₀ → max Cd 1 ≤ J ^ (1 / 4 : ℝ) → J ^ 2 ≤ heightLength (1 - s) η →
    ∀ (g₀₁ g₁ g₀₂ g₂ : Λ → ℂ) (z₁ z₂ : ℂ),
      ParamFacts a₀ b₀ (walkMatrix c Λ) J ν₀ ε η s 𝒬 H₀ H' g₀₁ g₁ z₁ Cpr q₀ n qStar Cd further →
      ParamFacts a₀ b₀ (walkMatrix c Λ) J ν₀ ε η s 𝒬 H₀ H' g₀₂ g₂ z₂ Cpr q₀ n qStar Cd further →
    ∀ (up₁ up₂ : Bool) (x₀ y : Λ) (ψ₂ ψ₁ : Λ × Fin M → ℂ), (∀ a : Λ × Fin M, a.1 ≠ x₀ → ψ₂ a = 0) →
      (∀ a : Λ × Fin M, a.1 ≠ y → ψ₁ a = 0) → ∑ a, ‖ψ₁ a‖ ^ 2 = 1 → ∑ a, ‖ψ₂ a‖ ^ 2 = 1 →
      ∑ x, ‖rowDrift (walkMatrix c Λ) s (M13.signedRes up₂ (shiftedResolvent H' (walkMatrix c Λ) s z₂ g₂))
          (M13.signedRes up₁ (shiftedResolvent H' (walkMatrix c Λ) s z₁ g₁)) ψ₂ ψ₁ x‖ ≤
        (4 * C' * max Cd 1 + 32 * Kb * max Cd 1 + 16 * Kb * max Cd 1 ^ 2) * heightLength (1 - s) η ^ (3.7 : ℝ) ∧
      ∀ u : Λ → ℂ, ∑ x, ‖u x‖ ^ 2 = 1 →
        ∑ ι : CubeDirection Λ M, ‖∑ x, rowNoise (walkMatrix c Λ) s
            (M13.signedRes up₂ (shiftedResolvent H' (walkMatrix c Λ) s z₂ g₂))
            (M13.signedRes up₁ (shiftedResolvent H' (walkMatrix c Λ) s z₁ g₁)) ψ₂ ψ₁ ι x * u x‖ ^ 2 ≤
          16 * Kn * max Cd 1 ^ 3 * heightLength (1 - s) η ^ (2.8 : ℝ) := by
  obtain ⟨Kb, Kn, C', L₀, ε₂₀, hKb, hKn, hC', hL₀, hε₀, hloc⟩ := local_data hBr hRk hDr hc0 hc1 ha hab hb
  refine ⟨Kb, Kn, C', L₀, ε₂₀, hKb, hKn, hC', hL₀, hε₀, ?_⟩
  intro ν₀ hν0 hν1 J hJ ε hε0 hεε hε4 n Λ hn hΛ c hc hdeg M hM η s hη hη1 hJs hs1 Cpr q₀ Cd qStar further 𝒬 H₀ H'
    hH₀ hH' hCpr hq₀ hR2 hJR hgapJ hlog hKJ hJh g₀₁ g₁ g₀₂ g₂ z₁ z₂ hP₁ hP₂ up₁ up₂ x₀ y ψ₂ ψ₁ hψ₂ hψ₁ h₁ h₂
  set h := heightLength (1 - s) η with hhdef
  set K := max Cd 1 with hKdef
  have hJ1 : 1 ≤ J := by linarith
  have hsJ : 1 / 2 ≤ timeOf J := (timeOf_facts (by linarith)).1
  obtain ⟨hh1, hJh2, hRX, hdK, hτ, hτ0⟩ := height_facts (Cd := Cd) hJ1 hν0 hν1 hJs hs1 hη hJh
  have hK1 : 1 ≤ K := le_max_right _ _
  set X := h ^ (1 / 10 ^ 8 : ℝ) with hXdef
  set q := h ^ (1 / 4 : ℝ) with hqdef
  have hq1 : 1 ≤ q := Real.one_le_rpow hh1 (by norm_num)
  have hhq : h = q ^ 4 := (rpow_quarter_pow_four (by linarith)).symm
  have hR1 : 1 ≤ J ^ ν₀ := by linarith
  set hd := M3.familyLength Cd M3.baseLengthExp J h (heightLength (1 - timeOf J) η) with hhd
  have hυ : J ^ ν₀ * √hd ≤ h :=
    (arith_B hR1 hRX hq1 hhq hdK hK1).trans (upsilon_le hJ1 (by nlinarith) hKJ)
  -- the data at the two parameters
  have hdata : ∀ (g₀' g' : Λ → ℂ) (z : ℂ),
      ParamFacts a₀ b₀ (walkMatrix c Λ) J ν₀ ε η s 𝒬 H₀ H' g₀' g' z Cpr q₀ n qStar Cd further →
      ∀ G' ∈ ({shiftedResolvent H' (walkMatrix c Λ) s z g', (shiftedResolvent H' (walkMatrix c Λ) s z g')ᴴ} :
          Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
        StepTwoData (walkMatrix c Λ) s G' (√((J ^ ν₀) ^ 2 / (9 / 10 * (J ^ ν₀)⁻¹ * (h ^ 2)⁻¹)))
          (9 / 10 * (J ^ ν₀)⁻¹ * (h ^ 2)⁻¹)⁻¹ (J ^ ν₀ * √hd) Kb (Kb * (M : ℝ)⁻¹)
          (C' * (J ^ ν₀) ^ 200 * (J ^ ν₀ * √hd / h) * h ^ 3) ∧
        StepThreeData (walkMatrix c Λ) s G' (√((J ^ ν₀) ^ 2 / (9 / 10 * (J ^ ν₀)⁻¹ * (h ^ 2)⁻¹)))
          (9 / 10 * (J ^ ν₀)⁻¹ * (h ^ 2)⁻¹)⁻¹ (J ^ ν₀ * √hd) (Kn / M) := by
    intro g₀' g' z hP
    have hzi : 0 < z.im := hP.im ▸ hη
    have key := hloc ν₀ hν0 hν1 J hJ ε hε0 hεε hε4 n Λ hn hΛ c hc hdeg M hM z hP.re hzi (hP.im ▸ hη1) s hsJ hJs hs1
      H₀ H' g₀' g' hH₀ hH' hP.up hP.br Cpr q₀ (timeOf J) 1 qStar Cd further 𝒬 g' (fun x => conj (g' x)) hCpr hq₀
    rw [hP.im] at key
    exact key hR2 hJR hgapJ hlog hJh2 hυ hP.crude hP.blk hP.dS hP.dW hP.unit hP.tests
  obtain ⟨hD₁, hE₁⟩ := hdata g₀₁ g₁ z₁ hP₁ _ (signedRes_mem up₁ _)
  obtain ⟨hD₂, hE₂⟩ := hdata g₀₂ g₂ z₂ hP₂ _ (signedRes_mem up₂ _)
  have hpow := powers_le hh1
  constructor
  · have hdr := sum_norm_rowDrift_le_of (hcf := fun x j => hc0.le.trans (hc x j)) hdeg hM hD₂ hD₁ hψ₂ hψ₁ h₁ h₂
    have har := drift_arith hR1 hRX hq1 hhq hdK hK1 hC'.le hKb hM hτ0 hτ
    have hcoef : 0 ≤ 4 * C' * K + 32 * Kb * K + 16 * Kb * K ^ 2 := by positivity
    calc _ ≤ _ := hdr
      _ ≤ (4 * C' * K + 32 * Kb * K + 16 * Kb * K ^ 2) * X ^ 204 * q ^ 14 := har
      _ = (4 * C' * K + 32 * Kb * K + 16 * Kb * K ^ 2) * (X ^ 204 * q ^ 14) := by ring
      _ ≤ (4 * C' * K + 32 * Kb * K + 16 * Kb * K ^ 2) * h ^ (3.7 : ℝ) :=
          mul_le_mul_of_nonneg_left hpow.1 hcoef
  · intro u hu
    have hθ : 0 < (q ^ 2)⁻¹ := by positivity
    have hno := sum_norm_rowNoise_pair_sq_le hθ hE₂ hE₁ hψ₂ hψ₁ h₁ h₂ hu
    have har := noise_arith hR1 hRX hq1 hhq hdK hK1 hKn hM
    have hcoef : 0 ≤ 16 * Kn * K ^ 3 := by positivity
    calc _ ≤ _ := hno
      _ ≤ 16 * Kn * K ^ 3 * X ^ 8 * q ^ 11 := har
      _ = 16 * Kn * K ^ 3 * (X ^ 8 * q ^ 11) := by ring
      _ ≤ 16 * Kn * K ^ 3 * h ^ (2.8 : ℝ) := mul_le_mul_of_nonneg_left hpow.2 hcoef

end QD.RowsEvolution
