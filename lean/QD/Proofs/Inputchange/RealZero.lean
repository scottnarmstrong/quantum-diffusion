module

public import QD.Proofs.Inputchange.Ward
public import QD.Proofs.Inputchange.StepReal
public import QD.Statements.M1.M1TransfersumsClaim
public import QD.Lib.CubeBox
public import QD.Lib.CellAverage

/-!
# Proposition 12.3: zero sums of `𝒞` at a real parameter

"Both sums ... at a real parameter, of `𝒞` are identically zero by (11.2) and (11.3)." At a real energy
`E` the data `(traceGap g (conj g), 𝒳(G, G*))` satisfy (5.19) with `Δ = specGap E E = 0` (`ward_pair_adj`), so
`M1TransfersumsClaim` gives `𝒞𝟙 = 𝒞ᵗ𝟙 = α_τ Tᵗ𝟙 = 0` (`α_τ = 0` at `Δ = 0`).
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma specGap_real (E : ℝ) : specGap (E : ℂ) (conj (E : ℂ)) = 0 := by
  rw [Complex.conj_ofReal, specGap, sub_self, zero_div]

/-- **Zero sums of `𝒞` at a real parameter** ((5.34)). -/
theorem real_zero_sums (hTS : QD.M1TransfersumsClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc : cstar ≤ 1 / 12)
    {n : ℕ} (hΛ : IsCubeOfSide Λ n) (hn : 1 ≤ n) {c : Cond} (hcs : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (𝒢 : Finpartition Λ) {J : ℝ} (hJ : 0 < J) {E : ℝ} {vs : ℂ} (hvs : vs ≠ 0)
    (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₁ : Λ → ℂ) (o : Old H' (walkMatrix c Λ) J (E : ℂ) g₁)
    (t : TSmall (walkMatrix c Λ) (tauOf J) (twoRes (shiftedResolvent H' (walkMatrix c Λ) (timeOf J) E g₁)
      (shiftedResolvent H' (walkMatrix c Λ) (timeOf J) E g₁)ᴴ)) :
    HasZeroSums (comparisonC (transformT (cellAverage 𝒢) (tauOf J) 0 vs (traceGap g₁ fun y => conj (g₁ y)))
      (transfer (walkMatrix c Λ) (tauOf J) (twoRes (shiftedResolvent H' (walkMatrix c Λ) (timeOf J) E g₁)
        (shiftedResolvent H' (walkMatrix c Λ) (timeOf J) E g₁)ᴴ))) := by
  have hτ := tauOf_pos hJ
  have hw := ward_pair_adj o.herm o.sol o.sol o.jac.1
  rw [specGap_real, one_sub_timeOf] at hw
  have hne : (0 : ℂ) + (tauOf J : ℂ) * vs ≠ 0 := by
    rw [zero_add]
    exact mul_ne_zero (by exact_mod_cast hτ.ne') hvs
  have h := hTS cstar hc0 hc Λ (QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn) c hcs hdeg (cellAverage 𝒢)
    (QD.Lib.cellAverage_mulVec_one 𝒢) (tauOf J) hτ 0 vs hne _ _ hw t.facts.1.1
  obtain ⟨-, -, -, h1, h2, -, -⟩ := h
  have hα : alphaTau (tauOf J) 0 vs = 0 := by rw [alphaTau, zero_div]
  rw [hα, zero_smul] at h1 h2
  refine ⟨h1, ?_⟩
  rw [← Matrix.mulVec_transpose, h2]

end QD.Inputchange
