module

public import QD.Proofs.Inputchange.Step
public import QD.Proofs.Inputchange.Setup
public import QD.Lib.SolvesConj
public import QD.Lib.InputchangeShared

/-!
# Proposition 12.3: the Ward identities of a pair

"For a small real variation in this direction the two Ward identities hold with the same `τ, S` and parameters." For two
solutions of the shifted equation with the same input, (5.19) (`X(Δ𝟙 + τSv) = Xᵗ(Δ𝟙 + τSv) = v`) is the trace of the
second resolvent identity in either order (`ward_pair`). With the adjoint of the second solution (`QD.Lib.SolvesConj`) this is
the pair `(z₁, z̄₂)` of the statement (`ward_pair_adj`). This identity is what Lemma 5.8 requires at every step of the
telescoping.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The difference of two arguments with the same input is diagonal. -/
lemma arg_sub_eq (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s : ℝ) (z₁ z₂ : ℂ) (g₁ g₂ : Λ → ℂ) :
    shiftedArg H S s z₁ g₁ - shiftedArg H S s z₂ g₂ =
      -orbDiag (fun x => (z₁ - z₂) + ((1 - s : ℝ) : ℂ) * (cplx S *ᵥ (g₁ - g₂)) x) := by
  rw [Matrix.mulVec_sub]
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp [shiftedArg, orbDiag]
    ring
  · simp [shiftedArg, orbDiag, hpq]

/-- **The Ward identities of a pair** of solutions with the same input. -/
theorem ward_pair {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {s : ℝ} {z₁ z₂ : ℂ} {g₁ g₂ : Λ → ℂ}
    (h₁ : SolvesShifted H S s z₁ g₁) (h₂ : SolvesShifted H S s z₂ g₂) :
    WardPair S (1 - s) (specGap z₁ z₂) (traceGap g₁ g₂)
      (twoRes (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)) := by
  set G₁ := shiftedResolvent H S s z₁ g₁
  set G₂ := shiftedResolvent H S s z₂ g₂
  set τ : ℂ := ((1 - s : ℝ) : ℂ)
  set w : Λ → ℂ := fun x => (z₁ - z₂) + τ * (cplx S *ᵥ (g₁ - g₂)) x
  have e₁ : G₁ - G₂ = G₁ * orbDiag w * G₂ := by
    have h := inv_sub_inv h₂.1 h₁.1
    rw [arg_sub_eq] at h
    simp only [G₁, G₂, shiftedResolvent]
    rw [h, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have e₂ : G₁ - G₂ = G₂ * orbDiag w * G₁ := by
    have h := inv_sub_inv h₁.1 h₂.1
    rw [← neg_sub (shiftedArg H S s z₁ g₁), arg_sub_eq, neg_neg] at h
    simp only [G₁, G₂, shiftedResolvent]
    rw [← neg_sub, h, neg_neg, Matrix.mul_assoc]
  have hg : ∀ x, g₁ x - g₂ x = siteTrace (G₁ - G₂) x := fun x => by rw [siteTrace_sub, ← h₁.2 x, ← h₂.2 x]
  have hv : (fun x => specGap z₁ z₂ + ((((1 - s : ℝ) : ℂ)) • (cplx S *ᵥ traceGap g₁ g₂)) x) =
      (2 * Complex.I)⁻¹ • w := by
    funext x
    have e : traceGap g₁ g₂ = (2 * Complex.I)⁻¹ • (g₁ - g₂) := by
      funext y
      simp [traceGap, div_eq_inv_mul]
    rw [e, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul, specGap, w, τ]
    ring
  have ht : traceGap g₁ g₂ = (2 * Complex.I)⁻¹ • (g₁ - g₂) := by
    funext y
    simp [traceGap, div_eq_inv_mul]
  refine ⟨?_, ?_⟩
  · rw [hv, Matrix.mulVec_smul, ht]
    congr 1
    funext x
    rw [Pi.sub_apply, hg x, e₁, QD.Lib.siteTrace_mul_orbDiag_mul]
  · rw [hv, Matrix.mulVec_smul, ht]
    congr 1
    funext x
    rw [Pi.sub_apply, hg x, e₂, QD.Lib.siteTrace_mul_orbDiag_mul, QD.Lib.twoRes_swap G₁ G₂]

/-- **The Ward identities of the pair `(z₁, z̄₂)`**: `X = 𝒳(G₁, G₂^*)`, `v = (g₁ - ḡ₂)/(2i)`, `Δ = (z₁ - z̄₂)/(2i)`. -/
theorem ward_pair_adj {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {S : Matrix Λ Λ ℝ} {s : ℝ}
    {z₁ z₂ : ℂ} {g₁ g₂ : Λ → ℂ} (h₁ : SolvesShifted H S s z₁ g₁) (h₂ : SolvesShifted H S s z₂ g₂)
    (hJ₂ : IsUnit (1 - ((1 - s : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H S s z₂ g₂) (shiftedResolvent H S s z₂ g₂) * cplx S))) :
    WardPair S (1 - s) (specGap z₁ (conj z₂)) (traceGap g₁ fun x => conj (g₂ x))
      (twoRes (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)ᴴ) := by
  have hfix : g₂ = siteTraces (shiftedResolvent H S s z₂ g₂) := funext fun x => h₂.2 x
  obtain ⟨hu, hfix', -⟩ := QD.Lib.SolvesConj.solves_conj S s H hH z₂ g₂ h₂.1 hfix hJ₂
  have h₂' : SolvesShifted H S s (conj z₂) (fun x => conj (g₂ x)) := ⟨hu, fun x => congrFun hfix' x⟩
  rw [QD.Lib.InputchangeShared.res_conjTranspose hH]
  exact ward_pair h₁ h₂'

end QD.Inputchange
