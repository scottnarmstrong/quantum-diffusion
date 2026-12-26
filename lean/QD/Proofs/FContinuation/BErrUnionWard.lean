module

public import QD.Proofs.FContinuation.BErrUnionDv
public import QD.Statements.M1.WardPairClaim
public import QD.Lib.SolvesConj
public import QD.Lib.ModDirection

/-!
# Proposition 11.5, part (b): the Ward pair of the data at a real parameter

§5.4 (`WardPairClaim`), used at the proof of Proposition 11.5. At a real parameter `z = E` the data of the conjugate
pair is `X⁺ = twoRes G Gᴴ` with `v = (g - conj g)/(2i)`; `Gᴴ` is the shifted resolvent at `conj z = z` with the trace field
`conj g` (`SolvesConj`), so `WardPairClaim` for the two solutions gives the Ward pair at `τ = 1 - t` with `Δ = specGap z z̄ = 0`
(`wardPair_real`). On the branch of Proposition 5.1 at a real parameter the trace field solves the equation (`solves_of_branch`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.FContinuation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- On the branch at a real parameter, the trace field solves (5.1). -/
lemma solves_of_branch {S : Matrix Λ Λ ℝ} {t : ℝ} {z : ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (hb : M4.IsStabilityBranch H S t z g) (hz : z.im = 0) : SolvesShifted H S t z g := by
  rcases hb with h | h
  · exact h.2.1
  · have e : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [hz])
    have := h.2.2.1
    rwa [e] at this

/-- **The Ward pair of the data at a real parameter** (`WardPairClaim` with the solutions at `z` and `conj z`).
-/
lemma wardPair_real (hward : QD.WardPairClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ}
    (hz : z.im = 0) {g : Λ → ℂ} (hsol : SolvesShifted H (walkMatrix c Λ) t z g) :
    WardPair (walkMatrix c Λ) (1 - t) 0 (traceGap g fun x => conj (g x))
      (twoRes (shiftedResolvent H (walkMatrix c Λ) t z g) (shiftedResolvent H (walkMatrix c Λ) t z g)ᴴ) := by
  set S := walkMatrix c Λ
  have hG : shiftedResolvent H S t (conj z) (fun x => conj (g x)) = (shiftedResolvent H S t z g)ᴴ := by
    rw [shiftedResolvent, shiftedResolvent, ← QD.Lib.SolvesConj.shiftedArg_conjTranspose S t H hH,
      Matrix.conjTranspose_nonsing_inv]
  have hsol' : SolvesShifted H S t (conj z) (fun x => conj (g x)) := by
    refine ⟨?_, fun x => ?_⟩
    · rw [← QD.Lib.SolvesConj.shiftedArg_conjTranspose S t H hH]
      exact hsol.1.star
    · rw [hG]
      have h := congrFun (QD.Lib.siteTraces_conjTranspose (shiftedResolvent H S t z g)) x
      have h2 : siteTraces (shiftedResolvent H S t z g) x = g x := (hsol.2 x).symm
      change conj (g x) = siteTraces _ x
      rw [h]
      change conj (g x) = star (siteTraces (shiftedResolvent H S t z g) x)
      rw [h2]
      rfl
  have hW := ((hward cstar hc0 hc1 Λ hbox c hc hdeg t ht0 ht1).1 M hM H hH z (conj z) g _ hsol hsol').1
  have hΔ : specGap z (conj z) = 0 := by
    rw [specGap, Complex.sub_conj, hz]
    simp
  rw [hG, hΔ] at hW
  exact hW

end QD.FContinuation
