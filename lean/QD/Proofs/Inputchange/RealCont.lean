module

public import QD.Proofs.Inputchange.Setup
public import QD.Statements.M1.M1Two
public import QD.Lib.RealTransform

/-!
# Proposition 12.3: the two deterministic continuations

"Both endpoints are therefore in the neighborhood of Lemma 5.14. Applying (5.52) gives the assertion about `𝓕` for
every `0 < τ' ≤ τ`." `cont_bound`: Lemma 5.14 at `s` and `s' = 1 - τ'`, written with the remaining time `τ'` and the continuation
`continuation S (τ - τ')`: the four inverses exist and `‖𝓕' - 𝓕‖ ≤ Cρ` when `‖[𝒞]‖_τ + ‖[T]‖ ≤ ρ`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)}

/-- **The continuations at a real parameter** (Lemma 5.14). -/
theorem cont_bound (hTwo : QD.M1Two.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc : cstar ≤ 1 / 12) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ 𝒢 : Finpartition Λ,
      ∀ {E : ℝ}, -2 < E → E < 2 → ∀ {s : ℝ}, 0 ≤ s → s < 1 →
      ∀ {v v' : Λ → ℝ} {X X' : Matrix Λ Λ ℝ},
      (∀ x, 0 < v x) → (∀ x y, 0 ≤ X x y) → WardPair (walkMatrix c Λ) (1 - s) 0 (fun x => (v x : ℂ)) (cplx X) →
      IsUnit (1 + ((1 - s : ℝ) : ℂ) • (cplx X * (1 - cplx (walkMatrix c Λ)))) →
      relError (walkMatrix c Λ) (1 - s) (transformT (cellAverage 𝒢) (1 - s) 0 (vStarReal E : ℂ) fun x => (v x : ℂ))
          (cplx X) + ENNReal.ofReal (matOpNorm
            (transformT (cellAverage 𝒢) (1 - s) 0 (vStarReal E : ℂ) (fun x => (v x : ℂ)) - 1)) ≤ ENNReal.ofReal c₀ →
      (∀ x, 0 < v' x) → (∀ x y, 0 ≤ X' x y) →
      WardPair (walkMatrix c Λ) (1 - s) 0 (fun x => (v' x : ℂ)) (cplx X') →
      IsUnit (1 + ((1 - s : ℝ) : ℂ) • (cplx X' * (1 - cplx (walkMatrix c Λ)))) →
      relError (walkMatrix c Λ) (1 - s) (transformT (cellAverage 𝒢) (1 - s) 0 (vStarReal E : ℂ) fun x => (v' x : ℂ))
          (cplx X') + ENNReal.ofReal (matOpNorm
            (transformT (cellAverage 𝒢) (1 - s) 0 (vStarReal E : ℂ) (fun x => (v' x : ℂ)) - 1)) ≤ ENNReal.ofReal c₀ →
      ∀ {ρ : ℝ}, 0 ≤ ρ →
      relNorm (energyForm (walkMatrix c Λ) (1 - s) 0)
          (comparisonC (transformT (cellAverage 𝒢) (1 - s) 0 (vStarReal E : ℂ) fun x => (v x : ℂ))
              (transfer (walkMatrix c Λ) (1 - s) (cplx X)) -
            comparisonC (transformT (cellAverage 𝒢) (1 - s) 0 (vStarReal E : ℂ) fun x => (v' x : ℂ))
              (transfer (walkMatrix c Λ) (1 - s) (cplx X'))) +
        ENNReal.ofReal (matOpNorm (transformT (cellAverage 𝒢) (1 - s) 0 (vStarReal E : ℂ) (fun x => (v x : ℂ)) -
          transformT (cellAverage 𝒢) (1 - s) 0 (vStarReal E : ℂ) fun x => (v' x : ℂ))) ≤ ENNReal.ofReal ρ →
      ∀ τ' : ℝ, 0 < τ' → τ' ≤ 1 - s →
        IsUnit (1 - ((1 - s - τ' : ℝ) : ℂ) • (cplx X * cplx (walkMatrix c Λ))) ∧
        IsUnit (1 - ((1 - s - τ' : ℝ) : ℂ) • (cplx X' * cplx (walkMatrix c Λ))) ∧
        IsUnit (1 + (τ' : ℂ) • (continuation (walkMatrix c Λ) (1 - s - τ') (cplx X) * (1 - cplx (walkMatrix c Λ)))) ∧
        IsUnit (1 + (τ' : ℂ) • (continuation (walkMatrix c Λ) (1 - s - τ') (cplx X') * (1 - cplx (walkMatrix c Λ)))) ∧
        matOpNorm (transfer (walkMatrix c Λ) τ' (continuation (walkMatrix c Λ) (1 - s - τ') (cplx X')) -
          transfer (walkMatrix c Λ) τ' (continuation (walkMatrix c Λ) (1 - s - τ') (cplx X))) ≤ C * ρ := by
  obtain ⟨c₀, C, hc₀, hC, h⟩ := hTwo cstar hc0 hc
  refine ⟨c₀, C, hc₀, hC, fun Λ hΛ c hcs hdeg 𝒢 E hE1 hE2 s hs0 hs1 v v' X X' hv hX hW hU hsm hv' hX' hW' hU' hsm'
    ρ hρ hrd τ' hτ' hτ's => ?_⟩
  have e1 : (1 - τ') - s = 1 - s - τ' := by ring
  have e2 : 1 - (1 - τ') = τ' := by ring
  obtain ⟨u1, u2, u3, u4, k⟩ := h Λ hΛ c hcs hdeg 𝒢 E hE1 hE2 s (1 - τ') hs0 (by linarith) (by linarith) v v' X X'
    ⟨hv, hX, hW, hU, hsm⟩ ⟨hv', hX', hW', hU', hsm'⟩
  rw [e1, e2] at u3 u4 k
  rw [e1] at u1 u2
  refine ⟨u1, u2, u3, u4, ?_⟩
  have k1 := (le_add_right (le_add_left le_rfl)).trans k
  have k2 := k1.trans (mul_le_mul_right hrd _)
  rw [← ENNReal.ofReal_mul hC.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at k2
  rw [QD.Lib.matOpNorm_sub_rev] at k2
  exact k2

end QD.Inputchange
