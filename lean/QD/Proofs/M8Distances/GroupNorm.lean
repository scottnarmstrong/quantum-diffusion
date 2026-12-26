module

public import QD.Proofs.M8Distances.CircBound
public import QD.Proofs.M8Distances.FactorBounds
public import QD.Proofs.M8Distances.Jump
public import QD.Lib.SiteBounds

/-!
# Lemma 13.8: each group derivative of `C°` has norm `O(ℓ_in^{-900})` (proof of Lemma 13.8)

"By (13.17) and (13.18) each such derivative has norm at most `ℓ_in^{-800}`, since `τh² ≤ 1`, the coefficient of the
trace in `T_τ` of (5.25) is bounded and the distance bounds `‖T_τ - Id‖` by `Cμ`."

* `QD.Lib.M8DistShared.norm_siteTrace_le_siteProj`, `norm_pairGap_le_of_jump`: the order-zero clause `‖P_x dG P_y‖ ≤ B` of (13.17) gives
  `|dvₓ| ≤ |⟨dG⟩ₓ| ≤ ‖P_x dG P_x‖ ≤ B`.
* `pairGap_eq_traceGap`: at a solution, the trace gap of the conjugate pair is `(g - ḡ)/2i`.
* `norm_circDeriv_group_le`: at a time with distance from the walk `≤ μ ≤ 1`, in the bulk `|Re z| ≤ A < 2`,
  `0 < Im z ≤ 1`, `‖circDeriv G D‖ ≤ circConst A · (B₁ + B₂)` when `‖P_x D P_x‖ ≤ B₁` and `τ‖𝒳(D, G^*) + 𝒳(G, D^*)‖ ≤ B₂`.
  The constant depends on `A` only (through `v_* ≥ √((4 - A²)/64)`); with `B₁ = ℓ_in^{-1000}` and `B₂ = ℓ_in^{-900}`
  (`τh² ≤ 1`) this is the bound `ℓ_in^{-800}` of the paper for large `ℓ_in`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The order-zero clause of (13.17) bounds the trace gap of the derivative. -/
lemma norm_pairGap_le_of_jump {dG : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L ht B : ℝ} {qs q : ℕ}
    (h : ∀ k ∈ M8.ordersUpTo q,
      ∀ x y : Λ, matOpNorm (siteProj M x * orbDisplaceNorm (QD.M3.jumpDenominators L ht qs) k dG * siteProj M y) ≤ B)
    (x : Λ) : ‖siteProj M x * dG * siteProj M x‖ ≤ B := by
  have h0 := h 0 (zero_mem_ordersUpTo q) x x
  rwa [QD.Lib.OrbDisplaceZero.orbDisplaceNorm_zero (jumpDenominators_zero L ht qs)] at h0

/-- At a solution, the trace gap of the conjugate pair is `(g - ḡ)/2i`. -/
lemma pairGap_eq_traceGap {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} {g : Λ → ℂ}
    (hg : SolvesShifted H S s z g) : pairGap (shiftedResolvent H S s z g) = traceGap g fun x => conj (g x) := by
  have hfix : g = siteTraces (shiftedResolvent H S s z g) := funext hg.2
  rw [pairGap, QD.Lib.siteTraces_conjTranspose, ← hfix]
  rfl

end QD.M8Distances
