module

public import QD.Proofs.M8DampingClaim.MainMem
public import QD.Proofs.M8DampingClaim.FarCut
public import QD.Lib.BranchRegularity.Closed

/-!
# Main part of (13.21): the condition `Q₀` of the stretch stop (proof of Lemma 13.8)

The good set of the level stop (`MainLevel`, `MainMem`) carries a condition `Q₀` implied by the stop clauses at every upper
solution and closed along limits. Here `Q₀ = stretchQ`: at times `u < 1`, the fourth-power bound (7.1) with
`υ = ℓ_in^{-0.04}` (`M3.FourthPowerHyp`, the hypothesis of Lemma 7.13) and the far blocks at distance `≥ d` with the value of
the block test at `q_* eᵢ` (`FarBlocks`, for the far coefficients of `FarCut`). Both come from clause (iii) (`M8.JumpTestsStrict`):
the fourth-power test is `∑ p² < 𝗐 = ℓ_in^{-0.08}h² = (υh)²`, the far blocks are `farBlocks_of_jumpTests`. `DataBounds` needs no
condition (it is `M4.EvolutionCore` of the good set plus deterministic sizes).

**Names.** `stretchQ`, `qClosed_stretchQ`, `stretchQ_of_clauses`, `sq_upsilonJump`.
-/

@[expose] public section

open Filter Topology Set
open scoped Matrix NNReal ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M8DampingClaim

open QD.Lib.M8GoodSet

open QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The condition `Q₀` of the stretch stop (see the module docstring). -/
def stretchQ (c : Cond) (E' η ℓin d : ℝ) (qstar : ℕ) :
    ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop :=
  fun u A _ g => u < 1 →
    M3.FourthPowerHyp (M4.upsilonJump ℓin) (heightLength (1 - u) η) (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) ∧
    FarBlocks d (M4.bJump ℓin * M3.jumpDenominators ℓin (heightLength (1 - u) 0) qstar qstar / d ^ qstar)
      (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)

/-- **`Q₀` is closed along limits.** -/
lemma qClosed_stretchQ (c : Cond) {E' η ℓin d : ℝ} (hη : 0 < η) (qstar : ℕ) :
    QClosed (Λ := Λ) (M := M) c E' η (stretchQ c E' η ℓin d qstar) := by
  intro uk Ak A₀k gk u A A₀ g hu _ _ _ hG _ _ hQ hu1
  have hev : ∀ᶠ k in atTop, uk k < 1 := hu.eventually (gt_mem_nhds hu1)
  have hQk : ∀ᶠ k in atTop, _ := hev.mono fun k hk => hQ k hk
  have hh : Tendsto (fun k => heightLength (1 - uk k) η) atTop (𝓝 (heightLength (1 - u) η)) :=
    (continuousAt_heightLength (by linarith)).tendsto.comp hu
  have hh0 : Tendsto (fun k => heightLength (1 - uk k) 0) atTop (𝓝 (heightLength (1 - u) 0)) :=
    (continuousAt_heightLength (by linarith)).tendsto.comp hu
  refine ⟨fun G' hG' x₀ ψ hψ => ?_, fun x y hxy => ?_⟩
  · have hGk : Tendsto (fun k => if G' = shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g then
        shiftedResolvent (Ak k) (walkMatrix c Λ) (uk k) ⟨E', η⟩ (gk k)
        else (shiftedResolvent (Ak k) (walkMatrix c Λ) (uk k) ⟨E', η⟩ (gk k))ᴴ) atTop (𝓝 G') := by
      rcases hG' with e | e
      · simp only [e, ↓reduceIte]
        exact hG
      · by_cases e' : G' = shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g
        · simp only [e', ↓reduceIte]
          exact e' ▸ hG
        · simp only [e', ↓reduceIte]
          rw [Set.mem_singleton_iff.1 e]
          exact (continuous_id.matrix_conjTranspose.tendsto _).comp hG
    have hL : Tendsto (fun k => √(∑ x, M3.columnWeight (if G' = shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g then
        shiftedResolvent (Ak k) (walkMatrix c Λ) (uk k) ⟨E', η⟩ (gk k)
        else (shiftedResolvent (Ak k) (walkMatrix c Λ) (uk k) ⟨E', η⟩ (gk k))ᴴ) x₀ ψ x ^ 2)) atTop
        (𝓝 (√(∑ x, M3.columnWeight G' x₀ ψ x ^ 2))) := by
      refine (Real.continuous_sqrt.tendsto _).comp (tendsto_finsetSum _ fun x _ => ?_)
      exact (((continuous_columnWeight x₀ ψ x).tendsto _).comp hGk).pow 2
    refine le_of_tendsto_of_tendsto hL (hh.const_mul _) (hQk.mono fun k hk => ?_)
    refine hk.1 _ ?_ x₀ ψ hψ
    by_cases e' : G' = shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g
    · simp only [e', ↓reduceIte]
      exact Set.mem_insert _ _
    · simp only [e', ↓reduceIte]
      exact Set.mem_insert_of_mem _ rfl
  · have hL : Tendsto (fun k => ‖block (shiftedResolvent (Ak k) (walkMatrix c Λ) (uk k) ⟨E', η⟩ (gk k)) x y‖) atTop
        (𝓝 ‖block (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) x y‖) :=
      (continuous_norm.tendsto _).comp (((continuous_block x y).tendsto _).comp hG)
    have hR : Tendsto (fun k => M4.bJump ℓin * M3.jumpDenominators ℓin (heightLength (1 - uk k) 0) qstar qstar / d ^ qstar)
        atTop (𝓝 (M4.bJump ℓin * M3.jumpDenominators ℓin (heightLength (1 - u) 0) qstar qstar / d ^ qstar)) :=
      (((continuousAt_jumpDenominators qstar qstar).tendsto.comp hh0).const_mul _).div_const _
    exact le_of_tendsto_of_tendsto hL hR (hQk.mono fun k hk => hk.2 x y hxy)

/-- `𝗐 = ℓ_in^{-0.08} h² = (υh)²` with `υ = ℓ_in^{-0.04}`. -/
lemma sq_upsilonJump {L : ℝ} (hL : 0 ≤ L) (h : ℝ) : M4.wJump L h = (M4.upsilonJump L * h) ^ 2 := by
  rw [M4.wJump, M4.upsilonJump, mul_pow, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hL]
  norm_num

variable {cstar : ℝ} {c : Cond} {𝒬 : Matrix Λ Λ ℂ} {μ E ℓ ℓin : ℝ} {qpol qstar qmax : ℕ}

/-- **The clauses give `Q₀`** at every upper solution (the hypothesis `hQ₀` of `mem_levelSet_of_reached`). -/
theorem stretchQ_of_clauses (hstab : QD.Stability.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin)
    {E' η : ℝ} (hz : M8.param E ℓ j = ⟨E', η⟩) (hη : 0 ≤ η) (hL : 0 < ℓin) {d : ℝ} (hd : 0 < d) (hq : qstar ≤ qmax) :
    ∀ (u : ℝ) (A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ), 0 ≤ u → u ≤ 1 → A.IsHermitian →
      M8.StopClausesAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar A₀ g₀ u A qmax →
      ∀ g, IsUpperSolution A (walkMatrix c Λ) u ⟨E', η⟩ g → stretchQ c E' η ℓin d qstar u A A₀ g := by
  intro u A A₀ g₀ hu0 hu1 hA hcl g hg hu1'
  obtain ⟨g', hg', -, -, -, -, htest, -⟩ := hcl j hj
  rw [hz] at hg' htest
  have e : g' = g := branch_unique hstab hc0 hc1 hbox hc hdeg hM hA hu0 hu1 (Or.inl hg') (Or.inl hg)
  subst e
  have hγ : 0 < M3.jumpDenominators ℓin (heightLength (1 - u) 0) qstar qstar :=
    jumpDenominators_pos hL (heightLength_pos (by linarith)) _ _
  refine ⟨fun G' hG' x₀ ψ hψ => ?_, farBlocks_of_jumpTests htest hq hγ hd⟩
  have h1 := ((htest G' hG').1 x₀ ψ hψ).1
  have hυ : 0 ≤ M4.upsilonJump ℓin * heightLength (1 - u) η :=
    mul_nonneg (Real.rpow_nonneg hL.le _) (Real.rpow_nonneg (by linarith) _)
  rw [sq_upsilonJump hL.le] at h1
  calc √(∑ x, M3.columnWeight G' x₀ ψ x ^ 2) ≤ √((M4.upsilonJump ℓin * heightLength (1 - u) η) ^ 2) :=
        Real.sqrt_le_sqrt h1.le
    _ = _ := Real.sqrt_sq hυ

end QD.M8DampingClaim
