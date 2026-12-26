module

public import QD.Proofs.Propagation.BadContactUsc
public import QD.Proofs.Propagation.DistOppClosed
public import QD.Lib.Walk

/-!
# Proposition 11.1, Step 3: the opposite-sign distance stays small after a contact time (upper parameter)

proof of Proposition 11.1 ("every inequality that could cause an exit is strict ... continuity"). At an upper parameter
(`η > 0`) the form of `distFromWalk` is coercive (`energyForm_coercive`, `Δ ≠ 0`), so `distFromWalk` is upper semicontinuous in
its data: if the value at the limit is below `y`, it is below `y` eventually along any filter on which the time, the trace
fields and the resolvents converge (`distFromWalk_eventually_lt`). With `l = 𝓝[≥] T` along a path continuous at a contact time
`T < s_fin` (`continuousAt_res_path`, `continuousAt_branchOf_path`) and the strict bound of `clause_dist` at `T`
(`cDist μ + C J^{-0.1} < ε_d`), the distance clause of the stop holds just after `T`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder

namespace QD.Propagation

open QD.Lib.BranchRegularity

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)}

/-- `Re Δ = η > 0` for two upper parameters at height `η`, so `Δ ≠ 0`. -/
lemma norm_specGap_pos {z₁ z₂ : ℂ} {η : ℝ} (h₁ : z₁.im = η) (h₂ : z₂.im = η) (hη : 0 < η) :
    0 < ‖specGap z₁ (conj z₂)‖ := by
  have hre : (specGap z₁ (conj z₂)).re = η := by
    unfold specGap
    rw [re_div_two_I, Complex.sub_im, Complex.conj_im, h₁, h₂]
    ring
  have := Complex.re_le_norm (specGap z₁ (conj z₂))
  linarith only [this, hre, hη]

/-- **Upper semicontinuity of `distFromWalk` at an upper parameter**, along any filter. -/
theorem distFromWalk_eventually_lt {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (𝒬 : Matrix Λ Λ ℂ) {z₁ z₂ : ℂ} {η : ℝ} (h₁ : z₁.im = η)
    (h₂ : z₂.im = η) (hη : 0 < η) {α : Type*} {l : Filter α} {tk : α → ℝ} {t : ℝ} (ht : Tendsto tk l (𝓝 t))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {g₁k g₂k : α → Λ → ℂ} {g₁ g₂ : Λ → ℂ}
    (hg₁ : Tendsto g₁k l (𝓝 g₁)) (hg₂ : Tendsto g₂k l (𝓝 g₂))
    {G₁k G₂k : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hG₁ : Tendsto G₁k l (𝓝 G₁)) (hG₂ : Tendsto G₂k l (𝓝 G₂)) {y : ℝ≥0∞}
    (hy : distFromWalk (walkMatrix c Λ) 𝒬 t z₁ (conj z₂) (mscOf z₁) (mscLowOf z₂) g₁ (fun x => conj (g₂ x))
      (twoRes G₁ G₂ᴴ) < y) :
    ∀ᶠ k in l, distFromWalk (walkMatrix c Λ) 𝒬 (tk k) z₁ (conj z₂) (mscOf z₁) (mscLowOf z₂) (g₁k k)
      (fun x => conj (g₂k k x)) (twoRes (G₁k k) (G₂k k)ᴴ) < y := by
  obtain ⟨B, hSB, hB, -, -⟩ := walk_facts (Λ := Λ) hc hdeg
  have hL := (QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hc hdeg).choose_spec.2.2.2.2.1
  have hτ : Tendsto (fun k => 1 - tk k) l (𝓝 (1 - t)) := tendsto_const_nhds.sub ht
  have hne : η = 0 → False := fun h => by linarith only [h, hη]
  have hden := re_den_pos (τ := 1 - t) h₁ h₂ hη.le (by linarith only [ht1]) fun hz => (hne hz).elim
  have hden' : specGap z₁ (conj z₂) + ((1 - t : ℝ) : ℂ) * vStarPair (mscOf z₁) (mscLowOf z₂) ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hden
    exact lt_irrefl 0 hden
  have hK := (continuousAt_walkKernel_opp (Λ := Λ) hc hdeg h₁ h₂ hη.le ht0 ht1 fun hz => (hne hz).elim).tendsto.comp ht
  have hv : Tendsto (fun k => traceGap (g₁k k) fun x => conj (g₂k k x)) l
      (𝓝 (traceGap g₁ fun x => conj (g₂ x))) := by
    unfold traceGap
    refine tendsto_pi_nhds.2 fun x => ?_
    refine Tendsto.div_const (Tendsto.sub ((continuous_apply x).tendsto _ |>.comp hg₁) ?_) _
    exact (Complex.continuous_conj.tendsto _).comp ((continuous_apply x).tendsto _ |>.comp hg₂)
  have hX := ((continuous_twoRes₂ (Λ := Λ) (M := M)).tendsto _).comp (hG₁.prodMk_nhds
    ((continuous_id.matrix_conjTranspose.tendsto _).comp hG₂))
  exact distOpp_eventually_lt_of_gap hSB hB hL 𝒬 (norm_specGap_pos h₁ h₂ hη) hτ (by linarith only [ht1]) hden' hv hX
    hK hy

end QD.Propagation
