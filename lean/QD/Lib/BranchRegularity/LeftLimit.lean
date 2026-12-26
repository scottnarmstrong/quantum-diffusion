module

public import QD.Lib.BranchRegularity.OkRight
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Persistence: left limits at the exit and at the corrections

Proposition 8.11, Definition 8.10, §8.2 (Definition 8.10, (P3)). If the bounds hold at the times before `t` and the
input has the left limit `H⁻` at `t` (the value before the jump at a correction, the value at `t` elsewhere), the branch exists
at `(H⁻, t)` and the trace fields and resolvents converge to those of the branch as `u ↑ t` (every subsequence has a subsequence
converging to the branch, `QD.Lib.BranchRegularity.branch_limit_eq`, which is unique).
(Moved from the proof of Proposition 8.11.)
-/

@[expose] public section

open Filter Topology
open scoped Matrix NNReal

namespace QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The left limit at a time before which the bounds hold.** -/
theorem tendsto_left_of_okAt (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {cont : Bool} {n : ℕ} {L R ε₂ E η δ J : ℝ} {sIn sFin : ℝ≥0} {qpol qstar : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {qmax : ℝ≥0 → ℕ} {g₀ : Λ → ℂ} {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {H' : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Λ → ℂ}
    (hR : 0 < R) (hη : 0 ≤ η) (hE : E ^ 2 ≤ 4) (hδ : 0 < δ)
    (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖) (hε : 2 * ε₂ < δ)
    {t : ℝ≥0} (ht0 : 0 < t) (ht1 : (t : ℝ) ≤ 1) (htη : η = 0 → (t : ℝ) < 1)
    {Hp : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gp : Λ → ℂ} (hH : Tendsto H' (𝓝[<] t) (𝓝 Hp))
    (hHerm : Hp.IsHermitian)
    (hgp : (∃ g', M4.IsStabilityBranch Hp (walkMatrix c Λ) t ⟨E, η⟩ g') →
      M4.IsStabilityBranch Hp (walkMatrix c Λ) t ⟨E, η⟩ gp)
    (hok : ∀ᶠ u : ℝ≥0 in 𝓝[<] t, okAt cont n L R ε₂ η (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) ⟨E, η⟩
      (walkMatrix c Λ) J sIn sFin qpol qstar Cd further qmax g₀ G₀ H' g (u : ℝ)) :
    M4.IsStabilityBranch Hp (walkMatrix c Λ) t ⟨E, η⟩ gp ∧ Tendsto g (𝓝[<] t) (𝓝 gp) ∧
      Tendsto (fun u => shiftedResolvent (H' u) (walkMatrix c Λ) u ⟨E, η⟩ (g u)) (𝓝[<] t)
        (𝓝 (shiftedResolvent Hp (walkMatrix c Λ) t ⟨E, η⟩ gp)) := by
  set S := walkMatrix c Λ
  set z : ℂ := ⟨E, η⟩
  have hm : η = 0 → (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) = mscBoundary E :=
    fun h0 => ite_eq_right (by rw [h0]; exact lt_irrefl 0)
  -- along a sequence of good times converging to `t` from the left, a subsequence converges to the branch
  have key : ∀ u : ℕ → ℝ≥0, Tendsto u atTop (𝓝[<] t) → ∃ N, M4.IsStabilityBranch Hp S t z gp ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => g (u (φ k + N))) atTop (𝓝 gp) := by
    intro u hu
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hu.eventually hok).and (hu.eventually self_mem_nhdsWithin))
    have hv : Tendsto (fun k => u (k + N)) atTop (𝓝[<] t) := hu.comp (tendsto_add_atTop_nat N)
    have hv' : Tendsto (fun k => ((u (k + N) : ℝ≥0) : ℝ)) atTop (𝓝 (t : ℝ)) :=
      (NNReal.continuous_coe.tendsto t).comp (tendsto_nhdsWithin_iff.1 hv).1
    have hok' := fun k => (hN (k + N) (Nat.le_add_left N k)).1
    have hlt := fun k => (hN (k + N) (Nat.le_add_left N k)).2
    simp only [okAt, Real.toNNReal_coe] at hok'
    obtain ⟨hbr, φ, hφ, hgφ, -⟩ := branch_limit_eq hstab hc0 hc1 hbox hc hdeg hM hR hη hE hδ hlam hε hm hv'
      (fun k => ⟨(u (k + N)).2, (NNReal.coe_le_coe.2 (le_of_lt (hlt k))).trans ht1⟩) htη (hH.comp hv) hHerm hgp
      (fun k => (hok' k).1) (fun k => (hok' k).2.2.2.1)
    exact ⟨N, hbr, φ, hφ, hgφ⟩
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
  obtain ⟨u₀, hu₀⟩ := exists_seq_tendsto (𝓝[<] t)
  have hbr : M4.IsStabilityBranch Hp S t z gp := (key u₀ hu₀).choose_spec.1
  have hg : Tendsto g (𝓝[<] t) (𝓝 gp) := by
    refine tendsto_of_subseq_tendsto fun u hu => ?_
    obtain ⟨N, -, φ, -, hgφ⟩ := key u hu
    exact ⟨fun k => φ k + N, hgφ⟩
  have hunit : IsUnit (shiftedArg Hp S t z gp) := by
    rcases hbr with h | ⟨hz, h⟩
    · exact h.2.1.1
    · have e : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [hz])
      have := h.2.1.1
      rwa [e] at this
  have h2 : Tendsto (fun u : ℝ≥0 => (H' u, (u : ℝ), g u)) (𝓝[<] t) (𝓝 (Hp, (t : ℝ), gp)) :=
    hH.prodMk_nhds ((((NNReal.continuous_coe.tendsto t).mono_left nhdsWithin_le_nhds)).prodMk_nhds hg)
  have h3 := (continuousAt_shiftedResolvent (S := S) (z := z) (q := (Hp, (t : ℝ), gp)) hunit).tendsto.comp h2
  exact ⟨hbr, hg, h3⟩

end QD.Lib.BranchRegularity
