module

public import QD.Proofs.M8Square.PathVal

/-!
# Lemma 13.10, item (6): the last reached side of a sample, case by case

One sample `ω ∉ N₀` with `RL s₀`, a target `(s, side)` in stretch `k` (`exists_target`), `m` the last stretch `≤ k` whose
event holds (`E` decreasing, `exists_last`). The statement's `pst ω` is identified (`eq_of_isLast`) and `f` bounded:
* `bound_start`: `pst = (s₀, false)` (the target `(s₀, false)`, or `RR s₀` fails): the initial estimate;
* `bound_stopR`: `ω ∈ E_m \ E'_m` (the clauses fail at `a_m⁺`): `pst = (a_m, true)`, `right_val`;
* `bound_run_lt`: `ω ∈ E'_m`, `m < k`: `pst = (ρ_m, false)`, `run_val` with `y_m`;
* `bound_run_eq`: `ω ∈ E'_k`: `pst = (s, true)` inside the stretch, `(s_fin, true)` reached (`right_val` with the jump at `a_K`),
  or `(min s ρ_k, false)`; `run_val` with `z_k(u)`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.M8SquareShared

variable {d : Det} {X : Setting d} {Kc : DriftConsts}

lemma Setting.Hside_true (ω : X.Ω) (t : ℝ) :
    X.Hside ω t true = M8.comparisonPath d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) t := by
  simp only [Setting.Hside, ↓reduceIte]

lemma Setting.Hside_false (ω : X.Ω) (t : ℝ) :
    X.Hside ω t false = M8.comparisonPathLeft d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) t := by
  simp only [Setting.Hside, Bool.false_eq_true, ↓reduceIte]

lemma Setting.upper_of_pst {j : ℕ} {s : ℝ} {side : Bool} {pst : X.Ω → ℝ × Bool} {gst : X.Ω → d.Λ → ℂ}
    (hpst : X.PstSpec j s side pst gst) {ω : X.Ω} (hRL : X.RL ω d.s₀) {t : ℝ} {sd : Bool} (hp : pst ω = (t, sd)) :
    IsUpperSolution (X.Hside ω t sd) d.S t (M8.param d.E d.ℓ j) (gst ω) := by
  have := (hpst ω hRL).2.2.2.2
  simpa only [hp] using this

namespace GridIdent

variable {G : GridPart X.P'} {ρ : ℕ → X.Ω → ℝ≥0} {N₀ : Set X.Ω} (hI : GridIdent X G Kc ρ N₀)
include hI

/-- `stop` at a real time. -/
lemma not_rl {ω : X.Ω} (hRL : X.RL ω d.s₀) (hN : ω ∉ N₀) {i : ℕ} (hi : i < G.K) (hω : ω ∈ G.E i) {t : ℝ}
    (h1 : (G.a i : ℝ) < t) (h2 : t ≤ G.a (i + 1)) (hρ : ω ∈ G.E' i → (ρ i ω : ℝ) < t) : ¬ X.RL ω t := by
  have ht0 : 0 ≤ t := (G.a i).2.trans h1.le
  have := hI.stopL ω hRL hN i hi hω t.toNNReal
    (by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht0]; exact h1)
    (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht0]; exact h2)
    (fun h => by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht0]; exact hρ h)
  rwa [Real.coe_toNNReal _ ht0] at this

/-- **`pst = (s₀, false)`**: the initial estimate. -/
lemma bound_start (hstab : QD.Stability.Stmt) (hD : DetHyp d) {j : ℕ} (hj : j ≤ d.jfin) {s : ℝ} {side : Bool}
    {pst : X.Ω → ℝ × Bool} {gst : X.Ω → d.Λ → ℂ} (hpst : X.PstSpec j s side pst gst) {k : ℕ} {u : ℝ≥0} {ω : X.Ω}
    (hRL : X.RL ω d.s₀) (hp : pst ω = (d.s₀, false)) :
    X.fval j pst gst ω ≤ (1 + Kc.Cf) * 36 * d.nobs ^ 5 + (1 + Kc.Cf⁻¹) * (G.chainTerm j k u ω + G.jumpK j ω) := by
  have hn := hI.num
  have e0 : ((G.a 0 : ℝ≥0) : ℝ) = d.s₀ := hI.a0
  rw [← e0] at hp
  have hg := X.upper_of_pst hpst hRL hp
  rw [fval_eq_sel hstab hD hn hRL hp (hI.a_lt_one 0).le hg, Setting.Hside_false, e0]
  refine hI.le_rhs_of_le_c₀ ((left_sel_le_start hstab hD hn hRL hj).trans ?_)
  have := hn.hCf
  have : 0 ≤ Kc.Cf * 36 * d.nobs ^ 5 := by positivity
  linarith

/-- **Stopped at the right side of `a_m`** (the clauses fail at `a_m⁺`). -/
lemma bound_stopR (hstab : QD.Stability.Stmt) (hD : DetHyp d) (hJH : JumpHyp d) {j : ℕ} (hj : j ≤ d.jfin) {s : ℝ}
    {side : Bool} {pst : X.Ω → ℝ × Bool} {gst : X.Ω → d.Λ → ℂ} (hpst : X.PstSpec j s side pst gst) {k : ℕ}
    (hkK : k < G.K) {u : ℝ≥0} (hak : (G.a k : ℝ) ≤ s) (hsk : s ≤ G.a (k + 1))
    (hsa : side = false → s = d.s₀ ∨ (G.a k : ℝ) < s) (h0 : ¬ (side = false ∧ s = d.s₀)) {ω : X.Ω} (hN : ω ∉ N₀)
    (hRL : X.RL ω d.s₀) {m : ℕ} (hmk : m ≤ k) (hreach : ∀ i ≤ m, ω ∈ G.E i)
    (hstop : ∀ i, m < i → i ≤ k → ω ∉ G.E i) (hE' : ω ∉ G.E' m) :
    X.fval j pst gst ω ≤ (1 + Kc.Cf) * 36 * d.nobs ^ 5 + (1 + Kc.Cf⁻¹) * (G.chainTerm j k u ω + G.jumpK j ω) := by
  have hn := hI.num
  have hmK : m < G.K := hmk.trans_lt hkK
  have hRRa : X.RR ω (G.a m) := (hI.rr ω hRL hN m hmK.le).1 (hreach m le_rfl)
  have ham : (G.a m : ℝ) ≤ s := (NNReal.coe_le_coe.2 (hI.mono hmk)).trans hak
  have hlast : IsLast (reachedSide (X.RL ω) (X.RR ω)) (s, side) ((G.a m : ℝ), true) := by
    refine isLast_right (X.rr_iff ω) hRRa ?_ fun t h1 h2 => ?_
    · rcases ham.lt_or_eq with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h, fun _ => ?_⟩
        by_contra hs
        rcases hsa (by simpa using hs) with h' | h'
        · exact h0 ⟨by simpa using hs, h'⟩
        · exact absurd (h ▸ (NNReal.coe_le_coe.2 (hI.mono hmk))) (not_le.2 h')
    · by_cases ht : t ≤ G.a (m + 1)
      · exact hI.not_rl hRL hN hmK (hreach m le_rfl) h1 ht fun h => absurd h hE'
      · push Not at ht
        have hmk' : m < k := by
          by_contra hc
          have : m = k := le_antisymm hmk (not_lt.1 hc)
          subst this
          linarith
        intro hRLt
        exact hI.not_rl hRL hN hmK (hreach m le_rfl) (NNReal.coe_lt_coe.2 (hI.a_lt_succ hmK)) le_rfl
          (fun h => absurd h hE') (rl_mono (X.rl_iff ω) hRLt ht.le)
  have hp : pst ω = ((G.a m : ℝ), true) := eq_of_isLast (X.isLast_pst hpst hRL) hlast
  have hg := X.upper_of_pst hpst hRL hp
  rw [fval_eq_sel hstab hD hn hRL hp (hI.a_lt_one m).le hg, Setting.Hside_true]
  rw [Setting.Hside_true] at hg
  refine hI.right_val hstab hD hJH hj hmK.le hN hRL (hreach m le_rfl) hg ?_
  by_cases hi : G.i₀ j ≤ m
  · exact Or.inl ((GridIdent.chain_le_x (G := G) (u := u) hi hmk hreach hstop hE').trans
      (le_add_of_nonneg_right (jumpK_nonneg j ω)))
  · refine Or.inr ?_
    rw [hI.a_eq]
    exact (hI.height_lt_of_lt_i0 hmK hi).le

end GridIdent

end QD.M8Square
