module

public import QD.Proofs.M8Square.PathCases

/-!
# Lemma 13.10, item (6): `path_claim`

The running stretches (`bound_run_lt`, `bound_run_eq`), the pathwise bound of one
sample (`path_bound`: off `RL s₀` `f = 0`; else `pst = (s₀, false)` or the last stretch `m ≤ k` whose event holds decides), and
**`path_claim`**: for the target stretch `k` of `(s, side)` and `u = s`, off `N₀`,
`f ≤ (1 + C_f)36n_obs⁵ + (1 + C_f⁻¹)(chainTerm + jumpK)`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.M8SquareShared

variable {d : Det} {X : Setting d} {Kc : DriftConsts}

namespace GridIdent

variable {G : GridPart X.P'} {ρ : ℕ → X.Ω → ℝ≥0} {N₀ : Set X.Ω} (hI : GridIdent X G Kc ρ N₀)
include hI

/-- **Running in stretch `m < k`**: `pst = (ρ_m, false)`. -/
lemma bound_run_lt (hstab : QD.Stability.Stmt) (hD : DetHyp d) {j : ℕ} (hj : j ≤ d.jfin) {s : ℝ} {side : Bool}
    {pst : X.Ω → ℝ × Bool} {gst : X.Ω → d.Λ → ℂ} (hpst : X.PstSpec j s side pst gst) {k : ℕ} (hkK : k < G.K)
    {u : ℝ≥0} (hak : (G.a k : ℝ) ≤ s) {ω : X.Ω} (hN : ω ∉ N₀) (hRL : X.RL ω d.s₀) {m : ℕ} (hmk : m < k)
    (hreach : ∀ i ≤ m, ω ∈ G.E i) (hstop : ∀ i, m < i → i ≤ k → ω ∉ G.E i) (hE' : ω ∈ G.E' m) :
    X.fval j pst gst ω ≤ (1 + Kc.Cf) * 36 * d.nobs ^ 5 + (1 + Kc.Cf⁻¹) * (G.chainTerm j k u ω + G.jumpK j ω) := by
  have hn := hI.num
  have hmK : m < G.K := hmk.trans hkK
  obtain ⟨hpos, hstopR⟩ := hI.stopR ω hRL hN m hmK hE'
  have hρb := (hI.hρ m ω).2
  have hnRR : ¬ X.RR ω (G.a (m + 1)) := fun h =>
    hstop (m + 1) (by omega) (by omega) ((hI.rr ω hRL hN (m + 1) (by omega)).2 h)
  have hRLρ : X.RL ω (ρ m ω) := hI.run ω hRL hN m hmK hE' (ρ m ω) hpos le_rfl
  have hbs : (G.a (m + 1) : ℝ) ≤ s := (NNReal.coe_le_coe.2 (hI.mono hmk)).trans hak
  have hρs : (ρ m ω : ℝ) ≤ s := (NNReal.coe_le_coe.2 hρb).trans hbs
  have hlast : IsLast (reachedSide (X.RL ω) (X.RR ω)) (s, side) ((ρ m ω : ℝ), false) := by
    refine isLast_left (X.rr_iff ω) hRLρ ?_ (fun _ => ?_) fun t h1 h2 => ?_
    · rcases hρs.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, fun h' => absurd h' (by simp)⟩
    · rcases hρb.lt_or_eq with h | h
      · exact hstopR h
      · rw [h]
        exact hnRR
    · by_cases ht : t ≤ G.a (m + 1)
      · exact hI.not_rl hRL hN hmK (hreach m le_rfl) ((NNReal.coe_lt_coe.2 hpos).trans h1) ht fun _ => h1
      · push Not at ht
        exact fun h => hnRR (rr_of_rl (X.rl_iff ω) (X.rr_iff ω) h (hI.s₀_le_a (m + 1)) ht)
  have hp : pst ω = ((ρ m ω : ℝ), false) := eq_of_isLast (X.isLast_pst hpst hRL) hlast
  have hg := X.upper_of_pst hpst hRL hp
  rw [fval_eq_sel hstab hD hn hRL hp ((NNReal.coe_le_coe.2 hρb).trans (hI.a_lt_one (m + 1)).le) hg,
    Setting.Hside_false, hI.freePath_left hpos hρb]
  refine hI.run_val hj hmk.le hkK hN hE' hreach hstop hpos.le le_rfl ?_
  rw [Function.update_of_ne (by omega), hI.y, hI.z j hj, min_eq_right hρb, max_eq_right hpos.le]

/-- **Running in the target stretch `k`.** -/
lemma bound_run_eq (hstab : QD.Stability.Stmt) (hD : DetHyp d) (hJH : JumpHyp d) {j : ℕ} (hj : j ≤ d.jfin) {s : ℝ}
    {side : Bool} {pst : X.Ω → ℝ × Bool} {gst : X.Ω → d.Λ → ℂ} (hpst : X.PstSpec j s side pst gst) {k : ℕ}
    (hkK : k < G.K) (hs0 : d.s₀ ≤ s) (hak : (G.a k : ℝ) ≤ s) (hsk : s ≤ G.a (k + 1))
    (hsa : side = false → s = d.s₀ ∨ (G.a k : ℝ) < s) (hsb : s = G.a (k + 1) → side = true → k + 1 = G.K)
    (h0 : ¬ (side = false ∧ s = d.s₀)) {ω : X.Ω} (hN : ω ∉ N₀) (hRL : X.RL ω d.s₀) (hreach : ∀ i ≤ k, ω ∈ G.E i)
    (hE' : ω ∈ G.E' k) :
    X.fval j pst gst ω ≤
      (1 + Kc.Cf) * 36 * d.nobs ^ 5 + (1 + Kc.Cf⁻¹) * (G.chainTerm j k s.toNNReal ω + G.jumpK j ω) := by
  have hn := hI.num
  have hu : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal _ ((startTime_nonneg hn.one_le_ℓin).trans hs0)
  set u := s.toNNReal with hudef
  obtain ⟨hpos, hstopR⟩ := hI.stopR ω hRL hN k hkK hE'
  have hρb := (hI.hρ k ω).2
  have hRLρ := hI.run ω hRL hN k hkK hE' (ρ k ω) hpos le_rfl
  have hstop : ∀ i, k < i → i ≤ k → ω ∉ G.E i := fun i h1 h2 => absurd h2 (not_le.2 h1)
  have hku : G.a k ≤ u := by rw [← NNReal.coe_le_coe, hu]; exact hak
  have hub : u ≤ G.a (k + 1) := by rw [← NNReal.coe_le_coe, hu]; exact hsk
  by_cases hB1 : side = true ∧ s < ρ k ω
  · obtain ⟨rfl, hsρ⟩ := hB1
    have huρ : u < ρ k ω := by rw [← NNReal.coe_lt_coe, hu]; exact hsρ
    have hRRs : X.RR ω s := rr_of_rl (X.rl_iff ω) (X.rr_iff ω) hRLρ hs0 hsρ
    have hp : pst ω = ((u : ℝ), true) := by
      rw [hu]
      exact eq_of_isLast (X.isLast_pst hpst hRL) (isLast_self (by simpa [reachedSide] using hRRs))
    have hg := X.upper_of_pst hpst hRL hp
    rw [fval_eq_sel hstab hD hn hRL hp ((NNReal.coe_le_coe.2 hub).trans (hI.a_lt_one (k + 1)).le) hg,
      Setting.Hside_true, hI.freePath_right hku (huρ.trans_le hρb)]
    refine hI.run_val hj le_rfl hkK hN hE' hreach hstop hku huρ.le ?_
    rw [Function.update_self, hI.z j hj, min_eq_left huρ.le, max_eq_right hku]
  by_cases hB2 : s = G.a (k + 1) ∧ side = true ∧ ω ∈ G.E (k + 1)
  · obtain ⟨hs, rfl, hEK⟩ := hB2
    have hK : k + 1 = G.K := hsb hs rfl
    have hRRK : X.RR ω (G.a (k + 1)) := (hI.rr ω hRL hN (k + 1) hK.le).1 hEK
    have hp : pst ω = ((G.a (k + 1) : ℝ), true) := by
      rw [← hs]
      exact eq_of_isLast (X.isLast_pst hpst hRL) (isLast_self (by simpa [reachedSide, hs] using hRRK))
    have hg := X.upper_of_pst hpst hRL hp
    rw [fval_eq_sel hstab hD hn hRL hp (hI.a_lt_one (k + 1)).le hg, Setting.Hside_true]
    rw [Setting.Hside_true] at hg
    refine hI.right_val hstab hD hJH hj hK.le hN hRL hEK hg ?_
    have hua : u = G.a (k + 1) := by rw [← NNReal.coe_inj, hu, hs]
    by_cases hi : G.i₀ j ≤ k
    · left
      have hjK : G.jumpK j ω = |G.x j (k + 1) ω - G.y j k ω| := by
        unfold GridPart.jumpK
        rw [← hK, Set.indicator_of_mem hEK]
        rfl
      have hy := GridIdent.chain_le_y (G := G) (u := u) hi le_rfl hreach hstop hE'
      rw [Function.update_self, show G.z j k u ω = G.y j k ω by rw [hua, hI.y]] at hy
      rw [hjK]
      have := le_abs_self (G.x j (k + 1) ω - G.y j k ω)
      linarith
    · right
      rw [hI.a_eq]
      exact height_le_nobs hn hj (hI.height_lt_of_lt_i0 hkK hi) le_rfl
  set T := min u (ρ k ω) with hT
  have hkT : G.a k < T := by
    refine lt_min ?_ hpos
    cases side with
    | false =>
      rcases hsa rfl with h | h
      · exact absurd ⟨rfl, h⟩ h0
      · rw [← NNReal.coe_lt_coe, hu]
        exact h
    | true =>
      have : ρ k ω ≤ u := by
        rw [← NNReal.coe_le_coe, hu]
        push Not at hB1
        exact hB1 rfl
      exact hpos.trans_le this
  have hTρ : T ≤ ρ k ω := min_le_right _ _
  have hRLT : X.RL ω T := hI.run ω hRL hN k hkK hE' T hkT hTρ
  have hTs : (T : ℝ) ≤ s := by rw [← hu]; exact NNReal.coe_le_coe.2 (min_le_left _ _)
  have hTeq : (T : ℝ) < s → T = ρ k ω := fun h => by
    rcases min_choice u (ρ k ω) with e | e
    · rw [hT, e, hu] at h
      exact absurd h (lt_irrefl s)
    · exact e
  have hlast : IsLast (reachedSide (X.RL ω) (X.RR ω)) (s, side) ((T : ℝ), false) := by
    refine isLast_left (X.rr_iff ω) hRLT ?_ (fun hle => ?_) fun t h1 h2 => ?_
    · rcases hTs.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, fun h' => absurd h' (by simp)⟩
    · rcases hle with h | ⟨h, hsd⟩
      · dsimp only at h
        have e := hTeq h
        rw [e] at h ⊢
        exact hstopR (by rw [← NNReal.coe_lt_coe]; exact h.trans_le hsk)
      · dsimp only at h hsd
        obtain rfl : side = true := hsd rfl
        have hρs : (ρ k ω : ℝ) ≤ s := by
          push Not at hB1
          exact hB1 rfl
        have hTρ' : T = ρ k ω := le_antisymm hTρ (by rw [← NNReal.coe_le_coe, h]; exact hρs)
        rw [hTρ'] at h ⊢
        rcases hρb.lt_or_eq with hl | hl
        · exact hstopR hl
        · rw [hl] at h ⊢
          have hK := hsb h.symm rfl
          exact fun hRR => hB2 ⟨h.symm, rfl, (hI.rr ω hRL hN (k + 1) hK.le).2 hRR⟩
    · have e := hTeq (h1.trans_le h2)
      rw [e] at h1
      exact hI.not_rl hRL hN hkK (hreach k le_rfl) ((NNReal.coe_lt_coe.2 hpos).trans h1) (h2.trans hsk) fun _ => h1
  have hp : pst ω = ((T : ℝ), false) := eq_of_isLast (X.isLast_pst hpst hRL) hlast
  have hg := X.upper_of_pst hpst hRL hp
  rw [fval_eq_sel hstab hD hn hRL hp ((NNReal.coe_le_coe.2 (hTρ.trans hρb)).trans (hI.a_lt_one (k + 1)).le) hg,
    Setting.Hside_false, hI.freePath_left hkT (hTρ.trans hρb)]
  refine hI.run_val hj le_rfl hkK hN hE' hreach hstop hkT.le hTρ ?_
  rw [Function.update_self, hI.z j hj, max_eq_right hkT.le]

/-- **The pathwise bound of one sample** at the target stretch `k` of `(s, side)`, `u = s`. -/
lemma path_bound (hstab : QD.Stability.Stmt) (hD : DetHyp d) (hJH : JumpHyp d) {j : ℕ} (hj : j ≤ d.jfin) {s : ℝ}
    {side : Bool} {pst : X.Ω → ℝ × Bool} {gst : X.Ω → d.Λ → ℂ} (hpst : X.PstSpec j s side pst gst) {k : ℕ}
    (hkK : k < G.K) (hs0 : d.s₀ ≤ s) (hak : (G.a k : ℝ) ≤ s) (hsk : s ≤ G.a (k + 1))
    (hsa : side = false → s = d.s₀ ∨ (G.a k : ℝ) < s) (hsb : s = G.a (k + 1) → side = true → k + 1 = G.K)
    {ω : X.Ω} (hN : ω ∉ N₀) :
    X.fval j pst gst ω ≤
      (1 + Kc.Cf) * 36 * d.nobs ^ 5 + (1 + Kc.Cf⁻¹) * (G.chainTerm j k s.toNNReal ω + G.jumpK j ω) := by
  by_cases hRL : X.RL ω d.s₀
  swap
  · have : X.fval j pst gst ω = 0 :=
      Set.indicator_of_notMem (show ω ∉ {ω | X.RL ω (M8.startTime (M8.ellIn d.M d.Θ))} from hRL) _
    rw [this]
    exact hI.le_rhs_of_le_c₀ (by have := hI.num.hCf; positivity)
  by_cases h0 : (side = false ∧ s = d.s₀) ∨ ω ∉ G.E 0
  · refine hI.bound_start hstab hD hj hpst hRL (eq_of_isLast (X.isLast_pst hpst hRL) ?_)
    rcases h0 with ⟨rfl, rfl⟩ | h0
    · exact isLast_self (by simpa [reachedSide] using hRL)
    · have hnRR : ¬ X.RR ω d.s₀ := by
        have e0 : ((G.a 0 : ℝ≥0) : ℝ) = d.s₀ := hI.a0
        rw [← e0]
        exact fun h => h0 ((hI.rr ω hRL hN 0 (Nat.zero_le _)).2 h)
      refine isLast_left (X.rr_iff ω) hRL ?_ (fun _ => hnRR) fun t h1 _ hRLt =>
        hnRR (rr_of_rl (X.rl_iff ω) (X.rr_iff ω) hRLt le_rfl h1)
      rcases hs0.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, fun h' => absurd h' (by simp)⟩
  push Not at h0
  obtain ⟨h0a, h0b⟩ := h0
  have h0' : ¬ (side = false ∧ s = d.s₀) := fun h => h0a h.1 h.2
  obtain ⟨m, -, hmk, hreach, hstop⟩ :=
    exists_last (e := fun i => ω ∈ G.E i) (fun i h => G.hE'E i (G.hnext i h)) h0b (Nat.zero_le k)
  have hreach' : ∀ i ≤ m, ω ∈ G.E i := fun i hi => hreach i (Nat.zero_le i) hi
  by_cases hE' : ω ∈ G.E' m
  · rcases hmk.lt_or_eq with hlt | rfl
    · exact hI.bound_run_lt hstab hD hj hpst hkK hak hN hRL hlt hreach' hstop hE'
    · exact hI.bound_run_eq hstab hD hJH hj hpst hkK hs0 hak hsk hsa hsb h0' hN hRL hreach' hE'
  · exact hI.bound_stopR hstab hD hJH hj hpst hkK hak hsk hsa h0' hN hRL hmk hreach' hstop hE'

end GridIdent

/-- **(Path)** The pathwise bound of the stopped value by the chain, off `N₀`. -/
theorem path_claim (hin : Inputs) : PathClaim FullHyp := by
  intro d hQ X G Kc ρ N₀ hI j hj s hs0 hs1 side pst gst hpst
  obtain ⟨hD, hJH, -⟩ := hQ
  obtain ⟨k, hkK, hak, hsk, hsa, hsb⟩ := hI.exists_target hs0 hs1 side
  have hs : 0 ≤ s := (startTime_nonneg hI.num.one_le_ℓin).trans hs0
  refine ⟨k, hkK, s.toNNReal, ⟨?_, ?_⟩, N₀, hI.hN₀, fun ω hN =>
    hI.path_bound hin.2.2.2.2.2.2.2.2.2.2.2.1 hD hJH hj hpst hkK hs0 hak hsk hsa hsb hN⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs]
    exact hak
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs]
    exact hsk

end QD.M8Square
