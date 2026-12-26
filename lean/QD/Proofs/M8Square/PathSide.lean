module

public import QD.Proofs.M8Square.PathRight

/-!
# Lemma 13.10, item (6): the last reached side on the grid

* Pure order logic (as in `Sides.lean`): `rl_mono`, `isLast_right` (stopped at the right side of `a`), `isLast_left` (stopped
  at the left side of `t`).
* On a grid of the statement's objects (`GridIdent`): the inputs inside a stretch are the free path (`freePath_right`,
  `freePath_left`), the target stretch of `(s, side)` (`exists_target`), and the chain bounds of a stopped value
  (`chain_le_x`, `chain_le_y`: `le_chainSum` at the last stretch `m` reached).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.M8SquareShared

section order

variable {Init : Prop} {s₀ : ℝ} {RL RR UL UR : ℝ → Prop}

lemma rl_mono (hRL : ∀ t, RL t ↔ Init ∧ ∀ u, s₀ ≤ u → u < t → UL u ∧ UR u) {t t' : ℝ} (ht : RL t) (htt : t' ≤ t) :
    RL t' := by
  rw [hRL] at ht ⊢
  exact ⟨ht.1, fun u hu hut => ht.2 u hu (hut.trans_le htt)⟩

/-- **Stopped at the right side of `a`.** -/
lemma isLast_right (hRR : ∀ t, RR t ↔ RL t ∧ UL t) {a : ℝ} {q : ℝ × Bool} (hRRa : RR a) (hq : SideLe (a, true) q)
    (hno : ∀ t, a < t → t ≤ q.1 → ¬ RL t) : IsLast (reachedSide RL RR) q (a, true) := by
  refine ⟨hq, by simpa [reachedSide] using hRRa, fun r h1 h2 hr => ?_⟩
  have hra : a < r.1 := by
    rcases h1 with h | ⟨_, h, _⟩
    exacts [h, absurd h (by simp)]
  have hrq : r.1 ≤ q.1 := by
    rcases h2 with h | ⟨e, _⟩
    exacts [h.le, e.le]
  exact hno r.1 hra hrq (reached_rl hRR hr)

/-- **Stopped at the left side of `t`.** -/
lemma isLast_left (hRR : ∀ t, RR t ↔ RL t ∧ UL t) {t : ℝ} {q : ℝ × Bool} (hRLt : RL t) (hq : SideLe (t, false) q)
    (hR : SideLe (t, true) q → ¬ RR t) (hno : ∀ t', t < t' → t' ≤ q.1 → ¬ RL t') :
    IsLast (reachedSide RL RR) q (t, false) := by
  refine ⟨hq, by simpa [reachedSide] using hRLt, fun r h1 h2 hr => ?_⟩
  obtain ⟨u, sd⟩ := r
  rcases h1 with h | ⟨e, -, hsd⟩
  · have hrq : u ≤ q.1 := by
      rcases h2 with h' | ⟨e, _⟩
      exacts [h'.le, e.le]
    exact hno u h hrq (reached_rl hRR hr)
  · simp only at e hsd
    subst e hsd
    exact hR h2 (by simpa [reachedSide] using hr)

end order

variable {d : Det} {X : Setting d} {Kc : DriftConsts}

lemma Setting.rl_iff (ω : X.Ω) (t : ℝ) : X.RL ω t ↔
    (M8.InitialEstimate d.S d.𝒬 d.Cpr d.qin d.μ₀ d.E d.ℓ d.ℓin d.Λobs (X.Hhat ω d.s₀) ∧
      ∀ j ≤ d.jfin, IsUpperSolution (X.Hhat ω d.s₀) d.S d.s₀ (M8.param d.E d.ℓ j) (X.g₀ ω j)) ∧
    ∀ u, d.s₀ ≤ u → u < t → M8.UnstoppedLeft d.S d.𝒬 d.E d.ℓ d.ℓin d.μ d.qpol d.qStar (X.Hhat ω) (X.Ytilde ω) (X.g₀ ω) u ∧
      M8.UnstoppedRight d.S d.𝒬 d.E d.ℓ d.ℓin d.μ d.qpol d.qStar (X.Hhat ω) (X.Ytilde ω) (X.g₀ ω) u :=
  reachedLeft_iff t

lemma Setting.rr_iff (ω : X.Ω) (t : ℝ) : X.RR ω t ↔
    X.RL ω t ∧ M8.UnstoppedLeft d.S d.𝒬 d.E d.ℓ d.ℓin d.μ d.qpol d.qStar (X.Hhat ω) (X.Ytilde ω) (X.g₀ ω) t :=
  Iff.rfl

/-- The statement's hypothesis on `pst` is `IsLast`. -/
lemma Setting.isLast_pst {j : ℕ} {s : ℝ} {side : Bool} {pst : X.Ω → ℝ × Bool} {gst : X.Ω → d.Λ → ℂ}
    (hpst : X.PstSpec j s side pst gst) {ω : X.Ω} (hRL : X.RL ω d.s₀) :
    IsLast (reachedSide (X.RL ω) (X.RR ω)) (s, side) (pst ω) :=
  ⟨(hpst ω hRL).1, (hpst ω hRL).2.2.1, (hpst ω hRL).2.2.2.1⟩

namespace GridIdent

variable {G : GridPart X.P'} {ρ : ℕ → X.Ω → ℝ≥0} {N₀ : Set X.Ω} (hI : GridIdent X G Kc ρ N₀)
include hI

lemma hcons (k : ℕ) : ∀ s', M8.IsCorrectionTime d.ℓ d.ℓin s' → ¬ ((G.a k : ℝ) < s' ∧ s' < G.a (k + 1)) := by
  rw [hI.a_eq, hI.a_eq]
  exact gridA_hcons hI.num k

lemma a_lt_succ {k : ℕ} (hk : k < G.K) : G.a k < G.a (k + 1) := by
  rw [hI.a_eq, hI.a_eq]
  exact gridA_lt_succ hI.num (hI.K_eq ▸ hk)

lemma one_le_K : 1 ≤ G.K := by
  by_contra h
  have h0 : G.K = 0 := by omega
  have := hI.aK
  rw [h0, hI.a0] at this
  linarith [hI.num.hs₀F]

lemma a_le_sFin {i : ℕ} (hi : i ≤ G.K) : (G.a i : ℝ) ≤ d.sFin := hI.aK ▸ NNReal.coe_le_coe.2 (hI.mono hi)

lemma s₀_le_a (i : ℕ) : d.s₀ ≤ G.a i := hI.a0 ▸ NNReal.coe_le_coe.2 (hI.mono (Nat.zero_le i))

/-- Inside a stretch the right input is the free path. -/
lemma freePath_right {k : ℕ} {t : ℝ≥0} (h1 : G.a k ≤ t) (h2 : t < G.a (k + 1)) (ω : X.Ω) :
    M8.comparisonPath d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) t = freePath d.S d.ℓ d.ℓin X.What X.Ytilde (G.a k) t ω := by
  have e : X.Hhat ω = hatPath d.S X.What ω := rfl
  rw [e, comparisonPath_stretch hI.num.one_le_ℓin (hI.hcons k) (NNReal.coe_le_coe.2 h1) (NNReal.coe_lt_coe.2 h2)]
  simp only [freePath, corrConst, hatPath_coe]

/-- Inside a stretch the left input is the free path. -/
lemma freePath_left {k : ℕ} {t : ℝ≥0} (h1 : G.a k < t) (h2 : t ≤ G.a (k + 1)) (ω : X.Ω) :
    M8.comparisonPathLeft d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) t = freePath d.S d.ℓ d.ℓin X.What X.Ytilde (G.a k) t ω :=
  (freePath_eq_left d.S hI.num.one_le_ℓin X.What X.Ytilde (hI.hcons k) (NNReal.coe_lt_coe.2 h1)
    (NNReal.coe_le_coe.2 h2) ω).symm

/-- **The stretch of a target** `(s, side)`. -/
lemma exists_target {s : ℝ} (hs0 : d.s₀ ≤ s) (hs1 : s ≤ d.sFin) (side : Bool) :
    ∃ k < G.K, (G.a k : ℝ) ≤ s ∧ s ≤ G.a (k + 1) ∧ (side = false → s = d.s₀ ∨ (G.a k : ℝ) < s) ∧
      (s = G.a (k + 1) → side = true → k + 1 = G.K) := by
  classical
  have hK := hI.one_le_K
  cases side with
  | false =>
    have hex : ∃ i, s ≤ G.a (i + 1) := ⟨G.K - 1, by rw [Nat.sub_add_cancel hK, hI.aK]; exact hs1⟩
    refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex, fun _ => ?_, fun _ h => absurd h (by simp)⟩
    · have := Nat.find_min' hex (show s ≤ G.a (G.K - 1 + 1) by rw [Nat.sub_add_cancel hK, hI.aK]; exact hs1)
      omega
    · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
      · rw [h, hI.a0]; exact hs0
      · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        rw [Nat.sub_add_cancel h] at this
        linarith
    · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
      · rw [h, hI.a0]
        rcases hs0.lt_or_eq with h' | h'
        · exact Or.inr h'
        · exact Or.inl h'.symm
      · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        rw [Nat.sub_add_cancel h] at this
        right
        linarith
  | true =>
    have hex : ∃ i, s < G.a (i + 1) ∨ i + 1 = G.K := ⟨G.K - 1, Or.inr (by omega)⟩
    have hle := Nat.find_min' hex (show s < G.a (G.K - 1 + 1) ∨ G.K - 1 + 1 = G.K from Or.inr (by omega))
    refine ⟨Nat.find hex, by omega, ?_, ?_, fun h => absurd h (by simp), fun e _ => ?_⟩
    · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
      · rw [h, hI.a0]; exact hs0
      · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        rw [Nat.sub_add_cancel h] at this
        push Not at this
        exact this.1
    · rcases Nat.find_spec hex with h | h
      · exact h.le
      · rw [h, hI.aK]; exact hs1
    · rcases Nat.find_spec hex with h | h
      · exact absurd e h.ne
      · exact h

omit hI in
/-- **The chain bound of a stopped value at a right side** (`le_chainSum`, the clauses failing at `a_m⁺`). -/
lemma chain_le_x {j k m : ℕ} {u : ℝ≥0} {ω : X.Ω} (h0m : G.i₀ j ≤ m) (hmk : m ≤ k)
    (hreach : ∀ i ≤ m, ω ∈ G.E i) (hstop : ∀ i, m < i → i ≤ k → ω ∉ G.E i) (hE' : ω ∉ G.E' m) :
    G.x j m ω ≤ G.chainTerm j k u ω := by
  classical
  unfold GridPart.chainTerm GridPart.chainAt
  have hk := h0m.trans hmk
  simp only [hk, ↓reduceIte]
  have := le_chainSum (e := fun i => ω ∈ G.E i) (e' := fun i => ω ∈ G.E' i) (x := fun i => G.x j i ω)
    (y := fun i => Function.update (G.y j) k (G.z j k u) i ω) (l := fun i => prevVal (G.x j) (G.y j) i ω) h0m hmk
    (fun i _ hi => hreach i hi) hstop (fun i _ hi => G.hnext i (hreach (i + 1) (by omega))) (fun i h => G.hE'E i h)
    (fun i _ hi => by
      change G.y j i ω = _
      rw [Function.update_of_ne (by omega)])
  simp only [hE', ↓reduceIte] at this
  convert this

omit hI in
/-- **The chain bound of a stopped value inside a stretch** (`le_chainSum`, the clauses holding at `a_m⁺`). -/
lemma chain_le_y {j k m : ℕ} {u : ℝ≥0} {ω : X.Ω} (h0m : G.i₀ j ≤ m) (hmk : m ≤ k)
    (hreach : ∀ i ≤ m, ω ∈ G.E i) (hstop : ∀ i, m < i → i ≤ k → ω ∉ G.E i) (hE' : ω ∈ G.E' m) :
    Function.update (G.y j) k (G.z j k u) m ω ≤ G.chainTerm j k u ω := by
  classical
  unfold GridPart.chainTerm GridPart.chainAt
  have hk := h0m.trans hmk
  simp only [hk, ↓reduceIte]
  have := le_chainSum (e := fun i => ω ∈ G.E i) (e' := fun i => ω ∈ G.E' i) (x := fun i => G.x j i ω)
    (y := fun i => Function.update (G.y j) k (G.z j k u) i ω) (l := fun i => prevVal (G.x j) (G.y j) i ω) h0m hmk
    (fun i _ hi => hreach i hi) hstop (fun i _ hi => G.hnext i (hreach (i + 1) (by omega))) (fun i h => G.hE'E i h)
    (fun i _ hi => by
      change G.y j i ω = _
      rw [Function.update_of_ne (by omega)])
  simp only [hE', ↓reduceIte] at this
  convert this

end GridIdent

end QD.M8Square
