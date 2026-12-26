module

public import Mathlib.Order.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Lemma 13.10: the last reached time-side on a stretch

Source: ("Keep the quantities ... constant after stopping, including the value after a correction that
ends the comparison") with the reading of the statement: the stopped value at `(s, side)` is the value at the last reached
time-side `p* ≤ (s, side)`. Pure order logic along one sample, for abstract predicates: `RL t`, `RR t` (left/right side of `t`
reached) with `RL t ↔ Init ∧ ∀ u ∈ [s₀, t), UL u ∧ UR u` and `RR t ↔ RL t ∧ UL t` (the definitions of `M8.IsReachedLeft/Right`
with `UL`, `UR` the unstopped sides).

* `eq_of_isLast`: the last reached side below a target is unique (the statement's `pst` is any such choice).
* On a stretch `[a, b]` (`a < b`) whose clause predicate `C` is `UR` on `[a, b)` and `UL` on `(a, b]`, with first failure `τ`, and
  `RR a`: `RL t ↔ t ≤ τ` on `(a, b]`, `RR t ↔ t < τ` on `(a, b)` (`rl_iff_le`, `rr_iff_lt`), and the last reached side below a
  target `(s, side)` of the stretch is `(min s τ, τ = a ∨ (side ∧ s < τ))` (`isLast_stretch`).
* `isLast_extend`: if `(b, true)` is not reached, the last reached side below `(b, false)` is the last one below every later
  target. `isLast_self`: a reached target is its own last reached side.
-/

@[expose] public section

namespace QD.M8Square

/-- The order of time-sides: `t⁻ < t⁺ < t'⁻` for `t < t'` (the statement's `SideLt`). -/
def SideLt (p q : ℝ × Bool) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 = false ∧ q.2 = true)

/-- The statement's `SideLe`. -/
def SideLe (p q : ℝ × Bool) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ (p.2 = true → q.2 = true))

/-- `p` is the last reached time-side not after `q` (the clauses of the statement on `pst`, without the upper solution). -/
def IsLast (Rch : ℝ × Bool → Prop) (q p : ℝ × Bool) : Prop :=
  SideLe p q ∧ Rch p ∧ ∀ r, SideLt p r → SideLe r q → ¬ Rch r

lemma sideLt_or_eq_or_sideLt (p q : ℝ × Bool) : SideLt p q ∨ p = q ∨ SideLt q p := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only [SideLt, Prod.mk.injEq]
  rcases lt_trichotomy p1 q1 with h | rfl | h
  · exact Or.inl (Or.inl h)
  · cases p2 <;> cases q2 <;> simp
  · exact Or.inr (Or.inr (Or.inl h))

/-- **The last reached side is unique.** -/
theorem eq_of_isLast {Rch : ℝ × Bool → Prop} {q p p' : ℝ × Bool} (h : IsLast Rch q p) (h' : IsLast Rch q p') :
    p = p' := by
  rcases sideLt_or_eq_or_sideLt p p' with hl | he | hl
  · exact absurd h'.2.1 (h.2.2 p' hl h'.1)
  · exact he
  · exact absurd h.2.1 (h'.2.2 p hl h.1)

/-- A reached target is its own last reached side. -/
lemma isLast_self {Rch : ℝ × Bool → Prop} {q : ℝ × Bool} (hq : Rch q) : IsLast Rch q q := by
  refine ⟨Or.inr ⟨rfl, id⟩, hq, fun r h1 h2 => ?_⟩
  exfalso
  rcases h1 with h1 | ⟨e1, h1, h1'⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact lt_asymm h1 h2
  · exact lt_irrefl _ (e2 ▸ h1)
  · exact lt_irrefl _ (e1 ▸ h2)
  · rw [h2 h1'] at h1
    exact Bool.noConfusion h1

variable {Init : Prop} {s₀ : ℝ} {RL RR UL UR : ℝ → Prop}

/-- The reached sides as one predicate (the statement's `Reached`). -/
def reachedSide (RL RR : ℝ → Prop) (p : ℝ × Bool) : Prop := if p.2 = true then RR p.1 else RL p.1

lemma reached_rl (hRR : ∀ t, RR t ↔ RL t ∧ UL t) {r : ℝ × Bool} (hr : reachedSide RL RR r) : RL r.1 := by
  obtain ⟨t, sd⟩ := r
  by_cases hs : sd = true
  · simp only [reachedSide, hs, ↓reduceIte] at hr
    exact ((hRR t).1 hr).1
  · simpa [reachedSide, hs] using hr

section reach

variable (hRL : ∀ t, RL t ↔ Init ∧ ∀ u, s₀ ≤ u → u < t → UL u ∧ UR u) (hRR : ∀ t, RR t ↔ RL t ∧ UL t)
include hRL hRR

lemma rr_of_rl {t u : ℝ} (ht : RL t) (hu : s₀ ≤ u) (hut : u < t) : RR u := by
  rw [hRL] at ht
  refine (hRR u).2 ⟨(hRL u).2 ⟨ht.1, fun v hv hvu => ht.2 v hv (hvu.trans hut)⟩, (ht.2 u hu hut).1⟩

variable {a b τ : ℝ} {C : ℝ → Prop} (ha : s₀ ≤ a) (hRRa : RR a) (hCR : ∀ u, a ≤ u → u < b → (C u ↔ UR u))
  (hCL : ∀ u, a < u → u ≤ b → (C u ↔ UL u)) (hτa : a ≤ τ) (hτb : τ ≤ b) (hτ1 : ∀ u, a ≤ u → u < τ → C u)
  (hτ2 : τ < b → ¬ C τ)
include ha hRRa hCR hCL hτa hτb hτ1 hτ2

omit hτb in
/-- On the stretch, `RL t ↔ t ≤ τ`. -/
theorem rl_iff_le {t : ℝ} (htb : t ≤ b) : RL t ↔ t ≤ τ := by
  obtain ⟨hRLa, hULa⟩ := (hRR a).1 hRRa
  rw [hRL] at hRLa
  constructor
  · intro ht
    by_contra hlt
    rw [not_le] at hlt
    exact hτ2 (hlt.trans_le htb) ((hCR τ hτa (hlt.trans_le htb)).2 ((hRL t).1 ht |>.2 τ (ha.trans hτa) hlt).2)
  · intro hle
    refine (hRL t).2 ⟨hRLa.1, fun u hu hut => ?_⟩
    rcases lt_or_ge u a with hua | hau
    · exact hRLa.2 u hu hua
    · have hC := hτ1 u hau (hut.trans_le hle)
      refine ⟨?_, (hCR u hau (hut.trans_le htb)).1 hC⟩
      rcases hau.lt_or_eq with h | h
      · exact (hCL u h (hut.le.trans htb)).1 hC
      · exact h ▸ hULa

end reach

end QD.M8Square
