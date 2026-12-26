module

public import QD.Statements.Background.DelmotteOscillation
public import QD.Proofs.DelmotteOscillation.LogBound

/-!
# Proof of `DelmotteOscillation`: oscillation decay for harmonic functions of the lazy conductance walk

Normalize `v = (u - lo)/(hi - lo) ∈ [0, 1]` on the ball of radius `4R`. Either `v ≥ 1/2` on at least half of the ball of
radius `2R`, or `1 - v ≥ 1/2` there. In the first case `lower_bound` (applied to `v + δ`, `δ ↓ 0`) gives `v ≥ η₀` on the ball
of radius `R`, in the second `1 - v ≥ η₀`; either way `u y - u y' ≤ (1 - η₀)(hi - lo)` there, with `η₀ = e^{-2K}/2` and `K`
depending only on `c_*` (log-Caccioppoli, box Poincaré, De Giorgi's local maximum principle).
-/

@[expose] public section

open QD.Lib.WalkOps

namespace QD.DelmotteOscillation

variable {c : Cond} {cstar : ℝ}

/-- The lower bound for a nonnegative affine image of a harmonic function. -/
lemma one_side (hcs : 0 < cstar) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (x : Site) {R : ℕ}
    (hR : 1 ≤ R) (u : Site → ℝ) (hu : ∀ y, supDist x y + 1 ≤ 4 * R → op c u y = u y) (a b : ℝ)
    (h0 : ∀ y, supDist x y ≤ 4 * R → 0 ≤ a * u y + b)
    (hhalf : (ball x (2 * R)).card ≤ 2 * ((ball x (2 * R)).filter (fun z => 1 / 2 ≤ a * u z + b)).card) :
    ∀ z, supDist x z ≤ R → Real.exp (-(2 * KL cstar)) / 2 ≤ a * u z + b := by
  classical
  intro z hz
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hsub : (ball x (2 * R)).filter (fun z => 1 / 2 ≤ a * u z + b) ⊆
      (ball x (2 * R)).filter (fun z => 1 / 2 ≤ a * u z + (b + δ)) := fun y hy => by
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, by linarith [hy.2]⟩
  have := lower_bound hcs hc hdeg x hR (fun y => a * u y + (b + δ))
    (fun y hy => by rw [op_affine, hu y hy]) (fun y hy => by linarith [h0 y hy])
    (hhalf.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))) z hz
  linarith

/-- **`DelmotteOscillation`.** -/
theorem proof : QD.DelmotteOscillation.Stmt := by
  classical
  intro cstar hcs
  have hη0 : 0 < Real.exp (-(2 * KL cstar)) / 2 := by positivity
  refine ⟨1, 1 - Real.exp (-(2 * KL cstar)) / 2, by linarith, ?_⟩
  intro cond hc hdeg x R hR u hharm lo hi hb y y' hy hy'
  set η₀ := Real.exp (-(2 * KL cstar)) / 2 with hη₀
  have hu : ∀ y, supDist x y + 1 ≤ 4 * R → op cond u y = u y := fun y h => by
    rw [← box_sum_walk]
    exact hharm y h
  have hy4 := hb y (by omega)
  have hy'4 := hb y' (by omega)
  rcases (hy4.1.trans hy4.2).lt_or_eq with hlt | heq
  · set d := hi - lo with hd
    have hd0 : 0 < d := sub_pos.2 hlt
    set P := ball x (2 * R) with hP
    by_cases hcase : P.card ≤ 2 * (P.filter (fun z => 1 / 2 ≤ (1 / d) * u z + (-lo / d))).card
    · have hl := one_side hcs hc hdeg x hR u hu (1 / d) (-lo / d) (fun z hz => by
        have := hb z hz
        rw [show (1 / d) * u z + (-lo / d) = (u z - lo) / d by ring]
        exact div_nonneg (by linarith) hd0.le) hcase y' hy'
      have h1 := mul_le_mul_of_nonneg_right hl hd0.le
      rw [show ((1 / d) * u y' + (-lo / d)) * d = u y' - lo by field_simp; ring] at h1
      nlinarith
    · push Not at hcase
      have hpart := Finset.card_filter_add_card_filter_not (s := P)
        (fun z => 1 / 2 ≤ (1 / d) * u z + (-lo / d))
      have hsub : P.filter (fun z => ¬ 1 / 2 ≤ (1 / d) * u z + (-lo / d)) ⊆
          P.filter (fun z => 1 / 2 ≤ (-1 / d) * u z + hi / d) := fun z hz => by
        rw [Finset.mem_filter] at hz ⊢
        refine ⟨hz.1, ?_⟩
        have h2 := hz.2
        push Not at h2
        have e : (-1 / d) * u z + hi / d = 1 - ((1 / d) * u z + (-lo / d)) := by field_simp; ring
        rw [e]
        linarith
      have hcard := Finset.card_le_card hsub
      have hl := one_side hcs hc hdeg x hR u hu (-1 / d) (hi / d) (fun z hz => by
        have := hb z hz
        rw [show (-1 / d) * u z + hi / d = (hi - u z) / d by ring]
        exact div_nonneg (by linarith) hd0.le) (by rw [← hP]; omega) y hy
      have h1 := mul_le_mul_of_nonneg_right hl hd0.le
      rw [show ((-1 / d) * u y + hi / d) * d = hi - u y by field_simp; ring] at h1
      nlinarith
  · have : u y - u y' ≤ 0 := by linarith [hy4.2, hy'4.1]
    rw [heq, sub_self, mul_zero]
    exact this

end QD.DelmotteOscillation
