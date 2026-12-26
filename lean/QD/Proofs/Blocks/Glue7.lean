module

public import QD.Proofs.Blocks.Glue6

/-!
# Proposition 21.1, glue: the numerical facts of the choice `δ' = r^{-2+β/2}`, `z = r^{β/1200}`

`r²δ' = z⁶⁰⁰`, `δ' ≤ gap`, `δ' ≤ 1`, `r^{-2} ≤ δ'`, `δ' ≤ δ z⁻⁶⁰⁰` when `δ ≥ r^{-2+β}`, `z³⁰⁰/(r²δ') = r^{-β/4}`,
`r^{-10} ≤ z⁻³⁰⁰⁰`, `|x|/r ≤ z²⁴⁰⁰/4` and `r^{1+β} + C_supp r ≤ r z²⁴⁰⁰/2` for large `r`.
-/

@[expose] public section

namespace QD.Blocks

lemma delta_facts {r : ℕ} {β gap : ℝ} (hr1 : (1 : ℝ) ≤ r) (hβ0 : 0 < β) (hβ1 : β < 1 / 10) (hgap0 : 0 < gap)
    (hr4 : 1 / gap ≤ (r : ℝ) ^ (2 - β / 2)) :
    0 < (r : ℝ) ^ (-2 + β / 2) ∧ (r : ℝ) ^ 2 * (r : ℝ) ^ (-2 + β / 2) = ((r : ℝ) ^ (β / 1200)) ^ 600 ∧
      (r : ℝ) ^ (-2 + β / 2) ≤ gap ∧ (r : ℝ) ^ (-2 + β / 2) ≤ 1 ∧ (r : ℝ) ^ (-2 : ℝ) ≤ (r : ℝ) ^ (-2 + β / 2) := by
  have hr0 : (0 : ℝ) < r := by linarith
  refine ⟨by positivity, ?_, ?_, Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith),
    Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)⟩
  · rw [z_pow' 600 (e := β / 2) (by ring), ← Real.rpow_natCast, ← Real.rpow_add hr0]
    congr 1
    push_cast
    ring
  · have e : (r : ℝ) ^ (-2 + β / 2) = ((r : ℝ) ^ (2 - β / 2))⁻¹ := by
      rw [← Real.rpow_neg hr0.le]
      congr 1
      ring
    rw [e, inv_le_comm₀ (by positivity) hgap0, ← one_div]
    exact hr4

lemma delta_le_div {r : ℕ} {β δ : ℝ} (hr0 : (0 : ℝ) < r) (hδ : (r : ℝ) ^ (-2 + β) ≤ δ) :
    (r : ℝ) ^ (-2 + β / 2) ≤ δ / ((r : ℝ) ^ (β / 1200)) ^ 600 := by
  rw [le_div_iff₀ (by positivity), z_pow' 600 (e := β / 2) (by ring), ← Real.rpow_add hr0]
  calc (r : ℝ) ^ (-2 + β / 2 + β / 2) = (r : ℝ) ^ (-2 + β) := by ring_nf
    _ ≤ δ := hδ

lemma z300_div {r : ℕ} {β rr : ℝ} (hr0 : (0 : ℝ) < r) (hrr : rr = ((r : ℝ) ^ (β / 1200)) ^ 600) :
    ((r : ℝ) ^ (β / 1200)) ^ 300 / rr = (r : ℝ) ^ (-(β / 4)) := by
  have hz : 0 < (r : ℝ) ^ (β / 1200) := by positivity
  rw [hrr, show ((r : ℝ) ^ (β / 1200)) ^ 600 = ((r : ℝ) ^ (β / 1200)) ^ 300 * ((r : ℝ) ^ (β / 1200)) ^ 300 by ring,
    div_mul_eq_div_div, div_self (by positivity)]
  exact one_div_z_pow 300 (by ring)

lemma mesh_le_z {r : ℕ} {β : ℝ} (hr1 : (1 : ℝ) ≤ r) (hβ1 : β < 1 / 10) :
    (r : ℝ) ^ (-10 : ℝ) ≤ 1 / ((r : ℝ) ^ (β / 1200)) ^ 3000 := by
  rw [one_div_z_pow 3000 (e := 5 * β / 2) (by ring)]
  exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)

lemma ux_le {r : ℕ} {β Csupp : ℝ} (hr0 : (0 : ℝ) < r) {x : Site} (hx : Site.norm x ≤ Csupp * r)
    (hr5 : 4 * Csupp ≤ (r : ℝ) ^ (2 * β)) : ‖(r : ℝ)⁻¹ • Site.toE x‖ ≤ ((r : ℝ) ^ (β / 1200)) ^ 2400 / 4 := by
  rw [z_pow' 2400 (e := 2 * β) (by ring), norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0,
    inv_mul_le_iff₀ hr0]
  have hxn : ‖Site.toE x‖ ≤ Csupp * r := hx
  nlinarith

lemma rfar_le {r : ℕ} {β Csupp : ℝ} (hr1 : (1 : ℝ) ≤ r) (hβ0 : 0 < β) (hCs : 0 < Csupp)
    (hr6 : 2 * (1 + Csupp) ≤ (r : ℝ) ^ β) :
    (r : ℝ) ^ (1 + β) + Csupp * r ≤ r * ((r : ℝ) ^ (β / 1200)) ^ 2400 / 2 := by
  have hr0 : (0 : ℝ) < r := by linarith
  rw [z_pow' 2400 (e := 2 * β) (by ring)]
  have hX1 : 1 ≤ (r : ℝ) ^ β := Real.one_le_rpow hr1 hβ0.le
  have e1 : (r : ℝ) ^ (1 + β) = r * (r : ℝ) ^ β := by rw [Real.rpow_add hr0, Real.rpow_one]
  have e2 : (r : ℝ) ^ (2 * β) = (r : ℝ) ^ β * (r : ℝ) ^ β := by rw [← Real.rpow_add hr0]; ring_nf
  rw [e1, e2]
  have key : (r : ℝ) ^ β + Csupp ≤ (r : ℝ) ^ β * (r : ℝ) ^ β / 2 := by nlinarith
  nlinarith

end QD.Blocks
