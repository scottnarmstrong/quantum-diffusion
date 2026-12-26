module

public import QD.Proofs.M9Transport.ArithLarge
public import QD.Lib.BulkInterval

/-!
# Lemma 14.8: the parameters of Proposition 13.2 (proof of Lemma 14.8)

"Start with Proposition 13.2." Proposition 13.2 needs `Θ ≥ M^{0.9}`, while `Θ = C_cnt log J_j = κ M^{0.9}` with
`κ = C_cnt B^j`,
which is below `M^{0.9}` for the finitely many `j` with `κ < 1`. For those, Proposition 13.2 is applied at `Θ' = M^{0.9}`
with
`c_box' = c_box κ`; then (both in the second case of (13.1)) `ℓ_in` and `n_obs` are unchanged (`box_params`).

Proposition 13.2 and the first step take an energy interval `[a', b'] ⊂ (-2, 2)`; `bulk_interval` gives one that contains
every
`I_i` once `M` is large.
-/

@[expose] public section

open Filter

namespace QD.M9Transport

/-- **The parameters of Proposition 13.2**: `Θ' = M^{0.9} max(κ, 1)`, `c_box' = c_box κ / max(κ, 1)` give the same `ℓ_in`,
`n_obs` and
case as `Θ = κ M^{0.9}`. -/
lemma box_params {M : ℕ} (hM : 2 ≤ M) {κ : ℝ} (hκ : 0 < κ) (cbox : ℝ) :
    M8.nObs M ((M : ℝ) ^ (0.9 : ℝ) * max κ 1) (cbox * κ / max κ 1) = M8.nObs M (κ * (M : ℝ) ^ (0.9 : ℝ)) cbox ∧
    M8.ellIn M ((M : ℝ) ^ (0.9 : ℝ) * max κ 1) = M8.ellIn M (κ * (M : ℝ) ^ (0.9 : ℝ)) ∧
    (M8.IsSmallOrbitalCase M ((M : ℝ) ^ (0.9 : ℝ) * max κ 1) ↔ M8.IsSmallOrbitalCase M (κ * (M : ℝ) ^ (0.9 : ℝ))) ∧
    (M8.IsSmallOrbitalCase M ((M : ℝ) ^ (0.9 : ℝ) * max κ 1) → (M : ℝ) ^ (0.9 : ℝ) * max κ 1 = κ * (M : ℝ) ^ (0.9 : ℝ)) := by
  rcases le_total 1 κ with h | h
  · have e : max κ 1 = κ := max_eq_left h
    rw [e, mul_div_assoc, div_self hκ.ne', mul_one, mul_comm ((M : ℝ) ^ (0.9 : ℝ)) κ]
    exact ⟨rfl, rfl, Iff.rfl, fun _ => rfl⟩
  · have e : max κ 1 = 1 := max_eq_right h
    rw [e, mul_one, div_one]
    have hM1 : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
    have hm0 : 0 < (M : ℝ) ^ (0.9 : ℝ) := by positivity
    have he : (0 : ℝ) < (10 : ℝ) ^ (-25 : ℤ) := by positivity
    have hs1 : ¬ M8.IsSmallOrbitalCase M ((M : ℝ) ^ (0.9 : ℝ)) := by
      unfold M8.IsSmallOrbitalCase
      rw [← Real.rpow_mul (by linarith), not_le]
      calc (M : ℝ) ^ (0.9 * (10 : ℝ) ^ (-25 : ℤ)) < (M : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt hM1 (by norm_num)
        _ = M := Real.rpow_one _
    have hs2 : ¬ M8.IsSmallOrbitalCase M (κ * (M : ℝ) ^ (0.9 : ℝ)) := by
      intro hs
      apply hs1
      unfold M8.IsSmallOrbitalCase at hs ⊢
      refine hs.trans (Real.rpow_le_rpow (by positivity) ?_ he.le)
      nlinarith
    refine ⟨?_, ?_, ⟨fun h' => absurd h' hs1, fun h' => absurd h' hs2⟩, fun h' => absurd h' hs1⟩
    · unfold M8.nObs
      simp only [hs1, hs2, ite_false]
      congr 2
      ring
    · unfold M8.ellIn
      simp only [hs1, hs2, ite_false]

/-- **An energy interval for Proposition 13.2 and the first step**, containing every `I_i` once `M` is
large. -/
lemma bulk_interval {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ b' : ℝ, -2 < -b' ∧ -b' ≤ b' ∧ b' < 2 ∧ ∀ Cbulk : ℝ, 0 ≤ Cbulk → ∀ B : ℝ, 2 ≤ B →
      ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → ∀ (i : ℕ) (E : ℝ), E ∈ intervalJ (Set.Icc a b) M B Cbulk i →
        E ∈ Set.Icc (-b') b' := by
  set A := max |a| |b| with hA
  have hA2 : A < 2 := max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)
  have hA0 : 0 ≤ A := (abs_nonneg a).trans (le_max_left _ _)
  refine ⟨3 / 2 + A / 4, by linarith, by linarith, by linarith, fun Cbulk hC B hB => ?_⟩
  set δ : ℝ := 1 / 2 - A / 4 with hδ
  have hδ0 : 0 < δ := by linarith
  obtain ⟨M₁, hM₁⟩ := exists_nat_of_eventually
    (eventually_one_le_mul_rpow (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 0.9) (2 * (2 * Cbulk + 1) / δ + 2))
  refine ⟨M₁, fun M hM i E hE => ?_⟩
  have hm := hM₁ M hM
  rw [one_mul] at hm
  set m := (M : ℝ) ^ (0.9 : ℝ) with hmdef
  have hm0 : 0 ≤ m := by positivity
  have hr : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) ≤ 1 / (1 + m) := by
    have e : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) = (Real.exp (2 * m))⁻¹ := by
      rw [← Real.exp_mul, ← Real.exp_neg]; congr 1; unfold Numbers.lengthExp; ring
    rw [e, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * m)])
  have hpos : 0 < 2 * (2 * Cbulk + 1) / δ := by positivity
  have h1m : 1 / (1 + m) ≤ δ / (2 * (2 * Cbulk + 1)) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have h := (div_le_iff₀ hδ0).1 (by linarith : 2 * (2 * Cbulk + 1) / δ ≤ m)
    nlinarith
  have hhalf : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) ≤ 1 / 2 := by
    refine hr.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have : 2 ≤ m := by
      have : 0 ≤ 2 * (2 * Cbulk + 1) / δ := hpos.le
      linarith
    linarith
  have henl := QD.Lib.BulkInterval.bulkEnlargement_le hB hC i hhalf
  have hE' := QD.Lib.BulkInterval.abs_le_of_mem_intervalJ hab
    (fun x hx => abs_le_max_abs_abs hx.1 hx.2) hE
  have hsmall : Cbulk * (2 * Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ)) ≤ δ := by
    have h2 : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) ≤ δ / (2 * (2 * Cbulk + 1)) := hr.trans h1m
    have h3 : Cbulk * (2 * (δ / (2 * (2 * Cbulk + 1)))) ≤ δ := by
      rw [show Cbulk * (2 * (δ / (2 * (2 * Cbulk + 1)))) = δ * (Cbulk / (2 * Cbulk + 1)) by field_simp]
      refine mul_le_of_le_one_right hδ0.le ?_
      rw [div_le_one (by linarith)]; linarith
    calc Cbulk * (2 * Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ)) ≤ Cbulk * (2 * (δ / (2 * (2 * Cbulk + 1)))) := by
          gcongr
      _ ≤ δ := h3
  have := abs_le.1 (hE'.trans (by linarith : 1 + A / 2 + bulkEnlargement M B Cbulk i ≤ 3 / 2 + A / 4))
  exact ⟨this.1, this.2⟩

end QD.M9Transport
