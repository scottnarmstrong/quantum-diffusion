module

public import QD.Proofs.M8Tail.Step2Num
public import QD.Proofs.M8Tail.Step4Mesh
public import QD.Defs.M3.Families

/-!
# The parameters of Step 2 of Lemma 13.9

"Suppose `h(s')/h(s₁) = ℓ_in^{4·10^{-8}}`. Let `r' = h̃(s')ℓ_in^{10^{-8}}` [...] A path ending there has a step longer than
`r'/(2m)`." "Here `r'/h̃(s₁) ≥ ½ℓ_in^{5·10^{-8}}`."

With `L = ℓ_in^{10^{-8}}`: the lattice radius `ρ = ⌊h̃(s')L⌋` and the step bound `b = ⌊ρ/(2m)⌋ - 1` of `step2_set`
(`rho_b_facts`), and `step2_num_at`: in the case `1 - s₁ + η = L⁸(1 - s' + η)`, with `h̃(s')L ≥ 32m`, the bound of
`step2_set` at these `ρ`, `b` is at most `ℓ_in^{-3·10^{-8}}h(s')²` (`step2_bound_le` with `x = 16m/L³`; `h̃(s₁) ≤ 2h(s₁)` since
`η ≤ 3(1 - s₁)`, `h(s') = L⁴h(s₁)`, `γ_{q*} = (h̃(s₁)L²)^{q*}`).
-/

@[expose] public section

namespace QD.M8Tail

/-- The lattice radius `ρ = ⌊X⌋` and `b = ⌊ρ/(2m)⌋ - 1` for `X ≥ 32m`. -/
lemma rho_b_facts {m ρ b : ℕ} (hm : 1 ≤ m) {X : ℝ} (hX : 32 * (m : ℝ) ≤ X) (hρ : ρ = ⌊X⌋₊)
    (hb : b = ρ / (2 * m) - 1) :
    0 < b ∧ 2 * (m * (b + 1)) ≤ ρ ∧ 1 ≤ ρ ∧ X / 2 ≤ (ρ : ℝ) ∧ X / (8 * m) ≤ (b : ℝ) := by
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hfl := Nat.lt_floor_add_one X
  rw [← hρ] at hfl
  have hρX : X / 2 ≤ (ρ : ℝ) := by linarith
  have h2m : 0 < 2 * m := by omega
  obtain ⟨k, hk⟩ : ∃ k, k = ρ / (2 * m) := ⟨_, rfl⟩
  rw [← hk] at hb
  have hk2 : 2 ≤ k := by
    rw [hk, Nat.le_div_iff_mul_le h2m]
    have : ((2 * (2 * m) : ℕ) : ℝ) ≤ ρ := by push_cast; linarith
    exact_mod_cast this
  have hkr : (ρ : ℝ) < (k + 1) * (2 * m) := by
    have h := Nat.lt_div_mul_add (a := ρ) h2m
    rw [← hk] at h
    have : ρ < (k + 1) * (2 * m) := by nlinarith
    exact_mod_cast this
  have hbk : b + 1 = k := by omega
  have hbr : (b : ℝ) = k - 1 := by
    have : ((b + 1 : ℕ) : ℝ) = k := by rw [hbk]
    push_cast at this
    linarith
  refine ⟨by omega, ?_, ?_, hρX, ?_⟩
  · rw [hbk]
    calc 2 * (m * k) = ρ / (2 * m) * (2 * m) := by rw [hk]; ring
      _ ≤ ρ := Nat.div_mul_le_self ρ _
  · have : (1 : ℝ) ≤ ρ := by linarith
    exact_mod_cast this
  · rw [hbr, div_le_iff₀ (by positivity)]
    nlinarith

/-- `γ_{q*} = (h̃ℓ^{2·10^{-8}})^{q*}`, written with `L = ℓ^{10^{-8}}`. -/
lemma jumpDen_self {ℓ : ℝ} (hℓ : 0 < ℓ) (ht : ℝ) (q : ℕ) :
    QD.M3.jumpDenominators ℓ ht q q = (ht * (ℓ ^ ((10 : ℝ) ^ (-8 : ℤ))) ^ 2) ^ q := by
  simp only [QD.M3.jumpDenominators, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero, lt_irrefl, ite_false, pow_zero,
    mul_one]
  rw [mul_pow]
  congr 1
  rw [← Real.rpow_mul_natCast hℓ.le, ← Real.rpow_mul_natCast hℓ.le]
  congr 1
  rw [show ((10 : ℝ) ^ (-8 : ℤ)) = 1 / 10 ^ 8 by norm_num]
  ring

/-- `L^{-3} = ℓ^{-3·10^{-8}}`. -/
lemma inv_L_cube {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ((ℓ ^ ((10 : ℝ) ^ (-8 : ℤ))) ^ 3)⁻¹ = ℓ ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) := by
  rw [← Real.rpow_mul_natCast hℓ.le, Real.rpow_neg hℓ.le]
  norm_num

/-- **Step 2 with its parameters**: in the case `1 - s₁ + η = L⁸(1 - s' + η)` the bound of `step2_set` at `ρ = ⌊h̃(s')L⌋`,
`b = ⌊ρ/(2m)⌋ - 1` is at most `ℓ_in^{-3·10^{-8}}h(s')²`. -/
theorem step2_num_at {ℓ L η s₁ s' μ Cs Cw R : ℝ} {m q ρ b : ℕ} (hℓ : 0 < ℓ) (hLd : L = ℓ ^ ((10 : ℝ) ^ (-8 : ℤ)))
    (hL3 : 3 ≤ L) (hss : s₁ ≤ s') (hs' : s' < 1) (hη : 0 < η) (hrel : 1 - s₁ + η = L ^ 8 * (1 - s' + η))
    (hm : 1 ≤ m) (hbig : 32 * (m : ℝ) ≤ heightLength (1 - s') 0 * L) (hρ : ρ = ⌊heightLength (1 - s') 0 * L⌋₊)
    (hb : b = ρ / (2 * m) - 1) (hh₁ : 1 ≤ heightLength (1 - s₁) η) (hq : 1 ≤ q) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 2)
    (hμm : μ ^ m * heightLength (1 - s') η ^ 2 ≤ 1) (hR : 1 ≤ R) (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw)
    (h1 : 3 * m * R ^ 8 ≤ L ^ 5) (h2 : 9 * m * R ^ 14 * (16 * m / L ^ 3) ^ 2 ≤ (L ^ 3)⁻¹)
    (h3 : 1728 * Cs * (4 / L) ^ 198 * (1 + 2 * R ^ 4 * Cw * L ^ 8) ≤ (L ^ 3)⁻¹) :
    m * (R ^ 4 * (R ^ 4 / ((1 - s₁) + η))) +
        R ^ 4 / ((1 - s₁) - (s' - s₁) + η) *
          (m * (3 * R ^ 3 * R ^ 3 * (s' - s₁) *
            QD.M3.jumpDenominators ℓ (heightLength (1 - s₁) 0) q q ^ 2 * heightLength (1 - s₁) η ^ 2 /
              (b : ℝ) ^ (2 * q)) * R ^ 4) +
        Cs * heightLength (1 - s') η ^ 2 *
          (μ ^ m + (s' - s₁) * (R ^ 4 * (Cw * √(heightLength (1 - s₁) η))) / (1 - μ)) *
          (12 * (Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * heightLength (1 - s') η / ρ) ^ 200)) ≤
      ℓ ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) * heightLength (1 - s') η ^ 2 := by
  have hL : 0 < L := by linarith
  have hτ' : 0 < 1 - s' := by linarith
  have hL8 : 2 ≤ L ^ 8 := by linarith [le_self_pow₀ (by linarith : (1 : ℝ) ≤ L) (by norm_num : (8 : ℕ) ≠ 0)]
  have hp₁ : 0 < 1 - s₁ + η := by linarith
  have hp' : 0 < 1 - s' + η := by linarith
  have hτ₁ : η ≤ 3 * (1 - s₁) := by
    have := mul_le_mul_of_nonneg_right hL8 hp'.le
    linarith
  obtain ⟨h₁, hh₁d⟩ : ∃ x, x = heightLength (1 - s₁) η := ⟨_, rfl⟩
  obtain ⟨h', hh'd⟩ : ∃ x, x = heightLength (1 - s') η := ⟨_, rfl⟩
  obtain ⟨ht₁, ht₁d⟩ : ∃ x, x = heightLength (1 - s₁) 0 := ⟨_, rfl⟩
  obtain ⟨ht', ht'd⟩ : ∃ x, x = heightLength (1 - s') 0 := ⟨_, rfl⟩
  rw [← hh₁d, ← hh'd, ← ht₁d]
  rw [← hh₁d] at hh₁
  rw [← hh'd] at hμm
  rw [← ht'd] at hbig hρ
  have hsq₁ : h₁ ^ 2 = (1 - s₁ + η)⁻¹ := hh₁d ▸ QD.Lib.HeightLength.heightLength_sq hp₁
  have hsq' : h' ^ 2 = (1 - s' + η)⁻¹ := hh'd ▸ QD.Lib.HeightLength.heightLength_sq hp'
  have hsqt₁ : ht₁ ^ 2 = (1 - s₁)⁻¹ := by
    have h := QD.Lib.HeightLength.heightLength_sq (τ := 1 - s₁) (η := 0) (by linarith)
    rw [add_zero, ← ht₁d] at h
    exact h
  have h₁0 : 0 < h₁ := hh₁d ▸ heightLength_pos hp₁
  have h'0 : 0 < h' := hh'd ▸ heightLength_pos hp'
  have ht₁0 : 0 < ht₁ := ht₁d ▸ heightLength_pos (by linarith)
  have ht'0 : 0 < ht' := ht'd ▸ heightLength_pos (by linarith)
  have hhh : h' ^ 2 = L ^ 8 * h₁ ^ 2 := by rw [hsq₁, hsq', hrel]; field_simp
  have hh'eq : h' = L ^ 4 * h₁ := by
    rw [← pow_left_inj₀ h'0.le (by positivity) two_ne_zero, hhh]
    ring
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ (by linarith)
  have hh₁h' : h₁ ≤ h' := by rw [hh'eq]; exact le_mul_of_one_le_left h₁0.le hL4
  have hh't' : h' ≤ ht' := by
    rw [hh'd, ht'd]
    unfold heightLength
    rw [add_zero]
    exact Real.rpow_le_rpow_of_nonpos hτ' (by linarith) (by norm_num)
  have ht₁le : ht₁ ≤ 2 * h₁ := by
    rw [← sq_le_sq₀ ht₁0.le (by positivity), mul_pow, hsqt₁, hsq₁]
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    rw [show (2 : ℝ) ^ 2 * (1 - s₁ + η)⁻¹ * (1 - s₁) = 4 * (1 - s₁) / (1 - s₁ + η) by field_simp; ring]
    rw [le_div_iff₀ hp₁]
    linarith
  obtain ⟨hb0, -, hρ1, hρX, hbX⟩ := rho_b_facts hm hbig hρ hb
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hγ : QD.M3.jumpDenominators ℓ ht₁ q q ≤ (16 * m / L ^ 3 * (b : ℝ)) ^ q := by
    rw [jumpDen_self hℓ, ← hLd]
    refine pow_le_pow_left₀ (by positivity) ?_ q
    have e : 16 * m / L ^ 3 * (ht' * L / (8 * m)) = 2 * ht' / L ^ 2 := by field_simp; ring
    calc ht₁ * L ^ 2 ≤ 2 * h₁ * L ^ 2 := mul_le_mul_of_nonneg_right ht₁le (by positivity)
      _ = 2 * h' / L ^ 2 := by rw [hh'eq]; field_simp
      _ ≤ 2 * ht' / L ^ 2 := by gcongr
      _ = 16 * m / L ^ 3 * (ht' * L / (8 * m)) := e.symm
      _ ≤ 16 * m / L ^ 3 * (b : ℝ) := mul_le_mul_of_nonneg_left hbX (by positivity)
  have hx1 : 16 * (m : ℝ) / L ^ 3 ≤ 1 := by
    have hL3' : 1 ≤ L ^ 3 := one_le_pow₀ (by linarith)
    have hc : 1 ≤ 9 * m * R ^ 14 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hR)
    have hsq : (16 * (m : ℝ) / L ^ 3) ^ 2 ≤ 1 :=
      (le_mul_of_one_le_left (sq_nonneg _) hc).trans (h2.trans (inv_le_one_of_one_le₀ hL3'))
    exact (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 hsq
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ1
  have hρh : 2 * h' / (ρ : ℝ) ≤ 4 / L := by
    rw [div_le_div_iff₀ hρ0 hL]
    have := mul_le_mul_of_nonneg_right hh't' hL.le
    linarith
  have hρ₁ : h₁ ≤ (ρ : ℝ) := by
    have : ht' ≤ ht' * L / 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ L) ht'0.le
      linarith
    linarith
  have hmain := step2_bound_le (m := m) (q := q) (A₁ := (1 - s₁) + η) (A' := (1 - s₁) - (s' - s₁) + η)
    (δ := s' - s₁) hR hh₁ (by rw [hsq₁]) (by rw [hsq']; ring_nf) hhh (by linarith)
    (by rw [hsq₁, ← div_eq_mul_inv, div_le_one hp₁]; linarith) hq hb0 (by rw [jumpDen_self hℓ]; positivity) hγ
    (by positivity) hx1 hρ₁ hρh hμ0 hμ hμm hCs hCw hL h'0.le h1 h2 h3
  rw [← inv_L_cube hℓ, ← hLd]
  exact hmain

end QD.M8Tail
