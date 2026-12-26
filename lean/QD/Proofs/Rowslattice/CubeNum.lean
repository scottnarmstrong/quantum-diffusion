module

public import QD.Proofs.Rowslattice.CubeEps

/-!
# Proposition 18.2, piece (a): the numerical hypotheses of `meshOk_of_events`

At a level `J` of `r` (`J^{200} ≤ r`) with the exponents of `RowExponents`
(`200ν₁ ≤ ν₂ ≤ 1/1000`), the errors of the inputs are `ε₀ = C_l J^{-ν₂/5}` (Lemma 18.7), `e = C_I J^{-1/4}`
(Lemma 18.3), `δ = |C_δ| J^{-1/4}` (Proposition 15.2), `β ≤ r⁻¹`, `K ≤ r^{-10}` (Proposition 15.1), the lag bounds
`c ≥ J^{-ν₂/20}/4`,
`c' ≤ 3J^{ν₂/20}`, the multiplier bound `F = J^{ν₁}` and the coefficient bound `|C_K| J^{12ν₁}` (x.rows-continuum (4)).
Once `J^{ν₂/20}` exceeds a constant (`hbig`), `hec` holds and the error of `meshOk_of_inputs` is at most `J^{-ν₂/10}/2`.
-/

@[expose] public section

namespace QD.Rowslattice

/-- The constant that `J^{ν₂/20}` must exceed. -/
noncomputable def meshBig (CI Cl CK Cδ : ℝ) : ℝ :=
  30 * Cl + 4 * (CI + 1 + 2 * |Cδ|) + 6 * |CK| * (2 * CI + 1 + |Cδ|)

lemma rpow_neg_eq_inv_pow {J : ℝ} (hJ : 0 < J) (t : ℝ) (k : ℕ) : J ^ (-(k * t)) = ((J ^ t) ^ k)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hJ.le, ← Real.rpow_neg hJ.le, mul_comm]

/-- The second term of the mesh error: `r⁻² F K (2η⁻¹ + K) ≤ 3r^{-8}`. -/
lemma mesh_t2 {r F K η : ℝ} (hr2 : 2 ≤ r) (hF : F ≤ r) (hηpos : 0 < η) (hηinv : η⁻¹ ≤ r ^ 2 * F) (hK0 : 0 ≤ K)
    (hK : K ≤ (r ^ 10)⁻¹) : |(r ^ 2)⁻¹| * (F * K * (η⁻¹ + η⁻¹ + K)) ≤ 3 * (r ^ 8)⁻¹ := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hr2' : 0 < r ^ 2 := by positivity
  have hK1 : K ≤ 1 := hK.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hr1))
  rw [abs_of_pos (inv_pos.2 hr2')]
  have hA : η⁻¹ + η⁻¹ + K ≤ 3 * r ^ 3 := by
    have h1 : r ^ 2 * F ≤ r ^ 2 * r := mul_le_mul_of_nonneg_left hF hr2'.le
    have h2 : r ^ 2 * r = r ^ 3 := by ring
    have h3 : 1 ≤ r ^ 3 := one_le_pow₀ hr1
    linarith
  have hF0 : 0 ≤ F := by
    have : 0 < η⁻¹ := inv_pos.2 hηpos
    by_contra hneg
    push Not at hneg
    have : r ^ 2 * F < 0 := mul_neg_of_pos_of_neg hr2' hneg
    linarith
  have hpos : 0 ≤ η⁻¹ + η⁻¹ + K := by positivity
  have hB : F * K * (η⁻¹ + η⁻¹ + K) ≤ r * (r ^ 10)⁻¹ * (3 * r ^ 3) :=
    calc F * K * (η⁻¹ + η⁻¹ + K) ≤ r * (r ^ 10)⁻¹ * (η⁻¹ + η⁻¹ + K) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hF hK hK0 hr0.le) hpos
      _ ≤ r * (r ^ 10)⁻¹ * (3 * r ^ 3) := mul_le_mul_of_nonneg_left hA (by positivity)
  have hC : (r ^ 2)⁻¹ * (r * (r ^ 10)⁻¹ * (3 * r ^ 3)) = 3 * (r ^ 8)⁻¹ := by
    field_simp
  calc (r ^ 2)⁻¹ * (F * K * (η⁻¹ + η⁻¹ + K)) ≤ (r ^ 2)⁻¹ * (r * (r ^ 10)⁻¹ * (3 * r ^ 3)) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = 3 * (r ^ 8)⁻¹ := hC

lemma three_inv_pow_le {r X : ℝ} (hr2 : 2 ≤ r) (hX0 : 0 < X) (hXr : X ^ 2 ≤ r) : 3 * (r ^ 8)⁻¹ ≤ (X ^ 2)⁻¹ / 6 := by
  have hr0 : 0 < r := by linarith
  have h7 : (2 : ℝ) ^ 7 ≤ r ^ 7 := pow_le_pow_left₀ (by norm_num) hr2 7
  have h8 : 128 * r ≤ r ^ 7 * r := mul_le_mul_of_nonneg_right (by norm_num at h7; linarith) hr0.le
  have he : r ^ 8 = r ^ 7 * r := by ring
  have hr7 : 18 * X ^ 2 ≤ r ^ 8 := by nlinarith
  rw [show (3 : ℝ) * (r ^ 8)⁻¹ = 3 / r ^ 8 by ring, show (X ^ 2)⁻¹ / 6 = 1 / (6 * X ^ 2) by field_simp,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The powers of `J` used by `meshNum`, in terms of `X = J^{ν₂/20}`. -/
lemma mesh_powers {r J ν₁ ν₂ : ℝ} (hJ : 1 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (h12 : 200 * ν₁ ≤ ν₂) (hν₂s : ν₂ ≤ 1 / 1000) :
    1 ≤ J ^ (ν₂ / 20) ∧ J ^ (-(ν₂ / 10)) = ((J ^ (ν₂ / 20)) ^ 2)⁻¹ ∧ J ^ (-(ν₂ / 20)) = (J ^ (ν₂ / 20))⁻¹ ∧
      J ^ (-(1 / 4 : ℝ)) ≤ ((J ^ (ν₂ / 20)) ^ 3)⁻¹ ∧
      J ^ (12 * ν₁) * J ^ (-(1 / 4 : ℝ)) ≤ ((J ^ (ν₂ / 20)) ^ 3)⁻¹ ∧ (J ^ (ν₂ / 20)) ^ 2 ≤ r ∧
      J ^ ν₁ ≤ r ∧ r⁻¹ ≤ J ^ (-(1 / 4 : ℝ)) := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : J ≤ r := (Real.self_le_rpow_of_one_le hJ (by norm_num)).trans hr
  refine ⟨Real.one_le_rpow hJ (by positivity), ?_, Real.rpow_neg hJ0.le _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← rpow_neg_eq_inv_pow hJ0]; congr 1; push_cast; ring
  · rw [← rpow_neg_eq_inv_pow hJ0]
    exact Real.rpow_le_rpow_of_exponent_le hJ (by push_cast; linarith)
  · rw [← rpow_neg_eq_inv_pow hJ0, ← Real.rpow_add hJ0]
    exact Real.rpow_le_rpow_of_exponent_le hJ (by push_cast; linarith)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
    refine (Real.rpow_le_rpow_of_exponent_le hJ ?_).trans ((Real.rpow_one J).le.trans hJ1)
    push_cast; linarith
  · exact ((Real.rpow_le_rpow_of_exponent_le hJ (by linarith : ν₁ ≤ 1)).trans (Real.rpow_one J).le).trans hJ1
  · rw [Real.rpow_neg hJ0.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos hJ0 _) ?_
    exact (Real.rpow_le_rpow_of_exponent_le hJ (by norm_num : (1 / 4 : ℝ) ≤ 200)).trans hr

/-- `η⁻¹ ≤ r² J^{ν₁}` for `J^{-ν₁} ≤ r²η`. -/
lemma inv_le_of_height {r J ν₁ η : ℝ} (hJ0 : 0 < J) (hη : J ^ (-ν₁) ≤ r ^ 2 * η) (hηpos : 0 < η) :
    η⁻¹ ≤ r ^ 2 * J ^ ν₁ := by
  rw [inv_le_iff_one_le_mul₀ hηpos]
  have h1 : J ^ (-ν₁) * J ^ ν₁ = 1 := by rw [← Real.rpow_add hJ0]; simp
  calc (1 : ℝ) = J ^ (-ν₁) * J ^ ν₁ := h1.symm
    _ ≤ (r ^ 2 * η) * J ^ ν₁ := mul_le_mul_of_nonneg_right hη (Real.rpow_pos_of_pos hJ0 _).le
    _ = r ^ 2 * J ^ ν₁ * η := by ring

/-- **The lag condition `hec`** of `meshOk_of_events`. -/
lemma mesh_hec {X q CI β Cδ : ℝ} (hX1 : 1 ≤ X) (hX3 : q ≤ (X ^ 3)⁻¹) (hβq : β ≤ q) (hCI : 0 ≤ CI)
    (b2 : 4 * (CI + 1 + 2 * |Cδ|) ≤ X) : CI * q + β + 2 * (|Cδ| * q) ≤ X⁻¹ / 4 := by
  have hX0 : 0 < X := by linarith
  have hCδ := abs_nonneg Cδ
  have hm : (CI + 1 + 2 * |Cδ|) * q ≤ (CI + 1 + 2 * |Cδ|) * (X ^ 3)⁻¹ :=
    mul_le_mul_of_nonneg_left hX3 (by positivity)
  have he : (CI + 1 + 2 * |Cδ|) * q = CI * q + q + 2 * (|Cδ| * q) := by ring
  have hsmall : (CI + 1 + 2 * |Cδ|) * (X ^ 3)⁻¹ ≤ X⁻¹ / 4 := by
    rw [mul_inv_le_iff₀ (by positivity)]
    have : X⁻¹ / 4 * X ^ 3 = X ^ 2 / 4 := by field_simp
    rw [this]
    have : X ≤ X ^ 2 := by nlinarith
    linarith
  linarith

/-- The third term of the mesh error. -/
lemma mesh_t3 {X q CI β Cδ CK P : ℝ} {κ : ℂ} (hX1 : 1 ≤ X) (hq0 : 0 ≤ q) (hβ0 : 0 ≤ β) (hβq : β ≤ q)
    (hCI : 0 ≤ CI) (hP0 : 0 ≤ P) (hP : P * q ≤ (X ^ 3)⁻¹) (hκ : ‖κ‖ ≤ |CK| * P)
    (b3 : 6 * |CK| * (2 * CI + 1 + |Cδ|) ≤ X) :
    ‖κ‖ * (2 * (CI * q) + β + |Cδ| * q) ≤ (X ^ 2)⁻¹ / 6 := by
  have hX0 : 0 < X := by linarith
  have hCδ := abs_nonneg Cδ
  have hCK := abs_nonneg CK
  have hp : 0 ≤ 2 * (CI * q) + β + |Cδ| * q := by positivity
  have he : (2 * CI + 1 + |Cδ|) * q = 2 * (CI * q) + q + |Cδ| * q := by ring
  have hm : 2 * (CI * q) + β + |Cδ| * q ≤ (2 * CI + 1 + |Cδ|) * q := by linarith
  calc ‖κ‖ * (2 * (CI * q) + β + |Cδ| * q) ≤ |CK| * P * ((2 * CI + 1 + |Cδ|) * q) :=
        mul_le_mul hκ hm hp (by positivity)
    _ = |CK| * (2 * CI + 1 + |Cδ|) * (P * q) := by ring
    _ ≤ |CK| * (2 * CI + 1 + |Cδ|) * (X ^ 3)⁻¹ := mul_le_mul_of_nonneg_left hP (by positivity)
    _ ≤ (X ^ 2)⁻¹ / 6 := by
        rw [mul_inv_le_iff₀ (by positivity)]
        have : (X ^ 2)⁻¹ / 6 * X ^ 3 = X / 6 := by field_simp
        rw [this]
        linarith

/-- **The numerical hypotheses of `meshOk_of_events`.** -/
lemma meshNum {r J ν₁ ν₂ CI Cl CK Cδ β K c c' : ℝ} (hJ : 1 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) (hr2 : 2 ≤ r)
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (h12 : 200 * ν₁ ≤ ν₂) (hν₂s : ν₂ ≤ 1 / 1000) (hCI : 0 ≤ CI) (hCl : 0 ≤ Cl)
    (hβ0 : 0 ≤ β) (hβ : β ≤ r⁻¹) (hK0 : 0 ≤ K) (hK : K ≤ (r ^ 10)⁻¹) (hc : J ^ (-(ν₂ / 20)) / 4 ≤ c)
    (hc'0 : 0 ≤ c') (hc' : c' ≤ 3 * J ^ (ν₂ / 20)) (hbig : meshBig CI Cl CK Cδ ≤ J ^ (ν₂ / 20)) :
    CI * J ^ (-(1 / 4 : ℝ)) + β + 2 * (|Cδ| * J ^ (-(1 / 4 : ℝ))) ≤ c ∧
    ∀ η : ℝ, J ^ (-ν₁) ≤ r ^ 2 * η → ∀ κ : ℂ, ‖κ‖ ≤ |CK| * J ^ (12 * ν₁) →
      Cl * J ^ (-(ν₂ / 5)) * ((c' + (CI * J ^ (-(1 / 4 : ℝ)) + β + 2 * (|Cδ| * J ^ (-(1 / 4 : ℝ))))) +
          J ^ (-(1 / 10 ^ 10 : ℝ))) +
        |(r ^ 2)⁻¹| * (J ^ ν₁ * K * (η⁻¹ + η⁻¹ + K)) +
        ‖κ‖ * (2 * (CI * J ^ (-(1 / 4 : ℝ))) + β + |Cδ| * J ^ (-(1 / 4 : ℝ))) ≤ J ^ (-(ν₂ / 10)) / 2 := by
  have hJ0 : 0 < J := by linarith
  obtain ⟨hX1, hX2, hXm, hX3, hX3', hXr, hJν, hrq⟩ := mesh_powers hJ hr hν₁ hν₂ h12 hν₂s
  set X := J ^ (ν₂ / 20) with hXdef
  set q := J ^ (-(1 / 4 : ℝ)) with hqdef
  have hX0 : 0 < X := by linarith
  have hq0 : 0 ≤ q := Real.rpow_nonneg hJ0.le _
  have hβq : β ≤ q := hβ.trans hrq
  have hb : 0 ≤ 4 * (CI + 1 + 2 * |Cδ|) ∧ 0 ≤ 6 * |CK| * (2 * CI + 1 + |Cδ|) := by
    have := abs_nonneg Cδ
    have := abs_nonneg CK
    constructor <;> positivity
  have b1 : 30 * Cl ≤ X := by unfold meshBig at hbig; linarith
  have b2 : 4 * (CI + 1 + 2 * |Cδ|) ≤ X := by unfold meshBig at hbig; linarith
  have b3 : 6 * |CK| * (2 * CI + 1 + |Cδ|) ≤ X := by unfold meshBig at hbig; linarith
  have hec0 := mesh_hec hX1 hX3 hβq hCI b2
  refine ⟨hec0.trans (hXm ▸ hc), fun η hη κ hκ => ?_⟩
  have hs : CI * q + β + 2 * (|Cδ| * q) + J ^ (-(1 / 10 ^ 10 : ℝ)) ≤ 2 := by
    have : J ^ (-(1 / 10 ^ 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
    have : X⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hX1
    linarith
  have t1 := eps_first_le hCl hJ hν₂ hc'0 hc' hs b1
  have e1 : Cl * J ^ (-(ν₂ / 5)) * ((c' + (CI * q + β + 2 * (|Cδ| * q))) + J ^ (-(1 / 10 ^ 10 : ℝ))) =
      Cl * J ^ (-(ν₂ / 5)) * (c' + (CI * q + β + 2 * (|Cδ| * q) + J ^ (-(1 / 10 ^ 10 : ℝ)))) := by ring
  have hηpos : 0 < η := by
    have : 0 < r ^ 2 * η := lt_of_lt_of_le (Real.rpow_pos_of_pos hJ0 _) hη
    exact pos_of_mul_pos_right this (by positivity)
  have t2 := (mesh_t2 hr2 hJν hηpos (inv_le_of_height hJ0 hη hηpos) hK0 hK).trans
    (three_inv_pow_le hr2 hX0 hXr)
  have t3 := mesh_t3 hX1 hq0 hβ0 hβq hCI (Real.rpow_nonneg hJ0.le _) hX3' hκ b3
  rw [e1, hX2]
  rw [hX2] at t1
  linarith

end QD.Rowslattice
