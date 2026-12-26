module

public import QD.Proofs.Narrow.Numeric

/-!
# Proposition 21.4: the error sum against `δJ^{-150σ}`

Each error term is at most `δ K J^{-199σ}` with `K` independent of `M` and `J`, from (18.19): `201σ ≤ ν₁/4 - σ/2`,
`201σ ≤ ν₂/10 - σ`, `2000σ < 1/4`; then `K ≤ J^{49σ}/2` for large `J` closes.
-/

@[expose] public section

namespace QD.Narrow

/-- The constant of the Poisson bound after `poissonE_le`. -/
noncomputable def Ke (B L : ℝ) : ℝ :=
  5 * (Real.pi⁻¹ * (poissonK * √(2 * B * (L + B))) + 8 * B)

lemma Ke_nonneg {B : ℝ} (hB : 0 ≤ B) (L : ℝ) : 0 ≤ Ke B L := by
  have := poissonK_nonneg
  unfold Ke
  positivity

lemma rpow_mono {J a b : ℝ} (hJ : 1 ≤ J) (h : a ≤ b) : J ^ a ≤ J ^ b :=
  Real.rpow_le_rpow_of_exponent_le hJ h

lemma rpow_mul_rpow {J a b : ℝ} (hJ : 1 ≤ J) : J ^ a * J ^ b = J ^ (a + b) :=
  (Real.rpow_add (zero_lt_one.trans_le hJ) a b).symm

/-- `√(J^{2σ} J^{σ-ν₁/2}) ≤ J^{-200σ}`. -/
lemma sqrt_rpow_le {J σ ν₁ : ℝ} (hJ : 1 ≤ J) (hν : 201 * σ ≤ ν₁ / 4 - σ / 2) :
    √(J ^ (2 * σ) * J ^ (σ - ν₁ / 2)) ≤ J ^ (-(200 * σ)) := by
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  rw [rpow_mul_rpow hJ]
  have h : J ^ (2 * σ + (σ - ν₁ / 2)) ≤ (J ^ (-(200 * σ))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
    exact rpow_mono hJ (by push_cast; linarith only [hν])
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (Real.rpow_nonneg hJ0.le _))

/-- **Step 1** (proof of Proposition 21.4): `δΛe(4B+e) ≤ δ K J^{-199σ}`. -/
lemma term1_le {J σ ν₁ δ B L e₀ Lv eb ε A : ℝ} (hJ : 1 ≤ J) (hσ : 0 < σ) (hν : 201 * σ ≤ ν₁ / 4 - σ / 2)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hL : 0 ≤ L) (he₀ : 0 ≤ e₀) (hLv : Lv ≤ J ^ (σ / 10 ^ 5))
    (heb : eb ≤ e₀) (hA : A ≤ J ^ (2 * σ)) (hε0 : 0 ≤ ε) (hε : ε ≤ J ^ (σ - ν₁ / 2)) :
    δ * (3 * Lv + 2 * eb) * (poissonE B (L + B * A) ε * (4 * B + poissonE B (L + B * A) ε)) ≤
      δ * ((3 + 2 * e₀) * (Ke B L * (4 * B + Ke B L))) * J ^ (-(199 * σ)) := by
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hX : 1 ≤ J ^ (2 * σ) := Real.one_le_rpow hJ (by positivity)
  have hY : J ^ (σ - ν₁ / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by linarith only [hν, hσ])
  have hw := sqrt_rpow_le hJ hν
  have hw1 : J ^ (-(200 * σ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by linarith only [hσ])
  have he := poissonE_le hB hL hA hX hε0 hε hY
  set e := poissonE B (L + B * A) ε
  set w := √(J ^ (2 * σ) * J ^ (σ - ν₁ / 2))
  have hK := Ke_nonneg hB L
  change e ≤ Ke B L * w at he
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have he0 : 0 ≤ e := poissonE_nonneg hB hε0
  have he1 : e ≤ Ke B L * J ^ (-(200 * σ)) := he.trans (mul_le_mul_of_nonneg_left hw hK)
  have he2 : e ≤ Ke B L := he1.trans (mul_le_of_le_one_right hK hw1)
  have hs1 : 1 ≤ J ^ (σ / 10 ^ 5) := Real.one_le_rpow hJ (by positivity)
  have hΛ : 3 * Lv + 2 * eb ≤ (3 + 2 * e₀) * J ^ (σ / 10 ^ 5) := by nlinarith only [hLv, heb, hs1, he₀]
  have hp : e * (4 * B + e) ≤ Ke B L * (4 * B + Ke B L) * J ^ (-(200 * σ)) := by
    calc e * (4 * B + e) ≤ (Ke B L * J ^ (-(200 * σ))) * (4 * B + Ke B L) :=
          mul_le_mul he1 (by linarith only [he2]) (by positivity) (by positivity)
      _ = _ := by ring
  have hpow : J ^ (σ / 10 ^ 5) * J ^ (-(200 * σ)) ≤ J ^ (-(199 * σ)) := by
    rw [rpow_mul_rpow hJ]
    exact rpow_mono hJ (by linarith only [hσ])
  calc δ * (3 * Lv + 2 * eb) * (e * (4 * B + e)) ≤
        δ * ((3 + 2 * e₀) * J ^ (σ / 10 ^ 5)) * (Ke B L * (4 * B + Ke B L) * J ^ (-(200 * σ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hΛ hδ) hp (by positivity) (by positivity)
    _ = δ * ((3 + 2 * e₀) * (Ke B L * (4 * B + Ke B L))) * (J ^ (σ / 10 ^ 5) * J ^ (-(200 * σ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- **Step 2, the four pairs** (proof of Proposition 21.4): `(δ/π)²I₁I₂r²J^{-ν₂/10} ≤ δ K J^{-199σ}` since
`r²δ ≤ J^σ`. -/
lemma term2_le {J σ ν₂ δ r I₁ I₂ : ℝ} (hJ : 1 ≤ J) (hσ : 0 < σ) (hν : 201 * σ ≤ ν₂ / 10 - σ) (hδ : 0 ≤ δ)
    (hI₁ : 0 ≤ I₁) (hI₂ : 0 ≤ I₂) (hrδ : r ^ 2 * δ ≤ J ^ σ) :
    δ / Real.pi * (δ / Real.pi * (I₁ * (I₂ * (r ^ 2 * J ^ (-(ν₂ / 10)))))) ≤
      δ * (I₁ * I₂ / Real.pi ^ 2) * J ^ (-(199 * σ)) := by
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hpow : J ^ σ * J ^ (-(ν₂ / 10)) ≤ J ^ (-(199 * σ)) := by
    rw [rpow_mul_rpow hJ]
    exact rpow_mono hJ (by linarith only [hν, hσ])
  have hπ := Real.pi_pos
  calc δ / Real.pi * (δ / Real.pi * (I₁ * (I₂ * (r ^ 2 * J ^ (-(ν₂ / 10)))))) =
        δ * (I₁ * I₂ / Real.pi ^ 2) * ((r ^ 2 * δ) * J ^ (-(ν₂ / 10))) := by field_simp
    _ ≤ δ * (I₁ * I₂ / Real.pi ^ 2) * (J ^ σ * J ^ (-(ν₂ / 10))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrδ (Real.rpow_nonneg hJ0.le _)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- **Step 2, the damping and `𝒟_{M,J} → 𝒟_M`** (proof of Proposition 21.4). -/
lemma term3_le {J σ ν₁ cD δ r t η Tn Lv I₁ F Fm εD KD : ℝ} (hJ : 1 ≤ J) (hσ : 0 < σ)
    (hν : 201 * σ ≤ ν₁ / 4 - σ / 2) (hc : 200 * σ ≤ cD) (hδ : 0 ≤ δ) (hI₁ : 0 ≤ I₁) (hF : 0 ≤ F) (hFm : 0 ≤ Fm)
    (hKD : 0 ≤ KD) (hTn : Tn ≤ 3 * Lv) (hLv : Lv ≤ J ^ (σ / 10 ^ 5)) (hrη : r ^ 2 * η = J ^ (-(ν₁ / 2)))
    (ht : |t| ≤ J ^ σ) (hrδ0 : 0 < r ^ 2 * δ) (hrδ : J ^ (-σ) ≤ r ^ 2 * δ) (hεD0 : 0 ≤ εD)
    (hεD : εD ≤ KD * J ^ (-cD)) :
    δ / (2 * Real.pi ^ 2) * (Tn * (I₁ * (2 * r ^ 2 * η * (|t| * F) + 2 * r ^ 2 * η * (r ^ 2 * δ)⁻¹ * Fm + εD * F))) ≤
      δ * (3 * I₁ * (2 * F + 2 * Fm + KD * F) / (2 * Real.pi ^ 2)) * J ^ (-(199 * σ)) := by
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hπ := Real.pi_pos
  have hinv : (r ^ 2 * δ)⁻¹ ≤ J ^ σ := by
    rw [inv_le_comm₀ hrδ0 (Real.rpow_pos_of_pos hJ0 _), ← Real.rpow_neg hJ0.le]
    exact hrδ
  have h200 : J ^ σ * J ^ (-(ν₁ / 2)) ≤ J ^ (-(200 * σ)) := by
    rw [rpow_mul_rpow hJ]
    exact rpow_mono hJ (by linarith only [hν, hσ])
  have h1 : 2 * r ^ 2 * η * (|t| * F) ≤ 2 * F * J ^ (-(200 * σ)) := by
    rw [mul_assoc 2, hrη]
    calc 2 * J ^ (-(ν₁ / 2)) * (|t| * F) ≤ 2 * J ^ (-(ν₁ / 2)) * (J ^ σ * F) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hF) (by positivity)
      _ = 2 * F * (J ^ σ * J ^ (-(ν₁ / 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h200 (by positivity)
  have h2 : 2 * r ^ 2 * η * (r ^ 2 * δ)⁻¹ * Fm ≤ 2 * Fm * J ^ (-(200 * σ)) := by
    rw [mul_assoc 2, hrη]
    calc 2 * J ^ (-(ν₁ / 2)) * (r ^ 2 * δ)⁻¹ * Fm ≤ 2 * J ^ (-(ν₁ / 2)) * J ^ σ * Fm :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by positivity)) hFm
      _ = 2 * Fm * (J ^ σ * J ^ (-(ν₁ / 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h200 (by positivity)
  have h3 : εD * F ≤ KD * F * J ^ (-(200 * σ)) := by
    calc εD * F ≤ KD * J ^ (-cD) * F := mul_le_mul_of_nonneg_right hεD hF
      _ ≤ KD * J ^ (-(200 * σ)) * F :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rpow_mono hJ (by linarith only [hc])) hKD) hF
      _ = _ := by ring
  have hT : Tn ≤ 3 * J ^ (σ / 10 ^ 5) := hTn.trans (by linarith only [hLv])
  have hpow : J ^ (σ / 10 ^ 5) * J ^ (-(200 * σ)) ≤ J ^ (-(199 * σ)) := by
    rw [rpow_mul_rpow hJ]
    exact rpow_mono hJ (by linarith only [hσ])
  have hsum : 2 * r ^ 2 * η * (|t| * F) + 2 * r ^ 2 * η * (r ^ 2 * δ)⁻¹ * Fm + εD * F ≤
      (2 * F + 2 * Fm + KD * F) * J ^ (-(200 * σ)) := by linarith only [h1, h2, h3]
  have hs0 : 0 ≤ 2 * r ^ 2 * η * (|t| * F) + 2 * r ^ 2 * η * (r ^ 2 * δ)⁻¹ * Fm + εD * F := by
    have : 0 ≤ r ^ 2 * η := hrη ▸ Real.rpow_nonneg hJ0.le _
    have h4 : 0 ≤ (r ^ 2 * δ)⁻¹ := inv_nonneg.2 hrδ0.le
    have e1 : 2 * r ^ 2 * η = 2 * (r ^ 2 * η) := by ring
    rw [e1]
    positivity
  calc δ / (2 * Real.pi ^ 2) * (Tn * (I₁ * (2 * r ^ 2 * η * (|t| * F) + 2 * r ^ 2 * η * (r ^ 2 * δ)⁻¹ * Fm +
        εD * F))) ≤ δ / (2 * Real.pi ^ 2) * ((3 * J ^ (σ / 10 ^ 5)) * (I₁ * ((2 * F + 2 * Fm + KD * F) *
          J ^ (-(200 * σ))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hT (mul_le_mul_of_nonneg_left hsum hI₁) (by positivity)
          (by positivity)) (by positivity)
    _ = δ * (3 * I₁ * (2 * F + 2 * Fm + KD * F) / (2 * Real.pi ^ 2)) * (J ^ (σ / 10 ^ 5) * J ^ (-(200 * σ))) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- **Step 3** (proof of Proposition 21.4): the constant test,
`δ e Λ + (δ/π) I (2e_b + δη_J^{-2}) ≤ δ K J^{-199σ}`. -/
lemma term4_le {J σ ν₁ δ B L e₀ Lv eb ε I : ℝ} (hJ : 1 ≤ J) (hσ : 0 < σ) (hν : 201 * σ ≤ ν₁ / 4 - σ / 2)
    (hσ8 : 2000 * σ < 1 / 4) (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hL : 0 ≤ L) (he₀ : 0 ≤ e₀) (hI : 0 ≤ I)
    (hLv0 : 0 ≤ Lv) (heb0 : 0 ≤ eb) (hLv : Lv ≤ J ^ (σ / 10 ^ 5)) (heb : eb ≤ e₀ * J ^ (-(1 / 8 : ℝ))) (hε0 : 0 ≤ ε)
    (hε : ε ≤ J ^ (σ - ν₁ / 2)) (hδJ : δ ≤ J ^ (σ - 400)) :
    δ * (poissonE (B * B) (2 * B * L) ε * (3 * Lv + 2 * eb)) +
        δ / Real.pi * (I * (2 * eb + δ * ((J ^ (-12 : ℝ))⁻¹ * (J ^ (-12 : ℝ))⁻¹))) ≤
      δ * (Ke (B * B) (2 * B * L) * (3 + 2 * e₀) + I * (2 * e₀ + 1) / Real.pi) * J ^ (-(199 * σ)) := by
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hπ := Real.pi_pos
  have hY : J ^ (σ - ν₁ / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by linarith only [hν, hσ])
  have hX : 1 ≤ J ^ (2 * σ) := Real.one_le_rpow hJ (by positivity)
  have he := poissonE_le (L := 2 * B * L) (A := 0) (mul_nonneg hB hB) (by positivity) (zero_le_one.trans hX) hX hε0
    hε hY
  rw [mul_zero, add_zero] at he
  have hw : √(J ^ (2 * σ) * J ^ (σ - ν₁ / 2)) ≤ J ^ (-(200 * σ)) := sqrt_rpow_le hJ hν
  have hK := Ke_nonneg (mul_nonneg hB hB) (2 * B * L)
  set e := poissonE (B * B) (2 * B * L) ε
  have he0 : 0 ≤ e := poissonE_nonneg (mul_nonneg hB hB) hε0
  have he1 : e ≤ Ke (B * B) (2 * B * L) * J ^ (-(200 * σ)) := he.trans (mul_le_mul_of_nonneg_left hw hK)
  have hs1 : 1 ≤ J ^ (σ / 10 ^ 5) := Real.one_le_rpow hJ (by positivity)
  have hb8 : J ^ (-(1 / 8 : ℝ)) ≤ J ^ (-(199 * σ)) := rpow_mono hJ (by linarith only [hσ8])
  have hb1 : J ^ (-(1 / 8 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
  have heb1 : eb ≤ e₀ := heb.trans (mul_le_of_le_one_right he₀ hb1)
  have hΛ : 3 * Lv + 2 * eb ≤ (3 + 2 * e₀) * J ^ (σ / 10 ^ 5) := by nlinarith only [hLv, heb1, hs1, he₀]
  have hpow : J ^ (-(200 * σ)) * J ^ (σ / 10 ^ 5) ≤ J ^ (-(199 * σ)) := by
    rw [rpow_mul_rpow hJ]
    exact rpow_mono hJ (by linarith only [hσ])
  have hA : δ * (e * (3 * Lv + 2 * eb)) ≤ δ * (Ke (B * B) (2 * B * L) * (3 + 2 * e₀)) * J ^ (-(199 * σ)) := by
    calc δ * (e * (3 * Lv + 2 * eb)) ≤ δ * ((Ke (B * B) (2 * B * L) * J ^ (-(200 * σ))) *
          ((3 + 2 * e₀) * J ^ (σ / 10 ^ 5))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul he1 hΛ (by linarith only [hLv0, heb0])
            (by positivity)) hδ
      _ = δ * (Ke (B * B) (2 * B * L) * (3 + 2 * e₀)) * (J ^ (-(200 * σ)) * J ^ (σ / 10 ^ 5)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have h24 : δ * ((J ^ (-12 : ℝ))⁻¹ * (J ^ (-12 : ℝ))⁻¹) ≤ J ^ (-(199 * σ)) := by
    rw [← Real.rpow_neg hJ0.le, neg_neg, rpow_mul_rpow hJ]
    calc δ * J ^ ((12 : ℝ) + 12) ≤ J ^ (σ - 400) * J ^ ((12 : ℝ) + 12) :=
          mul_le_mul_of_nonneg_right hδJ (Real.rpow_nonneg hJ0.le _)
      _ = J ^ (σ - 400 + (12 + 12)) := rpow_mul_rpow hJ
      _ ≤ _ := rpow_mono hJ (by linarith only [hσ8, hσ])
  have hB2 : 2 * eb + δ * ((J ^ (-12 : ℝ))⁻¹ * (J ^ (-12 : ℝ))⁻¹) ≤ (2 * e₀ + 1) * J ^ (-(199 * σ)) := by
    nlinarith only [heb, hb8, he₀, h24]
  have hB' : δ / Real.pi * (I * (2 * eb + δ * ((J ^ (-12 : ℝ))⁻¹ * (J ^ (-12 : ℝ))⁻¹))) ≤
      δ * (I * (2 * e₀ + 1) / Real.pi) * J ^ (-(199 * σ)) := by
    calc δ / Real.pi * (I * (2 * eb + δ * ((J ^ (-12 : ℝ))⁻¹ * (J ^ (-12 : ℝ))⁻¹))) ≤
          δ / Real.pi * (I * ((2 * e₀ + 1) * J ^ (-(199 * σ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB2 hI) (by positivity)
      _ = _ := by ring
  linarith only [hA, hB']

/-- **The sum**: `δKJ^{-199σ} ≤ δJ^{-150σ}` once `K ≤ J^{49σ}`. -/
lemma final_le {J σ δ K X : ℝ} (hJ : 1 ≤ J) (hδ : 0 ≤ δ) (hX : X ≤ δ * K * J ^ (-(199 * σ)))
    (hK : K ≤ J ^ (49 * σ)) : X ≤ δ * J ^ (-(150 * σ)) := by
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  refine hX.trans ?_
  calc δ * K * J ^ (-(199 * σ)) ≤ δ * J ^ (49 * σ) * J ^ (-(199 * σ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hδ) (Real.rpow_nonneg hJ0.le _)
    _ = δ * J ^ (-(150 * σ)) := by
        rw [mul_assoc, rpow_mul_rpow hJ]
        ring_nf

end QD.Narrow
