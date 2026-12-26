module

public import QD.Proofs.PResponse.Event

/-!
# Proposition 17.1: the error sums of Steps 2-5 are `O(J^{-c})`

`numOK_of`: with `x = J^ν ≥ 1`, `u = J^{-c}`, `x^{10}u ≤ 1` and the error inputs bounded by multiples of `u⁴` (the bounds of
Lemma 16.5, Lemma 17.3, Proposition 16.3 and Proposition 11.1 are `J^{-3γ₃}`, `J^{-3}`, `J^{-c_h}`, `J^{-0.1}`, all `≤ u⁴`
for `c ≤ ¼ min{3γ₃, c_h, 0.1}`), the numerical conditions `NumOK` of `body_of_facts` hold with `Err = C_tot u` and `F = 6x³`.
-/

@[expose] public section

open MeasureTheory

namespace QD.PResponse

/-- The constant of `e`. -/
noncomputable def constE (C11 C12 v₀ : ℝ) : ℝ := C12 + C11 / 2 + 27 / (4 * v₀ ^ 2) + 3 * C12 / (2 * v₀)

/-- The constant of `β`. -/
noncomputable def constB (C11 C12 v₀ : ℝ) : ℝ := 16 * C12 + 48 * constE C11 C12 v₀ + 1

/-- The total constant. -/
noncomputable def constTot (C11 C12 Ch Cp CL V₁ v₀ : ℝ) : ℝ :=
  (36 * constB C11 C12 v₀ + 7 * Ch + 36 * Cp + 144 + 4 * CL * V₁ / v₀) +
    (12 * constB C11 C12 v₀ + 2 * Ch + 12 * Cp + 48 + 4 * CL / v₀) + 36 * (5 + Cp) + 12 * (5 + Cp)

lemma constE_nonneg {C11 C12 v₀ : ℝ} (h11 : 0 ≤ C11) (h12 : 0 ≤ C12) (hv : 0 < v₀) : 0 ≤ constE C11 C12 v₀ := by
  unfold constE; positivity

lemma constB_nonneg {C11 C12 v₀ : ℝ} (h11 : 0 ≤ C11) (h12 : 0 ≤ C12) (hv : 0 < v₀) : 0 ≤ constB C11 C12 v₀ := by
  unfold constB; have := constE_nonneg h11 h12 hv; positivity

/-- `J^{-ν} = x⁻¹` and `J^{2ν} = x²` for `x = J^ν`. -/
lemma rpow_facts {J ν x : ℝ} (hJ : 0 < J) (hx : J ^ ν = x) : J ^ (-ν) = x⁻¹ ∧ J ^ (2 * ν) = x ^ 2 := by
  refine ⟨by rw [Real.rpow_neg hJ.le, hx], ?_⟩
  rw [mul_comm, Real.rpow_mul hJ.le, hx, Real.rpow_two]

/-- The bound on `e`. -/
lemma bound_e {r τ x u vs v₀ ε₁ ε₂ d C11 C12 : ℝ} (hx1 : 1 ≤ x) (hv₀ : 0 < v₀) (hv : v₀ ≤ vs) (hτ0 : 0 < τ)
    (hr : 0 < r) (hτ : (r ^ 2 * τ)⁻¹ ≤ u ^ 4) (h11 : 0 ≤ C11) (h12 : 0 ≤ C12) (hε₁ : ε₁ ≤ C12 * u ^ 4)
    (hε₂ : ε₂ ≤ C11 * u ^ 4) (hd : d ≤ C12 * u ^ 4) :
    ε₁ + ε₂ / 2 + 3 * (9 / 4 * x ^ 2 / (r ^ 2 * τ * vs ^ 2)) + 3 / 2 * x / vs * d ≤
      constE C11 C12 v₀ * x ^ 2 * u ^ 4 := by
  have hvs : 0 < vs := hv₀.trans_le hv
  have hu4 : 0 ≤ u ^ 4 := (inv_nonneg.2 (by positivity)).trans hτ
  have hx2' : x ≤ x ^ 2 := by nlinarith
  have hx1' : 1 ≤ x ^ 2 := by nlinarith
  have k1 : ε₁ ≤ C12 * u ^ 4 * x ^ 2 := hε₁.trans (le_mul_of_one_le_right (by positivity) hx1')
  have k2 : ε₂ ≤ C11 * u ^ 4 * x ^ 2 := hε₂.trans (le_mul_of_one_le_right (by positivity) hx1')
  have k3 : 9 / 4 * x ^ 2 / (r ^ 2 * τ * vs ^ 2) ≤ 9 / (4 * v₀ ^ 2) * x ^ 2 * u ^ 4 := by
    have e1 : 9 / 4 * x ^ 2 / (r ^ 2 * τ * vs ^ 2) = 9 / 4 * x ^ 2 * (r ^ 2 * τ)⁻¹ / vs ^ 2 := by
      field_simp
    have e2 : 9 / (4 * v₀ ^ 2) * x ^ 2 * u ^ 4 = 9 / 4 * x ^ 2 * u ^ 4 / v₀ ^ 2 := by field_simp
    rw [e1, e2]
    calc 9 / 4 * x ^ 2 * (r ^ 2 * τ)⁻¹ / vs ^ 2 ≤ 9 / 4 * x ^ 2 * u ^ 4 / vs ^ 2 := by gcongr
      _ ≤ 9 / 4 * x ^ 2 * u ^ 4 / v₀ ^ 2 := by gcongr
  have k4 : 3 / 2 * x / vs * d ≤ 3 * C12 / (2 * v₀) * x ^ 2 * u ^ 4 := by
    calc 3 / 2 * x / vs * d ≤ 3 / 2 * x / vs * (C12 * u ^ 4) := by gcongr
      _ ≤ 3 / 2 * x / v₀ * (C12 * u ^ 4) := by gcongr
      _ = 3 * C12 / (2 * v₀) * x * u ^ 4 := by field_simp
      _ ≤ 3 * C12 / (2 * v₀) * x ^ 2 * u ^ 4 := by gcongr
  have e : constE C11 C12 v₀ * x ^ 2 * u ^ 4 = C12 * u ^ 4 * x ^ 2 + C11 * u ^ 4 * x ^ 2 / 2 +
      3 * (9 / (4 * v₀ ^ 2) * x ^ 2 * u ^ 4) + 3 * C12 / (2 * v₀) * x ^ 2 * u ^ 4 := by
    unfold constE; field_simp; ring
  rw [e]
  linarith

/-- The bound on `β`. -/
lemma bound_β {r τ x u v₀ e d C11 C12 : ℝ} (hx1 : 1 ≤ x) (h12 : 0 ≤ C12)
    (hu4 : 0 ≤ u ^ 4) (hτ : (r ^ 2 * τ)⁻¹ ≤ u ^ 4) (hd : d ≤ C12 * u ^ 4) (he : e ≤ constE C11 C12 v₀ * x ^ 2 * u ^ 4) :
    16 * d / x⁻¹ + 48 * e / (x⁻¹) ^ 2 + (r ^ 2 * τ)⁻¹ ≤ constB C11 C12 v₀ * x ^ 4 * u ^ 4 := by
  rw [div_inv_eq_mul, inv_pow, div_inv_eq_mul]
  have hx4 : x ≤ x ^ 4 := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have a1 : 16 * d * x ≤ 16 * C12 * x ^ 4 * u ^ 4 := by
    calc 16 * d * x ≤ 16 * (C12 * u ^ 4) * x := by gcongr
      _ ≤ 16 * (C12 * u ^ 4) * x ^ 4 := by gcongr
      _ = 16 * C12 * x ^ 4 * u ^ 4 := by ring
  have a2 : 48 * e * x ^ 2 ≤ 48 * constE C11 C12 v₀ * x ^ 4 * u ^ 4 := by
    calc 48 * e * x ^ 2 ≤ 48 * (constE C11 C12 v₀ * x ^ 2 * u ^ 4) * x ^ 2 := by gcongr
      _ = 48 * constE C11 C12 v₀ * x ^ 4 * u ^ 4 := by ring
  have a3 : (r ^ 2 * τ)⁻¹ ≤ x ^ 4 * u ^ 4 := hτ.trans (le_mul_of_one_le_left hu4 (one_le_pow₀ hx1))
  have : constB C11 C12 v₀ * x ^ 4 * u ^ 4 =
      16 * C12 * x ^ 4 * u ^ 4 + 48 * constE C11 C12 v₀ * x ^ 4 * u ^ 4 + x ^ 4 * u ^ 4 := by
    unfold constB; ring
  linarith

/-- `y x^m ≤ K u` from `y ≤ K u⁴` (or `K x^4 u^4`) and `x^{10}u ≤ 1`. -/
lemma mul_pow_le_of {y K x u : ℝ} {m : ℕ} (hm : m ≤ 10) (hx1 : 1 ≤ x) (hxu : x ^ 10 * u ≤ 1) (hu0 : 0 < u)
    (hu1 : u ≤ 1) (hK : 0 ≤ K) (hy : y ≤ K * u ^ 4) : y * x ^ m ≤ K * u := by
  have hxx : x ^ m * u ≤ 1 := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx1 hm) hu0.le).trans hxu
  have hu3 : u ^ 3 ≤ u := by
    calc u ^ 3 = u * u ^ 2 := by ring
      _ ≤ u * 1 := by gcongr; exact pow_le_one₀ hu0.le hu1
      _ = u := mul_one u
  calc y * x ^ m ≤ K * u ^ 4 * x ^ m := by gcongr
    _ = K * (x ^ m * u) * u ^ 3 := by ring
    _ ≤ K * 1 * u := by gcongr
    _ = K * u := by ring

/-- The first error sum. -/
lemma bound_sum₁ {x u β γ b hr4 ρ cU V Kβ Ch Cp L : ℝ} (hx1 : 1 ≤ x) (hxu : x ^ 10 * u ≤ 1) (hu0 : 0 < u)
    (hu1 : u ≤ 1) (hKβ : 0 ≤ Kβ) (hCh : 0 ≤ Ch) (hCp : 0 ≤ Cp) (hβ : β ≤ Kβ * x ^ 4 * u ^ 4)
    (hγ : γ ≤ Ch * u ^ 4) (hb : b ≤ Cp * u ^ 4) (hh : hr4 ≤ 1 * u ^ 4) (hL : |ρ| * (x * cU * V) ≤ L) :
    6 * x ^ 3 * (β * (6 * x ^ 3) + γ) + γ + b * x * (6 * x ^ 3) * (6 * x ^ 3) +
      4 * hr4 * x ^ 3 * (6 * x ^ 3) * (6 * x ^ 3) + |ρ| * (x * cU * V) ≤
      (36 * Kβ + 7 * Ch + 36 * Cp + 144) * u + L := by
  have q1 : β * x ^ 6 ≤ Kβ * u := by
    have : β * x ^ 6 ≤ Kβ * x ^ 4 * u ^ 4 * x ^ 6 := by gcongr
    have h2 : Kβ * x ^ 4 * u ^ 4 * x ^ 6 = Kβ * u ^ 4 * x ^ 10 := by ring
    have := mul_pow_le_of (m := 10) le_rfl hx1 hxu hu0 hu1 hKβ (le_refl (Kβ * u ^ 4))
    linarith
  have q2 : γ * x ^ 3 ≤ Ch * u := mul_pow_le_of (by norm_num) hx1 hxu hu0 hu1 hCh hγ
  have q3 : b * x ^ 7 ≤ Cp * u := mul_pow_le_of (by norm_num) hx1 hxu hu0 hu1 hCp hb
  have q4 : hr4 * x ^ 9 ≤ 1 * u := mul_pow_le_of (by norm_num) hx1 hxu hu0 hu1 zero_le_one hh
  have q5 : γ ≤ Ch * u := by
    have := mul_pow_le_of (m := 0) (by norm_num) hx1 hxu hu0 hu1 hCh hγ
    simpa using this
  have e : 6 * x ^ 3 * (β * (6 * x ^ 3) + γ) + γ + b * x * (6 * x ^ 3) * (6 * x ^ 3) +
      4 * hr4 * x ^ 3 * (6 * x ^ 3) * (6 * x ^ 3) =
      36 * (β * x ^ 6) + 6 * (γ * x ^ 3) + γ + 36 * (b * x ^ 7) + 144 * (hr4 * x ^ 9) := by ring
  rw [e]
  linarith

/-- The second error sum. -/
lemma bound_sum₂ {x u β γ b hr4 L Kβ Ch Cp : ℝ} (hx1 : 1 ≤ x) (hxu : x ^ 10 * u ≤ 1) (hu0 : 0 < u)
    (hu1 : u ≤ 1) (hKβ : 0 ≤ Kβ) (hCh : 0 ≤ Ch) (hCp : 0 ≤ Cp) (hβ : β ≤ Kβ * x ^ 4 * u ^ 4)
    (hγ : γ ≤ Ch * u ^ 4) (hb : b ≤ Cp * u ^ 4) (hh : hr4 ≤ 1 * u ^ 4) (Z : ℝ) (hZ : Z ≤ L) :
    2 * (β * (6 * x ^ 3) + γ) + 2 * (b * x * (6 * x ^ 3)) + 2 * (4 * hr4 * x ^ 3 * (6 * x ^ 3)) + Z ≤
      (12 * Kβ + 2 * Ch + 12 * Cp + 48) * u + L := by
  have q1 : β * x ^ 3 ≤ Kβ * u := by
    have : β * x ^ 3 ≤ Kβ * x ^ 4 * u ^ 4 * x ^ 3 := by gcongr
    have h2 : Kβ * x ^ 4 * u ^ 4 * x ^ 3 = Kβ * u ^ 4 * x ^ 7 := by ring
    have := mul_pow_le_of (m := 7) (by norm_num) hx1 hxu hu0 hu1 hKβ (le_refl (Kβ * u ^ 4))
    linarith
  have q3 : b * x ^ 4 ≤ Cp * u := mul_pow_le_of (by norm_num) hx1 hxu hu0 hu1 hCp hb
  have q4 : hr4 * x ^ 6 ≤ 1 * u := mul_pow_le_of (by norm_num) hx1 hxu hu0 hu1 zero_le_one hh
  have q5 : γ ≤ Ch * u := by
    have := mul_pow_le_of (m := 0) (by norm_num) hx1 hxu hu0 hu1 hCh hγ
    simpa using this
  have e : 2 * (β * (6 * x ^ 3) + γ) + 2 * (b * x * (6 * x ^ 3)) + 2 * (4 * hr4 * x ^ 3 * (6 * x ^ 3)) =
      12 * (β * x ^ 3) + 2 * γ + 12 * (b * x ^ 4) + 48 * (hr4 * x ^ 6) := by ring
  rw [e]
  linarith

/-- The third and fourth error sums. -/
lemma bound_sum₃ {x u t b hr4 Cp : ℝ} (hx1 : 1 ≤ x) (hxu : x ^ 10 * u ≤ 1) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hCp : 0 ≤ Cp) (ht : t ≤ 1 * u ^ 4) (hb : b ≤ Cp * u ^ 4) (hh : hr4 ≤ 1 * u ^ 4) :
    (t + b * x + 4 * hr4 * x ^ 3) * (6 * x ^ 3) * (6 * x ^ 3) ≤ 36 * (5 + Cp) * u ∧
      2 * ((t + b * x + 4 * hr4 * x ^ 3) * (6 * x ^ 3)) ≤ 12 * (5 + Cp) * u := by
  have a1 : t * x ^ 6 ≤ 1 * u := mul_pow_le_of (by norm_num) hx1 hxu hu0 hu1 zero_le_one ht
  have a2 : b * x ^ 7 ≤ Cp * u := mul_pow_le_of (by norm_num) hx1 hxu hu0 hu1 hCp hb
  have a3 : hr4 * x ^ 9 ≤ 1 * u := mul_pow_le_of (by norm_num) hx1 hxu hu0 hu1 zero_le_one hh
  have b1 : t * x ^ 3 ≤ 1 * u := mul_pow_le_of (by norm_num) hx1 hxu hu0 hu1 zero_le_one ht
  have b2 : b * x ^ 4 ≤ Cp * u := mul_pow_le_of (by norm_num) hx1 hxu hu0 hu1 hCp hb
  have b3 : hr4 * x ^ 6 ≤ 1 * u := mul_pow_le_of (by norm_num) hx1 hxu hu0 hu1 zero_le_one hh
  have e1 : (t + b * x + 4 * hr4 * x ^ 3) * (6 * x ^ 3) * (6 * x ^ 3) =
      36 * (t * x ^ 6) + 36 * (b * x ^ 7) + 144 * (hr4 * x ^ 9) := by ring
  have e2 : 2 * ((t + b * x + 4 * hr4 * x ^ 3) * (6 * x ^ 3)) =
      12 * (t * x ^ 3) + 12 * (b * x ^ 4) + 48 * (hr4 * x ^ 6) := by ring
  rw [e1, e2]
  constructor <;> nlinarith

/-- **The numerical conditions of `body_of_facts`.** -/
theorem numOK_of {J r ν vs nΛ ρ δ ε₁ ε₂ d γ b b₅ k Υ Lip h u x v₀ C11 C12 Ch Cp CL V₁ : ℝ} {N : ℕ}
    (hJ : 0 < J) (hr : 0 < r) (hx : J ^ ν = x) (hx1 : 1 ≤ x) (hxu : x ^ 10 * u ≤ 1) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hv₀ : 0 < v₀) (hv : v₀ ≤ vs) (hτ0 : 0 < tauOf J) (hτ : (r ^ 2 * tauOf J)⁻¹ ≤ u ^ 4)
    (h11 : 0 ≤ C11) (h12 : 0 ≤ C12) (hCh : 0 ≤ Ch) (hCp : 0 ≤ Cp) (hCL : 0 ≤ CL) (hV₁ : 0 ≤ V₁)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ ≤ C12 * u ^ 4) (hε₂0 : 0 ≤ ε₂)
    (hε₂ : ε₂ ≤ C11 * u ^ 4) (hd : d ≤ C12 * u ^ 4) (hd1 : d ≤ 1 / 4) (hγ : γ ≤ Ch * u ^ 4)
    (hb0 : 0 ≤ b) (hb : b ≤ Cp * u ^ 4) (hh0 : 0 ≤ h) (hh : h * r ^ 4 ≤ u ^ 4) (hLip0 : 0 ≤ Lip)
    (hLip : Lip ≤ CL * x ^ N) (hΥ0 : 0 ≤ Υ) (hρ : |ρ| ≤ 2)
    (hV : (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) x)).toReal ≤ V₁ * x ^ 3)
    (f5 : x ^ (N + 4) * (r ^ 2 * h) ≤ u) (f6 : r ^ (-(3 / 2 : ℝ)) * (√nΛ * (Υ * x ^ N)) * (r ^ 2 * h) ≤ u)
    (hsmall : 4 * constE C11 C12 v₀ * u ^ 3 ≤ 1) (hk : tauOf J * k + b₅ ≤ 1 / 2) :
    NumOK J r ν vs nΛ ρ δ ε₁ ε₂ d γ (6 * x ^ 3) b b₅ k Υ Lip h (constTot C11 C12 Ch Cp CL V₁ v₀ * u) := by
  obtain ⟨hxn, hx2⟩ := rpow_facts hJ hx
  unfold NumOK
  intro τ e β ηi δ₁ δ₅ cU
  have hee : e = ε₁ + ε₂ / 2 + 3 * (9 / 4 * J ^ (2 * ν) / (r ^ 2 * τ * vs ^ 2)) + 3 / 2 * J ^ ν / vs * d := rfl
  have hβe : β = 16 * d / J ^ (-ν) + 48 * e / (J ^ (-ν)) ^ 2 + (r ^ 2 * τ)⁻¹ := rfl
  have hηe : ηi = J ^ ν * r ^ 2 := rfl
  have hδ₁e : δ₁ = b * ηi := rfl
  have hδ₅e : δ₅ = 2 * (2 * h) * (ηi * ηi * ηi) := rfl
  have hcUe : cU = Lip * (r ^ 2 * (2 * h) / vs) := rfl
  have hτe : τ = tauOf J := rfl
  rw [hx2, hx] at hee
  rw [hxn] at hβe
  rw [hx] at hηe
  rw [hxn, hx]
  clear_value τ e β ηi δ₁ δ₅ cU
  subst hτe
  have hvs : 0 < vs := hv₀.trans_le hv
  have hx0 : 0 < x := one_pos.trans_le hx1
  have hu4 : 0 ≤ u ^ 4 := by positivity
  have hKe := constE_nonneg h11 h12 hv₀
  have hKβ := constB_nonneg h11 h12 hv₀
  have he : e ≤ constE C11 C12 v₀ * x ^ 2 * u ^ 4 := hee ▸ bound_e hx1 hv₀ hv hτ0 hr hτ h11 h12 hε₁ hε₂ hd
  have hβ : β ≤ constB C11 C12 v₀ * x ^ 4 * u ^ 4 := hβe ▸ bound_β hx1 h12 hu4 hτ hd he
  have hr2 : r ^ (-2 : ℤ) * r ^ 2 = 1 := by rw [zpow_neg, zpow_two, sq]; field_simp
  have p1 : r ^ (-2 : ℤ) * δ₁ = b * x := by
    rw [hδ₁e, hηe]
    calc r ^ (-2 : ℤ) * (b * (x * r ^ 2)) = b * x * (r ^ (-2 : ℤ) * r ^ 2) := by ring
      _ = b * x := by rw [hr2, mul_one]
  have p5 : r ^ (-2 : ℤ) * δ₅ = 4 * (h * r ^ 4) * x ^ 3 := by
    rw [hδ₅e, hηe]
    calc r ^ (-2 : ℤ) * (2 * (2 * h) * (x * r ^ 2 * (x * r ^ 2) * (x * r ^ 2))) =
        4 * (h * r ^ 4) * x ^ 3 * (r ^ (-2 : ℤ) * r ^ 2) := by ring
      _ = 4 * (h * r ^ 4) * x ^ 3 := by rw [hr2, mul_one]
  have pτ : r ^ (-2 : ℤ) * (tauOf J)⁻¹ = (r ^ 2 * tauOf J)⁻¹ := by
    rw [zpow_neg, mul_inv, zpow_two, sq]
  have hcU : cU ≤ CL * x ^ N * (r ^ 2 * h) * 2 / v₀ := by
    rw [hcUe]
    calc Lip * (r ^ 2 * (2 * h) / vs) ≤ CL * x ^ N * (r ^ 2 * (2 * h) / vs) := by gcongr
      _ ≤ CL * x ^ N * (r ^ 2 * (2 * h) / v₀) := by gcongr
      _ = CL * x ^ N * (r ^ 2 * h) * 2 / v₀ := by ring
  have hcU0 : 0 ≤ cU := by rw [hcUe]; positivity
  have hc1 : |ρ| * (x * cU * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) x)).toReal) ≤
      4 * CL * V₁ / v₀ * u := by
    have hv0 : 0 ≤ (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) x)).toReal := ENNReal.toReal_nonneg
    calc |ρ| * (x * cU * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) x)).toReal) ≤
        2 * (x * (CL * x ^ N * (r ^ 2 * h) * 2 / v₀) * (V₁ * x ^ 3)) := by gcongr
      _ = 4 * CL * V₁ / v₀ * (x ^ (N + 4) * (r ^ 2 * h)) := by rw [pow_add]; ring
      _ ≤ 4 * CL * V₁ / v₀ * u := by gcongr
  have hc2 : 2 * (r ^ (-(3 / 2 : ℝ)) * (√nΛ * (Υ * cU))) ≤ 4 * CL / v₀ * u := by
    have hr0 : 0 ≤ r ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hr.le _
    calc 2 * (r ^ (-(3 / 2 : ℝ)) * (√nΛ * (Υ * cU))) ≤
        2 * (r ^ (-(3 / 2 : ℝ)) * (√nΛ * (Υ * (CL * x ^ N * (r ^ 2 * h) * 2 / v₀)))) := by gcongr
      _ = 4 * CL / v₀ * (r ^ (-(3 / 2 : ℝ)) * (√nΛ * (Υ * x ^ N)) * (r ^ 2 * h)) := by ring
      _ ≤ 4 * CL / v₀ * u := by gcongr
  have hh' : h * r ^ 4 ≤ 1 * u ^ 4 := by rwa [one_mul]
  have hτ' : (r ^ 2 * tauOf J)⁻¹ ≤ 1 * u ^ 4 := by rwa [one_mul]
  have hsplit : constTot C11 C12 Ch Cp CL V₁ v₀ * u =
      ((36 * constB C11 C12 v₀ + 7 * Ch + 36 * Cp + 144) * u + 4 * CL * V₁ / v₀ * u) +
      ((12 * constB C11 C12 v₀ + 2 * Ch + 12 * Cp + 48) * u + 4 * CL / v₀ * u) + 36 * (5 + Cp) * u +
        12 * (5 + Cp) * u := by
    unfold constTot; ring
  have a1 : 0 ≤ (36 * constB C11 C12 v₀ + 7 * Ch + 36 * Cp + 144) * u + 4 * CL * V₁ / v₀ * u := by positivity
  have a2 : 0 ≤ (12 * constB C11 C12 v₀ + 2 * Ch + 12 * Cp + 48) * u + 4 * CL / v₀ * u := by positivity
  have a3 : 0 ≤ 36 * (5 + Cp) * u := by positivity
  have a4 : 0 ≤ 12 * (5 + Cp) * u := by positivity
  have e3 : r ^ (-2 : ℤ) * ((tauOf J)⁻¹ + δ₁ + δ₅) = (r ^ 2 * tauOf J)⁻¹ + b * x + 4 * (h * r ^ 4) * x ^ 3 := by
    rw [mul_add, mul_add, pτ, p1, p5]
  have s3 := bound_sum₃ hx1 hxu hu0 hu1 hCp hτ' hb hh'
  refine ⟨hδ0, hδ, hε₁0, hε₂0, hd1, hb0, hh0, hLip0, by positivity, hΥ0, ?_, inv_le_one_of_one_le₀ hx1, hk, ?_, ?_, ?_,
    ?_⟩
  · -- `e ≤ J^{-ν}/4`
    have hx3u : x ^ 3 * u ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx1 (by norm_num : 3 ≤ 10)) hu0.le).trans hxu
    refine he.trans ?_
    rw [show x⁻¹ / 4 = 1 / (4 * x) by field_simp, le_div_iff₀ (by positivity)]
    calc constE C11 C12 v₀ * x ^ 2 * u ^ 4 * (4 * x) = 4 * constE C11 C12 v₀ * u ^ 3 * (x ^ 3 * u) := by ring
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1
  · rw [p1, p5]
    have := bound_sum₁ hx1 hxu hu0 hu1 hKβ hCh hCp hβ hγ hb hh' hc1
    linarith
  · rw [p1, p5]
    have := bound_sum₂ hx1 hxu hu0 hu1 hKβ hCh hCp hβ hγ hb hh' _ hc2
    linarith
  · rw [e3]
    linarith [s3.1]
  · rw [e3]
    linarith [s3.2]

end QD.PResponse
