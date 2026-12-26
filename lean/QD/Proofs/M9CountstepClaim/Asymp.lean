module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import QD.Defs.M8.Count
public import QD.Defs.M9.Parameters

/-!
# `M9CountstepClaim`: the conditions "for `J` large" and "for `M` large" (proof of Proposition 14.1)

`Θ = C_cnt log J`; every condition below holds once `log J` (or `M`) is large: powers of `log J` against powers of `J`
(the cube `Λ'` and the observation cube inside `Λ`, `|Λ| ≥ J^{80}`), `η ≤ Θ^{-2}`, the shifted energy in the
bulk, the start's bound on `Tr Y²` (`n_obs` of order `Θ^{1.05}`), the radius, and the final sum of the two exceptions
`J^{-D₁-1} + C(1 + log Θ) e^{-2Θ} ≤ J^{-D₁}` (`C_cnt > 10(1 + D₁)`).
-/

@[expose] public section

open Filter Real Asymptotics

namespace QD.M9CountstepClaim

/-- `c x^s ≤ e^{bx}` for large `x`. -/
lemma ev_mul_rpow_le_exp (c s : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ x : ℝ in atTop, c * x ^ s ≤ exp (b * x) := by
  have hpos : (0 : ℝ) < 1 / (|c| + 1) := by positivity
  filter_upwards [(isLittleO_rpow_exp_pos_mul_atTop s hb).bound hpos, eventually_ge_atTop 0] with x hx hx0
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0 _), Real.norm_of_nonneg (exp_pos _).le] at hx
  have h0 := Real.rpow_nonneg hx0 s
  have h1 : (|c| + 1) * x ^ s ≤ exp (b * x) := by
    have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ |c| + 1)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
  nlinarith [le_abs_self c]

lemma ev_log_atTop {P : ℝ → Prop} (h : ∀ᶠ x : ℝ in atTop, P x) : ∀ᶠ J : ℝ in atTop, P (log J) :=
  tendsto_log_atTop.eventually h

lemma rpow_eq_exp {J : ℝ} (hJ : 0 < J) (c : ℝ) : J ^ c = exp (c * log J) := by
  rw [Real.rpow_def_of_pos hJ, mul_comm]

/-- `Θ ≥ T` for large `J`. -/
lemma ev_theta_ge {Ccnt : ℝ} (hC : 0 < Ccnt) (T : ℝ) : ∀ᶠ J : ℝ in atTop, T ≤ countTheta Ccnt J := by
  refine ev_log_atTop (P := fun x => T ≤ Ccnt * x) ?_
  filter_upwards [eventually_ge_atTop (T / Ccnt)] with x hx
  rw [div_le_iff₀ hC] at hx
  linarith

/-- The radius of the first case: `(k + 1)(1 + log Θ) ≤ c_rad log J`. -/
lemma ev_radius {Ccnt cRad : ℝ} (hC : 0 < Ccnt) (hR : 0 < cRad) (k : ℕ) :
    ∀ᶠ J : ℝ in atTop, (k + 1) * (1 + log (countTheta Ccnt J)) ≤ cRad * log J := by
  refine ev_log_atTop (P := fun x => (k + 1) * (1 + log (Ccnt * x)) ≤ cRad * x) ?_
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hb : 0 < cRad / (2 * (k + 1)) := by positivity
  filter_upwards [isLittleO_log_id_atTop.bound hb, eventually_ge_atTop (2 * (k + 1) * (1 + log Ccnt) / cRad),
    eventually_ge_atTop 1] with x hx hx1 hx2
  have hx0 : 0 < x := by linarith
  rw [Real.norm_of_nonneg (log_nonneg hx2), id, Real.norm_of_nonneg hx0.le] at hx
  rw [div_le_iff₀ hR] at hx1
  change (k + 1) * (1 + log (Ccnt * x)) ≤ cRad * x
  rw [log_mul hC.ne' hx0.ne']
  have h2 : (k + 1) * log x ≤ cRad * x / 2 := by
    calc (k + 1) * log x ≤ (k + 1) * (cRad / (2 * (k + 1)) * x) := mul_le_mul_of_nonneg_left hx hk.le
      _ = cRad * x / 2 := by field_simp
  nlinarith

/-- The cubes fit: `2Θ^{1.05} + 2 c_box Θ + 2k + 2 ≤ J^{80}`. -/
lemma ev_fit {Ccnt cbox : ℝ} (hC : 0 < Ccnt) (k : ℕ) :
    ∀ᶠ J : ℝ in atTop, 2 * countTheta Ccnt J ^ (1.05 : ℝ) + 2 * |cbox| * countTheta Ccnt J + 2 * k + 2 ≤
      J ^ (80 : ℝ) := by
  filter_upwards [ev_log_atTop (ev_mul_rpow_le_exp (6 * Ccnt ^ (1.05 : ℝ)) (1.05 : ℝ) (b := 80) (by norm_num)),
    ev_log_atTop (ev_mul_rpow_le_exp (6 * |cbox| * Ccnt) 1 (b := 80) (by norm_num)),
    ev_log_atTop (ev_mul_rpow_le_exp (3 * (2 * k + 2)) 0 (b := 80) (by norm_num)), eventually_ge_atTop 1]
    with J h1 h2 h3 hJ
  have hJ0 : 0 < J := by linarith
  have hl : 0 ≤ log J := log_nonneg hJ
  rw [Real.rpow_one] at h2
  rw [Real.rpow_zero, mul_one] at h3
  rw [rpow_eq_exp hJ0]
  unfold countTheta
  rw [Real.mul_rpow hC.le hl]
  nlinarith

/-- `4 J^{-2} ≤ Θ^{-2}` and `J^{-2} ≤ 3/4`. -/
lemma ev_eta {Ccnt : ℝ} (hC : 0 < Ccnt) :
    ∀ᶠ J : ℝ in atTop, 4 * J ^ (-2 : ℝ) ≤ countTheta Ccnt J ^ (-2 : ℝ) ∧ J ^ (-2 : ℝ) ≤ 3 / 4 := by
  filter_upwards [ev_log_atTop (ev_mul_rpow_le_exp (4 * Ccnt ^ 2) 2 (b := 2) (by norm_num)), eventually_ge_atTop 2]
    with J h1 hJ
  have hJ0 : 0 < J := by linarith
  have hl : 0 < log J := log_pos (by linarith)
  have hT : 0 < countTheta Ccnt J := mul_pos hC hl
  rw [Real.rpow_two] at h1
  rw [rpow_eq_exp hJ0, Real.rpow_neg hT.le, Real.rpow_two]
  have he : exp (-2 * log J) = (exp (2 * log J))⁻¹ := by rw [← exp_neg]; ring_nf
  rw [he]
  have hE : 0 < exp (2 * log J) := exp_pos _
  have h4 : (4 : ℝ) ≤ exp (2 * log J) := by
    rw [show 2 * log J = log (J ^ 2) by rw [Real.log_pow]; push_cast; ring, exp_log (by positivity)]
    nlinarith
  constructor
  · rw [← div_eq_mul_inv, div_le_iff₀ hE, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    unfold countTheta
    nlinarith
  · rw [inv_le_comm₀ hE (by norm_num)]
    linarith

/-- `c + J^{-2} ≤ b'(1 - J^{-2})` for `c < b'`. -/
lemma ev_energy {c b' : ℝ} (hcb : c < b') :
    ∀ᶠ J : ℝ in atTop, c + J ^ (-2 : ℝ) ≤ b' * (1 - J ^ (-2 : ℝ)) := by
  filter_upwards [ev_log_atTop (ev_mul_rpow_le_exp ((1 + b') / (b' - c)) 0 (b := 2) (by norm_num)),
    eventually_gt_atTop 0] with J h1 hJ0
  rw [Real.rpow_zero, mul_one, div_le_iff₀ (by linarith)] at h1
  rw [rpow_eq_exp hJ0]
  have he : exp (-2 * log J) * exp (2 * log J) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  have hE : 0 ≤ exp (-2 * log J) := (exp_pos _).le
  nlinarith

/-- The sum of the two exceptions: `J^{-D₁-1} + C_p(1 + log Θ) e^{-2Θ} ≤ J^{-D₁}`. -/
lemma ev_final {Ccnt D₁ Cp : ℝ} (hD : 0 < D₁) (hC : 10 * (1 + D₁) < Ccnt) :
    ∀ᶠ J : ℝ in atTop, exp (-((D₁ + 1) / Ccnt * countTheta Ccnt J)) +
      Cp * (1 + log (countTheta Ccnt J)) * exp (-2 * countTheta Ccnt J) ≤ J ^ (-D₁) := by
  have hC0 : 0 < Ccnt := by linarith
  have hb : 0 < 2 * Ccnt - D₁ := by linarith
  filter_upwards [ev_log_atTop (ev_mul_rpow_le_exp (4 * |Cp|) 0 hb),
    ev_log_atTop (ev_mul_rpow_le_exp (4 * |Cp| * Ccnt) 1 hb), eventually_ge_atTop (exp (max 1 (1 / Ccnt)))]
    with J h1 h2 hJ
  have hJ0 : 0 < J := lt_of_lt_of_le (exp_pos _) hJ
  have hx : max 1 (1 / Ccnt) ≤ log J := by rwa [le_log_iff_exp_le hJ0]
  set x := log J with hxdef
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxC : 1 ≤ Ccnt * x := by
    have := le_trans (le_max_right _ _) hx
    rwa [div_le_iff₀ hC0, mul_comm] at this
  rw [Real.rpow_zero, mul_one] at h1
  rw [Real.rpow_one] at h2
  rw [rpow_eq_exp hJ0]
  unfold countTheta
  rw [← hxdef]
  have e1 : -((D₁ + 1) / Ccnt * (Ccnt * x)) = -D₁ * x + -x := by field_simp; ring
  have e2 : -2 * (Ccnt * x) = -D₁ * x + -((2 * Ccnt - D₁) * x) := by ring
  rw [e1, e2, exp_add, exp_add]
  set A := exp (-D₁ * x) with hA
  have hA0 : 0 < A := exp_pos _
  have hex : 2 ≤ exp x := by
    have := add_one_le_exp x
    linarith
  have hx' : exp (-x) ≤ 1 / 2 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith
  set Eb := exp ((2 * Ccnt - D₁) * x) with hEb
  have hEb0 : 0 < Eb := exp_pos _
  have hinv : exp (-((2 * Ccnt - D₁) * x)) = Eb⁻¹ := by rw [exp_neg]
  rw [hinv]
  have hlog : 0 ≤ 1 + log (Ccnt * x) := by have := log_nonneg hxC; linarith
  have hlog2 : log (Ccnt * x) ≤ Ccnt * x := by have := log_le_sub_one_of_pos (by linarith : 0 < Ccnt * x); linarith
  have hterm : Cp * (1 + log (Ccnt * x)) ≤ |Cp| * (1 + Ccnt * x) :=
    (mul_le_mul_of_nonneg_right (le_abs_self Cp) hlog).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
  have hbound : |Cp| * (1 + Ccnt * x) * Eb⁻¹ ≤ 1 / 2 := by
    rw [mul_inv_le_iff₀ hEb0]
    nlinarith [abs_nonneg Cp]
  have h3 : Cp * (1 + log (Ccnt * x)) * (A * Eb⁻¹) ≤ A * (1 / 2) := by
    have := mul_le_mul_of_nonneg_right hterm (inv_nonneg.2 hEb0.le)
    nlinarith
  nlinarith

/-- `n_obs` of the first case: `L^{100} Θ^{1/2} ≤ k ⌊Θ^{1.05}/k⌋` for `Θ ≥ 4`, `L = Θ^{10^{-9}}`. -/
lemma countCubeSide_ge {Θ : ℝ} (hΘ : 4 ≤ Θ) :
    (Θ ^ ((10 : ℝ) ^ (-9 : ℤ))) ^ (100 : ℝ) * Θ ^ (1 / 2 : ℝ) ≤ (M8.countCubeSide Θ : ℝ) ∧
      1 ≤ M8.countCubeSide Θ ∧ (M8.countCubeSide Θ : ℝ) ≤ Θ ^ (1.05 : ℝ) := by
  have hΘ0 : 0 ≤ Θ := by linarith
  have hΘ1 : 1 ≤ Θ := by linarith
  set k := M8.cellSide Θ with hk
  have hq1 : 1 ≤ Θ ^ (1 / 4 : ℝ) := Real.one_le_rpow hΘ1 (by norm_num)
  have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hq1)
  have hkle : (k : ℝ) ≤ Θ ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  set y := Θ ^ (1.05 : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  have hfl : y / k - 1 < (⌊y / k⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have hfl2 : (⌊y / k⌋₊ : ℝ) ≤ y / k := Nat.floor_le (by positivity)
  have hcs : (M8.countCubeSide Θ : ℝ) = k * ⌊y / k⌋₊ := by rw [M8.countCubeSide]; push_cast; rfl
  have hlow : y - Θ ^ (1 / 4 : ℝ) ≤ (M8.countCubeSide Θ : ℝ) := by
    rw [hcs]
    have := mul_le_mul_of_nonneg_left hfl.le hk0.le
    rw [mul_sub, mul_div_cancel₀ _ hk0.ne', mul_one] at this
    linarith
  have hup : (M8.countCubeSide Θ : ℝ) ≤ y := by
    rw [hcs]
    calc (k : ℝ) * ⌊y / k⌋₊ ≤ k * (y / k) := mul_le_mul_of_nonneg_left hfl2 hk0.le
      _ = y := mul_div_cancel₀ _ hk0.ne'
  have hL : (Θ ^ ((10 : ℝ) ^ (-9 : ℤ))) ^ (100 : ℝ) * Θ ^ (1 / 2 : ℝ) = Θ ^ ((10 : ℝ) ^ (-9 : ℤ) * 100 + 1 / 2) := by
    rw [← Real.rpow_mul hΘ0, ← Real.rpow_add (by linarith)]
  set e := (10 : ℝ) ^ (-9 : ℤ) * 100 + 1 / 2 with he
  have he1 : e ≤ 0.55 := by rw [he]; norm_num
  have he2 : 1 / 4 ≤ e := by rw [he]; norm_num
  have hy' : y = Θ ^ e * Θ ^ (1.05 - e) := by rw [hy, ← Real.rpow_add (by linarith)]; ring_nf
  have h2 : 2 ≤ Θ ^ (1.05 - e) := by
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (2 : ℝ) = 4 ^ (1 / 2 : ℝ) := h4.symm
      _ ≤ Θ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hΘ (by norm_num)
      _ ≤ Θ ^ (1.05 - e) := Real.rpow_le_rpow_of_exponent_le hΘ1 (by linarith)
  have h3 : Θ ^ (1 / 4 : ℝ) ≤ Θ ^ e := Real.rpow_le_rpow_of_exponent_le hΘ1 he2
  have h5 : 0 ≤ Θ ^ e := by positivity
  have h6 : Θ ^ e * 2 ≤ Θ ^ e * Θ ^ (1.05 - e) := mul_le_mul_of_nonneg_left h2 h5
  have h7 : (1 : ℝ) ≤ Θ ^ e := le_trans hq1 h3
  have h8 : Θ ^ e ≤ (M8.countCubeSide Θ : ℝ) := by
    have := hlow
    rw [hy'] at this
    clear_value y e k
    generalize Θ ^ e = u at *
    generalize Θ ^ (1.05 - e) = v at *
    generalize Θ ^ (1 / 4 : ℝ) = w at *
    linarith
  refine ⟨?_, ?_, hup⟩
  · rw [hL]
    exact h8
  · have : (1 : ℝ) ≤ M8.countCubeSide Θ := by linarith
    exact_mod_cast this

lemma lengthExp_eq : Numbers.lengthExp = 0.9 := rfl

lemma tendsto_natCast_rpow : Tendsto (fun M : ℕ => (M : ℝ) ^ Numbers.lengthExp) atTop atTop :=
  (tendsto_rpow_atTop (by rw [lengthExp_eq]; norm_num)).comp tendsto_natCast_atTop_atTop

/-- `J₀^{-2} = exp(M^{0.9})^{-2} ≤ ε` for large `M`. -/
lemma ev_bulk {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) ≤ ε := by
  filter_upwards [tendsto_natCast_rpow.eventually (eventually_ge_atTop (max 0 (1 / ε)))] with M hM
  set x := (M : ℝ) ^ Numbers.lengthExp
  have hx : 1 / ε ≤ x := le_trans (le_max_right _ _) hM
  have hx0 : 0 ≤ x := le_trans (le_max_left _ _) hM
  rw [← Real.exp_mul]
  have h1 : 1 / ε ≤ exp (2 * x) := by
    have := add_one_le_exp (2 * x)
    linarith
  rw [div_le_iff₀ hε] at h1
  have he : exp (x * -2) * exp (2 * x) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  have hE : 0 < exp (x * -2) := exp_pos _
  nlinarith

/-- The observation cube of the second case is large: `K M^e + K ≤ c_box Θ / log(eM) - 1` once `Θ ≥ C_cnt M^{0.9}`. -/
lemma ev_nobs {cbox Ccnt : ℝ} (hb : 0 < cbox) (hC : 0 < Ccnt) (K : ℝ) {e : ℝ} (he0 : 0 ≤ e) (he : e < 0.8) :
    ∀ᶠ M : ℕ in atTop, ∀ Θ : ℝ, Ccnt * (M : ℝ) ^ Numbers.lengthExp ≤ Θ →
      K * (M : ℝ) ^ e + K ≤ cbox * Θ / log (exp 1 * M) - 1 := by
  have hT : Tendsto (fun M : ℕ => (M : ℝ) ^ (0.8 - e)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hT.eventually (eventually_ge_atTop (11 * (2 * |K| + 1) / (cbox * Ccnt))), eventually_ge_atTop 1]
    with M hM hM1 Θ hΘ
  rw [lengthExp_eq] at hΘ
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hM0 : (0 : ℝ) < M := by linarith
  have hp1 : 1 ≤ (M : ℝ) ^ (0.1 : ℝ) := Real.one_le_rpow hM1' (by norm_num)
  have hpe : 1 ≤ (M : ℝ) ^ e := Real.one_le_rpow hM1' he0
  have hlogM : log M ≤ (M : ℝ) ^ (0.1 : ℝ) / 0.1 := log_le_rpow_div hM0.le (by norm_num)
  have hlog0 : 0 ≤ log M := log_nonneg hM1'
  have hl : log (exp 1 * M) = 1 + log M := by rw [log_mul (exp_pos 1).ne' hM0.ne', log_exp]
  have h10 : (M : ℝ) ^ (0.1 : ℝ) / 0.1 = 10 * (M : ℝ) ^ (0.1 : ℝ) := by norm_num [div_eq_mul_inv, mul_comm]
  have hl11 : log (exp 1 * M) ≤ 11 * (M : ℝ) ^ (0.1 : ℝ) := by rw [hl]; linarith
  have hlpos : 0 < log (exp 1 * M) := by rw [hl]; linarith
  have hsplit : (M : ℝ) ^ (0.9 : ℝ) = (M : ℝ) ^ (0.1 : ℝ) * ((M : ℝ) ^ e * (M : ℝ) ^ (0.8 - e)) := by
    rw [← Real.rpow_add hM0, ← Real.rpow_add hM0]
    ring_nf
  have hcb : 0 < cbox * Ccnt := mul_pos hb hC
  rw [div_le_iff₀ hcb] at hM
  have hΘ' : cbox * Ccnt * (M : ℝ) ^ (0.9 : ℝ) ≤ cbox * Θ := by nlinarith
  have hstep : cbox * Ccnt * ((M : ℝ) ^ e * (M : ℝ) ^ (0.8 - e)) / 11 ≤ cbox * Θ / log (exp 1 * M) := by
    rw [le_div_iff₀ hlpos]
    have h0 : 0 ≤ cbox * Ccnt * ((M : ℝ) ^ e * (M : ℝ) ^ (0.8 - e)) := by positivity
    calc cbox * Ccnt * ((M : ℝ) ^ e * (M : ℝ) ^ (0.8 - e)) / 11 * log (exp 1 * M)
        ≤ cbox * Ccnt * ((M : ℝ) ^ e * (M : ℝ) ^ (0.8 - e)) / 11 * (11 * (M : ℝ) ^ (0.1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hl11 (by positivity)
      _ = cbox * Ccnt * (M : ℝ) ^ (0.9 : ℝ) := by rw [hsplit]; ring
      _ ≤ cbox * Θ := hΘ'
  have h2 : (2 * |K| + 1) * (M : ℝ) ^ e * 11 ≤ cbox * Ccnt * ((M : ℝ) ^ e * (M : ℝ) ^ (0.8 - e)) := by
    have := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ e)
    nlinarith
  nlinarith [le_abs_self K, abs_nonneg K]

/-- The threshold of the second case: `J^{-ν} ≤ (c/32) M^{-e'}` once `J ≥ exp(M^{0.9})`. -/
lemma ev_threshold {ν ctr e' : ℝ} (hν : 0 < ν) (hctr : 0 < ctr) (he1 : e' ≤ 1) :
    ∀ᶠ M : ℕ in atTop, ∀ J : ℝ, exp ((M : ℝ) ^ Numbers.lengthExp) ≤ J →
      J ^ (-ν) ≤ ctr / 32 / (M : ℝ) ^ e' := by
  filter_upwards [tendsto_natCast_rpow.eventually (ev_mul_rpow_le_exp (32 / ctr) (1 / 0.9) hν),
    eventually_ge_atTop 1] with M hM hM1 J hJ
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hJ0 : 0 < J := lt_of_lt_of_le (exp_pos _) hJ
  have hx : (M : ℝ) ^ Numbers.lengthExp ≤ log J := by rwa [le_log_iff_exp_le hJ0]
  have hpow : ((M : ℝ) ^ Numbers.lengthExp) ^ (1 / 0.9 : ℝ) = M := by
    rw [lengthExp_eq, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [hpow] at hM
  have hpe : 0 < (M : ℝ) ^ e' := by positivity
  have hpeM : (M : ℝ) ^ e' ≤ M := by
    calc (M : ℝ) ^ e' ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1' he1
      _ = M := Real.rpow_one _
  rw [rpow_eq_exp hJ0, le_div_iff₀ hpe]
  have h1 : exp (-ν * log J) ≤ exp (-ν * (M : ℝ) ^ Numbers.lengthExp) := exp_le_exp.2 (by nlinarith)
  have h2 : exp (-ν * (M : ℝ) ^ Numbers.lengthExp) * exp (ν * (M : ℝ) ^ Numbers.lengthExp) = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  have h3 : 32 * (M : ℝ) ≤ ctr * exp (ν * (M : ℝ) ^ Numbers.lengthExp) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hctr] at hM
    linarith
  have h4 : 0 < exp (-ν * (M : ℝ) ^ Numbers.lengthExp) := exp_pos _
  have h5 : 0 < exp (-ν * log J) := exp_pos _
  nlinarith

lemma exp_theta {Ccnt J : ℝ} (hC : Ccnt ≠ 0) (hJ : 0 < J) (c : ℝ) :
    exp (-(c / Ccnt * countTheta Ccnt J)) = J ^ (-c) := by
  rw [rpow_eq_exp hJ]
  unfold countTheta
  congr 1
  field_simp

/-- The parameters of the second case (`QD.M9CountstepClaim.large_core`) from a large observation cube. -/
lemma large_params {a C N nb Lp Mr : ℝ} (ha : 0 < a) (hC : 0 < C) (hN : 0 ≤ N) (hMr : 0 < Mr) (hLp : 1 ≤ Lp)
    (hnb : (32 * N ^ 2 * C ^ 2 / a ^ 4 + 4 * C * (N + 2) / a ^ 2 + 1) * Lp +
      (32 * N ^ 2 * C ^ 2 / a ^ 4 + 4 * C * (N + 2) / a ^ 2 + 1) ≤ nb) :
    N ≤ a ^ 2 * nb ^ 3 / (4 * C) ∧ 2 ≤ a ^ 2 * nb ^ 3 / (4 * C) ∧
      2 * N ^ 2 * (Lp * Mr * nb ^ 5) ≤ (a ^ 2 * nb ^ 3 / (4 * C)) ^ 2 * Mr := by
  set K₁ := 32 * N ^ 2 * C ^ 2 / a ^ 4 with hK₁
  set K₂ := 4 * C * (N + 2) / a ^ 2 with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  have hnb1 : 1 ≤ nb := by nlinarith
  have hnb3 : nb ≤ nb ^ 3 := by
    have h1 : 1 ≤ nb ^ 2 := by nlinarith
    nlinarith
  have hK₂nb : K₂ ≤ nb := by nlinarith
  have ha2 : 0 < a ^ 2 := by positivity
  have h2 : N + 2 ≤ a ^ 2 * nb ^ 3 / (4 * C) := by
    rw [le_div_iff₀ (by positivity)]
    have : 4 * C * (N + 2) ≤ a ^ 2 * nb := by
      have := mul_le_mul_of_nonneg_left hK₂nb ha2.le
      rwa [hK₂, mul_div_cancel₀ _ ha2.ne'] at this
    nlinarith
  refine ⟨by linarith, by linarith, ?_⟩
  have hK₁nb : K₁ * Lp ≤ nb := by nlinarith
  have ha4 : 0 < a ^ 4 := by positivity
  have h3 : 32 * N ^ 2 * C ^ 2 * Lp ≤ a ^ 4 * nb := by
    have := mul_le_mul_of_nonneg_left hK₁nb ha4.le
    rw [hK₁, ← mul_assoc, mul_div_cancel₀ _ ha4.ne'] at this
    linarith
  have heq : (a ^ 2 * nb ^ 3 / (4 * C)) ^ 2 * Mr = a ^ 4 * nb * (Mr * nb ^ 5) / (16 * C ^ 2) := by
    field_simp
    ring
  rw [heq, le_div_iff₀ (by positivity)]
  have h0 : 0 ≤ Mr * nb ^ 5 := by positivity
  have := mul_le_mul_of_nonneg_right h3 h0
  nlinarith

/-- The start's bound on `Tr Y²` in the first case: `L^{100} M n^5 ≤ C (M n³)² Θ^{-1/2}` once `L^{100} Θ^{1/2} ≤ n`. -/
lemma small_R_bound {Θ Lp nb Mr Cm : ℝ} (hΘ : 0 < Θ) (hnb : Lp * Θ ^ (1 / 2 : ℝ) ≤ nb) (hLp : 0 ≤ Lp) (hMr : 1 ≤ Mr)
    (hCm : 1 ≤ Cm) : Lp * Mr * nb ^ 5 ≤ Cm * (Mr * nb ^ 3) ^ 2 * Θ ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg hΘ.le]
  have hr : 0 < Θ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hΘ _
  set r := Θ ^ (1 / 2 : ℝ)
  have hnb0 : 0 ≤ nb := le_trans (by positivity) hnb
  rw [← div_eq_mul_inv, le_div_iff₀ hr]
  have h1 := mul_le_mul_of_nonneg_right hnb (by positivity : (0 : ℝ) ≤ Mr * nb ^ 5)
  have h2 : Mr * nb ^ 6 ≤ Cm * (Mr * nb ^ 3) ^ 2 := by
    have h6 : 0 ≤ nb ^ 6 := by positivity
    have : Mr * nb ^ 6 * 1 ≤ Mr * nb ^ 6 * (Cm * Mr) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith
  nlinarith

/-- The sum of the two exceptions. -/
lemma final_prob {x y y' u : ℝ} (hx : 0 ≤ x) (hy : y ≤ y') (hy' : 0 ≤ y') (h : x + y' ≤ u) :
    ENNReal.ofReal x + ENNReal.ofReal y ≤ ENNReal.ofReal u :=
  calc ENNReal.ofReal x + ENNReal.ofReal y ≤ ENNReal.ofReal x + ENNReal.ofReal y' :=
        add_le_add le_rfl (ENNReal.ofReal_le_ofReal hy)
    _ = ENNReal.ofReal (x + y') := (ENNReal.ofReal_add hx hy').symm
    _ ≤ ENNReal.ofReal u := ENNReal.ofReal_le_ofReal h

end QD.M9CountstepClaim
