module

public import QD.Defs.M8.Count
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Proposition 13.3: the sizes for large `Θ`

With `M ≤ Θ^{0.001}` the number `m = 100 (k_* + 1)⁴ M` of coordinates is at most `Θ^{0.003}`, the
union `Ω_*` has `M |Ω_*| = o(Θ)` orbitals and there are `exp(o(M Θ))` candidates.
-/

@[expose] public section

namespace QD.Count

/-- The side of the corner subcube `Λ'₀`. -/
noncomputable def cornerSide (Θ : ℝ) : ℕ :=
  QD.M8.cellSide Θ * ⌊Θ ^ (0.90 : ℝ) / (QD.M8.cellSide Θ : ℝ)⌋₊

lemma cornerSubcube_eq (c ε : Fin 3 → ℤ) (Θ : ℝ) :
    QD.M8.cornerSubcube c ε Θ = QD.M8.orientedBox c ε 0 (cornerSide Θ) :=
  rfl

lemma cellSide_bounds {Θ : ℝ} (hΘ : 1 ≤ Θ) : 0 < QD.M8.cellSide Θ ∧ (QD.M8.cellSide Θ : ℝ) ≤ Θ ^ (1 / 4 : ℝ) := by
  have h1 : (1 : ℝ) ≤ Θ ^ (1 / 4 : ℝ) := Real.one_le_rpow hΘ (by norm_num)
  refine ⟨Nat.floor_pos.2 h1, Nat.floor_le (zero_le_one.trans h1)⟩

lemma cornerSide_le {Θ : ℝ} (hΘ : 1 ≤ Θ) : (cornerSide Θ : ℝ) ≤ Θ ^ (0.90 : ℝ) := by
  have hk : (0 : ℝ) < QD.M8.cellSide Θ := by exact_mod_cast (cellSide_bounds hΘ).1
  have h0 : 0 ≤ Θ ^ (0.90 : ℝ) / (QD.M8.cellSide Θ : ℝ) := div_nonneg (Real.rpow_nonneg (by linarith) _) hk.le
  have h := Nat.floor_le h0
  rw [le_div_iff₀ hk] at h
  unfold cornerSide
  push_cast
  linarith

lemma le_cornerSide {Θ : ℝ} (hΘ : 16 ≤ Θ) : Θ ^ (1 / 2 : ℝ) / 2 ≤ (cornerSide Θ : ℝ) := by
  have hΘ1 : (1 : ℝ) ≤ Θ := by linarith
  have hΘ0 : (0 : ℝ) < Θ := by linarith
  obtain ⟨hk0, hk⟩ := cellSide_bounds hΘ1
  have hk' : (0 : ℝ) < QD.M8.cellSide Θ := by exact_mod_cast hk0
  have h := Nat.lt_floor_add_one (Θ ^ (0.90 : ℝ) / (QD.M8.cellSide Θ : ℝ))
  rw [div_lt_iff₀ hk'] at h
  have h1 : Θ ^ (0.90 : ℝ) - Θ ^ (1 / 4 : ℝ) ≤ (cornerSide Θ : ℝ) := by
    unfold cornerSide
    push_cast
    linarith
  have h2 : (2 : ℝ) ≤ Θ ^ (0.65 : ℝ) := by
    have h3 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h3]
    exact (Real.rpow_le_rpow (by norm_num) hΘ (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hΘ1 (by norm_num))
  have h4 : 2 * Θ ^ (1 / 4 : ℝ) ≤ Θ ^ (0.90 : ℝ) := by
    have : Θ ^ (0.90 : ℝ) = Θ ^ (0.65 : ℝ) * Θ ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hΘ0]
      norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hΘ0.le _)
  have h5 : Θ ^ (1 / 2 : ℝ) ≤ Θ ^ (0.90 : ℝ) := Real.rpow_le_rpow_of_exponent_le hΘ1 (by norm_num)
  linarith

lemma cornerSide_le_countCubeSide {Θ : ℝ} (hΘ : 1 ≤ Θ) : cornerSide Θ ≤ QD.M8.countCubeSide Θ := by
  refine Nat.mul_le_mul_left _ (Nat.floor_le_floor (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)))
  exact Real.rpow_le_rpow_of_exponent_le hΘ (by norm_num)

/-- The sizes used in the count, for `Θ` large. -/
structure Large (kStar w₀ : ℕ) (C c Θ : ℝ) : Prop where
  two_le : 2 ≤ Θ
  side_w : w₀ ≤ cornerSide Θ
  side_k : 100 * (kStar + 1) ^ 4 ≤ cornerSide Θ
  side_le : cornerSide Θ ≤ QD.M8.countCubeSide Θ
  sizes : ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ Θ ^ (0.001 : ℝ) →
    ((100 * (kStar + 1) ^ 4 * M : ℕ) : ℝ) ≤ Θ ^ (0.003 : ℝ) ∧
      100 * ((kStar : ℝ) + 1) ^ 4 * (Real.log (M * (cornerSide Θ : ℝ) ^ 3) + Θ ^ (0.98 : ℝ)) +
        ((kStar : ℝ) + 1) * Real.log (50 * ((kStar : ℝ) + 1) ^ 4 * M) +
        C * ((w₀ : ℝ) ^ 3 * (1 + 100 * ((kStar : ℝ) + 1) ^ 4 * M * (3 * cornerSide Θ))) ≤ c * Θ

lemma exists_large (kStar w₀ : ℕ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ Θ₀ : ℝ, ∀ Θ : ℝ, Θ₀ ≤ Θ → Large kStar w₀ C c Θ := by
  set κ : ℝ := (kStar : ℝ) + 1 with hκ
  have hκ1 : 1 ≤ κ := by
    rw [hκ]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  set K : ℝ := 700 * κ ^ 4 + 2 * κ + 301 * κ ^ 4 * C * (w₀ : ℝ) ^ 3 with hK
  have hK0 : 0 ≤ K := by positivity
  set B : ℝ := 2 * ((w₀ : ℝ) + 100 * κ ^ 4) with hB
  have e1 : ∀ᶠ Θ : ℝ in Filter.atTop, 16 ≤ Θ := Filter.eventually_ge_atTop _
  have e2 : ∀ᶠ Θ : ℝ in Filter.atTop, B ≤ Θ ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop _
  have e3 : ∀ᶠ Θ : ℝ in Filter.atTop, 100 * κ ^ 4 ≤ Θ ^ (0.002 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.002)).eventually_ge_atTop _
  have e4 : ∀ᶠ Θ : ℝ in Filter.atTop, K / c ≤ Θ ^ (0.02 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.02)).eventually_ge_atTop _
  obtain ⟨Θ₀, h⟩ := Filter.eventually_atTop.1 (e1.and (e2.and (e3.and e4)))
  refine ⟨Θ₀, fun Θ hΘ => ?_⟩
  obtain ⟨h16, h2, h3, h4⟩ := h Θ hΘ
  have hΘ1 : (1 : ℝ) ≤ Θ := by linarith
  have hΘ0 : (0 : ℝ) < Θ := by linarith
  have hL := le_cornerSide h16
  have hLB : (w₀ : ℝ) + 100 * κ ^ 4 ≤ cornerSide Θ := by linarith
  have hw : (0 : ℝ) ≤ w₀ := Nat.cast_nonneg _
  have hk4 : (1 : ℝ) ≤ κ ^ 4 := one_le_pow₀ hκ1
  have hside_k : 100 * (kStar + 1) ^ 4 ≤ cornerSide Θ := by
    have : ((100 * (kStar + 1) ^ 4 : ℕ) : ℝ) ≤ cornerSide Θ := by
      push_cast
      rw [← hκ]
      linarith
    exact_mod_cast this
  have hside_w : w₀ ≤ cornerSide Θ := by
    have : (w₀ : ℝ) ≤ cornerSide Θ := by linarith
    exact_mod_cast this
  refine ⟨by linarith, hside_w, hside_k, cornerSide_le_countCubeSide hΘ1, fun M hM hMΘ => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hL1 : (1 : ℝ) ≤ cornerSide Θ := by linarith
  have hL9 := cornerSide_le hΘ1
  have hm : 100 * κ ^ 4 * M ≤ Θ ^ (0.003 : ℝ) := by
    have e : Θ ^ (0.003 : ℝ) = Θ ^ (0.002 : ℝ) * Θ ^ (0.001 : ℝ) := by
      rw [← Real.rpow_add hΘ0]
      norm_num
    rw [e]
    exact mul_le_mul h3 hMΘ (Nat.cast_nonneg _) (Real.rpow_nonneg hΘ0.le _)
  refine ⟨by push_cast; rw [← hκ]; exact hm, ?_⟩
  set R := Θ ^ (0.98 : ℝ) with hR
  have hR0 : 0 ≤ R := Real.rpow_nonneg hΘ0.le _
  have hlog : Real.log Θ ≤ 2 * R := by
    refine (Real.log_le_rpow_div hΘ0.le (by norm_num : (0 : ℝ) < 0.98)).trans ?_
    rw [div_le_iff₀ (by norm_num), ← hR]
    linarith
  have hlog0 : 0 ≤ Real.log Θ := Real.log_nonneg hΘ1
  have hlogN : Real.log (M * (cornerSide Θ : ℝ) ^ 3) ≤ 3 * Real.log Θ := by
    have h5 : (M : ℝ) * (cornerSide Θ : ℝ) ^ 3 ≤ Θ ^ 3 := by
      have h6 : (cornerSide Θ : ℝ) ^ 3 ≤ (Θ ^ (0.90 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hL9 3
      refine (mul_le_mul hMΘ h6 (by positivity) (Real.rpow_nonneg hΘ0.le _)).trans ?_
      rw [← Real.rpow_mul_natCast hΘ0.le, ← Real.rpow_add hΘ0, ← Real.rpow_natCast Θ 3]
      exact Real.rpow_le_rpow_of_exponent_le hΘ1 (by norm_num)
    have h7 : (0 : ℝ) < M * (cornerSide Θ : ℝ) ^ 3 := mul_pos (by linarith) (pow_pos (by linarith) 3)
    refine (Real.log_le_log h7 h5).trans_eq ?_
    rw [Real.log_pow]
    norm_num
  have hlogm : Real.log (50 * κ ^ 4 * M) ≤ Real.log Θ := by
    have h5 : 50 * κ ^ 4 * M ≤ Θ := by
      have h6 : Θ ^ (0.003 : ℝ) ≤ Θ := by
        conv_rhs => rw [← Real.rpow_one Θ]
        exact Real.rpow_le_rpow_of_exponent_le hΘ1 (by norm_num)
      have h7 : 50 * κ ^ 4 * M ≤ 100 * κ ^ 4 * M :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      exact h7.trans (hm.trans h6)
    refine Real.log_le_log ?_ h5
    have : (0 : ℝ) < M := by linarith
    positivity
  have hML : (M : ℝ) * cornerSide Θ ≤ R := by
    refine (mul_le_mul hMΘ hL9 (by positivity) (Real.rpow_nonneg hΘ0.le _)).trans ?_
    rw [← Real.rpow_add hΘ0, hR]
    exact Real.rpow_le_rpow_of_exponent_le hΘ1 (by norm_num)
  have hR1 : 1 ≤ R := Real.one_le_rpow hΘ1 (by norm_num)
  have hΩ : 1 + 100 * κ ^ 4 * M * (3 * cornerSide Θ) ≤ 301 * κ ^ 4 * R := by
    have h5 : 100 * κ ^ 4 * M * (3 * cornerSide Θ) = 300 * κ ^ 4 * (M * cornerSide Θ) := by ring
    have h6 := mul_le_mul_of_nonneg_left hML (show 0 ≤ 300 * κ ^ 4 by positivity)
    have h7 : 1 ≤ κ ^ 4 * R := one_le_mul_of_one_le_of_one_le hk4 hR1
    linarith
  have hfinal : K * R ≤ c * Θ := by
    have h5 : Θ = Θ ^ (0.02 : ℝ) * R := by
      rw [hR, ← Real.rpow_add hΘ0]
      norm_num
    rw [div_le_iff₀ hc] at h4
    calc K * R ≤ Θ ^ (0.02 : ℝ) * c * R := mul_le_mul_of_nonneg_right h4 hR0
      _ = c * (Θ ^ (0.02 : ℝ) * R) := by ring
      _ = c * Θ := by rw [← h5]
  refine le_trans ?_ hfinal
  have t1 : 100 * κ ^ 4 * (Real.log (M * (cornerSide Θ : ℝ) ^ 3) + R) ≤ 700 * κ ^ 4 * R := by
    have h5 : Real.log (M * (cornerSide Θ : ℝ) ^ 3) + R ≤ 7 * R := by linarith
    refine (mul_le_mul_of_nonneg_left h5 (show 0 ≤ 100 * κ ^ 4 by positivity)).trans_eq ?_
    ring
  have t2 : κ * Real.log (50 * κ ^ 4 * M) ≤ 2 * κ * R := by
    refine (mul_le_mul_of_nonneg_left (hlogm.trans hlog) (by positivity)).trans_eq ?_
    ring
  have t3 : C * ((w₀ : ℝ) ^ 3 * (1 + 100 * κ ^ 4 * M * (3 * cornerSide Θ))) ≤
      301 * κ ^ 4 * C * (w₀ : ℝ) ^ 3 * R := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΩ (by positivity)) hC).trans_eq ?_
    ring
  rw [hK]
  linarith

end QD.Count
