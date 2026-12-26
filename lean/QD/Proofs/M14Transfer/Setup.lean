module

public import QD.Proofs.M14Transfer.Cubes
public import QD.Proofs.M14Transfer.Det
public import QD.Defs.M6.Initial
public import QD.Lib.GridDiameter
public import QD.Lib.LengthLarge
public import QD.Lib.LevelGrid
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma 19.9: the sizes of the cubes, the grid and the datum

The facts that hold once the length `J` is large.
-/

public section

open Filter
open scoped Matrix

namespace QD.M14Transfer

variable {M : ℕ}

/-- The conditions on the length `J` used in the proof, all of them "for large `J`". -/
structure Far (N νe ν₀ ν₅ κ c₀ cE CD D' gap : ℝ) (l : ℕ) (J : ℝ) : Prop where
  large : Large N νe ν₀ ν₅ κ c₀ J
  eight : 8 ≤ J
  near : J ^ (-10 : ℝ) ≤ gap
  logn : 802 * Real.log J ≤ J ^ ν₀
  cut : 802 * |CD| * Real.log J ≤ J ^ νe
  prob : D' * Real.log J ≤ J ^ (0.00003 : ℝ)
  seven : 440 ≤ cE * c₀ * J ^ 7
  side : 8 * (l : ℝ) + 24 ≤ J ^ 80
  tail : 512 * N ^ 2 / c₀ ^ 2 * J ^ 2649 * Real.exp (-J ^ 70) ≤ J ^ (-100 : ℝ)
  grid : 6 * J ^ (0.6 : ℝ) ≤ J

lemma eventually_far {N νe ν₀ ν₅ κ c₀ cE gap : ℝ} (CD D' : ℝ) (l : ℕ) (hN : 1 ≤ N) (hνe : 0 < νe)
    (hνe1 : νe ≤ 1 / 1000) (hν₀ : 0 < ν₀) (hν₀1 : ν₀ ≤ 1 / 1000) (hν₅1 : ν₅ ≤ 1 / 1000) (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1 / 1000) (hc : 0 < c₀) (hcE : 0 < cE) (hgap : 0 < gap) :
    ∀ᶠ J : ℝ in atTop, Far N νe ν₀ ν₅ κ c₀ cE CD D' gap l J := by
  have h10 : ∀ᶠ J : ℝ in atTop, J ^ (-10 : ℝ) ≤ gap :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 10)).eventually (eventually_le_nhds hgap)
  have h7 : ∀ᶠ J : ℝ in atTop, 440 ≤ cE * c₀ * J ^ 7 :=
    (tendsto_pow_atTop (by norm_num : (7 : ℕ) ≠ 0)).const_mul_atTop (mul_pos hcE hc) |>.eventually_ge_atTop 440
  have hs : ∀ᶠ J : ℝ in atTop, 8 * (l : ℝ) + 24 ≤ J ^ 80 :=
    (tendsto_pow_atTop (by norm_num : (80 : ℕ) ≠ 0)).eventually_ge_atTop _
  have ht : ∀ᶠ J : ℝ in atTop, 512 * N ^ 2 / c₀ ^ 2 * J ^ 2749 * Real.exp (-J) < 1 := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2749).const_mul (512 * N ^ 2 / c₀ ^ 2)
    rw [mul_zero] at h
    filter_upwards [h.eventually_lt_const one_pos] with J hJ
    rwa [mul_assoc]
  filter_upwards [eventually_large hN hνe.le hνe1 hν₀.le hν₀1 hν₅1 hκ hκ1 hc, eventually_ge_atTop (8 : ℝ), h10,
    QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow 802 hν₀,
    QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow (802 * |CD|) hνe,
    QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow D' (by norm_num : (0 : ℝ) < 0.00003), h7, hs, ht,
    QD.Lib.RpowEventually.eventually_const_mul_rpow_lt_mul_rpow 6 (a := 0.6) (b := 1) (by norm_num)
      one_pos] with J a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  rw [one_mul, Real.rpow_one] at a10
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, ?_, a10.le⟩
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have h100 : J ^ (-100 : ℝ) = (J ^ 100)⁻¹ := by
    rw [Real.rpow_neg hJ0.le, ← Real.rpow_natCast J 100]
    norm_num
  have hexp : Real.exp (-J ^ 70) ≤ Real.exp (-J) :=
    Real.exp_le_exp.2 (neg_le_neg (le_self_pow₀ hJ1 (by norm_num)))
  have e : J ^ 2749 = J ^ 2649 * J ^ 100 := by rw [← pow_add]
  have h0 : 0 ≤ 512 * N ^ 2 / c₀ ^ 2 * J ^ 2649 := by positivity
  rw [h100, inv_eq_one_div, le_div_iff₀ (pow_pos hJ0 _)]
  refine le_trans ?_ a9.le
  rw [e]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp h0) (pow_nonneg hJ0.le _))
    (le_of_eq ?_)
  rw [mul_right_comm, mul_assoc (512 * N ^ 2 / c₀ ^ 2)]

/-- The side `⌈J^m⌉` of the cubes. -/
lemma side_bounds {J : ℝ} (hJ1 : 1 ≤ J) (m : ℕ) (hm : m ≠ 0) :
    J ^ m ≤ (⌈J ^ (m : ℝ)⌉₊ : ℝ) ∧ (⌈J ^ (m : ℝ)⌉₊ : ℝ) ≤ 2 * J ^ m ∧ J ≤ (⌈J ^ (m : ℝ)⌉₊ : ℝ) := by
  rw [Real.rpow_natCast]
  have h1 : 1 ≤ J ^ m := one_le_pow₀ hJ1
  refine ⟨Nat.le_ceil _, ?_, (le_self_pow₀ hJ1 hm).trans (Nat.le_ceil _)⟩
  have h := Nat.ceil_lt_add_one (show 0 ≤ J ^ m from zero_le_one.trans h1)
  linarith

/-- `b_n ≤ J^{ν_e}` for the sides of both cubes. -/
lemma cutBound_le {J νe CD : ℝ} (hJ8 : 8 ≤ J) (hcut : 802 * |CD| * Real.log J ≤ J ^ νe) (hM : 1 ≤ M) (m side : ℕ)
    (hs1 : 1 ≤ side) (hs2 : (side : ℝ) ≤ 2 * J ^ m) (hm : m ≤ 800) : cutBound CD side M ≤ J ^ νe := by
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hlogJ : 2 ≤ Real.log J := by
    refine (Real.le_log_iff_exp_le hJ0).2 (le_trans ?_ hJ8)
    have h := Real.exp_one_lt_d9
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]
    nlinarith only [h, Real.exp_pos 1]
  have hs0 : (0 : ℝ) < side := by exact_mod_cast hs1
  have hls : Real.log side ≤ 801 * Real.log J := by
    have h1 : (side : ℝ) ≤ J ^ 801 := by
      refine hs2.trans ?_
      rw [show J ^ 801 = J * J ^ 800 from pow_succ' J 800]
      exact mul_le_mul (by linarith) (pow_le_pow_right₀ hJ1 hm) (pow_nonneg hJ0.le _) hJ0.le
    refine (Real.log_le_log hs0 h1).trans_eq ?_
    rw [Real.log_pow, Nat.cast_ofNat]
  have hls0 : 0 ≤ Real.log side := Real.log_nonneg (by exact_mod_cast hs1)
  have hsqrt : √(Real.log side / M) ≤ 801 * Real.log J + 1 := by
    have h1 : Real.log side / M ≤ 801 * Real.log J := (div_le_self hls0 (by exact_mod_cast hM)).trans hls
    have h2 : 0 ≤ 801 * Real.log J := by linarith
    refine Real.sqrt_le_iff.2 ⟨by linarith, h1.trans ?_⟩
    nlinarith only [h2]
  have h3 : 1 + √(Real.log side / M) ≤ 802 * Real.log J := by linarith
  refine le_trans ?_ hcut
  unfold cutBound
  refine (mul_le_mul (le_abs_self CD) h3 (by positivity) (abs_nonneg _)).trans_eq ?_
  ring

/-- The subcube centred at `x₀` lies in the cube centred at `x₀`. -/
lemma subcube_subset {x₀ : Site} {n n' : ℕ} {Λ Λ' : Finset Site} (hΛ : IsCubeCenteredNear x₀ n Λ)
    (hΛ' : IsCubeCenteredNear x₀ n' Λ') (h : 2 * n' + 3 ≤ n) (h2 : 2 ≤ n') : Λ' ⊆ Λ := by
  intro x hx
  refine mem_of_centred hΛ ?_
  obtain ⟨u, hu, hcen⟩ := hΛ'
  rw [hu] at hx
  have hx' := Finset.mem_Icc.1 hx
  have key : supDist x x₀ ≤ (n' + 2) / 2 := by
    refine Finset.sup_le fun i _ => ?_
    have h1 : u i + 1 ≤ x i := hx'.1 i
    have h2 : x i ≤ u i + (n' : ℤ) := hx'.2 i
    have h3 := abs_le.1 (hcen i)
    have h4 : ((2 * (x i - x₀ i) : ℤ) : ℝ) ≤ ((n' : ℤ) + 2 : ℤ) := by
      have : ((x i : ℤ) : ℝ) ≤ u i + n' := by exact_mod_cast h2
      push_cast
      linarith only [this, h3.2]
    have h5 : ((-((n' : ℤ) + 2) : ℤ) : ℝ) ≤ ((2 * (x i - x₀ i) : ℤ) : ℝ) := by
      have : ((u i : ℤ) : ℝ) + 1 ≤ x i := by exact_mod_cast h1
      push_cast
      linarith only [this, h3.1]
    have h6 : 2 * (x i - x₀ i) ≤ (n' : ℤ) + 2 := Int.cast_le.1 h4
    have h7 : -((n' : ℤ) + 2) ≤ 2 * (x i - x₀ i) := Int.cast_le.1 h5
    omega
  omega

lemma subcube_side {J : ℝ} (hJ8 : 8 ≤ J) {n n' : ℕ} (hn : J ^ 800 ≤ (n : ℝ)) (hn' : (n' : ℝ) ≤ 2 * J ^ 80) :
    2 * n' + 3 ≤ n := by
  have hJ1 : 1 ≤ J := by linarith
  have h1 : 2 * J ^ 80 * 2 + 3 ≤ J ^ 800 := by
    have h2 : J ^ 800 = J ^ 80 * J ^ 720 := by rw [← pow_add]
    have h3 : 8 ≤ J ^ 720 := hJ8.trans (le_self_pow₀ hJ1 (by norm_num))
    have h4 : (1 : ℝ) ≤ J ^ 80 := one_le_pow₀ hJ1
    have h5 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans h4)
    rw [h2]
    linarith only [h4, h5]
  have h6 : 2 * (n' : ℝ) + 3 ≤ n := by linarith only [h1, hn', hn]
  exact_mod_cast h6

/-- A grid of level `j` on the cube, of cell diameter at most `J`. -/
lemma exists_grid {J : ℝ} (hJ1 : 1 ≤ J) (hgrid : 6 * J ^ (0.6 : ℝ) ≤ J) {Λ : Finset Site} {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) (hn : J ≤ (n : ℝ)) :
    ∃ 𝒢 : Finpartition Λ, IsGridOfLevel (ellOf J) Λ 𝒢 ∧ (M3.gridDiameter 𝒢 : ℝ) ≤ J := by
  have h1 : 1 ≤ J ^ (0.6 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
  have h2 : (ellOf J : ℝ) ≤ 2 * J ^ (0.6 : ℝ) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ J ^ (0.6 : ℝ) from zero_le_one.trans h1)
    unfold ellOf Numbers.cellExp
    linarith
  have h3 : 3 * (ellOf J : ℝ) ≤ J := by linarith only [h2, hgrid]
  have hpos : 0 < ellOf J := Nat.ceil_pos.2 (lt_of_lt_of_le one_pos h1)
  have hle : ellOf J ≤ n := by
    have h4 : (ellOf J : ℝ) ≤ (n : ℝ) := by
      have h5 : (0 : ℝ) ≤ ellOf J := Nat.cast_nonneg _
      linarith only [h3, h5, hn]
    exact_mod_cast h4
  obtain ⟨u, rfl⟩ := hΛ
  obtain ⟨𝒢, h𝒢⟩ := QD.Lib.LevelGrid.exists_isGridOfLevel u hpos hle
  refine ⟨𝒢, h𝒢, ?_⟩
  have h6 : (M3.gridDiameter 𝒢 : ℝ) ≤ 3 * (ellOf J : ℝ) := by
    exact_mod_cast QD.Lib.GridDiameter.gridDiameter_le h𝒢
  exact h6.trans h3

/-- The setup of the initial estimate. -/
lemma initialSetup {J ν₀ : ℝ} (hJ8 : 8 ≤ J) (hν₀ : 0 < ν₀) (hν₀1 : ν₀ ≤ 10 ^ (-16 : ℝ))
    (hlog : 802 * Real.log J ≤ J ^ ν₀) (hM : (M : ℝ) ≤ J ^ ν₀) (hMJ : (M : ℝ) ≤ J) {n : ℕ} (hn1 : J ^ 800 ≤ (n : ℝ))
    (hn2 : (n : ℝ) ≤ 2 * J ^ 800) : M6.IsInitialSetup ν₀ J n M := by
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have h90 : J ^ (90 : ℝ) ≤ (n : ℝ) := by
    rw [show (90 : ℝ) = ((90 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (pow_le_pow_right₀ hJ1 (by norm_num)).trans hn1
  refine ⟨by linarith, hν₀, hν₀1, h90, max_le hM (le_trans ?_ hlog)⟩
  have h1 : (n : ℝ) + M ≤ J ^ 802 := by
    have h2 : J ≤ J ^ 800 := le_self_pow₀ hJ1 (by norm_num)
    have h3 : J ^ 802 = J ^ 800 * J ^ 2 := by rw [← pow_add]
    have h4 : 8 ≤ J ^ 2 := hJ8.trans (le_self_pow₀ hJ1 (by norm_num))
    have h5 := mul_le_mul_of_nonneg_left h4 (pow_nonneg hJ0.le 800)
    rw [h3]
    linarith only [h2, h5, hMJ, hn2, hJ0]
  have h6 : (0 : ℝ) < n + M := by
    have : (0 : ℝ) < n := lt_of_lt_of_le (pow_pos hJ0 _) hn1
    positivity
  refine (Real.log_le_log h6 h1).trans_eq ?_
  rw [Real.log_pow, Nat.cast_ofNat]

/-- The datum with the one upper parameter `E' + iη`. -/
lemma datum {a b J B Cbulk E E' η : ℝ} {j : ℕ} (hJ : J = lengthJ M B j) (hJ8 : 8 ≤ J) (hB : 1000 ≤ B)
    (ha : -2 < a) (hb : b < 2) (hC : 0 ≤ Cbulk) (hE : E ∈ Set.Icc a b) {Λ : Finset Site} {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) (hn1 : J ^ 800 ≤ (n : ℝ)) (hn2 : (n : ℝ) ≤ 2 * J ^ 800) {𝒢 : Finpartition Λ}
    (h𝒢 : IsGridOfLevel (ellOf J) Λ 𝒢) (hηn : (n : ℝ) ^ (-2 : ℝ) ≤ η) (hE' : |E' - E| ≤ J ^ (-10 : ℝ))
    (hη : η ≤ J ^ (-10 : ℝ)) : IsDatumAtLevel (Set.Icc a b) M B Cbulk j Λ n E 𝒢 [⟨E', η⟩] := by
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hB3 : (801 : ℝ) ≤ B ^ 3 := by
    have h := le_self_pow₀ (show 1 ≤ B by linarith) (show 3 ≠ 0 by norm_num)
    linarith only [h, hB]
  have h90 : J ^ Numbers.minSideExp ≤ (n : ℝ) := by
    unfold Numbers.minSideExp
    rw [show (90 : ℝ) = ((90 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (pow_le_pow_right₀ hJ1 (by norm_num)).trans hn1
  have hnB : (n : ℝ) ≤ J ^ (B ^ 3) := by
    have h1 : 2 * J ^ 800 ≤ J ^ 801 := by
      rw [show J ^ 801 = J * J ^ 800 from pow_succ' J 800]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hJ0.le _)
    refine (hn2.trans h1).trans ?_
    rw [← Real.rpow_natCast J 801]
    exact Real.rpow_le_rpow_of_exponent_le hJ1 (by exact_mod_cast hB3)
  have h10 : J ^ (-Numbers.paramExp) = J ^ (-10 : ℝ) := by unfold Numbers.paramExp; rfl
  have hmem := QD.Lib.LengthLarge.mem_intervalJ_of_mem_Icc (B := B) ha hb hC M j hE
  unfold IsDatumAtLevel IsDatum
  rw [← hJ]
  refine ⟨hΛ, h90, hnB, hmem, h𝒢, by simp, η, hηn, h10 ▸ hη, fun w hw => ?_⟩
  rw [List.mem_singleton.1 hw]
  exact ⟨rfl, h10 ▸ hE'⟩

end QD.M14Transfer
