module

public import QD.Defs.M8.Count
public import QD.Lib.CountCells
public import QD.Lib.Walk
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import QD.Lib.CornerShared

/-!
# Lemma 13.11: the sizes of cells and regions, and the large-`Θ` inequalities

proof of Lemma 13.11: the shifted set has at most `C m M k^{3.06}` orbitals, the number of supports and minors is
`exp(o(Θ))`, and the moment of Proposition 9.5 costs `exp(C m Θ^{0.272})`.
-/

public section

open Filter Real

namespace QD.M8Minors

/-! ### Cells and enlarged regions -/

/-- The sites within distance `R` of a box of side `len` lie in a box of side `len + 2 R + 1`. -/
lemma exists_card_near {c ε : Fin 3 → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) (lo : Fin 3 → ℕ) (len R : ℕ) :
    ∃ B : Finset (Fin 3 → ℤ), B.card ≤ (len + 2 * R + 1) ^ 3 ∧
      ∀ x : Fin 3 → ℤ, ∀ y ∈ M8.orientedBox c ε lo len, supDist x y ≤ R → x ∈ B := by
  refine ⟨(Fintype.piFinset fun _ : Fin 3 => Finset.range (len + 2 * R + 1)).image
    (fun t i => c i + ε i * ((lo i : ℤ) + (t i : ℤ) - (R : ℤ))), ?_, fun x y hy hxy => ?_⟩
  · refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ, Fintype.card_fin]
  · rw [M8.orientedBox, Finset.mem_image] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    rw [Fintype.mem_piFinset] at ht
    have h1 : ∀ i, (x i - (c i + ε i * ((lo i + t i : ℕ) : ℤ))).natAbs ≤ R := fun i =>
      (Finset.le_sup (f := fun j => (x j - (c j + ε j * ((lo j + t j : ℕ) : ℤ))).natAbs) (Finset.mem_univ i)).trans hxy
    have hε2 : ∀ i, ε i * ε i = 1 := fun i => by rcases hε i with h | h <;> rw [h] <;> norm_num
    rw [Finset.mem_image]
    refine ⟨fun i => (ε i * (x i - c i) - (lo i : ℤ) + (R : ℤ)).toNat, ?_, ?_⟩
    all_goals
      have h2 : ∀ i, 0 ≤ ε i * (x i - c i) - (lo i : ℤ) + (R : ℤ) ∧
          ε i * (x i - c i) - (lo i : ℤ) + (R : ℤ) < ((len + 2 * R + 1 : ℕ) : ℤ) := by
        intro i
        have h3 := h1 i
        have h4 := Finset.mem_range.1 (ht i)
        rcases hε i with h | h <;> rw [h] at h3 ⊢ <;> push_cast at h3 ⊢ <;> omega
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      have := h2 i
      omega
    · funext i
      have h3 := (h2 i).1
      change c i + ε i * ((lo i : ℤ) + (((ε i * (x i - c i) - (lo i : ℤ) + (R : ℤ)).toNat : ℕ) : ℤ) - (R : ℤ)) = x i
      rw [Int.toNat_of_nonneg h3,
        show (lo i : ℤ) + (ε i * (x i - c i) - (lo i : ℤ) + (R : ℤ)) - (R : ℤ) = ε i * (x i - c i) by ring,
        ← mul_assoc, hε2]
      ring

/-- `|Ω⁺| ≤ 1024 k^{3.06}` for the region of a pair of cells. -/
lemma card_regionPlus_le {Λ : Finset (Fin 3 → ℤ)} {c ε : Fin 3 → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) (Θ : ℝ)
    (m m' : Fin 3 → ℕ) (hk : 2 ≤ M8.cellSide Θ) :
    ((M8.regionPlus (M8.pairRegion Λ (M8.countCell c ε Θ m) (M8.countCell c ε Θ m') (M8.cellSide Θ))).card : ℝ) ≤
      1024 * (M8.cellSide Θ : ℝ) ^ (3.06 : ℝ) := by
  set k := M8.cellSide Θ with hk'
  set L := ⌈(k : ℝ) ^ (1.02 : ℝ)⌉₊ with hL
  set Ω := M8.pairRegion Λ (M8.countCell c ε Θ m) (M8.countCell c ε Θ m') k with hΩ
  obtain ⟨B, hB, hBm⟩ := exists_card_near (c := c) hε (k • m) k (L + 1)
  obtain ⟨B', hB', hBm'⟩ := exists_card_near (c := c) hε (k • m') k (L + 1)
  have hsub : (M8.regionPlus Ω).map (Function.Embedding.subtype _) ⊆ B ∪ B' := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hx
    have hnear : ∃ y ∈ M8.countCell c ε Θ m ∪ M8.countCell c ε Θ m', supDist z.1 y ≤ L + 1 :=
      QD.Lib.CountCells.exists_near_of_mem_regionPlus hz
    obtain ⟨y, hy, h1⟩ := hnear
    rcases Finset.mem_union.1 hy with h | h
    · exact Finset.mem_union_left _ (hBm _ y h h1)
    · exact Finset.mem_union_right _ (hBm' _ y h h1)
  have hcard : (M8.regionPlus Ω).card ≤ 2 * (k + 2 * (L + 1) + 1) ^ 3 := by
    have h := Finset.card_le_card hsub
    rw [Finset.card_map] at h
    exact h.trans ((Finset.card_union_le _ _).trans (by omega))
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans one_le_two hk)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkk : (k : ℝ) ≤ (k : ℝ) ^ (1.02 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one (k : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
  have hLr : (L : ℝ) ≤ (k : ℝ) ^ (1.02 : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)).le
  have hside : ((k + 2 * (L + 1) + 1 : ℕ) : ℝ) ≤ 8 * (k : ℝ) ^ (1.02 : ℝ) := by
    push_cast
    linarith
  have h3 : ((k : ℝ) ^ (1.02 : ℝ)) ^ 3 = (k : ℝ) ^ (3.06 : ℝ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  calc ((M8.regionPlus Ω).card : ℝ) ≤ 2 * ((k + 2 * (L + 1) + 1 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hcard
    _ ≤ 2 * (8 * (k : ℝ) ^ (1.02 : ℝ)) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hside 3) zero_le_two
    _ = 1024 * (k : ℝ) ^ (3.06 : ℝ) := by
      rw [mul_pow, h3]
      ring

/-! ### Large `Θ` -/

/-- The inequalities of the proof that hold for large `Θ`. -/
structure Large (cloc Ca Θ : ℝ) : Prop where
  ge : 16 ≤ Θ
  logs : 80 * Θ ^ (0.93 : ℝ) * log Θ ≤ Θ
  moment : 2048 * Ca * Θ ^ (0.272 : ℝ) ≤ Θ ^ (0.28 : ℝ)
  rank : 8 ≤ cloc * Θ ^ (0.12 : ℝ)
  cut : 8 ≤ √(cloc / 2) * Θ ^ (0.369 : ℝ)

lemma eventually_large {cloc Ca : ℝ} (hcloc : 0 < cloc) : ∀ᶠ Θ : ℝ in atTop, Large cloc Ca Θ := by
  have hlog := (isLittleO_log_rpow_atTop (r := 0.07) (by norm_num)).bound (c := 1 / 80) (by norm_num)
  have h1 := (tendsto_rpow_atTop (show (0 : ℝ) < 0.008 by norm_num)).eventually_ge_atTop (2048 * Ca)
  have h2 := ((tendsto_rpow_atTop (show (0 : ℝ) < 0.12 by norm_num)).const_mul_atTop hcloc).eventually_ge_atTop 8
  have h3 := ((tendsto_rpow_atTop (show (0 : ℝ) < 0.369 by norm_num)).const_mul_atTop
    (show 0 < √(cloc / 2) by positivity)).eventually_ge_atTop 8
  filter_upwards [eventually_ge_atTop (16 : ℝ), hlog, h1, h2, h3] with Θ h16 hl hm hr hc
  have h0 : (0 : ℝ) < Θ := by linarith
  refine ⟨h16, ?_, ?_, hr, hc⟩
  · rw [Real.norm_of_nonneg (log_nonneg (by linarith)), Real.norm_of_nonneg (rpow_nonneg h0.le _)] at hl
    have h4 : Θ ^ (0.93 : ℝ) * Θ ^ (0.07 : ℝ) = Θ := by
      rw [← rpow_add h0]
      norm_num
    have h5 := mul_le_mul_of_nonneg_left hl (rpow_nonneg h0.le (0.93 : ℝ))
    nlinarith
  · have h4 : Θ ^ (0.008 : ℝ) * Θ ^ (0.272 : ℝ) = Θ ^ (0.28 : ℝ) := by
      rw [← rpow_add h0]
      norm_num
    rw [← h4]
    exact mul_le_mul_of_nonneg_right hm (rpow_nonneg h0.le _)

/-- The sizes of `k`, `m_cells`, `m_rows`. -/
lemma sizes {Θ : ℝ} (h : 16 ≤ Θ) :
    2 ≤ M8.cellSide Θ ∧ (M8.cellSide Θ : ℝ) ≤ Θ ^ (1 / 4 : ℝ) ∧ Θ ^ (1 / 4 : ℝ) ≤ 2 * M8.cellSide Θ ∧
      (M8.cellSide Θ : ℝ) ^ 4 ≤ Θ ∧ (M8.mCells Θ : ℝ) ≤ 2 * Θ ^ (0.80 : ℝ) ∧
      (M8.mRows Θ : ℝ) ≤ 2 * Θ ^ (0.13 : ℝ) ∧ 1 ≤ M8.mRows Θ := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have h2 : (2 : ℝ) ≤ Θ ^ (1 / 4 : ℝ) := by
    have h3 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← rpow_mul zero_le_two]
      norm_num
    exact h3 ▸ rpow_le_rpow (by norm_num) h (by norm_num)
  have hk2 : 2 ≤ M8.cellSide Θ := Nat.le_floor (by exact_mod_cast h2)
  have hkle : (M8.cellSide Θ : ℝ) ≤ Θ ^ (1 / 4 : ℝ) := Nat.floor_le (rpow_nonneg h0 _)
  have hceil : ∀ e : ℝ, 0 ≤ e → (⌈Θ ^ e⌉₊ : ℝ) ≤ 2 * Θ ^ e := by
    intro e he
    have h3 := (Nat.ceil_lt_add_one (rpow_nonneg h0 e)).le
    have h4 := one_le_rpow h1 he
    linarith
  refine ⟨hk2, hkle, ?_, ?_, hceil _ (by norm_num), hceil _ (by norm_num), ?_⟩
  · have h3 : Θ ^ (1 / 4 : ℝ) < M8.cellSide Θ + 1 := Nat.lt_floor_add_one _
    have h4 : (2 : ℝ) ≤ M8.cellSide Θ := by exact_mod_cast hk2
    linarith
  · have h3 : (Θ ^ (1 / 4 : ℝ)) ^ 4 = Θ := by
      rw [← rpow_mul_natCast h0]
      norm_num
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hkle 4).trans_eq h3
  · exact Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (rpow_pos_of_pos (by linarith) _)))

/-- `(1 + C_a (v/σ)^{0.99})^{|A|} ≤ exp(m Θ^{0.28})` (proof of Lemma 13.11). -/
lemma moment_le {cloc Ca Θ v : ℝ} (hL : Large cloc Ca Θ) (hCa : 0 ≤ Ca) {M m K : ℕ} (hM : 1 ≤ M)
    (hMΘ : (M : ℝ) ≤ Θ ^ (0.001 : ℝ)) (hv : 0 ≤ v) (hvk : v ≤ ((M8.cellSide Θ : ℝ) ^ 2)⁻¹)
    (hK : (K : ℝ) ≤ 1024 * M * m * (M8.cellSide Θ : ℝ) ^ (3.06 : ℝ)) :
    (1 + Ca * (v / √(1 / (2 * M))) ^ (99 / 100 : ℝ)) ^ K ≤ exp (m * Θ ^ (0.28 : ℝ)) := by
  obtain ⟨hk2, hkle, -, -, -, -, -⟩ := sizes hL.ge
  set k := M8.cellSide Θ with hk
  have h0 : (0 : ℝ) < Θ := by linarith [hL.ge]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le two_pos hk2)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans one_le_two hk2)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set x := v / √(1 / (2 * (M : ℝ))) with hx
  have hx0 : 0 ≤ x := div_nonneg hv (sqrt_nonneg _)
  have hxle : x ^ (99 / 100 : ℝ) ≤ 2 * (M : ℝ) ^ (0.495 : ℝ) * (k : ℝ) ^ (-1.98 : ℝ) := by
    have h1 : x ≤ (2 * (M : ℝ)) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-2 : ℝ) := by
      rw [hx, one_div, sqrt_inv, div_inv_eq_mul, mul_comm, ← sqrt_eq_rpow, rpow_neg hk0.le, rpow_two]
      exact mul_le_mul_of_nonneg_left hvk (sqrt_nonneg _)
    refine (rpow_le_rpow hx0 h1 (by norm_num)).trans ?_
    rw [mul_rpow (rpow_nonneg (by positivity) _) (rpow_nonneg hk0.le _), ← rpow_mul (by positivity),
      ← rpow_mul hk0.le, mul_rpow zero_le_two hM0.le]
    have h2 : (2 : ℝ) ^ (1 / 2 * (99 / 100) : ℝ) ≤ 2 := by
      conv_rhs => rw [← rpow_one 2]
      exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have h3 : (M : ℝ) ^ (1 / 2 * (99 / 100) : ℝ) = (M : ℝ) ^ (0.495 : ℝ) := by norm_num
    have h4 : (k : ℝ) ^ (-2 * (99 / 100) : ℝ) = (k : ℝ) ^ (-1.98 : ℝ) := by norm_num
    rw [h3, h4]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (rpow_nonneg hM0.le _)) (rpow_nonneg hk0.le _)
  have hKx : (K : ℝ) * x ^ (99 / 100 : ℝ) ≤ 2048 * m * Θ ^ (0.272 : ℝ) := by
    have h1 := mul_le_mul hK hxle (rpow_nonneg hx0 _) (by positivity)
    have h2 : (M : ℝ) * (M : ℝ) ^ (0.495 : ℝ) = (M : ℝ) ^ (1.495 : ℝ) := by
      conv_lhs => arg 1; rw [← rpow_one (M : ℝ)]
      rw [← rpow_add hM0]
      norm_num
    have h3 : (k : ℝ) ^ (3.06 : ℝ) * (k : ℝ) ^ (-1.98 : ℝ) = (k : ℝ) ^ (1.08 : ℝ) := by
      rw [← rpow_add hk0]
      norm_num
    have h4 : (M : ℝ) ^ (1.495 : ℝ) ≤ Θ ^ (0.001495 : ℝ) := by
      refine (rpow_le_rpow hM0.le hMΘ (by norm_num)).trans_eq ?_
      rw [← rpow_mul h0.le]
      norm_num
    have h5 : (k : ℝ) ^ (1.08 : ℝ) ≤ Θ ^ (0.27 : ℝ) := by
      refine (rpow_le_rpow hk0.le hkle (by norm_num)).trans_eq ?_
      rw [← rpow_mul h0.le]
      norm_num
    have h6 : (M : ℝ) ^ (1.495 : ℝ) * (k : ℝ) ^ (1.08 : ℝ) ≤ Θ ^ (0.272 : ℝ) := by
      refine (mul_le_mul h4 h5 (rpow_nonneg hk0.le _) (rpow_nonneg h0.le _)).trans ?_
      rw [← rpow_add h0]
      exact rpow_le_rpow_of_exponent_le (by linarith [hL.ge]) (by norm_num)
    refine h1.trans ?_
    calc 1024 * M * m * (k : ℝ) ^ (3.06 : ℝ) * (2 * (M : ℝ) ^ (0.495 : ℝ) * (k : ℝ) ^ (-1.98 : ℝ))
        = 2048 * m * ((M : ℝ) * (M : ℝ) ^ (0.495 : ℝ)) * ((k : ℝ) ^ (3.06 : ℝ) * (k : ℝ) ^ (-1.98 : ℝ)) := by ring
      _ = 2048 * m * ((M : ℝ) ^ (1.495 : ℝ) * (k : ℝ) ^ (1.08 : ℝ)) := by
          rw [h2, h3]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
  have hy : 0 ≤ Ca * x ^ (99 / 100 : ℝ) := mul_nonneg hCa (rpow_nonneg hx0 _)
  have h1 : 1 + Ca * x ^ (99 / 100 : ℝ) ≤ exp (Ca * x ^ (99 / 100 : ℝ)) := by
    linarith [add_one_le_exp (Ca * x ^ (99 / 100 : ℝ))]
  refine (pow_le_pow_left₀ (by linarith) h1 K).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  calc (K : ℝ) * (Ca * x ^ (99 / 100 : ℝ)) = Ca * ((K : ℝ) * x ^ (99 / 100 : ℝ)) := by ring
    _ ≤ Ca * (2048 * m * Θ ^ (0.272 : ℝ)) := mul_le_mul_of_nonneg_left hKx hCa
    _ = m * (2048 * Ca * Θ ^ (0.272 : ℝ)) := by ring
    _ ≤ m * Θ ^ (0.28 : ℝ) := mul_le_mul_of_nonneg_left hL.moment (Nat.cast_nonneg _)

/-- The number of supports and minors is `exp(o(Θ))` (proof of Lemma 13.11). -/
lemma count_le {cloc Ca Θ : ℝ} (hL : Large cloc Ca Θ) {m nc no : ℕ} (hm : m ≤ M8.mCells Θ) (hnc : (nc : ℝ) ≤ Θ ^ 2)
    (hno : (no : ℝ) ≤ Θ ^ 4) :
    (((nc ^ 3 * nc ^ 3) ^ m * (no ^ (m * M8.mRows Θ) * no ^ (m * M8.mRows Θ)) : ℕ) : ℝ) ≤ exp Θ := by
  obtain ⟨-, -, -, -, hmc, hmr, hr1⟩ := sizes hL.ge
  set r := M8.mRows Θ with hr
  have h0 : (0 : ℝ) < Θ := by linarith [hL.ge]
  have h1 : (1 : ℝ) ≤ Θ := by linarith [hL.ge]
  have h2 : (((nc ^ 3 * nc ^ 3) ^ m * (no ^ (m * r) * no ^ (m * r)) : ℕ) : ℝ) ≤ Θ ^ (20 * (m * r)) := by
    push_cast
    have h3 : (nc : ℝ) ^ 3 * (nc : ℝ) ^ 3 ≤ Θ ^ 12 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hnc 6
      rw [← pow_add]
      exact this.trans_eq (by rw [← pow_mul])
    have h4 : (no : ℝ) ^ (m * r) ≤ Θ ^ (4 * (m * r)) := by
      rw [pow_mul Θ]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hno _
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h3 m)
      (mul_le_mul h4 h4 (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_add]
    refine pow_le_pow_right₀ h1 ?_
    have h5 : m ≤ m * r := Nat.le_mul_of_pos_right m hr1
    omega
  refine h2.trans ?_
  rw [← exp_log h0, ← exp_nat_mul, exp_le_exp, exp_log h0]
  have h3 : ((m * r : ℕ) : ℝ) ≤ 4 * Θ ^ (0.93 : ℝ) := by
    push_cast
    have h4 : (m : ℝ) ≤ 2 * Θ ^ (0.80 : ℝ) := le_trans (by exact_mod_cast hm) hmc
    refine (mul_le_mul h4 hmr (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    rw [show (0.93 : ℝ) = 0.80 + 0.13 by norm_num, rpow_add h0]
    ring
  have h4 : ((20 * (m * r) : ℕ) : ℝ) = 20 * ((m * r : ℕ) : ℝ) := by push_cast; ring
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_right h3 (log_nonneg h1)
  nlinarith [hL.logs]

end QD.M8Minors
