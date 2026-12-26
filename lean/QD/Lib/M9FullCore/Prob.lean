module

public import QD.Lib.M9FullCore.DirProb
public import QD.Lib.InputNorm
public import QD.Lib.PersistShared

/-!
# Lemma 14.20: the probability bound (Step 1)

"Take the events of Lemma 14.9 and Lemma 14.16 for the at most `n³`
subcubes. Also require `‖H^Λ_{s_J}‖ ≤ J^{ν₀/2}` on them and on the whole cube. Gaussian nets and bounded degree give this last
bound outside every fixed inverse power of `n`. The total failure is `o(n^{-D_raw})` by the choices of `D₁, C_sel`, since
`log n ≤ B⁴ log J_-`."
* `eventually_rpow_mul_exp_neg_le`: `x^a exp(-b x^ν) ≤ ε` for large `x`;
* `norm_prob`: `‖H^Λ_{s_J}‖ ≤ J^ν` outside probability `J^{-K}` on a cube of side `≤ J^A` (`M7aBlockNetsClaim`);
* `corr_bound_le`: the failure bound `exp(-4C_sel log J) + exp(-J_-^{0.00002})` of Lemma 14.16 is at most `J^{-K}` for
  `C_sel = (|K| + 1)/4`, `J = J_-^B` and `J_-` large;
* `measure_bad_le`, `union_numeric`: the union bound over the sites of the cube, and `(3n³ + 1)J^{-K} ≤ δn^{-D}` for
  `K = B³(D + 3) + 3`, `n ≤ J^{B³}`, `δJ³ ≥ 4`; `prob_final`: the two together over the sites of the cube `cube a₀ n`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix ENNReal NNReal

namespace QD.Lib.M9FullCore

/-- `x^a exp(-b x^ν) ≤ ε` for all large `x`, when `ν, b, ε > 0`. -/
lemma eventually_rpow_mul_exp_neg_le (a : ℝ) {ν b ε : ℝ} (hν : 0 < ν) (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, x ^ a * Real.exp (-(b * x ^ ν)) ≤ ε := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a / ν) b hb).comp (tendsto_rpow_atTop hν)
  filter_upwards [h.eventually (ge_mem_nhds hε), eventually_ge_atTop 0] with x hx hx0
  simp only [Function.comp_apply] at hx
  rwa [← Real.rpow_mul hx0, mul_div_cancel₀ a hν.ne', neg_mul] at hx

/-- `0 < s_J ≤ 1` for `J > 1`. -/
lemma timeOf_mem {J : ℝ} (hJ : 1 < J) : 0 < timeOf J ∧ timeOf J ≤ 1 := by
  have h1 : J ^ (-2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hJ (by norm_num)
  have h0 : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  unfold timeOf
  constructor <;> linarith

/-- The numerical core of `norm_prob`: `C N³ exp(CM - cM(J^ν/27)²) ≤ J^{-K}` once `J` is large, for `M ≥ 1`, `N ≤ J^A`. -/
lemma norm_numeric {C c ν : ℝ} (hC : 0 < C) (hc : 0 < c) (hν : 0 < ν) (A K : ℝ) :
    ∀ᶠ J : ℝ in atTop, ∀ (N : ℕ) (M : ℕ), 1 ≤ M → (N : ℝ) ≤ J ^ A →
      C * (N : ℝ) ^ 3 * Real.exp (C * M - c * M * (J ^ ν / 27) ^ 2) ≤ J ^ (-K) := by
  have hb : 0 < c / 729 := by positivity
  have h1 := eventually_rpow_mul_exp_neg_le (3 * A + K) (mul_pos two_pos hν) hb
    (by positivity : 0 < (C * Real.exp C)⁻¹)
  have h2 : ∀ᶠ J : ℝ in atTop, C ≤ c / 729 * J ^ (2 * ν) :=
    ((tendsto_rpow_atTop (mul_pos two_pos hν)).const_mul_atTop hb).eventually_ge_atTop C
  filter_upwards [h1, h2, eventually_ge_atTop 1] with J hJ1 hJ2 hJ N M hM hN
  have hJ0 : 0 < J := by linarith
  have hsq : (J ^ ν / 27) ^ 2 = J ^ (2 * ν) / 729 := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
    norm_num [mul_comm]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hexp : C * M - c * M * (J ^ ν / 27) ^ 2 ≤ C - c / 729 * J ^ (2 * ν) := by
    rw [hsq]
    nlinarith
  have hN3 : (N : ℝ) ^ 3 ≤ J ^ (3 * A) := by
    calc (N : ℝ) ^ 3 ≤ (J ^ A) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN 3
      _ = J ^ (3 * A) := by rw [mul_comm, Real.rpow_mul hJ0.le]; norm_num
  have hK : J ^ (3 * A) * Real.exp (C - c / 729 * J ^ (2 * ν)) ≤ J ^ (-K) * C⁻¹ := by
    have hJK : 0 < J ^ K := Real.rpow_pos_of_pos hJ0 K
    have hE : 0 < Real.exp C := Real.exp_pos C
    have e1 : Real.exp (C - c / 729 * J ^ (2 * ν)) = Real.exp C * Real.exp (-(c / 729 * J ^ (2 * ν))) := by
      rw [sub_eq_add_neg, Real.exp_add]
    have e2 : J ^ (3 * A) * Real.exp (-(c / 729 * J ^ (2 * ν))) ≤ (C * Real.exp C)⁻¹ * (J ^ K)⁻¹ := by
      rw [le_mul_inv_iff₀ hJK]
      calc J ^ (3 * A) * Real.exp (-(c / 729 * J ^ (2 * ν))) * J ^ K
          = J ^ (3 * A + K) * Real.exp (-(c / 729 * J ^ (2 * ν))) := by rw [Real.rpow_add hJ0]; ring
        _ ≤ _ := hJ1
    rw [e1, Real.rpow_neg hJ0.le K]
    calc J ^ (3 * A) * (Real.exp C * Real.exp (-(c / 729 * J ^ (2 * ν))))
        = Real.exp C * (J ^ (3 * A) * Real.exp (-(c / 729 * J ^ (2 * ν)))) := by ring
      _ ≤ Real.exp C * ((C * Real.exp C)⁻¹ * (J ^ K)⁻¹) := by gcongr
      _ = (J ^ K)⁻¹ * C⁻¹ := by field_simp
  calc C * (N : ℝ) ^ 3 * Real.exp (C * M - c * M * (J ^ ν / 27) ^ 2)
      ≤ C * J ^ (3 * A) * Real.exp (C - c / 729 * J ^ (2 * ν)) := by
        gcongr
    _ = C * (J ^ (3 * A) * Real.exp (C - c / 729 * J ^ (2 * ν))) := by ring
    _ ≤ C * (J ^ (-K) * C⁻¹) := by gcongr
    _ = J ^ (-K) := by field_simp

/-- `M7aBlockNetsClaim` with bounded degree: on a cube of side `N ≤ J^A`, `‖H^Λ_{s_J}‖ ≤ J^ν` outside probability `J^{-K}`,
at
every level, once `M` is large. -/
theorem norm_prob (hN : QD.M7aBlockNetsClaim.Stmt) {ν B : ℝ} (hν : 0 < ν) (hB : 1 ≤ B) (A K : ℝ) :
    ∀ᶠ M : ℕ in atTop, ∀ (j N : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ N → (N : ℝ) ≤ lengthJ M B j ^ A →
      ∀ cf : Cond, (∀ x j, 0 ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
        P {ω | ¬ matOpNorm (hermitianBM (walkMatrix cf Λ) W (timeOf (lengthJ M B j)).toNNReal ω :
            Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ≤ lengthJ M B j ^ ν} ≤ ENNReal.ofReal (lengthJ M B j ^ (-K)) := by
  obtain ⟨C, c, hC, hc, h⟩ := QD.Lib.InputNorm.norm_input hN
  filter_upwards [QD.Lib.LengthLarge.eventually_forall_lengthJ hB
    ((norm_numeric hC hc hν A K).and (eventually_gt_atTop 1)), eventually_ge_atTop 1]
    with M hM hM1 j N Λ hΛ hNJ cf hcf hdeg Ω mΩ P ℱ W hW
  obtain ⟨hnum, hJ1⟩ := hM j
  obtain ⟨hs0, hs1⟩ := timeOf_mem hJ1
  have hJ0 : 0 < lengthJ M B j := by linarith
  have hmain := h N Λ hΛ cf hcf hdeg M hM1 Ω mΩ P ℱ W hW (timeOf (lengthJ M B j)).toNNReal
    (Real.toNNReal_pos.2 hs0) (by rw [Real.coe_toNNReal _ hs0.le]; exact hs1) (lengthJ M B j ^ ν / 27)
    (by positivity)
  rw [show 27 * (lengthJ M B j ^ ν / 27) = lengthJ M B j ^ ν by ring] at hmain
  exact hmain.trans (ENNReal.ofReal_le_ofReal (hnum N M hM1 hNJ))

/-- The failure bound of Lemma 14.16 with `C_sel = (|K| + 1)/4` is at most `J^{-K}` at every level `j ≥ 1`, once `M` is
large. -/
lemma corr_bound_le {B : ℝ} (hB : 1 ≤ B) (K : ℝ) :
    ∀ᶠ M : ℕ in atTop, ∀ j : ℕ, 1 ≤ j →
      Real.exp (-4 * selTheta ((|K| + 1) / 4) (lengthJ M B j)) + Real.exp (-(lengthJ M B (j - 1) ^ (0.00002 : ℝ))) ≤
        lengthJ M B j ^ (-K) := by
  have hP := (eventually_ge_atTop (2 : ℝ)).and
    (eventually_rpow_mul_exp_neg_le (B * |K|) (by norm_num : (0 : ℝ) < 0.00002) one_pos (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [QD.Lib.LengthLarge.eventually_forall_lengthJ hB hP] with M hM j hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨hJm2, hJm⟩ := hM i
  obtain ⟨hJ2, -⟩ := hM (i + 1)
  have hJeq : lengthJ M B (i + 1) = lengthJ M B i ^ B := rfl
  set Jm := lengthJ M B i
  set J := lengthJ M B (i + 1)
  have hJ0 : 0 < J := by linarith
  have hJm0 : 0 < Jm := by linarith
  have hKK : J ^ (-|K|) ≤ J ^ (-K) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [le_abs_self K])
  have h1 : Real.exp (-4 * selTheta ((|K| + 1) / 4) J) ≤ J ^ (-K) / 2 := by
    have he : Real.exp (-4 * selTheta ((|K| + 1) / 4) J) = J ^ (-|K|) * (J ^ (1 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg hJ0.le, ← Real.rpow_add hJ0, Real.rpow_def_of_pos hJ0, selTheta]
      congr 1
      ring
    rw [he, Real.rpow_one]
    have hJi : J⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hJ0 (by norm_num)]; linarith
    have : 0 ≤ J ^ (-|K|) := Real.rpow_nonneg hJ0.le _
    nlinarith
  have h2 : Real.exp (-(Jm ^ (0.00002 : ℝ))) ≤ J ^ (-K) / 2 := by
    have hpos : 0 < Jm ^ (B * |K|) := Real.rpow_pos_of_pos hJm0 _
    have h3 : Real.exp (-(Jm ^ (0.00002 : ℝ))) ≤ 1 / 2 * (Jm ^ (B * |K|))⁻¹ := by
      rw [le_mul_inv_iff₀ hpos, mul_comm]
      simpa only [one_mul] using hJm
    have h4 : (Jm ^ (B * |K|))⁻¹ = J ^ (-|K|) := by
      rw [hJeq, ← Real.rpow_neg hJm0.le, ← Real.rpow_mul hJm0.le]
      ring_nf
    rw [h4] at h3
    linarith
  linarith

/-- The union bound over the sites of the cube: three failure events at each site and one more, each of probability at most
`a`. -/
lemma measure_bad_le {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Finset ι) (A₁ A₂ A₃ : ι → Set Ω)
    (B₀ bad : Set Ω) {a : ℝ} (ha : 0 ≤ a) (hsub : bad ⊆ (⋃ x ∈ X, (A₁ x ∪ A₂ x ∪ A₃ x)) ∪ B₀)
    (h₁ : ∀ x ∈ X, P (A₁ x) ≤ ENNReal.ofReal a) (h₂ : ∀ x ∈ X, P (A₂ x) ≤ ENNReal.ofReal a)
    (h₃ : ∀ x ∈ X, P (A₃ x) ≤ ENNReal.ofReal a) (h₀ : P B₀ ≤ ENNReal.ofReal a) :
    P bad ≤ ENNReal.ofReal ((3 * X.card + 1) * a) := by
  have hX3 : ∀ x ∈ X, P (A₁ x ∪ A₂ x ∪ A₃ x) ≤ ENNReal.ofReal (3 * a) := by
    intro x hx
    calc P (A₁ x ∪ A₂ x ∪ A₃ x) ≤ P (A₁ x) + P (A₂ x) + P (A₃ x) :=
          (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
      _ ≤ ENNReal.ofReal a + ENNReal.ofReal a + ENNReal.ofReal a := by
          gcongr
          exacts [h₁ x hx, h₂ x hx, h₃ x hx]
      _ = ENNReal.ofReal (3 * a) := by
          rw [← ENNReal.ofReal_add ha ha, ← ENNReal.ofReal_add (by positivity) ha]
          ring_nf
  calc P bad ≤ P (⋃ x ∈ X, (A₁ x ∪ A₂ x ∪ A₃ x)) + P B₀ := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ∑ x ∈ X, P (A₁ x ∪ A₂ x ∪ A₃ x) + P B₀ := by gcongr; exact measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ X, ENNReal.ofReal (3 * a) + ENNReal.ofReal a := by gcongr with x hx; exact hX3 x hx
    _ = ENNReal.ofReal ((3 * X.card + 1) * a) := by
        rw [Finset.sum_const, ← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_add (by positivity) ha, nsmul_eq_mul]
        ring_nf

/-- `(3n³ + 1)J^{-(B³(D+3)+3)} ≤ δn^{-D}` when `1 ≤ n ≤ J^{B³}`, `D ≥ 0` and `δJ³ ≥ 4`. -/
lemma union_numeric {J n D δ B : ℝ} (hJ : 1 ≤ J) (hn : 1 ≤ n) (hnJ : n ≤ J ^ (B ^ 3)) (hD : 0 ≤ D)
    (hδ : 4 ≤ δ * J ^ (3 : ℝ)) : (3 * n ^ 3 + 1) * J ^ (-(B ^ 3 * (D + 3) + 3)) ≤ δ * n ^ (-D) := by
  have hJ0 : 0 < J := by linarith
  have hn0 : 0 < n := by linarith
  have h1 : n ^ (3 + D) ≤ J ^ (B ^ 3 * (D + 3)) := by
    calc n ^ (3 + D) ≤ (J ^ (B ^ 3)) ^ (3 + D) := Real.rpow_le_rpow hn0.le hnJ (by linarith)
      _ = J ^ (B ^ 3 * (D + 3)) := by rw [← Real.rpow_mul hJ0.le]; ring_nf
  have h2 : n ^ 3 = n ^ (3 + D) * n ^ (-D) := by
    rw [← Real.rpow_add hn0, add_neg_cancel_right]
    norm_num
  have h3 : J ^ (-(B ^ 3 * (D + 3) + 3)) = (J ^ (B ^ 3 * (D + 3)))⁻¹ * (J ^ (3 : ℝ))⁻¹ := by
    rw [neg_add, Real.rpow_add hJ0, Real.rpow_neg hJ0.le, Real.rpow_neg hJ0.le]
  have hY : 0 < J ^ (B ^ 3 * (D + 3)) := Real.rpow_pos_of_pos hJ0 _
  have hZ : 0 < J ^ (3 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hw : 0 ≤ n ^ (-D) := Real.rpow_nonneg hn0.le _
  have hX : 0 ≤ n ^ (3 + D) := Real.rpow_nonneg hn0.le _
  have hn3 : 1 ≤ n ^ 3 := one_le_pow₀ hn
  have hXY : n ^ (3 + D) * (J ^ (B ^ 3 * (D + 3)))⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ hY, one_mul]; exact h1
  have hZδ : 4 * (J ^ (3 : ℝ))⁻¹ ≤ δ := by
    rw [mul_inv_le_iff₀ hZ]; linarith
  rw [h3]
  calc (3 * n ^ 3 + 1) * ((J ^ (B ^ 3 * (D + 3)))⁻¹ * (J ^ (3 : ℝ))⁻¹)
      ≤ (4 * n ^ 3) * ((J ^ (B ^ 3 * (D + 3)))⁻¹ * (J ^ (3 : ℝ))⁻¹) := by gcongr; linarith
    _ = 4 * (J ^ (3 : ℝ))⁻¹ * n ^ (-D) * (n ^ (3 + D) * (J ^ (B ^ 3 * (D + 3)))⁻¹) := by rw [h2]; ring
    _ ≤ 4 * (J ^ (3 : ℝ))⁻¹ * n ^ (-D) * 1 := by gcongr
    _ ≤ δ * n ^ (-D) := by rw [mul_one]; gcongr

/-- The probability bound of Lemma 14.20: three failure events at each site of the cube `cube a₀ n` and one more, each of
probability at most `J^{-(B³(D+3)+3)}`, fail together with probability at most `δn^{-D}`. -/
lemma prob_final {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {a₀ : Fin 3 → ℤ} {n : ℕ} {J D δ B : ℝ}
    (A₁ A₂ A₃ : (Fin 3 → ℤ) → Set Ω) (B₀ bad : Set Ω)
    (hsub : bad ⊆ (⋃ x ∈ cube a₀ n, (A₁ x ∪ A₂ x ∪ A₃ x)) ∪ B₀)
    (h₁ : ∀ x ∈ cube a₀ n, P (A₁ x) ≤ ENNReal.ofReal (J ^ (-(B ^ 3 * (D + 3) + 3))))
    (h₂ : ∀ x ∈ cube a₀ n, P (A₂ x) ≤ ENNReal.ofReal (J ^ (-(B ^ 3 * (D + 3) + 3))))
    (h₃ : ∀ x ∈ cube a₀ n, P (A₃ x) ≤ ENNReal.ofReal (J ^ (-(B ^ 3 * (D + 3) + 3))))
    (h₀ : P B₀ ≤ ENNReal.ofReal (J ^ (-(B ^ 3 * (D + 3) + 3))))
    (hJ : 1 ≤ J) (hn : 1 ≤ n) (hnJ : (n : ℝ) ≤ J ^ (B ^ 3)) (hD : 0 ≤ D) (hδ : 4 ≤ δ * J ^ (3 : ℝ)) :
    P bad ≤ ENNReal.ofReal (δ * (n : ℝ) ^ (-D)) := by
  have hJ0 : 0 < J := by linarith
  refine (measure_bad_le P (cube a₀ n) A₁ A₂ A₃ B₀ bad (Real.rpow_nonneg hJ0.le _) hsub h₁ h₂ h₃ h₀).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [QD.Lib.PersistShared.card_cube ⟨a₀, rfl⟩, Nat.cast_pow]
  exact union_numeric hJ (by exact_mod_cast hn) hnJ hD hδ

end QD.Lib.M9FullCore
