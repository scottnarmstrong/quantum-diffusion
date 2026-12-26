module

public import QD.Defs.M8.Count
public import QD.Proofs.M8Jacobian.Rational
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Lemma 13.12: counting the choices

§13.7: the dyadic intervals, the projections, and "the logarithm of the total factor from the
density, multiplicity, projections, intervals, sets and lists is `o(Θ)`".
-/

public section

open Filter Topology
open scoped Matrix

namespace QD.M8Jacobian

/-- The conditions on `Θ` used by the union bound. -/
lemma eventually_large (Ccut : ℝ) : ∀ᶠ Θ : ℝ in atTop,
    17 ≤ Θ ∧ 3 * Ccut + 2 ≤ Θ ∧ 4 ≤ Θ ^ (0.07 : ℝ) ∧ 65 * Real.log Θ ≤ Θ ^ (0.07 : ℝ) := by
  have h07 : (0 : ℝ) < 0.07 := by norm_num
  filter_upwards [eventually_ge_atTop (17 : ℝ), eventually_ge_atTop (3 * Ccut + 2),
    (tendsto_rpow_atTop h07).eventually_ge_atTop 4,
    (isLittleO_log_rpow_atTop h07).def (show (0 : ℝ) < 1 / 65 by norm_num)] with Θ h1 h2 h3 h4
  refine ⟨h1, h2, h3, ?_⟩
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h4
  linarith

/-- The logarithm of the number of choices is at most `Θ`. -/
lemma union_count {Θ : ℝ} (h17 : 17 ≤ Θ) (h4 : 4 ≤ Θ ^ (0.07 : ℝ)) (hlog : 65 * Real.log Θ ≤ Θ ^ (0.07 : ℝ))
    {p Nmax : ℕ} (hp : (p : ℝ) ≤ Θ ^ (0.003 : ℝ)) (hN : (Nmax : ℝ) ≤ 4 * Θ ^ (0.93 : ℝ))
    (a : ℕ → ℝ) (ha : ∀ N ∈ Finset.Icc 1 Nmax, a N ≤ Θ ^ (4 * p + 15 * N)) :
    ∑ N ∈ Finset.Icc 1 Nmax, a N ≤ Real.exp Θ := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have h0 : (0 : ℝ) < Θ := by linarith
  have h93 : (1 : ℝ) ≤ Θ ^ (0.93 : ℝ) := Real.one_le_rpow h1 (by norm_num)
  have hNΘ : (Nmax : ℝ) ≤ Θ := by
    refine hN.trans ((mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq ?_)
    rw [← Real.rpow_add h0]
    norm_num
  have hsum : ∑ N ∈ Finset.Icc 1 Nmax, a N ≤ Θ ^ (1 + (4 * p + 15 * Nmax)) := by
    refine (Finset.sum_le_card_nsmul _ _ (Θ ^ (4 * p + 15 * Nmax)) fun N hNm => (ha N hNm).trans ?_).trans ?_
    · have := (Finset.mem_Icc.1 hNm).2
      exact pow_le_pow_right₀ h1 (by omega)
    · rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, pow_add _ 1, pow_one]
      exact mul_le_mul_of_nonneg_right hNΘ (by positivity)
  refine hsum.trans ?_
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos h0, Real.exp_le_exp]
  have hp' : (p : ℝ) ≤ Θ ^ (0.93 : ℝ) := hp.trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
  have hE : ((1 + (4 * p + 15 * Nmax) : ℕ) : ℝ) ≤ 65 * Θ ^ (0.93 : ℝ) := by
    push_cast
    linarith
  have hl : 0 ≤ Real.log Θ := Real.log_nonneg h1
  calc Real.log Θ * ((1 + (4 * p + 15 * Nmax) : ℕ) : ℝ) ≤ Real.log Θ * (65 * Θ ^ (0.93 : ℝ)) :=
        mul_le_mul_of_nonneg_left hE hl
    _ = (65 * Real.log Θ) * Θ ^ (0.93 : ℝ) := by ring
    _ ≤ Θ ^ (0.07 : ℝ) * Θ ^ (0.93 : ℝ) := mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = Θ := by
        rw [← Real.rpow_add h0]
        norm_num

/-- `|Λ'| M ≤ Θ⁴`. -/
lemma card_orbitals_le {Θ : ℝ} (h1 : 1 ≤ Θ) (corner ε : Fin 3 → ℤ) (Λ : Finset (Fin 3 → ℤ)) {M : ℕ}
    (hM : (M : ℝ) ≤ Θ ^ (0.001 : ℝ)) :
    (Fintype.card {q : Λ × Fin M // q.1.1 ∈ M8.countCube corner ε Θ} : ℝ) ≤ Θ ^ 4 := by
  have h0 : (0 : ℝ) < Θ := by linarith
  have hside : (M8.countCubeSide Θ : ℝ) ≤ Θ ^ (1.05 : ℝ) := by
    rw [M8.countCubeSide, Nat.cast_mul]
    rcases Nat.eq_zero_or_pos (M8.cellSide Θ) with h | h
    · rw [h, Nat.cast_zero, zero_mul]
      positivity
    have hk : (0 : ℝ) < (M8.cellSide Θ : ℝ) := by exact_mod_cast h
    refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hk.le).trans_eq ?_
    field_simp
  have hcube : (M8.countCube corner ε Θ).card ≤ M8.countCubeSide Θ ^ 3 := by
    refine Finset.card_image_le.trans_eq ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ, Fintype.card_fin]
  have hcard : Fintype.card {q : Λ × Fin M // q.1.1 ∈ M8.countCube corner ε Θ} ≤
      (M8.countCube corner ε Θ).card * M := by
    have := Fintype.card_le_of_injective
      (fun q : {q : Λ × Fin M // q.1.1 ∈ M8.countCube corner ε Θ} =>
        ((⟨q.1.1.1, q.2⟩, q.1.2) : M8.countCube corner ε Θ × Fin M))
      (fun a b hab => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
        exact Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext_iff.1 h1 :)) h2))
    rwa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at this
  have h3 : (Fintype.card {q : Λ × Fin M // q.1.1 ∈ M8.countCube corner ε Θ} : ℝ) ≤
      (Θ ^ (1.05 : ℝ)) ^ 3 * Θ ^ (0.001 : ℝ) := by
    refine (Nat.cast_le.2 (hcard.trans (Nat.mul_le_mul_right M hcube))).trans ?_
    push_cast
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hside 3) hM (Nat.cast_nonneg _) (by positivity)
  refine h3.trans ?_
  rw [← Real.rpow_natCast (Θ ^ (1.05 : ℝ)), ← Real.rpow_mul h0.le, ← Real.rpow_add h0, ← Real.rpow_natCast Θ 4]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

lemma cornerSubcube_subset {Θ : ℝ} (h1 : 1 ≤ Θ) (corner ε : Fin 3 → ℤ) :
    M8.cornerSubcube corner ε Θ ⊆ M8.countCube corner ε Θ := by
  have hle : M8.cellSide Θ * ⌊Θ ^ (0.90 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊ ≤ M8.countCubeSide Θ := by
    refine Nat.mul_le_mul_left _ (Nat.floor_le_floor ?_)
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)) (Nat.cast_nonneg _)
  refine Finset.image_subset_image fun t ht => ?_
  rw [Fintype.mem_piFinset] at ht ⊢
  exact fun i => Finset.range_mono hle (ht i)

/-- The dyadic interval of a value in `[c, c⁻¹]` with `c = e^{-C Θ}`. -/
lemma exists_dyadic {C Θ v : ℝ} (hC : 0 ≤ C * Θ) (h1 : Real.exp (-(C * Θ)) ≤ v)
    (h2 : v ≤ (Real.exp (-(C * Θ)))⁻¹) :
    ∃ j < ⌈3 * C * Θ⌉₊ + 1, Real.exp (-(C * Θ)) * 2 ^ j ≤ v ∧ v ≤ 2 * (Real.exp (-(C * Θ)) * 2 ^ j) := by
  set c := Real.exp (-(C * Θ)) with hc
  have hc0 : 0 < c := Real.exp_pos _
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ((one_le_div hc0).2 h1) (one_lt_two : (1 : ℝ) < 2)
  rw [le_div_iff₀ hc0] at hn1
  rw [div_lt_iff₀ hc0, pow_succ] at hn2
  refine ⟨n, ?_, by linarith, by linarith⟩
  have h3 : (2 : ℝ) ^ n ≤ Real.exp (2 * (C * Θ)) := by
    have h4 : (2 : ℝ) ^ n * c ≤ c⁻¹ := hn1.trans h2
    rw [← le_div_iff₀ hc0] at h4
    refine h4.trans_eq ?_
    rw [hc, ← Real.exp_neg, ← Real.exp_sub]
    ring_nf
  have h5 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow, Real.log_exp] at h5
  have h6 : (n : ℝ) ≤ 3 * C * Θ := by
    have := mul_le_mul_of_nonneg_left (show (0.69 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
      (Nat.cast_nonneg (α := ℝ) n)
    linarith
  exact Nat.lt_succ_of_le (by exact_mod_cast h6.trans (Nat.le_ceil _))

/-- One of the `2^N` choices of real or imaginary parts of the rows keeps the determinant up to `2^{-N}`. -/
lemma exists_part_det {N : ℕ} (J : Matrix (Fin N) (Fin N) ℂ) :
    ∃ σ : Fin N → Bool, ‖J.det‖ ≤ 2 ^ N * |(Matrix.of fun i k => part (σ i) (J i k)).det| := by
  set g : Fin N → Bool → Fin N → ℂ := fun i b k => (if b then Complex.I else 1) * (part b (J i k) : ℂ) with hg
  have hJ : J = fun i => ∑ b, g i b := by
    funext i k
    rw [Finset.sum_apply, Fintype.sum_bool]
    simp only [hg, part, ite_true, Bool.false_eq_true, ite_false, Complex.imCLM_apply, Complex.reCLM_apply, one_mul]
    rw [add_comm, mul_comm, Complex.re_add_im]
  have hexp : J.det = ∑ σ : Fin N → Bool, Matrix.det fun i => g i (σ i) := by
    conv_lhs => rw [hJ]
    exact (Matrix.detRowAlternating (R := ℂ) (n := Fin N)).toMultilinearMap.map_sum g
  have hterm : ∀ σ : Fin N → Bool,
      ‖Matrix.det fun i => g i (σ i)‖ = |(Matrix.of fun i k => part (σ i) (J i k)).det| := by
    intro σ
    have h1 : (Matrix.det fun i => g i (σ i)) = (∏ i, if σ i then Complex.I else 1) *
        (Matrix.det (Complex.ofRealHom.mapMatrix (Matrix.of fun i k => part (σ i) (J i k)))) :=
      Matrix.det_mul_column (fun i => if σ i then Complex.I else 1)
        (Complex.ofRealHom.mapMatrix (Matrix.of fun i k => part (σ i) (J i k)))
    have h2 : ‖∏ i, if σ i then Complex.I else 1‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun i _ => by split_ifs <;> simp
    rw [h1, norm_mul, h2, one_mul, ← RingHom.map_det, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
  have hle : ‖J.det‖ ≤ ∑ σ : Fin N → Bool, |(Matrix.of fun i k => part (σ i) (J i k)).det| := by
    rw [hexp]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun σ _ => hterm σ)
  have hcard : ∑ _σ : Fin N → Bool, ‖J.det‖ / 2 ^ N = ‖J.det‖ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)]
  obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (hcard.trans_le hle)
  exact ⟨σ, (div_le_iff₀' (by positivity)).1 hσ⟩

end QD.M8Jacobian
