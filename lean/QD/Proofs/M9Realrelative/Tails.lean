module

public import QD.Lib.Approx
public import QD.Lib.LocalityInverse
public import QD.Lib.PolyInverse
public import QD.Lib.Schur
public import QD.Lib.MatrixBasics
public import QD.Lib.Walk
public import QD.Defs.M1.Transforms
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma 14.22, Step 1: the deterministic tails of `𝒞`

The block tails of the resolvents make `X` banded up to a small error; the inverse in the
transfer is then approximated by a polynomial of degree `O(log n)` in the banded matrix, so the entries of `𝒞 = Tᵗ𝓕T` beyond the
distance `J^{1+γ₄}` are negligible.
-/

@[expose] public section

open Matrix Filter QD.Lib.Approx
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M9Realrelative

/-- For large `J` the range `2J + (2k+1)(r+1) + r` of the approximation, `k = O(log J)`, `r = J^{1+γ/4}`, is at most
`J^{1+γ}`. -/
lemma eventually_range_le {γ : ℝ} (hγ : 0 < γ) (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ J : ℝ in atTop, 2 * J + (2 * (K * Real.log J + 2) + 1) * (J ^ (1 + γ / 4) + 1) + J ^ (1 + γ / 4) ≤
      J ^ (1 + γ) := by
  have h1 : ∀ᶠ J : ℝ in atTop, Real.log J ≤ J ^ (γ / 2) := by
    have h := (isLittleO_log_rpow_atTop (half_pos hγ)).bound one_pos
    filter_upwards [h, eventually_ge_atTop 1] with J hJ h1
    rwa [Real.norm_of_nonneg (Real.log_nonneg h1), one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hJ
  have h2 : ∀ᶠ J : ℝ in atTop, 4 * K + 13 + 2 ≤ J ^ (γ / 4) :=
    (tendsto_rpow_atTop (by linarith : 0 < γ / 4)).eventually_ge_atTop _
  filter_upwards [h1, h2, eventually_ge_atTop 1] with J hlog hbig hJ
  have hJ0 : 0 < J := by linarith
  set r := J ^ (1 + γ / 4) with hr
  have hJr : J ≤ r := by
    have h := Real.rpow_le_rpow_of_exponent_le hJ (show (1 : ℝ) ≤ 1 + γ / 4 by linarith)
    rwa [Real.rpow_one] at h
  have hr1 : 1 ≤ r := hJ.trans hJr
  have hg : 1 ≤ J ^ (γ / 2) := Real.one_le_rpow hJ (by linarith)
  have e : J ^ (1 + γ) = r * J ^ (γ / 2) * J ^ (γ / 4) := by
    rw [hr, ← Real.rpow_add hJ0, ← Real.rpow_add hJ0]
    congr 1
    ring
  have hlog0 : 0 ≤ Real.log J := Real.log_nonneg hJ
  have h3 : (2 * (K * Real.log J + 2) + 1) * (r + 1) ≤ (4 * K + 10) * (r * J ^ (γ / 2)) := by
    have h4 : 2 * (K * Real.log J + 2) + 1 ≤ (2 * K + 5) * J ^ (γ / 2) := by
      have h5 : K * Real.log J ≤ K * J ^ (γ / 2) := mul_le_mul_of_nonneg_left hlog hK
      nlinarith
    have h6 : r + 1 ≤ 2 * r := by linarith
    refine (mul_le_mul h4 h6 (by linarith) (by positivity)).trans_eq ?_
    ring
  have h7 : 2 * J + r ≤ 3 * (r * J ^ (γ / 2)) := by
    have h8 : r ≤ r * J ^ (γ / 2) := le_mul_of_one_le_right (by linarith) hg
    linarith
  rw [e]
  have h9 : (4 * K + 13) * (r * J ^ (γ / 2)) ≤ r * J ^ (γ / 2) * J ^ (γ / 4) := by
    rw [mul_comm (r * J ^ (γ / 2))]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) (by linarith))
  linarith

variable {Λ : Finset (Fin 3 → ℤ)}

/-- **The tails of `𝒞`.** A transform of range `J`, a transfer with bounded factors and a two-resolvent matrix with entries at
most `n^{-300}` beyond `J^{1+γ/4}` give entries of `𝒞 = Tᵗ𝓕T` at most `n^{-101}` beyond `J^{1+γ}`. -/
lemma exists_comparison_tail {γ : ℝ} (hγ : 0 < γ) (B C : ℝ) (hC : 0 ≤ C) :
    ∃ J₀ : ℝ, ∀ J : ℝ, J₀ ≤ J → ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ), J ≤ n → (n : ℝ) ≤ J ^ B → Λ.card = n ^ 3 →
      ∀ S : Matrix Λ Λ ℝ, ‖cplx S‖ ≤ 1 → Rng id 1 (cplx S) → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      ∀ T X : Matrix Λ Λ ℂ, ‖T‖ ≤ C → Rng id J T → ‖(τ : ℂ) • X‖ ≤ C → IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))) →
        ‖(1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹‖ ≤ C →
        (∀ x y : Λ, J ^ (1 + γ / 4) < (supDist x.1 y.1 : ℝ) → ‖X x y‖ ≤ (n : ℝ) ^ (-300 : ℝ)) →
        ∀ x y : Λ, J ^ (1 + γ) < (supDist x.1 y.1 : ℝ) →
          ‖comparisonC T (transfer S τ X) x y‖ ≤ (n : ℝ) ^ (-101 : ℝ) := by
  set C₁ : ℝ := 2 + 3 * C with hC₁
  obtain ⟨β₀, c, C', ε₀, -, hc, hC', hε₀, hpoly⟩ :=
    QD.Lib.PolyInverse.exists_polyInverse_approx C₁ (by positivity)
  set K : ℝ := 300 / c * max B 0 with hK
  have hK0 : 0 ≤ K := mul_nonneg (div_nonneg (by norm_num) hc.le) (le_max_right _ _)
  set L : ℝ := C ^ 2 * (3 * C' * C + (C + 1)) with hL
  have hL0 : 0 ≤ L := by positivity
  have hev : ∀ᶠ J : ℝ in atTop,
      2 * J + (2 * (K * Real.log J + 2) + 1) * (J ^ (1 + γ / 4) + 1) + J ^ (1 + γ / 4) ≤ J ^ (1 + γ) ∧
        L ≤ J ∧ 2 ≤ J ∧ 2 / ε₀ ≤ J ∧ 3 * C' ≤ J := by
    filter_upwards [eventually_range_le hγ K hK0, eventually_ge_atTop L, eventually_ge_atTop 2,
      eventually_ge_atTop (2 / ε₀), eventually_ge_atTop (3 * C')] with J h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 hev
  refine ⟨J₀, fun J hJ Λ n hJn hnB hcard S hSn hSr τ hτ0 hτ1 T X hT hTr hX hu hV htail x y hxy => ?_⟩
  obtain ⟨hR, hLJ, hJ2, hεJ, hCJ⟩ := hJ₀ J hJ
  have hJ0 : 0 < J := by linarith
  have hn2 : (2 : ℝ) ≤ n := hJ2.trans hJn
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  set r : ℝ := J ^ (1 + γ / 4) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hJ0.le _
  -- powers of `n`
  have hpow : ∀ a b : ℝ, a ≤ b → (n : ℝ) ^ a ≤ (n : ℝ) ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hn1 h
  set δ : ℝ := (n : ℝ) ^ (-297 : ℝ) with hδ
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg hn0.le _
  have hnpow : ∀ a : ℝ, a ≤ -1 → (n : ℝ) ^ a ≤ (n : ℝ)⁻¹ := fun a h => by
    rw [← Real.rpow_neg_one]
    exact hpow _ _ h
  -- the band approximation of `X`
  set Xb : Matrix Λ Λ ℂ := Matrix.of fun x y => if (supDist x.1 y.1 : ℝ) ≤ r then X x y else 0 with hXb
  have hXbr : Rng id r Xb := fun i j h => by
    by_contra hc'
    exact h (ite_eq_right hc')
  have hXe : ‖X - Xb‖ ≤ δ := by
    have hent : ∀ i j, ‖(X - Xb) i j‖ ≤ (n : ℝ) ^ (-300 : ℝ) := fun i j => by
      rw [Matrix.sub_apply, hXb, of_apply]
      split_ifs with h
      · rw [sub_self, norm_zero]
        exact Real.rpow_nonneg hn0.le _
      · rw [sub_zero]
        exact htail i j (not_le.1 h)
    have hsum : ∑ _j : Λ, (n : ℝ) ^ (-300 : ℝ) = δ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcard, nsmul_eq_mul, hδ, Nat.cast_pow,
        ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_add hn0]
      norm_num
    exact QD.Lib.Schur.norm_le_of_row_col_sum _ hδ0 (fun i => (Finset.sum_le_sum fun j _ => hent i j).trans hsum.le)
      fun j => (Finset.sum_le_sum fun i _ => hent i j).trans hsum.le
  have hL1 : ‖(1 : Matrix Λ Λ ℂ) - cplx S‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := by
      rw [Matrix.cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    linarith
  set A := 1 + (τ : ℂ) • (X * (1 - cplx S)) with hA
  set Ab := 1 + (τ : ℂ) • (Xb * (1 - cplx S)) with hAb
  have hτn : ‖(τ : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hτ0]
  have hAe : ‖A - Ab‖ ≤ 2 * δ := by
    have e : A - Ab = (τ : ℂ) • ((X - Xb) * (1 - cplx S)) := by
      rw [hA, hAb, Matrix.sub_mul, smul_sub]
      abel
    rw [e, norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hτn).trans ((norm_mul_le _ _).trans ?_)
    rw [mul_comm 2]
    exact mul_le_mul hXe hL1 (norm_nonneg _) hδ0
  have hAn : ‖A‖ + ‖A⁻¹‖ ≤ C₁ := by
    have h1 : ‖A‖ ≤ 1 + C * 2 := by
      rw [hA, ← Matrix.smul_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_mul_le _ _).trans (mul_le_mul hX hL1 (norm_nonneg _) hC)))
      rw [Matrix.cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    rw [hC₁]
    linarith
  have hAbr : Rng id (r + 1) Ab := by
    refine (Rng.one (by linarith)).add (Rng.smul _ (hXbr.mul ((Rng.one zero_le_one).add hSr.neg |>.mono le_rfl) le_rfl)
      |>.mono le_rfl)
  -- the polynomial approximation of the inverse
  set k : ℕ := ⌈300 / c * Real.log n⌉₊ + 1 with hk
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hkK : (k : ℝ) ≤ K * Real.log J + 2 := by
    have h1 : (⌈300 / c * Real.log n⌉₊ : ℝ) < 300 / c * Real.log n + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (div_nonneg (by norm_num) hc.le) hlogn0)
    have h2 : Real.log n ≤ max B 0 * Real.log J := by
      have h3 := Real.log_le_log hn0 hnB
      rw [Real.log_rpow hJ0] at h3
      exact h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg (by linarith)))
    have h4 := mul_le_mul_of_nonneg_left h2 (div_nonneg (by norm_num : (0 : ℝ) ≤ 300) hc.le)
    rw [hk, Nat.cast_add, Nat.cast_one, hK, mul_assoc]
    linarith
  have hexp : Real.exp (-(c * k)) ≤ (n : ℝ) ^ (-300 : ℝ) := by
    rw [Real.rpow_def_of_pos hn0]
    refine Real.exp_le_exp.2 ?_
    have h1 : 300 / c * Real.log n ≤ k := by
      rw [hk, Nat.cast_add, Nat.cast_one]
      exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    have e : c * (300 / c * Real.log n) = 300 * Real.log n := by
      field_simp
    linarith
  have h2δ : 2 * δ ≤ ε₀ := by
    have h1 : δ ≤ (n : ℝ)⁻¹ := hnpow _ (by norm_num)
    have h2 : (n : ℝ)⁻¹ ≤ ε₀ / 2 := by
      have h3 : 2 / ε₀ ≤ n := hεJ.trans hJn
      rw [inv_le_comm₀ hn0 (by positivity), inv_div]
      exact h3
    linarith
  have hAbu := hpoly (2 * δ) (by positivity) h2δ k (by omega) (r + 1) (by linarith) Λ 1 (QD.Lib.Locality.toOrb Λ A)
    (QD.Lib.Locality.toOrb Λ Ab) (hu.map (QD.Lib.Locality.toOrb Λ)) (by
      rw [QD.Lib.Locality.toOrb_inv, matOpNorm, matOpNorm, ← Matrix.cstar_norm_def, ← Matrix.cstar_norm_def,
        QD.Lib.Locality.norm_toOrb, QD.Lib.Locality.norm_toOrb]
      exact hAn) (QD.Lib.Locality.orbHasRange_toOrb hAbr) (by
      rw [← map_sub, matOpNorm, ← Matrix.cstar_norm_def, QD.Lib.Locality.norm_toOrb]
      exact hAe)
  rw [QD.Lib.Locality.toOrb_polyInverse, QD.Lib.Locality.toOrb_inv] at hAbu
  obtain ⟨herr, hrng⟩ := hAbu
  set V := polyInverse (β₀ : ℂ) k Ab with hVdef
  have hVr : Rng id ((2 * k + 1) * (r + 1)) V := QD.Lib.Locality.rng_of_orbHasRange_toOrb hrng
  have hVe : ‖A⁻¹ - V‖ ≤ 3 * C' * δ := by
    rw [← map_sub, matOpNorm, ← Matrix.cstar_norm_def, QD.Lib.Locality.norm_toOrb] at herr
    refine herr.trans ?_
    have h1 : Real.exp (-(c * k)) ≤ δ := hexp.trans (hpow _ _ (by norm_num))
    have h2 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (2 * δ)) h1) hC'.le
    linarith
  have h3δ : 3 * C' * δ ≤ 1 := by
    have h1 : δ ≤ (n : ℝ)⁻¹ := hnpow _ (by norm_num)
    have h2 : 3 * C' ≤ n := hCJ.trans hJn
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rwa [← div_eq_mul_inv, div_le_one hn0]
  have hVn : ‖V‖ ≤ C + 1 := by
    have h1 : ‖V‖ ≤ ‖A⁻¹‖ + ‖A⁻¹ - V‖ := norm_le_norm_add_norm_sub _ _
    linarith
  -- the approximation of the transfer and of `𝒞`
  set Fb := 1 - V * ((τ : ℂ) • Xb) with hFb
  set F := transfer S τ X with hF
  have hFe : ‖F - Fb‖ ≤ (3 * C' * C + (C + 1)) * δ := by
    have e : F - Fb = -((A⁻¹ - V) * ((τ : ℂ) • X)) - V * ((τ : ℂ) • (X - Xb)) := by
      rw [hF, hFb, transfer, ← hA, smul_sub, Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, add_mul]
    refine add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_)
    · refine (mul_le_mul hVe hX (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
    · refine mul_le_mul hVn ?_ (norm_nonneg _) (by positivity)
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hτn).trans hXe
  set Cb := Tᵀ * Fb * T with hCb
  have hCe : ‖comparisonC T F - Cb‖ ≤ (n : ℝ) ^ (-101 : ℝ) := by
    have e : comparisonC T F - Cb = Tᵀ * (F - Fb) * T := by
      rw [comparisonC, hCb, Matrix.mul_sub Tᵀ F Fb, Matrix.sub_mul]
    have hTt : ‖Tᵀ‖ ≤ C := (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans hT
    have h1 : ‖Tᵀ * (F - Fb) * T‖ ≤ C * ((3 * C' * C + (C + 1)) * δ) * C := by
      refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hTt hFe (norm_nonneg _) hC)) hT
        (norm_nonneg _) (by positivity))
    rw [e]
    refine h1.trans ?_
    have h2 : C * ((3 * C' * C + (C + 1)) * δ) * C = L * δ := by
      rw [hL]
      ring
    have h3 : L ≤ (n : ℝ) ^ (196 : ℝ) := by
      refine (hLJ.trans hJn).trans ?_
      have h4 := hpow 1 196 (by norm_num)
      rwa [Real.rpow_one] at h4
    have h5 : (n : ℝ) ^ (196 : ℝ) * δ = (n : ℝ) ^ (-101 : ℝ) := by
      rw [hδ, ← Real.rpow_add hn0]
      norm_num
    rw [h2, ← h5]
    exact mul_le_mul_of_nonneg_right h3 hδ0
  -- the range of the approximation
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  set w : ℝ := (2 * k + 1) * (r + 1) + r with hw
  have hw0 : 0 ≤ w := by positivity
  have hFr : Rng id w Fb := by
    have h1 : Rng id w (V * ((τ : ℂ) • Xb)) := hVr.mul (hXbr.smul _) le_rfl
    rw [hFb, sub_eq_add_neg]
    exact (Rng.one hw0).add h1.neg
  have hCr : Rng id (J + w + J) Cb := (hTr.transpose.mul hFr le_rfl).mul hTr le_rfl
  have hzero : Cb x y = 0 := by
    by_contra h
    have h1 : (supDist x.1 y.1 : ℝ) ≤ J + w + J := hCr x y h
    have h2 : J + w + J ≤ J ^ (1 + γ) := by
      refine le_trans ?_ hR
      have h3 : (2 * (k : ℝ) + 1) * (r + 1) ≤ (2 * (K * Real.log J + 2) + 1) * (r + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      rw [hw]
      linarith
    linarith
  have h := (QD.Lib.Walk.norm_entry_le_norm (comparisonC T F - Cb) x y).trans hCe
  rwa [Matrix.sub_apply, hzero, sub_zero] at h

end QD.M9Realrelative
