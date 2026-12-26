module

public import QD.Proofs.M9Symmetric.Reference
public import QD.Proofs.M9Symmetric.Phase
public import QD.Lib.SlopeMultipliers
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The local tests (proof of Lemma 14.14)

The parameters for large `J`, the multipliers and supports of the local tests, the phase sum, and the estimate of
`⟨f', Y f'⟩` from the local bounds of the tests.
-/

@[expose] public section

open scoped Matrix

open Filter MeasureTheory

namespace QD.M9Symmetric

open Finset QD.Lib.AltSlopes

variable {J : ℝ} {a₀ : Fin 3 → ℤ} {n : ℕ} {P : (i : Fin 3) → Finpartition (Finset.Icc (a₀ i + 1) (a₀ i + n))}

/-! ### Large lengths -/

lemma eventually_sym (κ₁ κ₂ : ℝ) : ∀ᶠ J : ℝ in atTop,
    1 ≤ J ∧ 3 ≤ Real.log J ∧ Real.log J ^ (24 : ℝ) ≤ J ^ (0.04 : ℝ) ∧
      Real.log (Real.log J) ≤ Real.log J ^ (0.06 : ℝ) ∧ 4 ≤ J ^ (0.01 : ℝ) ∧ κ₁ ≤ Real.log J ^ (0.94 : ℝ) ∧
      κ₂ ≤ Real.log J := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (24 : ℝ) (s := 0.04) (by norm_num)).bound one_pos
  have h2 := Real.tendsto_log_atTop.eventually ((isLittleO_log_rpow_atTop (r := 0.06) (by norm_num)).bound one_pos)
  have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.01)).eventually_ge_atTop 4
  have h4 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.94)).comp Real.tendsto_log_atTop).eventually_ge_atTop κ₁
  filter_upwards [h1, h2, h3, h4, eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 3,
    Real.tendsto_log_atTop.eventually_ge_atTop κ₂] with J a1 a2 a3 a4 a5 a6 a7
  have hl : 0 ≤ Real.log J := by linarith
  refine ⟨a5, a6, ?_, ?_, a3, a4, a7⟩
  · rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hl _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at a1
    exact a1
  · rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hl _)] at a2
    exact (Real.le_norm_self _).trans a2

/-- The powers of `q = (log J)^{12}`. -/
lemma q_facts {q r : ℝ} (hlog : 3 ≤ Real.log J) (hlog24 : Real.log J ^ (24 : ℝ) ≤ J ^ (0.04 : ℝ))
    (hq : q = Real.log J ^ (12 : ℝ)) (hr : r = q ^ (1 / 3 : ℝ)) :
    1 < q ∧ 1 ≤ r ∧ r ^ 3 = q ∧ q ^ 2 ≤ J ^ (0.04 : ℝ) ∧ q ^ (2 / 3 : ℝ) = r ^ 2 ∧
      q ^ (-(2 / 3 : ℝ)) = (r ^ 2)⁻¹ ∧ q ^ (-(1 / 3 : ℝ)) = r⁻¹ ∧ Real.log J ≤ r ∧
      r⁻¹ ≤ Real.log J ^ (-(0.47 : ℝ)) := by
  have hlog0 : 0 < Real.log J := by linarith
  have hq1 : 1 < q := hq ▸ Real.one_lt_rpow (by linarith) (by norm_num)
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hr1 : 1 ≤ r := hr ▸ Real.one_le_rpow hq1.le (by norm_num)
  have hr3 : r ^ 3 = q := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hr2 : q ^ (2 / 3 : ℝ) = r ^ 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hrlog : r = Real.log J ^ (4 : ℝ) := by
    rw [hr, hq, ← Real.rpow_mul hlog0.le]
    norm_num
  refine ⟨hq1, hr1, hr3, ?_, hr2, ?_, ?_, ?_, ?_⟩
  · have e : q ^ 2 = Real.log J ^ (24 : ℝ) := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hlog0.le]
      norm_num
    rw [e]
    exact hlog24
  · rw [Real.rpow_neg hq0.le, hr2]
  · rw [Real.rpow_neg hq0.le, hr]
  · have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ Real.log J by linarith)
      (show (1 : ℝ) ≤ 4 by norm_num)
    rwa [Real.rpow_one, ← hrlog] at h
  · rw [hrlog, ← Real.rpow_neg hlog0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

/-- `ρ`, the size of the middle band. -/
lemma rho_facts {cstar q ρ : ℝ} (hcs : 0 < cstar) (hlog : 3 ≤ Real.log J)
    (hloglog : Real.log (Real.log J) ≤ Real.log J ^ (0.06 : ℝ)) (hκ1 : 7200 / cstar ≤ Real.log J ^ (0.94 : ℝ))
    (hq : q = Real.log J ^ (12 : ℝ)) (hq1 : 1 < q) (hρ : ρ = √(150 / cstar * (Real.log q / Real.log J))) :
    0 < ρ ∧ ρ ≤ 1 / 2 ∧ ρ ^ 2 = 150 / cstar * (Real.log q / Real.log J) ∧
      ρ ≤ √(1800 / cstar) * Real.log J ^ (-(0.47 : ℝ)) := by
  have hlog0 : 0 < Real.log J := by linarith
  have hlq : Real.log q = 12 * Real.log (Real.log J) := by rw [hq, Real.log_rpow hlog0]
  have hlq0 : 0 < Real.log q := Real.log_pos hq1
  have hρ0 : 0 < ρ := hρ ▸ Real.sqrt_pos.2 (mul_pos (div_pos (by norm_num) hcs) (div_pos hlq0 hlog0))
  have hρ2 : ρ ^ 2 = 150 / cstar * (Real.log q / Real.log J) := by
    rw [hρ, Real.sq_sqrt (mul_nonneg (div_nonneg (by norm_num) hcs.le) (div_nonneg hlq0.le hlog0.le))]
  have hρb : ρ ^ 2 ≤ 1800 / cstar * Real.log J ^ (-(0.94 : ℝ)) := by
    have h1 : Real.log (Real.log J) / Real.log J ≤ Real.log J ^ (-(0.94 : ℝ)) := by
      have e : Real.log J ^ (-(0.94 : ℝ)) = Real.log J ^ (0.06 : ℝ) / Real.log J := by
        rw [show (-(0.94 : ℝ)) = 0.06 - 1 by norm_num, Real.rpow_sub hlog0, Real.rpow_one]
      rw [e]
      exact div_le_div_of_nonneg_right hloglog hlog0.le
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1800 / cstar from div_nonneg (by norm_num) hcs.le)
    refine le_trans (le_of_eq ?_) h2
    rw [hρ2, hlq]
    ring
  refine ⟨hρ0, ?_, hρ2, ?_⟩
  · refine (sq_le_sq₀ hρ0.le (by norm_num)).1 (hρb.trans ?_)
    rw [Real.rpow_neg hlog0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hlog0 _)]
    have h := (div_le_iff₀ hcs).1 hκ1
    rw [div_le_iff₀ hcs]
    linarith
  · have h1 : (Real.log J ^ (-(0.47 : ℝ))) ^ 2 = Real.log J ^ (-(0.94 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0.le]
      norm_num
    refine (sq_le_sq₀ hρ0.le (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hlog0.le _))).1 ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg (by norm_num) hcs.le), h1]
    exact hρb

/-! ### The multipliers and the supports -/

lemma mult_const_le {q r A L M B : ℝ} (hJ1 : 1 ≤ J) (hr1 : 1 ≤ r) (hr3 : r ^ 3 = q)
    (hq2 : q ^ 2 ≤ J ^ (0.04 : ℝ)) (hA1 : J ^ (1.02 : ℝ) ≤ A) (hA0 : 0 < A) (hB : 0 ≤ B)
    (hMle : M ≤ 2 * B ^ 3 * (r ^ 4 / A ^ 2)) (_hL : L = L) : M * (4 * J) ^ 2 ≤ 32 * B ^ 3 / r ^ 2 := by
  have hJ0 : (0 : ℝ) < J := zero_lt_one.trans_le hJ1
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have h3 : r ^ 4 / A ^ 2 * J ^ 2 ≤ (r ^ 2)⁻¹ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hA0 2), ← div_eq_inv_mul, le_div_iff₀ (pow_pos hr0 2)]
    have h4 : r ^ 4 * J ^ 2 * r ^ 2 = q ^ 2 * J ^ 2 := by
      rw [← hr3]
      ring
    have h5 : J ^ (0.04 : ℝ) * J ^ 2 = (J ^ (1.02 : ℝ)) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add hJ0, ← Real.rpow_natCast (J ^ (1.02 : ℝ)), ← Real.rpow_mul hJ0.le]
      norm_num
    rw [h4]
    refine (mul_le_mul_of_nonneg_right hq2 (sq_nonneg _)).trans (h5.le.trans ?_)
    exact pow_le_pow_left₀ (Real.rpow_nonneg hJ0.le _) hA1 2
  have h6 := mul_le_mul_of_nonneg_right hMle (show 0 ≤ (4 * J) ^ 2 from sq_nonneg _)
  refine h6.trans ?_
  have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 32 * B ^ 3 from mul_nonneg (by norm_num) (pow_nonneg hB _))
  refine (le_of_eq ?_).trans (h7.trans_eq (by rw [div_eq_mul_inv]))
  ring

/-- The multipliers are at most the cutoffs and vary little between neighbouring boxes. -/
lemma mult_bounds {ι : Type*} [Fintype ι] {A C q r Kκ B : ℝ} {κ : ℝ → ℝ} {ψ : ι → (Fin 3 → ℤ) → ℝ}
    {cen : ι → Fin 3 → ℝ} (hfam : IsSquareCutoffFamily (cube a₀ n) A C ψ cen) (hκ : IsMollifierKernel κ)
    (hKκ : Kκ = ∫ s, |deriv κ s|) (hB : B = |C| + 30 * Kκ + 1) (hP : IsAuxSidePartitions J a₀ n P) (hJ1 : 1 ≤ J)
    (hA1 : J ^ (1.02 : ℝ) ≤ A) (hA0 : 0 < A) (hq0 : 0 < q) (hr1 : 1 ≤ r) (hr3 : r ^ 3 = q)
    (hr2 : q ^ (2 / 3 : ℝ) = r ^ 2) (hq2 : q ^ 2 ≤ J ^ (0.04 : ℝ)) (u : ι → Fin 3 → ℝ) (θ : ι → ℝ)
    (xQ : (Fin 3 → Finset ℤ) → Fin 3 → ℤ)
    (hxQ : ∀ I ∈ auxBoxes P, xQ I ∈ productBox I ∧ xQ I ∈ cube a₀ n) :
    (∀ i x, slopeMultiplier (smoothedTriangle κ A q) (ψ i) (u i) (θ i) x ^ 2 ≤ ψ i x ^ 2) ∧
      ∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P, ∀ x : cube a₀ n, x.1 ∈ productBox I' →
        ∑ i, (slopeMultiplier (smoothedTriangle κ A q) (ψ i) (u i) (θ i) x.1 -
          slopeMultiplier (smoothedTriangle κ A q) (ψ i) (u i) (θ i) (xQ I)) ^ 2 ≤
          32 * B ^ 3 / r ^ 2 * (1 + (onorm (boff P I I') : ℝ)) ^ 2 := by
  have hJ0 : (0 : ℝ) < J := zero_lt_one.trans_le hJ1
  have hKκ0 : 0 ≤ Kκ := by
    rw [hKκ]
    exact integral_nonneg fun _ => abs_nonneg _
  have hB0 : 0 ≤ B := by
    have := abs_nonneg C
    linarith
  obtain ⟨φ, hφdef⟩ : ∃ φ, φ = smoothedTriangle κ A q := ⟨_, rfl⟩
  obtain ⟨-, -, hφ1, hφL⟩ := wave_facts hκ hA0 hq0
  rw [← hφdef] at hφ1 hφL ⊢
  rw [hr2, ← hKκ] at hφL
  obtain ⟨L, hL⟩ : ∃ L, L = 10 * r ^ 2 / A * Kκ := ⟨_, rfl⟩
  rw [← hL] at hφL
  have hL0 : 0 ≤ L := hL ▸ mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hA0.le) hKκ0
  constructor
  · intro i x
    unfold slopeMultiplier
    split_ifs
    · exact le_rfl
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (hφ1 _))
  intro I hI I' hI' x hx
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (⌊C⌋₊ : ℝ) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ Nat.cast_nonneg _
  have hmB : m ≤ B := by
    have h3 : m ≤ |C| := by
      rw [hm]
      exact (Nat.cast_le.2 (Nat.floor_mono (le_abs_self C))).trans (Nat.floor_le (abs_nonneg _))
    linarith
  have hqJ : q ≤ J ^ (0.02 : ℝ) := by
    have e : (J ^ (0.02 : ℝ)) ^ 2 = J ^ (0.04 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
      norm_num
    exact (sq_le_sq₀ hq0.le (Real.rpow_nonneg hJ0.le _)).1 (e ▸ hq2)
  have hqA : r ^ 3 ≤ A := by
    rw [hr3]
    exact hqJ.trans ((Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)).trans hA1)
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * m * (|C| / A + 3 * L) ^ 2 := ⟨_, rfl⟩
  obtain ⟨hM0, hMle, -, -⟩ := mult_le_of hA0 hr1 hqA hKκ0 hB hL hm0 hmB hM rfl
  have hMν := mult_const_le hJ1 hr1 hr3 hq2 hA1 hA0 hB0 hMle (rfl : L = L)
  set k := onorm (boff P I I') with hk
  have hd : (supDist (xQ I) x.1 : ℝ) ≤ (k + 1) * (2 * J + 2) :=
    supDist_le_offset hP hJ0.le hI hI' (hxQ I hI).1 hx k fun i =>
      le_sup (f := fun i => (boff P I I' i).natAbs) (mem_univ i)
  have hd' : (supDist (xQ I) x.1 : ℝ) ≤ (1 + k) * (4 * J) := by
    rw [add_comm (1 : ℝ)]
    exact hd.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h3 := mult_sum hfam hφ1 hL0 hφL hA0 u θ ⟨xQ I, (hxQ I hI).2⟩ x
  rw [← hm, ← hM] at h3
  have e : ∑ i, (slopeMultiplier φ (ψ i) (u i) (θ i) x.1 - slopeMultiplier φ (ψ i) (u i) (θ i) (xQ I)) ^ 2 =
      ∑ i, (slopeMultiplier φ (ψ i) (u i) (θ i) (xQ I) - slopeMultiplier φ (ψ i) (u i) (θ i) x.1) ^ 2 :=
    sum_congr rfl fun i _ => by ring
  rw [e]
  refine h3.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hd' 2) hM0).trans ?_)
  rw [mul_pow, mul_left_comm, mul_comm (32 * B ^ 3 / r ^ 2)]
  exact mul_le_mul_of_nonneg_left hMν (sq_nonneg _)

/-- A function supported where a cutoff is nonzero is supported in a box of radius `J^{1.05}`. -/
lemma supported_of_cutoff {ι : Type*} [Fintype ι] {A C : ℝ} {ψ : ι → (Fin 3 → ℤ) → ℝ} {cen : ι → Fin 3 → ℝ}
    (hfam : IsSquareCutoffFamily (cube a₀ n) A C ψ cen) (hJ0 : 0 < J) (hJ4 : 4 ≤ J ^ (0.01 : ℝ)) (hA0 : 0 < A)
    (hA2 : A ≤ J ^ (1.04 : ℝ)) (i : ι) (g : cube a₀ n → ℝ) (hg : ∀ x : cube a₀ n, g x ≠ 0 → ψ i x.1 ≠ 0) :
    IsSupportedInBox (J ^ (1.05 : ℝ)) g := by
  by_cases hex : ∃ x : cube a₀ n, g x ≠ 0
  swap
  · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hex⟩
  obtain ⟨x₀, hx₀⟩ := hex
  refine ⟨x₀.1, fun x hx => ?_⟩
  have h3 : (supDist x₀.1 x.1 : ℝ) ≤ 4 * A := by
    obtain ⟨j, -, hj⟩ := exists_mem_eq_sup (univ : Finset (Fin 3)) univ_nonempty
      (fun j => (x₀.1 j - x.1 j).natAbs)
    have h4 := abs_coord_le hfam (hg x₀ hx₀) j
    have h5 := abs_coord_le hfam (hg x hx) j
    have h6 := abs_sub_le (x₀.1 j : ℝ) (cen i j) (x.1 j : ℝ)
    rw [abs_sub_comm (cen i j)] at h6
    rw [supDist, hj, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
    linarith
  refine h3.trans ?_
  have e : J ^ (1.05 : ℝ) = J ^ (0.01 : ℝ) * J ^ (1.04 : ℝ) := by
    rw [← Real.rpow_add hJ0]
    norm_num
  rw [e]
  exact mul_le_mul hJ4 hA2 hA0.le (Real.rpow_nonneg hJ0.le _)

/-! ### The tests of (14.24) -/

/-- The two bounds of Lemma 14.15 in the form used below. -/
lemma slope_terms {ι : Type*} [Fintype ι] {dec : ∀ I I' k, Decidable (IsBoxOffset P I I' k)} {wt fi : ι → cube a₀ n → ℝ}
    {s : ι → (Fin 3 → ℤ) → ℝ} {v f' : cube a₀ n → ℝ} {xQ : (Fin 3 → Finset ℤ) → Fin 3 → ℤ} {Cs q r σ : ℝ}
    {tt : ι → (Fin 3 → Finset ℤ) → ℝ} (htt : ∀ i I, tt i I = s i (xQ I))
    (hq : q ^ (-(2 / 3 : ℝ)) = (r ^ 2)⁻¹) (hσ : σ ^ 2 = |Cs| / r ^ 2)
    (h1 : J ^ 2 * ∑ i, ∑ x : cube a₀ n, ∑ k, (edgeGrad (wt i) x k - s i x.1 * edgeGrad v x k) ^ 2 +
      ∑ i, ∑ I ∈ auxBoxes P, ∑ x : cube a₀ n,
        (cellResidual (productBox I) (fi i) (smean (productBox I) (wt i)) x -
          s i (xQ I) * cellResidual (productBox I) f' (smean (productBox I) v) x) ^ 2 ≤ Cs * q ^ (-(2 / 3 : ℝ)))
    (h2 : ∀ kk : Fin 3 → ℤ, ∑ i, ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P with IsBoxOffset P I I' kk,
      J ^ 3 * (smean (productBox I') (wt i) - smean (productBox I) (wt i) -
        s i (xQ I) * (smean (Λ := cube a₀ n) (productBox I') v - smean (productBox I) v)) ^ 2 ≤
      Cs * (1 + ((univ.sup fun i => (kk i).natAbs : ℕ) : ℝ)) ^ 4 * q ^ (-(2 / 3 : ℝ))) :
    (J ^ 2 * ∑ i, ∑ x : cube a₀ n, ∑ k, (edgeGrad (wt i) x k - s i x.1 * edgeGrad v x k) ^ 2 ≤ σ ^ 2) ∧
    (∑ i, ∑ I ∈ auxBoxes P, ‖WithLp.toLp 2 (cellResidual (productBox I) (fi i) (smean (productBox I) (wt i))) -
        tt i I • WithLp.toLp 2 (cellResidual (productBox I) f' (smean (productBox I) v))‖ ^ 2 ≤ |Cs| / r ^ 2) ∧
    ∀ k, ∑ i, ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P with boff P I I' = k,
        J ^ 3 * (smean (productBox I') (wt i) - smean (productBox I) (wt i) -
          tt i I * (smean (Λ := cube a₀ n) (productBox I') v - smean (productBox I) v)) ^ 2 ≤
        |Cs| / r ^ 2 * (1 + (onorm k : ℝ)) ^ 4 := by
  rw [hq] at h1
  have hCsr : Cs * (r ^ 2)⁻¹ ≤ |Cs| / r ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.2 (sq_nonneg _))
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [hσ]
    refine le_trans (le_add_of_nonneg_right ?_) (h1.trans hCsr)
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  · have e1 : ∀ i I, ‖WithLp.toLp 2 (cellResidual (productBox I) (fi i) (smean (productBox I) (wt i))) -
          tt i I • WithLp.toLp 2 (cellResidual (productBox I) f' (smean (productBox I) v))‖ ^ 2 =
        ∑ x : cube a₀ n, (cellResidual (productBox I) (fi i) (smean (productBox I) (wt i)) x -
          s i (xQ I) * cellResidual (productBox I) f' (smean (productBox I) v) x) ^ 2 := by
      intro i I
      rw [← WithLp.toLp_smul, ← WithLp.toLp_sub, norm_sq_toLp, htt]
      rfl
    simp only [e1]
    refine le_trans (le_add_of_nonneg_left ?_) (h1.trans hCsr)
    exact mul_nonneg (sq_nonneg _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  · have h3 := h2 k
    rw [hq] at h3
    have h4 : Cs * (1 + (onorm k : ℝ)) ^ 4 * (r ^ 2)⁻¹ ≤ |Cs| / r ^ 2 * (1 + (onorm k : ℝ)) ^ 4 := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hCsr (by positivity)
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun I hI => ?_)) (h3.trans h4)
    refine sum_congr (filter_congr fun I' hI' => (isBoxOffset_iff hI hI' k).symm) fun I' _ => ?_
    rw [htt]

/-! ### The phases -/

/-- With every phase at least as good as its average, the weight lost by `∑ᵢ tᵢ²` is small. -/
lemma phase_sum {α ι : Type*} [Fintype ι] {B : Finset α} {T W : α → α → ℝ} {ψs ts : ι → α → ℝ} {r Tb Wb : ℝ}
    (hr : 0 < r)
    (h : ∀ i, (1 - r⁻¹ / 5) * ∑ p ∈ B ×ˢ B, ψs i p.1 ^ 2 * (|T p.1 p.2| + |W p.1 p.2|) ≤
      ∑ p ∈ B ×ˢ B, ts i p.1 ^ 2 * (|T p.1 p.2| + |W p.1 p.2|))
    (h1 : ∀ I ∈ B, ∑ i, ψs i I ^ 2 = 1) (hT : ∑ I ∈ B, ∑ I' ∈ B, |T I I'| ≤ Tb)
    (hW : ∑ I ∈ B, ∑ I' ∈ B, |W I I'| ≤ Wb) :
    (∑ I ∈ B, ∑ I' ∈ B, (1 - ∑ i, ts i I ^ 2) * |T I I'|) +
      (∑ I ∈ B, ∑ I' ∈ B, (1 - ∑ i, ts i I ^ 2) * |W I I'|) ≤ (Tb + Wb) / r := by
  obtain ⟨Sp, hSp⟩ : ∃ Sp : α × α → ℝ, Sp = fun p => |T p.1 p.2| + |W p.1 p.2| := ⟨_, rfl⟩
  have hSp' : ∀ p : α × α, |T p.1 p.2| + |W p.1 p.2| = Sp p := fun p => by rw [hSp]
  simp only [hSp'] at h
  have h3 := sum_le_sum fun i (_ : i ∈ univ) => h i
  rw [← mul_sum, sum_comm] at h3
  have h3' : ∑ i, ∑ p ∈ B ×ˢ B, ts i p.1 ^ 2 * Sp p = ∑ p ∈ B ×ˢ B, ∑ i, ts i p.1 ^ 2 * Sp p := sum_comm
  rw [h3'] at h3
  have h4 : ∑ p ∈ B ×ˢ B, ∑ i, ψs i p.1 ^ 2 * Sp p = ∑ p ∈ B ×ˢ B, Sp p := by
    refine sum_congr rfl fun p hp => ?_
    rw [← sum_mul, h1 _ (mem_product.1 hp).1, one_mul]
  simp only [← sum_mul] at h3 h4
  rw [h4] at h3
  have h6 : ∑ p ∈ B ×ˢ B, (1 - ∑ i, ts i p.1 ^ 2) * Sp p ≤ r⁻¹ / 5 * ∑ p ∈ B ×ˢ B, Sp p := by
    simp only [sub_mul, one_mul, sum_sub_distrib]
    linarith
  have h7 : ∑ p ∈ B ×ˢ B, Sp p ≤ Tb + Wb := by
    rw [sum_product, hSp]
    simp only [sum_add_distrib]
    exact add_le_add hT hW
  have h8 : ∑ p ∈ B ×ˢ B, (1 - ∑ i, ts i p.1 ^ 2) * Sp p =
      (∑ I ∈ B, ∑ I' ∈ B, (1 - ∑ i, ts i I ^ 2) * |T I I'|) +
        ∑ I ∈ B, ∑ I' ∈ B, (1 - ∑ i, ts i I ^ 2) * |W I I'| := by
    rw [sum_product, hSp]
    simp only [mul_add, sum_add_distrib]
  rw [← h8]
  refine h6.trans ?_
  have h9 : 0 ≤ Tb + Wb := (add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)).trans (add_le_add hT hW)
  refine (mul_le_mul_of_nonneg_left h7 (div_nonneg (inv_nonneg.2 hr.le) (by norm_num))).trans ?_
  have h10 := mul_nonneg (inv_nonneg.2 hr.le) h9
  rw [div_eq_inv_mul (Tb + Wb)]
  linarith

/-! ### The estimate of `⟨f', Y f'⟩` -/

/-- The block term of `f` with the box means of `v`. -/
noncomputable def fterm (Y : Matrix (cube a₀ n) (cube a₀ n) ℝ) (f v : cube a₀ n → ℝ) (I I' : Fin 3 → Finset ℤ) : ℝ :=
  cellTerm Y f (productBox I) (productBox I') (smean (productBox I) v) (smean (productBox I') v)

/-- The block pairing of `𝒫` with `w`. -/
noncomputable def mterm (Pm : Matrix (cube a₀ n) (cube a₀ n) ℝ) (w : cube a₀ n → ℝ) (I I' : Fin 3 → Finset ℤ) : ℝ :=
  inner ℝ (WithLp.toLp 2 (restr (Λ := cube a₀ n) (productBox I) w))
    (blk Pm (productBox I) (productBox I') (WithLp.toLp 2 (restr (productBox I') w)))

/-- A sum of block terms against its approximation by multiples of the block terms of `f'`. -/
lemma abs_sum_le_of_approx {α : Type*} {B : Finset α} {T Ti : α → α → ℝ} {s : α → ℝ} {a b : ℝ}
    (hs : ∀ I ∈ B, s I ≤ 1) (ha : |∑ I ∈ B, ∑ I' ∈ B, Ti I I'| ≤ a)
    (hb : ∑ I ∈ B, ∑ I' ∈ B, |Ti I I' - s I * T I I'| ≤ b) :
    |∑ I ∈ B, ∑ I' ∈ B, T I I'| ≤ a + b + ∑ I ∈ B, ∑ I' ∈ B, (1 - s I) * |T I I'| := by
  have h4 : ∑ I ∈ B, ∑ I' ∈ B, T I I' = (∑ I ∈ B, ∑ I' ∈ B, Ti I I') -
      (∑ I ∈ B, ∑ I' ∈ B, (Ti I I' - s I * T I I')) + ∑ I ∈ B, ∑ I' ∈ B, (1 - s I) * T I I' := by
    simp only [sum_sub_distrib, sub_mul, one_mul]
    ring
  have h5 : |∑ I ∈ B, ∑ I' ∈ B, (Ti I I' - s I * T I I')| ≤ b :=
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun I _ => abs_sum_le_sum_abs _ _)).trans hb
  have h6 : |∑ I ∈ B, ∑ I' ∈ B, (1 - s I) * T I I'| ≤ ∑ I ∈ B, ∑ I' ∈ B, (1 - s I) * |T I I'| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun I hI => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun I' _ => le_of_eq ?_))
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hs I hI))]
  rw [h4]
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ha h5)) h6)

lemma mass_arith {Cp B r X : ℝ} (hCp : 0 ≤ Cp) (hB : 0 ≤ B) (hr1 : 1 ≤ r) (hX0 : 0 ≤ X) (hX : X ≤ 2) :
    64 * Cp * (r⁻¹ * X + (r⁻¹⁻¹ + 1) * (32 * B ^ 3 / r ^ 2 * X)) ≤ 64 * Cp * (2 + 128 * B ^ 3) / r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  obtain ⟨ν, hν⟩ : ∃ ν, ν = 32 * B ^ 3 / r ^ 2 := ⟨_, rfl⟩
  have hν0 : 0 ≤ ν := hν ▸ div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hB _)) (sq_nonneg _)
  rw [← hν, inv_inv, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hCp)
  have h5 := mul_le_mul_of_nonneg_left hX (inv_nonneg.2 hr0.le)
  have h6 := mul_le_mul (show r + 1 ≤ 2 * r by linarith) (mul_le_mul_of_nonneg_left hX hν0)
    (mul_nonneg hν0 hX0) (by linarith : (0 : ℝ) ≤ 2 * r)
  have e : r⁻¹ * 2 + 2 * r * (ν * 2) = (2 + 128 * B ^ 3) / r := by
    rw [hν]
    field_simp
    ring
  linarith

lemma err_arith {Cd X Cs B R r : ℝ} (hCd : 0 ≤ Cd) (hB : 0 ≤ B) (hR : 0 ≤ R) (hr1 : 1 ≤ r) :
    224 * Cd * (r⁻¹ * X + (r⁻¹⁻¹ + 1) * (64 * (|Cs| / r ^ 2) + 2 * (32 * B ^ 3 / r ^ 2) * R)) ≤
      224 * Cd * (X + 128 * |Cs| + 128 * B ^ 3 * R) / r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  rw [inv_inv, mul_div_assoc (224 * Cd)]
  refine mul_le_mul_of_nonneg_left ?_ (show (0 : ℝ) ≤ 224 * Cd from mul_nonneg (by norm_num) hCd)
  have h3 : 64 * (|Cs| / r ^ 2) + 2 * (32 * B ^ 3 / r ^ 2) * R = (64 * |Cs| + 64 * B ^ 3 * R) / r ^ 2 := by
    ring
  have h4 : (r + 1) * ((64 * |Cs| + 64 * B ^ 3 * R) / r ^ 2) ≤ (128 * |Cs| + 128 * B ^ 3 * R) / r := by
    have h5 : 0 ≤ (64 * |Cs| + 64 * B ^ 3 * R) / r ^ 2 :=
      div_nonneg (add_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hB _)) hR)) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_right (show r + 1 ≤ 2 * r by linarith) h5).trans_eq ?_
    field_simp
    ring
  have e : (X + 128 * |Cs| + 128 * B ^ 3 * R) / r = r⁻¹ * X + (128 * |Cs| + 128 * B ^ 3 * R) / r := by
    ring
  rw [h3, e]
  exact add_le_add le_rfl h4

/-- The local bounds of the tests, summed: `⟨f', Y f'⟩` is at most `e` up to the errors. -/
lemma core_bound (hcells : QD.M2Cells.Stmt) (hP : IsAuxSidePartitions J a₀ n P) (hJ1 : 1 ≤ J)
    {c : Cond} (hc0 : ∀ x j, 0 ≤ c x j) (hc2 : ∀ x j, c x j ≤ 1 / 2) {Pm U Y : Matrix (cube a₀ n) (cube a₀ n) ℝ}
    {Cd Cp Cs B R D r ρ σ e : ℝ} (hCd : 0 ≤ Cd) (hCp : 0 ≤ Cp) (hB : 0 ≤ B) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hr1 : 1 ≤ r) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hρσ : ρ + σ ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hYt : Yᵀ = Y)
    (hY1 : Y *ᵥ (fun _ => 1) = 0)
    (hYb : ∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P, ‖blk Y (productBox I) (productBox I')‖ ≤ Cd * owt (boff P I I'))
    (hPb : ∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P, ‖blk Pm (productBox I) (productBox I')‖ ≤ Cp * owt (boff P I I'))
    (hUle : ∀ g w : cube a₀ n → ℝ, g ⬝ᵥ (U *ᵥ g) ≤ (g - w) ⬝ᵥ (Pm *ᵥ (g - w)) + J ^ 2 * edgeForm c w)
    {w w' w₀ v f' : cube a₀ n → ℝ} (hvw : v = w - w₀) (hW2 : ∑ x, w' x ^ 2 ≤ 2)
    (hobj : w' ⬝ᵥ (Pm *ᵥ w') + J ^ 2 * edgeForm c w = 1) (hWw : J ^ 2 * edgeForm c w ≤ 1)
    (hg0 : J ^ 2 * gradSq w₀ ≤ ρ ^ 2)
    (hres0 : ∑ I ∈ auxBoxes P, ‖WithLp.toLp 2 (cellResidual (productBox I) f' (smean (productBox I) v))‖ ^ 2 ≤ R)
    (hmean0 : ∀ k, ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P with boff P I I' = k,
        J ^ 3 * (smean (Λ := cube a₀ n) (productBox I') v - smean (productBox I) v) ^ 2 ≤
          D * (1 + (onorm k : ℝ)) ^ 4)
    {ι : Type*} [Fintype ι] {wt fi : ι → cube a₀ n → ℝ} {t : ι → (Fin 3 → ℤ) → ℝ}
    {tt : ι → (Fin 3 → Finset ℤ) → ℝ} (htx : ∀ x : cube a₀ n, ∑ i, t i x.1 ^ 2 ≤ 1) (htt : ∀ I ∈ auxBoxes P, ∑ i, tt i I ^ 2 ≤ 1)
    (hmult : ∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P, ∀ x : cube a₀ n, x.1 ∈ productBox I' →
      ∑ i, (t i x.1 - tt i I) ^ 2 ≤ 32 * B ^ 3 / r ^ 2 * (1 + (onorm (boff P I I') : ℝ)) ^ 2)
    (hmultc : ∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P,
      ∑ i, (tt i I' - tt i I) ^ 2 ≤ 32 * B ^ 3 / r ^ 2 * (1 + (onorm (boff P I I') : ℝ)) ^ 2)
    (hfi : ∀ i, fi i - wt i = (fun x : cube a₀ n => t i x.1) * w')
    (hgrad : J ^ 2 * ∑ i, ∑ x : cube a₀ n, ∑ k, (edgeGrad (wt i) x k - t i x.1 * edgeGrad v x k) ^ 2 ≤ σ ^ 2)
    (hres : ∑ i, ∑ I ∈ auxBoxes P,
        ‖WithLp.toLp 2 (cellResidual (productBox I) (fi i) (smean (productBox I) (wt i))) -
          tt i I • WithLp.toLp 2 (cellResidual (productBox I) f' (smean (productBox I) v))‖ ^ 2 ≤ |Cs| / r ^ 2)
    (hmean : ∀ k, ∑ i, ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P with boff P I I' = k,
        J ^ 3 * (smean (productBox I') (wt i) - smean (productBox I) (wt i) -
          tt i I * (smean (Λ := cube a₀ n) (productBox I') v - smean (productBox I) v)) ^ 2 ≤
        |Cs| / r ^ 2 * (1 + (onorm k : ℝ)) ^ 4)
    (hloc : ∀ i, |fi i ⬝ᵥ (Y *ᵥ fi i)| ≤ e * (fi i ⬝ᵥ (U *ᵥ fi i)))
    (hphase : (∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P, (1 - ∑ i, tt i I ^ 2) * |fterm Y f' v I I'|) +
      (∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P, (1 - ∑ i, tt i I ^ 2) * |mterm Pm w' I I'|) ≤
        (224 * Cd * (R + 64 * D) + 128 * Cp) / r) :
    |f' ⬝ᵥ (Y *ᵥ f')| ≤ e + 3 * (ρ + σ) + 64 * Cp * (2 + 128 * B ^ 3) / r +
      224 * Cd * (R + 64 * D + 128 * |Cs| + 128 * B ^ 3 * R) / r + (224 * Cd * (R + 64 * D) + 128 * Cp) / r := by
  have hJ0 : (0 : ℝ) < J := zero_lt_one.trans_le hJ1
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hν0 : 0 ≤ 32 * B ^ 3 / r ^ 2 := div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hB _)) (sq_nonneg _)
  have hexpf : f' ⬝ᵥ (Y *ᵥ f') = ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P, fterm Y f' v I I' :=
    expansion hcells hP hJ0 Y hYt hY1 (fun I => smean (productBox I) v) f'
  have hexpi : ∀ i, fi i ⬝ᵥ (Y *ᵥ fi i) = ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P, fterm Y (fi i) (wt i) I I' :=
    fun i => expansion hcells hP hJ0 Y hYt hY1 (fun I => smean (productBox I) (wt i)) (fi i)
  have herrY : ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P,
      |(∑ i, fterm Y (fi i) (wt i) I I') - (∑ i, tt i I ^ 2) * fterm Y f' v I I'| ≤
      224 * Cd * (R + 64 * D + 128 * |Cs| + 128 * B ^ 3 * R) / r :=
    (sum_cellTerm_err_le (Z := Y) (f := f') (u := fun I => smean (productBox I) v) (fi := fi)
      (ui := fun i I => smean (productBox I) (wt i)) (t := tt) (lam := r⁻¹) (E := |Cs| / r ^ 2)
      (ν := 32 * B ^ 3 / r ^ 2) hP hJ1 hD hR hCd (inv_pos.2 hr0) (div_nonneg (abs_nonneg _) (sq_nonneg _)) hν0
      hYb hres0 hmean0 htt hmultc hres hmean).trans (err_arith hCd hB hR hr1)
  have hmass := sum_mass_le (lam := r⁻¹) (ν := 32 * B ^ 3 / r ^ 2) hP hCp (inv_pos.2 hr0) hν0 hPb w'
    (fun i x => t i x.1) tt htt hmult
  have hgradE := sum_edgeForm_le hc0 hc2 w w₀ v hvw wt t htx hJ0.le hρ hσ hρσ hWw hg0 hgrad
  have henergy : ∀ i, fi i ⬝ᵥ (U *ᵥ fi i) ≤
      ((fun x : cube a₀ n => t i x.1) * w') ⬝ᵥ (Pm *ᵥ ((fun x : cube a₀ n => t i x.1) * w')) +
        J ^ 2 * edgeForm c (wt i) := fun i => by
    rw [← hfi]
    exact hUle (fi i) (wt i)
  have hsumU : ∑ i, fi i ⬝ᵥ (U *ᵥ fi i) ≤ 1 +
      (∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P, (1 - ∑ i, tt i I ^ 2) * |mterm Pm w' I I'|) +
      64 * Cp * (2 + 128 * B ^ 3) / r + 3 * (ρ + σ) := by
    have h3 := sum_le_sum fun i (_ : i ∈ univ) => henergy i
    rw [sum_add_distrib, ← mul_sum] at h3
    have h4 := mass_arith hCp hB hr1 (sum_nonneg fun x _ => sq_nonneg (w' x)) hW2
    have h5 : ∑ i, ((fun x : cube a₀ n => t i x.1) * w') ⬝ᵥ (Pm *ᵥ ((fun x : cube a₀ n => t i x.1) * w')) ≤
        w' ⬝ᵥ (Pm *ᵥ w') +
        (∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P, (1 - ∑ i, tt i I ^ 2) * |mterm Pm w' I I'|) +
        64 * Cp * (r⁻¹ * ∑ x, w' x ^ 2 + (r⁻¹⁻¹ + 1) * (32 * B ^ 3 / r ^ 2 * ∑ x, w' x ^ 2)) := hmass
    linarith
  have hfsum : |∑ i, fi i ⬝ᵥ (Y *ᵥ fi i)| ≤ e +
      (∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P, (1 - ∑ i, tt i I ^ 2) * |mterm Pm w' I I'|) +
      64 * Cp * (2 + 128 * B ^ 3) / r + 3 * (ρ + σ) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hloc i).trans ?_)
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hsumU he0).trans ?_
    have h3 : 0 ≤ ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P, (1 - ∑ i, tt i I ^ 2) * |mterm Pm w' I I'| :=
      sum_nonneg fun I hI => sum_nonneg fun I' _ => mul_nonneg (sub_nonneg.2 (htt I hI)) (abs_nonneg _)
    have h4 : 0 ≤ 64 * Cp * (2 + 128 * B ^ 3) / r :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCp)
        (add_nonneg zero_le_two (mul_nonneg (by norm_num) (pow_nonneg hB _)))) hr0.le
    have h5 := mul_le_mul_of_nonneg_right he1 (add_nonneg (add_nonneg h3 h4)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (add_nonneg hρ hσ)))
    linarith
  have h3 : ∑ i, fi i ⬝ᵥ (Y *ᵥ fi i) =
      ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P, ∑ i, fterm Y (fi i) (wt i) I I' := by
    rw [sum_congr rfl fun i _ => hexpi i, sum_comm]
    exact sum_congr rfl fun I _ => sum_comm
  rw [h3] at hfsum
  have h4 := abs_sum_le_of_approx (B := auxBoxes P) (T := fterm Y f' v)
    (Ti := fun I I' => ∑ i, fterm Y (fi i) (wt i) I I') (s := fun I => ∑ i, tt i I ^ 2) htt hfsum herrY
  rw [hexpf]
  linarith

end QD.M9Symmetric
