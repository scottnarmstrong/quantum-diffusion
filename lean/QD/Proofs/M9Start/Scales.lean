module

public import QD.Defs.M8.Setup
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The scales of Lemma 14.4

Paper. In the small-orbital case the length `L = ℓ_in` satisfies `M ≤ R = L^{10^{-16}}`,
and `ℓ` and the side `n` of the cube are bounded by fixed powers of `L`. All other smallness comes from `L ≥ M ≥ M₀`.
-/

public section

open Filter
open scoped Topology

namespace QD.M9Start

/-- The relations between `M`, `ℓ`, `L = ℓ_in` and the side `n` of the cube. -/
structure Scale (M : ℕ) (K ℓ L : ℝ) (n : ℕ) : Prop where
  two : 2 ≤ L
  le_L : (M : ℝ) ≤ L
  le_radius : (M : ℝ) ≤ M8.radius L
  le_ell : L ^ (10 : ℝ) ≤ ℓ
  ell_le : ℓ ≤ L ^ K
  le_side : ℓ ^ (100 : ℝ) ≤ n
  side_le : (n : ℝ) ≤ 2 * ℓ ^ (100 : ℝ)

/-- The scales in the small-orbital case. -/
lemma scale_of_small {M : ℕ} {Θ b₁ b₂ ℓ : ℝ} (hM : 2 ≤ M) (hΘ : 0 ≤ Θ) (hs : M8.IsSmallOrbitalCase M Θ) (hb₁ : 1 ≤ b₁)
    (h1 : Θ ^ b₁ ≤ ℓ) (h2 : ℓ ≤ Θ ^ b₂) :
    Scale M (10 ^ 9 * b₂) ℓ (M8.ellIn M Θ) (M8.sideLength ℓ) := by
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hs' : (M : ℝ) ≤ Θ ^ ((10 : ℝ) ^ (-25 : ℤ)) := hs
  have e1 : M8.ellIn M Θ = Θ ^ ((10 : ℝ) ^ (-9 : ℤ)) := by
    unfold M8.ellIn
    exact ite_eq_left hs
  have hΘ1 : 1 ≤ Θ := by
    by_contra h
    have := Real.rpow_le_one hΘ (not_le.1 h).le (z := (10 : ℝ) ^ (-25 : ℤ)) (by positivity)
    linarith
  have hΘ0 : 0 < Θ := by linarith
  set L := M8.ellIn M Θ with hL
  have eR : M8.radius L = Θ ^ ((10 : ℝ) ^ (-25 : ℤ)) := by
    unfold M8.radius
    rw [e1, ← Real.rpow_mul hΘ]
    norm_num
  have hL1 : 1 ≤ L := by
    rw [e1]
    exact Real.one_le_rpow hΘ1 (by positivity)
  have hRL : M8.radius L ≤ L := by
    unfold M8.radius
    conv_rhs => rw [← Real.rpow_one L]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hMR : (M : ℝ) ≤ M8.radius L := eR ▸ hs'
  have hℓ1 : 1 ≤ ℓ := (Real.one_le_rpow hΘ1 (by linarith)).trans h1
  have eL : ∀ x : ℝ, L ^ x = Θ ^ ((10 : ℝ) ^ (-9 : ℤ) * x) := fun x => by
    rw [e1, ← Real.rpow_mul hΘ]
  refine ⟨hM2.trans (hMR.trans hRL), hMR.trans hRL, hMR, ?_, ?_, Nat.le_ceil _, ?_⟩
  · rw [eL]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hΘ1 (le_trans ?_ hb₁)) h1
    norm_num
  · rw [eL]
    refine h2.trans_eq (congrArg (Θ ^ ·) ?_)
    have e : (10 : ℝ) ^ (-9 : ℤ) * 10 ^ 9 = 1 := by norm_num
    rw [← mul_assoc, e, one_mul]
  · have h3 : 1 ≤ ℓ ^ (100 : ℝ) := Real.one_le_rpow hℓ1 (by norm_num)
    have h4 := (Nat.ceil_lt_add_one (zero_le_one.trans h3)).le
    unfold M8.sideLength
    linarith

namespace Scale

variable {M n : ℕ} {K ℓ L : ℝ}

lemma self_le_ell (h : Scale M K ℓ L n) : L ≤ ℓ := by
  refine le_trans ?_ h.le_ell
  conv_lhs => rw [← Real.rpow_one L]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [h.two]) (by norm_num)

lemma four_le_ell (h : Scale M K ℓ L n) : 4 ≤ ℓ := by
  refine le_trans ?_ h.le_ell
  rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h.two 10)

lemma inv_sq_ell_le (h : Scale M K ℓ L n) : ℓ ^ (-2 : ℝ) ≤ L ^ (-10 : ℝ) := by
  have hL0 : 0 < L := by linarith [h.two]
  have h1 : ℓ ^ (-2 : ℝ) ≤ (L ^ (10 : ℝ)) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hL0 _) h.le_ell (by norm_num)
  refine h1.trans ?_
  rw [← Real.rpow_mul hL0.le]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [h.two]) (by norm_num)

lemma side_pos (h : Scale M K ℓ L n) : (0 : ℝ) < n :=
  (Real.rpow_pos_of_pos (by linarith [h.four_le_ell]) _).trans_le h.le_side

/-- The squared reciprocal of the side is below the squared reciprocal of `ℓ`. -/
lemma inv_sq_side_le (h : Scale M K ℓ L n) : (n : ℝ) ^ (-2 : ℝ) ≤ ℓ ^ (-2 : ℝ) := by
  have hℓ1 : 1 ≤ ℓ := by linarith [h.four_le_ell]
  refine Real.rpow_le_rpow_of_nonpos (by linarith) (le_trans ?_ h.le_side) (by norm_num)
  conv_lhs => rw [← Real.rpow_one ℓ]
  exact Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)

/-- `1/n ≤ ℓ^{-100}`. -/
lemma inv_side_le (h : Scale M K ℓ L n) : (n : ℝ) ^ (-1 : ℝ) ≤ ℓ ^ (-(100 : ℝ)) := by
  have hℓ0 : 0 < ℓ := by linarith [h.four_le_ell]
  rw [Real.rpow_neg_one, Real.rpow_neg hℓ0.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hℓ0 _) h.le_side

end Scale

/-- `c ℓ^{-100} ≤ ℓ^{-10}` for a constant `c ≤ 4` and `ℓ ≥ 4`. -/
lemma mul_rpow_le {ℓ c : ℝ} (hℓ : 4 ≤ ℓ) (hc : c ≤ 4) : c * ℓ ^ (-(100 : ℝ)) ≤ ℓ ^ (-(10 : ℝ)) := by
  have hℓ0 : 0 < ℓ := by linarith
  have e : ℓ ^ (-(10 : ℝ)) = ℓ ^ (90 : ℝ) * ℓ ^ (-(100 : ℝ)) := by
    rw [← Real.rpow_add hℓ0]
    norm_num
  have h1 : ℓ ≤ ℓ ^ (90 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one ℓ]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hℓ0.le _)

/-- A property of all large reals holds at every `L ≥ M` for large `M`. -/
lemma exists_nat_of_eventually {p : ℝ → Prop} (h : ∀ᶠ x in atTop, p x) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ L : ℝ, (M : ℝ) ≤ L → p L := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 h
  exact ⟨⌈X⌉₊, fun M hM L hL => hX L ((Nat.le_ceil X).trans ((Nat.cast_le.2 hM).trans hL))⟩

/-- The radius tends to infinity with the length. -/
lemma eventually_le_radius (C : ℝ) : ∀ᶠ L in atTop, C ≤ M8.radius L :=
  (tendsto_rpow_atTop (by positivity)).eventually (eventually_ge_atTop C)

/-- `C M^{-p} ≤ μ` for large `M`. -/
lemma eventually_mul_rpow_le (C : ℝ) {p μ : ℝ} (hp : 0 < p) (hμ : 0 < μ) :
    ∀ᶠ M : ℕ in atTop, C * (M : ℝ) ^ (-p) ≤ μ := by
  have h : Tendsto (fun M : ℕ => C * (M : ℝ) ^ (-p)) atTop (𝓝 (C * 0)) :=
    ((tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at h
  exact h.eventually (eventually_le_nhds hμ)

/-- The condition `log (n + 1) ≤ M^{0.95}` when `log L ≤ b M^{0.9}`. -/
lemma log_side {K b : ℝ} (hK : 0 < K) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ n : ℕ, ∀ ℓ L : ℝ,
    Scale M K ℓ L n → Real.log L ≤ b * (M : ℝ) ^ (0.9 : ℝ) → Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) := by
  have h1 : ∀ᶠ M : ℕ in atTop, (100 * K * b + 4) * (M : ℝ) ^ (-(0.05 : ℝ)) ≤ 1 :=
    eventually_mul_rpow_le _ (by norm_num) one_pos
  obtain ⟨M₀, h⟩ := eventually_atTop.1 (h1.and (eventually_ge_atTop 1))
  refine ⟨M₀, fun M hM n ℓ L hS hlog => ?_⟩
  obtain ⟨h2, hM1⟩ := h M hM
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hM0 : (0 : ℝ) < M := by linarith
  have hℓ4 := hS.four_le_ell
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ100 : 1 ≤ ℓ ^ (100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h3 : (n : ℝ) + 1 ≤ 4 * ℓ ^ (100 : ℝ) := by linarith [hS.side_le]
  have hL0 : 0 < L := by linarith [hS.two]
  have h4 : Real.log ℓ ≤ K * Real.log L := by
    rw [← Real.log_rpow hL0]
    exact Real.log_le_log hℓ0 hS.ell_le
  have h5 : Real.log ((n : ℝ) + 1) ≤ 4 + 100 * (K * (b * (M : ℝ) ^ (0.9 : ℝ))) := by
    refine (Real.log_le_log (by positivity) h3).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hℓ0]
    have h6 : Real.log 4 ≤ 4 := Real.log_le_self (by norm_num)
    have h7 := h4.trans (mul_le_mul_of_nonneg_left hlog hK.le)
    linarith
  have h8 : 1 ≤ (M : ℝ) ^ (0.9 : ℝ) := Real.one_le_rpow hM1' (by norm_num)
  have h9 : (M : ℝ) ^ (0.9 : ℝ) = (M : ℝ) ^ (0.95 : ℝ) * (M : ℝ) ^ (-(0.05 : ℝ)) := by
    rw [← Real.rpow_add hM0]
    norm_num
  refine h5.trans (le_trans (b := (100 * K * b + 4) * (M : ℝ) ^ (0.9 : ℝ)) ?_ ?_)
  · nlinarith only [h8]
  · rw [h9, mul_left_comm]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hM0.le _) h2

end QD.M9Start
