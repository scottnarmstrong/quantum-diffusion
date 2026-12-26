module

public import QD.Proofs.M8DampingClaim.NumericSizes
public import QD.Lib.M8Shared
public import QD.Lib.M8Lengths
public import QD.Defs.M3.Data
public import QD.Lib.BranchRegularity.Margin
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Helper (E) of (13.21): the constants, (13.20) and the counting for the union bound

Part (E) of the plan in `QD.Proofs.M8DampingClaim` (proof of Lemma 13.8, Step 4 of Lemma 13.8).

**Names provided by the files `Numeric*`** (all in the namespace `QD.M8DampingClaim`):
* `NumericSizes`: `card_cubeDirection_le`, `supDist_le_of_cube`, `size_facts` (the size
  `K = ℓ_in^{3C_vol}`), `bTail` (`b_tail = ℓ_in^{-10⁵C_vol}`), `bTail_nonneg`, `rpow_pow_eq`, `jumpDenominators_self`,
  `far_value_le` ((13.19): the far value of the block test is `≤ ℓ_in^{-10^{-8}q_*}`), `far_poly_le` (the losses
  of `FarCut` are absorbed: `36K^{417}F² ≤ b_tail`, `86K^{218}F ≤ b_tail`), `two_mul_quarter_add_one_le`.
* `Numeric`:
  - the stability margin of the energies (`|λ - 1/2| ≥ 1/2 + δ_I`, `λ = m_sc(E + i0)⁻²`): `energyMargin K`
    (`δ_I = √(9/4 - K/2) - 1/2` for `E² ≤ K < 4`), `energyMargin_pos`, `half_add_energyMargin_le`, `sq_le_energyBound`
    (`K = max(a², b²)` bounds `E²` on `[min a 0, max b 0]`), `energyBound_lt`;
  - constants: `muMax` (`μ_max = min(1/16, ε₂₀, (2C₂₀₀)^{-200}, δ_I/4)`), `muMax_pos`, `muMax_le`, `mu_facts`
    (`μ ≤ ε₂₀`, `C₂₀₀ μ^{1/200} ≤ 1/2`), `two_mul_lt_of_le_muMax` (`2μ < δ_I`, for `branchProc_facts`), `eps3_le_one` (`ε₃ = C₂₀₀(μ^{1/200} + h₀⁻¹) ≤ 1` once `2C₂₀₀ ≤ h₀`),
    `damping_le` ((7.48) with `ε₃ ≤ 1` is below the bound of (13.21)), `le_add_of_ofReal_le`;
  - `continuous_le` ((13.20): `C₂₀₀(n'/h₀)^{200} · C R^{2000}(√(wυ_*) + υ_*) ≤ ℓ_in^{-0.018}` with
    `w = ℓ_in^{0.001}`, `υ_* = ℓ_in^{-0.04}`, `R = ℓ_in^{ν₀}`, `n' ≤ 2h₀ℓ_in^{4·10⁻⁸}`), `threshold_le` (the whole
    threshold of Lemma 7.13 with `u₁ = √b_tail`, `u₂ = b_tail` is `≤ δ`);
  - counting: `count_facts` (`QD.Lib.M8Shared.correctionsFrom_le`, `jFin_facts`), `union_small` (the polylogarithmic
    number of terms times `Cn³e^{-cw}` is `≤ ε`), `exists_large`, `exists_M₀_ellIn` (`ℓ_in ≥ L₀` for `M ≥ M₀`).

Inputs: the constants `C₂₀₀, ε₂₀` of Lemma 7.12 and `C, c, C₂₀₀` of Lemma 7.13; (13.10) (`M8.Orders`); the
lengths of the setup (`QD.Lib.M8Lengths.ellIn_bounds`). The union-bound assembly itself is not here.
-/

public section

open Filter Topology
open scoped ENNReal

namespace QD.M8DampingClaim

/-! ### The constant `μ_max` and `ε₃ ≤ 1` (proof of Lemma 13.8,
"`C₂₀₀((Cμ)^{1/200} + h_in^{-1}) ≤ 1`") -/

/-- The margin `δ_I = √(9/4 - K/2) - 1/2` of the stability condition for energies with `E² ≤ K`. -/
noncomputable def energyMargin (K : ℝ) : ℝ := √(9 / 4 - K / 2) - 1 / 2

lemma energyMargin_pos {K : ℝ} (hK : K < 4) : 0 < energyMargin K := by
  have : (1 / 2 : ℝ) < √(9 / 4 - K / 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  rw [energyMargin]
  linarith

/-- `|λ - 1/2| ≥ 1/2 + δ_I` for `λ = m_sc(E + i0)⁻²` and `E² ≤ K ≤ 4` (`norm_lam_sub_half_sq`). -/
lemma half_add_energyMargin_le {K E : ℝ} (hEK : E ^ 2 ≤ K) (hK : K ≤ 4) :
    1 / 2 + energyMargin K ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖ := by
  have h1 := QD.Lib.BranchRegularity.norm_lam_sub_half_sq (hEK.trans hK)
  have h2 : √(9 / 4 - K / 2) ≤ √(‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖ ^ 2) :=
    Real.sqrt_le_sqrt (by rw [h1]; linarith)
  rw [Real.sqrt_sq (norm_nonneg _)] at h2
  rw [energyMargin]
  linarith

/-- The bound `K = max(a², b²)` of the squared energies of `[min a 0, max b 0]`. -/
lemma sq_le_energyBound {a b E : ℝ} (hE : E ∈ Set.Icc (min a 0) (max b 0)) : E ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
  obtain ⟨h1, h2⟩ := hE
  have ha2 := le_max_left (a ^ 2) (b ^ 2)
  have hb2 := le_max_right (a ^ 2) (b ^ 2)
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [min_eq_left ha] at h1; rw [max_eq_right hb] at h2; nlinarith
  · rw [min_eq_left ha] at h1; rw [max_eq_left hb] at h2
    rcases le_total 0 E with h | h <;> nlinarith
  · rw [min_eq_right ha] at h1; rw [max_eq_right hb] at h2; nlinarith
  · rw [min_eq_right ha] at h1; rw [max_eq_left hb] at h2; nlinarith

lemma energyBound_lt {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) : max (a ^ 2) (b ^ 2) < 4 :=
  max_lt (by nlinarith) (by nlinarith)

/-- `μ_max = min(1/16, ε₂₀, (2C₂₀₀)^{-200}, δ_I/4)`. -/
noncomputable def muMax (C200 ε₂₀ δI : ℝ) : ℝ :=
  min (1 / 16) (min ε₂₀ (min ((2 * C200) ^ (-200 : ℝ)) (δI / 4)))

lemma muMax_pos {C200 ε₂₀ δI : ℝ} (hC : 0 < C200) (hε : 0 < ε₂₀) (hδ : 0 < δI) : 0 < muMax C200 ε₂₀ δI :=
  lt_min (by norm_num) (lt_min hε (lt_min (Real.rpow_pos_of_pos (by positivity) _) (by positivity)))

lemma muMax_le (C200 ε₂₀ δI : ℝ) : muMax C200 ε₂₀ δI ≤ 1 / 16 := min_le_left _ _

/-- `2μ < δ_I` below `μ_max`. -/
lemma two_mul_lt_of_le_muMax {C200 ε₂₀ δI μ : ℝ} (hδ : 0 < δI) (hμ : μ ≤ muMax C200 ε₂₀ δI) : 2 * μ < δI := by
  have : μ ≤ δI / 4 := hμ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  linarith

lemma mu_facts {C200 ε₂₀ δI μ : ℝ} (hC : 0 < C200) (hμ0 : 0 ≤ μ) (hμ : μ ≤ muMax C200 ε₂₀ δI) :
    μ ≤ ε₂₀ ∧ C200 * μ ^ (1 / 200 : ℝ) ≤ 1 / 2 := by
  have h1 : μ ≤ ε₂₀ := hμ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h2 : μ ≤ (2 * C200) ^ (-200 : ℝ) :=
    hμ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨h1, ?_⟩
  have h3 : μ ^ (1 / 200 : ℝ) ≤ ((2 * C200) ^ (-200 : ℝ)) ^ (1 / 200 : ℝ) := Real.rpow_le_rpow hμ0 h2 (by norm_num)
  have e : (-200 : ℝ) * (1 / 200) = -1 := by norm_num
  rw [← Real.rpow_mul (by positivity), e, Real.rpow_neg_one] at h3
  calc C200 * μ ^ (1 / 200 : ℝ) ≤ C200 * (2 * C200)⁻¹ := mul_le_mul_of_nonneg_left h3 hC.le
    _ = 1 / 2 := by field_simp

/-- `ε₃ = C₂₀₀(μ^{1/200} + h₀⁻¹) ≤ 1`. -/
lemma eps3_le_one {C200 μ h₀ : ℝ} (hμ : C200 * μ ^ (1 / 200 : ℝ) ≤ 1 / 2) (hC : 0 < C200) (hh : 2 * C200 ≤ h₀) :
    C200 * (μ ^ (1 / 200 : ℝ) + h₀⁻¹) ≤ 1 := by
  have hh0 : 0 < h₀ := by linarith
  have h1 : C200 * h₀⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hh0]
    linarith
  linarith [mul_add C200 (μ ^ (1 / 200 : ℝ)) h₀⁻¹]

/-- From `ofReal m ≤ ofReal A + D` and `D ≤ ofReal δ`: `m ≤ A + δ`. -/
lemma le_add_of_ofReal_le {m A δ : ℝ} {D : ℝ≥0∞} (h : ENNReal.ofReal m ≤ ENNReal.ofReal A + D)
    (hD : D ≤ ENNReal.ofReal δ) (hA : 0 ≤ A) (hδ : 0 ≤ δ) : m ≤ A + δ := by
  have h1 : ENNReal.ofReal m ≤ ENNReal.ofReal (A + δ) := by
    rw [ENNReal.ofReal_add hA hδ]
    exact h.trans (add_le_add le_rfl hD)
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h1

/-! ### Large lengths -/

/-- `X ≤ L^a` for all large `L`. -/
lemma exists_large {a : ℝ} (ha : 0 < a) (X : ℝ) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → X ≤ L ^ a := by
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 ((tendsto_rpow_atTop ha).eventually_ge_atTop X)
  exact ⟨max 1 L₁, le_max_left _ _, fun L hL => hL₁ L ((le_max_right _ _).trans hL)⟩

/-- `ℓ_in ≥ L₀` once `M ≥ M₀` (from `ℓ_in ≥ M^{9·10⁻¹⁰}`). -/
lemma exists_M₀_ellIn (L₀ : ℝ) : ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M → ∀ b₁ b₂ cbox Θ ℓ : ℝ,
    M8.IsSetup M b₁ b₂ cbox Θ ℓ → L₀ ≤ M8.ellIn M Θ := by
  set e : ℝ := 9 / 10 * (10 : ℝ) ^ (-9 : ℤ) with he
  have he0 : 0 < e := by positivity
  set X := max L₀ 1 with hX
  refine ⟨max 1 (X ^ (1 / e)), le_max_left _ _, fun M hM b₁ b₂ cbox Θ ℓ hset => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := (le_max_left _ _).trans hM
  have hM1' : 1 ≤ M := by exact_mod_cast hM1
  have h1 := (QD.Lib.M8Lengths.ellIn_bounds hM1' hset).1
  have hX0 : 0 ≤ X := (zero_le_one.trans (le_max_right _ _))
  have h2 : X ^ (1 / e) ≤ (M : ℝ) := (le_max_right _ _).trans hM
  have h3 : (X ^ (1 / e)) ^ e ≤ (M : ℝ) ^ e := Real.rpow_le_rpow (Real.rpow_nonneg hX0 _) h2 he0.le
  rw [← Real.rpow_mul hX0, one_div_mul_cancel he0.ne', Real.rpow_one] at h3
  exact (le_max_left _ _).trans (h3.trans h1)

/-! ### (13.20) (proof of Lemma 13.8) and the threshold of Lemma 7.13 -/

lemma incrementBound_le {C L ν₀ : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L) :
    M3.incrementBound C (M3.lengthR L ν₀) (L ^ (1 / 1000 : ℝ)) (L ^ (-(4 / 100) : ℝ)) ≤
      2 * C * L ^ (ν₀ * 2000 + -(39 / 2000)) := by
  have hL0 : 0 < L := by linarith
  have hR : (M3.lengthR L ν₀) ^ 2000 = L ^ (ν₀ * 2000) := by
    rw [M3.lengthR, rpow_pow_eq hL0.le, Nat.cast_ofNat]
  have hs : √(L ^ (1 / 1000 : ℝ) * L ^ (-(4 / 100) : ℝ)) = L ^ (-(39 / 2000) : ℝ) := by
    rw [← Real.rpow_add hL0, Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
    norm_num
  have hυ : L ^ (-(4 / 100) : ℝ) ≤ L ^ (-(39 / 2000) : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  unfold M3.incrementBound
  rw [hR, hs, Real.rpow_add hL0]
  have hp : 0 ≤ C * L ^ (ν₀ * 2000) := mul_nonneg hC (Real.rpow_nonneg hL0.le _)
  calc C * L ^ (ν₀ * 2000) * (L ^ (-(39 / 2000) : ℝ) + L ^ (-(4 / 100) : ℝ))
      ≤ C * L ^ (ν₀ * 2000) * (L ^ (-(39 / 2000) : ℝ) + L ^ (-(39 / 2000) : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hυ) hp
    _ = _ := by ring

/-- (13.20) times the cutoff factor: `C₂₀₀(n'/h₀)^{200} b ≤ ℓ_in^{-0.018}` for `w = ℓ_in^{0.001}`,
`υ_* = ℓ_in^{-0.04}`, `R = ℓ_in^{ν₀}` and `n' ≤ 2h₀ℓ_in^{4·10⁻⁸}`. -/
lemma continuous_le {C C200 : ℝ} (hC : 0 < C) (hC200 : 0 < C200) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ ν₀ : ℝ, ν₀ ≤ 1 / 10 ^ 16 → ∀ n' h₀ : ℝ, 0 < h₀ → 0 ≤ n' →
      n' ≤ 2 * h₀ * L ^ (4 / 10 ^ 8 : ℝ) →
      C200 * (n' / h₀) ^ 200 * M3.incrementBound C (M3.lengthR L ν₀) (L ^ (1 / 1000 : ℝ)) (L ^ (-(4 / 100) : ℝ)) ≤
        L ^ (-(18 / 1000) : ℝ) := by
  obtain ⟨L₀, hL₀1, hL₀⟩ := exists_large (a := 1 / 1000) (by norm_num) (2 ^ 201 * C * C200)
  refine ⟨L₀, hL₀1, fun L hL ν₀ hν n' h₀ hh₀ hn0 hn => ?_⟩
  have hL1 : 1 ≤ L := hL₀1.trans hL
  have hL0 : 0 < L := by linarith
  have hX := hL₀ L hL
  have hq : n' / h₀ ≤ 2 * L ^ (4 / 10 ^ 8 : ℝ) := by
    rw [div_le_iff₀ hh₀]
    linarith
  have hp : (n' / h₀) ^ 200 ≤ 2 ^ 200 * L ^ (4 / 10 ^ 8 * 200 : ℝ) := by
    have h := pow_le_pow_left₀ (div_nonneg hn0 hh₀.le) hq 200
    rwa [mul_pow, rpow_pow_eq hL0.le, Nat.cast_ofNat] at h
  have hI := incrementBound_le (ν₀ := ν₀) hC.le hL1
  have hI0 : 0 ≤ M3.incrementBound C (M3.lengthR L ν₀) (L ^ (1 / 1000 : ℝ)) (L ^ (-(4 / 100) : ℝ)) := by
    unfold M3.incrementBound
    exact mul_nonneg (mul_nonneg hC.le (pow_nonneg (Real.rpow_nonneg hL0.le _) _))
      (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hL0.le _))
  have hA : 0 ≤ L ^ (4 / 10 ^ 8 * 200 : ℝ) := Real.rpow_nonneg hL0.le _
  have hB : 0 ≤ L ^ (ν₀ * 2000 + -(39 / 2000)) := Real.rpow_nonneg hL0.le _
  calc C200 * (n' / h₀) ^ 200 * M3.incrementBound C (M3.lengthR L ν₀) (L ^ (1 / 1000 : ℝ)) (L ^ (-(4 / 100) : ℝ))
      ≤ C200 * (2 ^ 200 * L ^ (4 / 10 ^ 8 * 200 : ℝ)) * (2 * C * L ^ (ν₀ * 2000 + -(39 / 2000))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp hC200.le) hI hI0 (by positivity)
    _ = (2 ^ 201 * C * C200) * (L ^ (4 / 10 ^ 8 * 200 : ℝ) * L ^ (ν₀ * 2000 + -(39 / 2000))) := by ring
    _ ≤ L ^ (1 / 1000 : ℝ) * (L ^ (4 / 10 ^ 8 * 200 : ℝ) * L ^ (ν₀ * 2000 + -(39 / 2000))) :=
        mul_le_mul_of_nonneg_right hX (mul_nonneg hA hB)
    _ = L ^ (1 / 1000 + (4 / 10 ^ 8 * 200 + (ν₀ * 2000 + -(39 / 2000)))) := by
        simp only [Real.rpow_add hL0]
    _ ≤ L ^ (-(18 / 1000) : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
        norm_num at hν ⊢
        linarith

/-- The threshold of Lemma 7.13 with `u₁ = √b_tail`, `u₂ = b_tail`, `w = ℓ_in^{0.001}`, after (13.20):
`ℓ_in^{-0.018} + C√w √b_tail + b_tail ≤ δ` for large `ℓ_in` (here `C_vol ≥ 1`, as (13.10) forces). -/
lemma threshold_le {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ Cvol : ℝ, 1 ≤ Cvol →
      L ^ (-(18 / 1000) : ℝ) + C * √(L ^ (1 / 1000 : ℝ)) * √(bTail L Cvol) + bTail L Cvol ≤ δ := by
  have ht := (tendsto_rpow_neg_atTop (y := 18 / 1000) (by norm_num)).eventually
    (ge_mem_nhds (show (0 : ℝ) < δ / (2 + C) by positivity))
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 ht
  refine ⟨max 1 L₁, le_max_left _ _, fun L hL Cvol hCvol => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  have h1 := hL₁ L ((le_max_right _ _).trans hL)
  have hb : bTail L Cvol ≤ L ^ (-(18 / 1000) : ℝ) := by
    rw [bTail]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num; nlinarith)
  have hs : √(L ^ (1 / 1000 : ℝ)) * √(bTail L Cvol) ≤ L ^ (-(18 / 1000) : ℝ) := by
    rw [← Real.sqrt_mul (Real.rpow_nonneg hL0.le _), bTail, ← Real.rpow_add hL0]
    have h2 : L ^ (1 / 1000 + -((10 : ℝ) ^ (5 : ℕ) * Cvol)) ≤ L ^ (-(36 / 1000) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num; nlinarith)
    refine (Real.sqrt_le_sqrt h2).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
    norm_num
  have h3 : L ^ (-(18 / 1000) : ℝ) * (2 + C) ≤ δ := by
    have := (le_div_iff₀ (show (0 : ℝ) < 2 + C by positivity)).1 h1
    simpa using this
  have hp : 0 ≤ L ^ (-(18 / 1000) : ℝ) := Real.rpow_nonneg hL0.le _
  nlinarith [mul_le_mul_of_nonneg_left hs hC]

/-! ### Counting for the union bound -/

/-- The number of intervals and of parameters is logarithmic (`QD.Lib.M8Shared.correctionsFrom_le`, `jFin_facts`). -/
lemma count_facts {ℓ L Cvol t : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ Cvol) (hℓ : 1 ≤ ℓ) (hℓ2 : ℓ ^ 2 ≤ L ^ Cvol) :
    (M8.correctionsFrom ℓ L t : ℝ) ≤ 2 * Cvol * Real.log L + 3 ∧
      (M8.jFin ℓ L : ℝ) + 1 ≤ 2 * Cvol * Real.log L + 2 := by
  have hℓℓ : ℓ ≤ ℓ ^ 2 := le_self_pow₀ hℓ (by norm_num)
  refine ⟨QD.Lib.M8Shared.correctionsFrom_le hL hC (hℓℓ.trans hℓ2), ?_⟩
  have := (QD.Lib.M8Shared.jFin_facts hL hC (by linarith) hℓ2).1
  linarith

/-- The union bound is small: `(2C_vol log L + 3)(2C_vol log L + 2) · 3 · C L^{C_vol} e^{-cL^{0.001}} ≤ ε` for large `L`
(with `n³ ≤ L^{C_vol}`, `w = L^{0.001}`). -/
lemma union_small {C c Cvol ε : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hCvol : 0 ≤ Cvol) (hε : 0 < ε) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      (2 * Cvol * Real.log L + 3) * (2 * Cvol * Real.log L + 2) * 3 *
        (C * L ^ Cvol * Real.exp (-(c * L ^ (1 / 1000 : ℝ)))) ≤ ε := by
  set A : ℝ := (2 * Cvol + 3) ^ 2 * 3 * C with hA
  set s : ℝ := 1000 * (Cvol + 2) with hs
  have hT : Tendsto (fun L : ℝ => A * ((L ^ (1 / 1000 : ℝ)) ^ s * Real.exp (-c * L ^ (1 / 1000 : ℝ)))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s c hc).comp (tendsto_rpow_atTop (by norm_num :
      (0 : ℝ) < 1 / 1000))
    simpa using h.const_mul A
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (hT.eventually (ge_mem_nhds hε))
  refine ⟨max 1 L₁, le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  have h1 := hL₁ L ((le_max_right _ _).trans hL)
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hlog : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
  have hu : (L ^ (1 / 1000 : ℝ)) ^ s = L ^ Cvol * L ^ (2 : ℝ) := by
    rw [← Real.rpow_mul hL0.le, ← Real.rpow_add hL0, hs]
    congr 1
    ring
  rw [hu, Real.rpow_two] at h1
  have hE : 0 ≤ Real.exp (-(c * L ^ (1 / 1000 : ℝ))) := (Real.exp_pos _).le
  have hP : 0 ≤ L ^ Cvol := Real.rpow_nonneg hL0.le _
  have h2 : (2 * Cvol * Real.log L + 3) * (2 * Cvol * Real.log L + 2) ≤ (2 * Cvol + 3) ^ 2 * L ^ 2 := by
    have h3 : 2 * Cvol * Real.log L + 3 ≤ (2 * Cvol + 3) * L := by nlinarith
    have h4 : 2 * Cvol * Real.log L + 2 ≤ (2 * Cvol + 3) * L := by nlinarith
    nlinarith [mul_le_mul h3 h4 (by positivity) (by positivity)]
  have h5 : 0 ≤ 3 * (C * L ^ Cvol * Real.exp (-(c * L ^ (1 / 1000 : ℝ)))) := by positivity
  calc (2 * Cvol * Real.log L + 3) * (2 * Cvol * Real.log L + 2) * 3 *
        (C * L ^ Cvol * Real.exp (-(c * L ^ (1 / 1000 : ℝ))))
      = (2 * Cvol * Real.log L + 3) * (2 * Cvol * Real.log L + 2) *
          (3 * (C * L ^ Cvol * Real.exp (-(c * L ^ (1 / 1000 : ℝ))))) := by ring
    _ ≤ (2 * Cvol + 3) ^ 2 * L ^ 2 * (3 * (C * L ^ Cvol * Real.exp (-(c * L ^ (1 / 1000 : ℝ))))) :=
        mul_le_mul_of_nonneg_right h2 h5
    _ = A * (L ^ Cvol * L ^ 2 * Real.exp (-c * L ^ (1 / 1000 : ℝ))) := by rw [hA, neg_mul]; ring
    _ ≤ ε := h1

end QD.M8DampingClaim
