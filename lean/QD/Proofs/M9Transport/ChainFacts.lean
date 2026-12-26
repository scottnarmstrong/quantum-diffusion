module

public import QD.Proofs.M9Transport.Arith
public import QD.Proofs.M9Transport.ArithLarge
public import QD.Proofs.M9Transport.Sizes
public import QD.Lib.LengthLarge
public import QD.Lib.RpowEventually

/-!
# Lemma 14.8: the scalar facts of the chain, for `M` large, uniformly in `j` (proof of Lemma 14.8)

With `m = M^{0.9}`, `Θ = C_cnt m B^j`, `T = m max(C_cnt B^j, 1) = max(Θ, m)` (the scale of Proposition 13.2) and
`x = b₀ log T` (the
first length `T^{b₀}` of the chain), `level_facts` collects every scalar inequality used by `chain_step` and by the box start.
-/

@[expose] public section

open Filter

namespace QD.M9Transport

/-- `Θ = C_cnt M^{0.9} B^j`. -/
noncomputable def thetaOf (Ccnt B : ℝ) (M j : ℕ) : ℝ := Ccnt * ((M : ℝ) ^ (0.9 : ℝ) * B ^ j)

/-- The scale `T = M^{0.9} max(C_cnt B^j, 1)` of Proposition 13.2. -/
noncomputable def topOf (Ccnt B : ℝ) (M j : ℕ) : ℝ := (M : ℝ) ^ (0.9 : ℝ) * max (Ccnt * B ^ j) 1

/-- The first level `x = b₀ log T` of the chain. -/
noncomputable def startOf (p : M9.Params) (Ccnt : ℝ) (M j : ℕ) : ℝ := p.b₀ * Real.log (topOf Ccnt p.B M j)

/-- The scalar facts at a level `j`. -/
structure LevelFacts (p : M9.Params) (Ccnt cbox Θ₀ t₀ c₁ C₁ : ℝ) (M j : ℕ) : Prop where
  hΘ₀ : Θ₀ ≤ thetaOf Ccnt p.B M j
  hΘ4 : 4 ≤ thetaOf Ccnt p.B M j
  hx0 : 0 ≤ startOf p Ccnt M j
  hxtop : startOf p Ccnt M j ≤ (M : ℝ) ^ (0.9 : ℝ) * p.B ^ (j - 1)
  hx₀ : t₀ ≤ startOf p Ccnt M j
  hxΘ : thetaOf Ccnt p.B M j ^ p.b₀ ≤ Real.exp (startOf p Ccnt M j)
  hx4 : thetaOf Ccnt p.B M j ^ 4 ≤ Real.exp (2 * p.b₅ * startOf p Ccnt M j)
  hxM : (M : ℝ) ≤ Real.exp (p.ν₀ * startOf p Ccnt M j)
  hxm : p.b₀ * Real.log ((M : ℝ) ^ (0.9 : ℝ)) ≤ startOf p Ccnt M j
  hMb : (M : ℝ) ^ p.b ≤ Real.exp (startOf p Ccnt M j)
  hside : Real.exp (100 * p.b₅ * ((M : ℝ) ^ (0.9 : ℝ) * p.B ^ (j - 1))) + 1 ≤
    Real.exp (80 * ((M : ℝ) ^ (0.9 : ℝ) * p.B ^ j))
  hnobs : (M8.nObs M (thetaOf Ccnt p.B M j) cbox : ℝ) + 2 ≤ Real.exp (100 * p.b₅ * startOf p Ccnt M j) / 4
  hnobs1 : 1 ≤ M8.nObs M (thetaOf Ccnt p.B M j) cbox
  hnobs2 : (M8.nObs M (thetaOf Ccnt p.B M j) cbox : ℝ) ≤ 2 * thetaOf Ccnt p.B M j ^ (1.05 : ℝ)
  hηlo : ∀ n : ℕ, Real.exp (80 * ((M : ℝ) ^ (0.9 : ℝ) * p.B ^ j)) ≤ n →
    (n : ℝ) ^ (-2 : ℝ) ≤ c₁ * Real.exp (-2 * ((M : ℝ) ^ (0.9 : ℝ) * p.B ^ j))
  hηhi : C₁ * Real.exp (-2 * ((M : ℝ) ^ (0.9 : ℝ) * p.B ^ j)) ≤
    Real.exp (-2 * p.b₅ * ((M : ℝ) ^ (0.9 : ℝ) * p.B ^ (j - 1)))
  hℓ₁ : topOf Ccnt p.B M j ^ p.b₁ ≤ Real.exp (p.b₅ * startOf p Ccnt M j)
  hℓ₂ : Real.exp (p.b₅ * (p.B * startOf p Ccnt M j)) ≤ topOf Ccnt p.B M j ^ p.b₂

/-- `P(M^{0.9})` eventually in `M` from `P(m)` eventually in `m`. -/
lemma eventually_rpow_09 {q : ℝ → Prop} (h : ∀ᶠ m : ℝ in atTop, q m) : ∀ᶠ y : ℝ in atTop, q (y ^ (0.9 : ℝ)) :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.9)).eventually h

/-- `n_obs ≤ 2Θ^{1.05}` and `n_obs ≥ 1`, in both cases of (13.1). -/
lemma nobs_facts {M : ℕ} {Θ cbox : ℝ} (hcbox : 0 < cbox) (hM1 : (1 : ℝ) ≤ M) (hΘ4 : 4 ≤ Θ)
    (hΘc : cbox ≤ 2 * Θ ^ (0.05 : ℝ)) (h2l : 2 * Real.log (Real.exp 1 * M) ≤ cbox * Θ) :
    (M8.nObs M Θ cbox : ℝ) ≤ 2 * Θ ^ (1.05 : ℝ) ∧ 1 ≤ M8.nObs M Θ cbox := by
  have hΘ0 : 0 < Θ := by linarith
  by_cases hs : M8.IsSmallOrbitalCase M Θ
  · obtain ⟨h1, h2⟩ := nObs_small (cbox := cbox) hΘ4 hs
    have h3 : Θ ≤ Θ ^ (1.05 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one Θ]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    refine ⟨by linarith [Real.rpow_nonneg hΘ0.le (1.05 : ℝ)], ?_⟩
    have : (1 : ℝ) ≤ M8.nObs M Θ cbox := by linarith
    exact_mod_cast this
  · have hM0 : (0 : ℝ) < M := by linarith
    have hl1 : 1 ≤ Real.log (Real.exp 1 * M) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hM0.ne', Real.log_exp]; linarith [Real.log_nonneg hM1]
    obtain ⟨h1, h2⟩ := nObs_large (by exact_mod_cast hM1) hcbox hs (by linarith)
    constructor
    · refine h2.trans ?_
      have : cbox * Θ ≤ (2 * Θ ^ (0.05 : ℝ)) * Θ := mul_le_mul_of_nonneg_right hΘc hΘ0.le
      rw [mul_assoc, ← Real.rpow_add_one hΘ0.ne'] at this
      norm_num at this ⊢; linarith
    · have : (1 : ℝ) ≤ M8.nObs M Θ cbox := by
        refine le_trans ?_ h1
        rw [le_div_iff₀ (by positivity)]; linarith
      exact_mod_cast this

/-- `j ≤ 2^{j-1} ≤ B^{j-1}`. -/
lemma nat_le_pow_pred {B : ℝ} (hB : 2 ≤ B) {j : ℕ} (hj : 1 ≤ j) : (j : ℝ) ≤ B ^ (j - 1) := by
  have h1 : j ≤ 2 ^ (j - 1) := by
    have := Nat.lt_two_pow_self (n := j - 1)
    omega
  calc (j : ℝ) ≤ (2 : ℝ) ^ (j - 1) := by exact_mod_cast h1
    _ ≤ B ^ (j - 1) := pow_le_pow_left₀ (by norm_num) hB _

/-- `b₀ log T ≤ m B^{j-1}` from `log T ≤ log C' + log m + j log B` and `m` large. -/
lemma start_le_top {b₀ L C' m B : ℝ} {j : ℕ} (hj : 1 ≤ j) (hB2 : 2 ≤ B) (hb0 : 1 ≤ b₀) (hm0 : 0 < m)
    (hlC' : 0 ≤ Real.log C') (hlogm0 : 0 ≤ Real.log m) (hlogT : L ≤ Real.log C' + Real.log m + j * Real.log B)
    (h1 : b₀ * Real.log m ≤ m / 2) (h2C : 2 * b₀ * (Real.log C' + Real.log B) ≤ m) : b₀ * L ≤ m * B ^ (j - 1) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hlB : 0 < Real.log B := Real.log_pos (by linarith)
  have hjB := nat_le_pow_pred hB2 hj
  have hA : 0 ≤ (j - 1 : ℝ) * (b₀ * (Real.log C' + Real.log m)) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  calc b₀ * L ≤ b₀ * (Real.log C' + Real.log m + j * Real.log B) := mul_le_mul_of_nonneg_left hlogT (by linarith)
    _ ≤ j * (b₀ * (Real.log C' + Real.log m + Real.log B)) := by
        have e : j * (b₀ * (Real.log C' + Real.log m + Real.log B)) =
            b₀ * (Real.log C' + Real.log m + j * Real.log B) + (j - 1 : ℝ) * (b₀ * (Real.log C' + Real.log m)) := by
          ring
        rw [e]; linarith
    _ ≤ j * m := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    _ ≤ B ^ (j - 1) * m := mul_le_mul_of_nonneg_right hjB hm0.le
    _ = m * B ^ (j - 1) := mul_comm _ _

/-- The facts at a level `j` from the facts in `M`. -/
lemma levelFacts_of {p : M9.Params} (hsf : SizeFacts p) {Ccnt cbox Θ₀ t₀ m₀ c₁ C₁ : ℝ} (hCcnt : 0 < Ccnt)
    (hcbox : 0 < cbox) (hc₁ : 0 < c₁) {Θ₂ : ℝ}
    (hΘ₂ : ∀ Θ : ℝ, Θ₂ ≤ Θ → max Θ₀ 4 ≤ Θ ∧ 16 * Θ ^ (1.05 : ℝ) < 1 * Θ ^ (2 : ℝ) ∧ cbox ≤ 2 * Θ ^ (0.05 : ℝ))
    {M : ℕ} (hmax : max (max m₀ 1) (max (Θ₂ / Ccnt) (max |Real.log c₁| |C₁|)) ≤ (M : ℝ) ^ (0.9 : ℝ))
    (hlogm : t₀ / p.b₀ ≤ Real.log ((M : ℝ) ^ (0.9 : ℝ)))
    (h2log : 2 * p.b₀ * Real.log ((M : ℝ) ^ (0.9 : ℝ)) ≤ ((M : ℝ) ^ (0.9 : ℝ)) ^ (1 : ℝ))
    (h2C : 2 * p.b₀ * (Real.log (max Ccnt 1) + Real.log p.B) ≤ (M : ℝ) ^ (0.9 : ℝ)) (hM2 : (2 : ℝ) ≤ M)
    (hlog4 : 4 / (cbox * Ccnt) * Real.log M ≤ (M : ℝ) ^ (0.9 : ℝ)) (h4 : 4 ≤ cbox * Ccnt * (M : ℝ) ^ (0.9 : ℝ))
    {j : ℕ} (hj : 1 ≤ j) : LevelFacts p Ccnt cbox Θ₀ t₀ c₁ C₁ M j := by
  have hB2 : 2 ≤ p.B := hsf.B_ge
  have hb5 : 100 ≤ p.b₅ := hsf.b₅_ge
  have hb0 : 1 ≤ p.b₀ := hsf.b₀_ge
  set C' := max Ccnt 1 with hC'
  have hlC' : 0 ≤ Real.log C' := Real.log_nonneg (le_max_right _ _)
  set m := (M : ℝ) ^ (0.9 : ℝ) with hm
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hm1 : 1 ≤ m := ((le_max_right _ _).trans (le_max_left _ _)).trans hmax
  have hm0 : 0 < m := by linarith
  have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  set κ := Ccnt * p.B ^ j with hκ
  have hBj : 1 ≤ p.B ^ j := one_le_pow₀ (by linarith)
  have hBj1 : 1 ≤ p.B ^ (j - 1) := one_le_pow₀ (by linarith)
  set Θ := thetaOf Ccnt p.B M j with hΘ
  have hΘκ : Θ = κ * m := by rw [hΘ, thetaOf, hκ]; ring
  set T := topOf Ccnt p.B M j with hT
  have hTm : T = m * max κ 1 := rfl
  have hmT : m ≤ T := by rw [hTm]; exact le_mul_of_one_le_right hm0.le (le_max_right _ _)
  have hΘT : Θ ≤ T := by rw [hTm, hΘκ, mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hm0.le
  have hT0 : 0 < T := by linarith
  have hΘm : Ccnt * m ≤ Θ := by
    rw [hΘκ, hκ]
    have := mul_le_mul_of_nonneg_left hBj (mul_nonneg hCcnt.le hm0.le)
    linarith
  have hΘ2 : Θ₂ ≤ Θ := by
    have h1 : Θ₂ / Ccnt ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hmax
    rw [div_le_iff₀ hCcnt] at h1; linarith
  obtain ⟨hΘ04, hΘsq, hΘc⟩ := hΘ₂ Θ hΘ2
  have hΘ4 : 4 ≤ Θ := (le_max_right _ _).trans hΘ04
  have hΘ0 : 0 < Θ := by linarith
  set L := Real.log T with hL
  have hLm : Real.log m ≤ L := Real.log_le_log hm0 hmT
  have hL0 : 0 ≤ L := hlogm0.trans hLm
  have hx : startOf p Ccnt M j = p.b₀ * L := rfl
  have hexpx : Real.exp (startOf p Ccnt M j) = T ^ p.b₀ := by
    rw [hx, Real.rpow_def_of_pos hT0, mul_comm]
  set Y := m * p.B ^ j with hY
  set Y' := m * p.B ^ (j - 1) with hY'
  have hYY' : Y = p.B * Y' := by rw [hY, hY', mul_left_comm, ← pow_succ']; congr 2; omega
  have hY'm : m ≤ Y' := le_mul_of_one_le_right hm0.le hBj1
  have hYm : m ≤ Y := le_mul_of_one_le_right hm0.le hBj
  have hbb : 100 ≤ p.b₅ * p.b₀ := by
    have := mul_le_mul hb5 hb0 (by norm_num) (by linarith); linarith
  have hlm : Real.log m = 0.9 * Real.log M := by rw [hm, Real.log_rpow hM0]
  clear_value Y Y' L T Θ κ m
  -- the observation side
  have hlogeM : Real.log (Real.exp 1 * M) = 1 + Real.log M := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hM0.ne', Real.log_exp]
  have h2l : 2 * Real.log (Real.exp 1 * M) ≤ cbox * Θ := by
    have hlog4' : 4 * Real.log M ≤ cbox * Ccnt * m := by
      have := hlog4
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
      linarith
    rw [hlogeM]
    have : cbox * Ccnt * m ≤ cbox * Θ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hΘm hcbox.le
    have h4' : 4 ≤ cbox * Ccnt * m := h4
    linarith
  have hnobs_le := nobs_facts hcbox hM1 hΘ4 hΘc h2l
  have hT1 : 1 ≤ T := by linarith
  refine LevelFacts.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try simp only [← hΘ, ← hT, ← hm, ← hY, ← hY']
  · exact (le_max_left _ _).trans hΘ04
  · exact hΘ4
  · rw [hx]; positivity
  · -- `x ≤ m B^{j-1}`
    rw [hx]
    have hTle : T ≤ C' * m * p.B ^ j := by
      rw [hTm]
      have : max κ 1 ≤ C' * p.B ^ j := max_le
        (by rw [hκ]; exact mul_le_mul_of_nonneg_right (le_max_left Ccnt 1) (by linarith))
        (one_le_mul_of_one_le_of_one_le (le_max_right _ _) hBj)
      calc m * max κ 1 ≤ m * (C' * p.B ^ j) := mul_le_mul_of_nonneg_left this hm0.le
        _ = C' * m * p.B ^ j := by ring
    have hlogT : L ≤ Real.log C' + Real.log m + j * Real.log p.B := by
      have hC'0 : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
      rw [hL]
      refine (Real.log_le_log hT0 hTle).trans (le_of_eq ?_)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
    rw [hY']
    exact start_le_top hj hB2 hb0 hm0 hlC' hlogm0 hlogT (by rw [Real.rpow_one] at h2log; linarith) h2C
  · rw [hx]
    have h1 : t₀ / p.b₀ ≤ L := hlogm.trans hLm
    rw [div_le_iff₀ (by linarith)] at h1; linarith
  · rw [hexpx]; exact Real.rpow_le_rpow hΘ0.le hΘT (by linarith)
  · -- `Θ^4 ≤ e^{2b₅x}`
    rw [hx]
    calc Θ ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ hΘ0.le hΘT 4
      _ = Real.exp (4 * L) := by
          rw [hL, ← Real.rpow_natCast, Real.rpow_def_of_pos hT0, mul_comm]; norm_num
      _ ≤ Real.exp (2 * p.b₅ * (p.b₀ * L)) := by
          refine Real.exp_le_exp.2 ?_
          have : 0 ≤ (p.b₅ * p.b₀ - 2) * L := mul_nonneg (by linarith) hL0
          linarith
  · -- `M ≤ e^{ν₀ x}`
    rw [hx, ← Real.exp_log hM0]
    refine Real.exp_le_exp.2 ?_
    have hν : 10 ^ 5 ≤ p.b₀ * p.ν₀ := hsf.b₀_ν₀
    have : 0 ≤ (p.b₀ * p.ν₀ - 10 ^ 5) * L := mul_nonneg (by linarith) hL0
    linarith [hlm, hLm, hlogM0]
  · rw [hx]; exact mul_le_mul_of_nonneg_left hLm (by linarith)
  · -- `M^b ≤ e^x`
    rw [hx, Real.rpow_def_of_pos hM0]
    refine Real.exp_le_exp.2 ?_
    have hb : 100 * p.b ≤ p.b₀ := hsf.b₀_b
    have hbp := hsf.b_pos
    have : 0 ≤ (p.b₀ - 100 * p.b) * Real.log M := mul_nonneg (by linarith) hlogM0
    have h1 : 0 ≤ p.b₀ * (L - 0.9 * Real.log M) := mul_nonneg (by linarith) (by linarith [hLm, hlm])
    have h4 : 0 ≤ p.b * Real.log M := mul_nonneg hbp.le hlogM0
    linarith
  · -- the cubes of the chain fit in `Λ`
    have hY1 : 1 ≤ Y := hm1.trans hYm
    have h1 : 100 * p.b₅ * Y' ≤ 0.1 * Y := by
      rw [hYY']
      have hB5 : 1000 * p.b₅ ≤ p.B := hsf.B_b₅
      have : 0 ≤ Y' := by linarith
      have := mul_le_mul_of_nonneg_right hB5 this
      linarith
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
    calc Real.exp (100 * p.b₅ * Y') + 1 ≤ 2 * Real.exp (100 * p.b₅ * Y') := by
          linarith [Real.one_le_exp (show 0 ≤ 100 * p.b₅ * Y' from
            mul_nonneg (by linarith) (by linarith))]
      _ ≤ Real.exp 1 * Real.exp (100 * p.b₅ * Y') := by gcongr
      _ = Real.exp (1 + 100 * p.b₅ * Y') := (Real.exp_add _ _).symm
      _ ≤ Real.exp (80 * Y) := Real.exp_le_exp.2 (by linarith)
  · -- `n_obs + 2 ≤ e^{100 b₅ x}/4`
    have h1 : 2 * Θ ^ (1.05 : ℝ) + 2 ≤ Θ ^ (2 : ℝ) / 4 := by
      have h1' : 1 ≤ Θ ^ (1.05 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      linarith
    have h2 : Θ ^ (2 : ℝ) ≤ Real.exp (100 * p.b₅ * startOf p Ccnt M j) := by
      rw [hx]
      calc Θ ^ (2 : ℝ) ≤ T ^ (2 : ℝ) := Real.rpow_le_rpow hΘ0.le hΘT (by norm_num)
        _ = Real.exp (L * 2) := by rw [Real.rpow_def_of_pos hT0, ← hL]
        _ ≤ Real.exp (100 * p.b₅ * (p.b₀ * L)) := by
            refine Real.exp_le_exp.2 ?_
            have : 0 ≤ (p.b₅ * p.b₀ - 1) * L := mul_nonneg (by linarith) hL0
            linarith
    linarith [hnobs_le.1]
  · exact hnobs_le.2
  · exact hnobs_le.1
  · -- `n^{-2} ≤ c₁ J^{-2}`
    intro n hn
    have hpos := Real.exp_pos (80 * Y)
    calc (n : ℝ) ^ (-2 : ℝ) ≤ Real.exp (80 * Y) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos hpos hn (by norm_num)
      _ = Real.exp (-158 * Y) * Real.exp (-2 * Y) := by
          rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ c₁ * Real.exp (-2 * Y) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have h1 : |Real.log c₁| ≤ m := (((le_max_left _ _).trans (le_max_right _ _)).trans
            (le_max_right _ _)).trans hmax
          rw [← Real.exp_log hc₁]
          refine Real.exp_le_exp.2 ?_
          have := neg_abs_le (Real.log c₁)
          linarith
  · -- `η_* ≤ C₁ J^{-2} ≤ J_{j-1}^{-2b₅}`
    have h1 : C₁ ≤ Real.exp m := by
      have h1 : |C₁| ≤ m := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hmax
      have := Real.add_one_le_exp m
      linarith [le_abs_self C₁]
    have hB5 : p.b₅ + 1 ≤ p.B := by have := hsf.B_b₅; linarith
    calc C₁ * Real.exp (-2 * Y) ≤ Real.exp m * Real.exp (-2 * Y) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (m + -2 * Y) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-2 * p.b₅ * Y') := by
          refine Real.exp_le_exp.2 ?_
          rw [hYY']
          have : 0 ≤ (p.B - p.b₅ - 1) * Y' := mul_nonneg (by linarith) (by linarith)
          linarith
  · rw [hx, M9.Params.b₁, Real.rpow_def_of_pos hT0, ← hL]
    exact le_of_eq (by congr 1; ring)
  · rw [hx, M9.Params.b₂, M9.Params.b₁, Real.rpow_def_of_pos hT0, ← hL]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ p.b₅ * p.B * p.b₀ * L := by
      have := hsf.b₅_ge; have := hsf.B_ge; positivity
    linarith

/-- **The scalar facts of the chain** for `M` large, uniformly in `j ≥ 1`. -/
theorem level_facts {p : M9.Params} (hsf : SizeFacts p) {Ccnt cbox : ℝ} (hCcnt : 0 < Ccnt) (hcbox : 0 < cbox)
    (Θ₀ t₀ m₀ c₁ C₁ CG : ℝ) (hc₁ : 0 < c₁) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 2 ≤ M ∧ m₀ ≤ (M : ℝ) ^ (0.9 : ℝ) ∧ (M : ℝ) ≤ Real.exp ((M : ℝ) ^ (0.9 : ℝ)) ∧
      Real.log ((⌈Real.exp (100 * p.b₅ * (M : ℝ) ^ (0.9 : ℝ))⌉₊ : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) ∧
      CG * (M : ℝ) ^ (-Numbers.formBoundExp) ≤ (M : ℝ) ^ (-0.40 : ℝ) ∧
      CG * (M : ℝ) ^ (-Numbers.sameSignExp) ≤ (M : ℝ) ^ (-0.40 : ℝ) ∧
      ∀ j : ℕ, 1 ≤ j → LevelFacts p Ccnt cbox Θ₀ t₀ c₁ C₁ M j := by
  have hB2 : 2 ≤ p.B := hsf.B_ge
  have hlB : 0 < Real.log p.B := Real.log_pos (by linarith)
  have hb5 : 100 ≤ p.b₅ := hsf.b₅_ge
  have hb0 : 1 ≤ p.b₀ := hsf.b₀_ge
  set C' := max Ccnt 1 with hC'
  have hlC' : 0 ≤ Real.log C' := Real.log_nonneg (le_max_right _ _)
  -- the facts in `Θ`
  obtain ⟨Θ₂, hΘ₂⟩ := eventually_atTop.1 ((eventually_ge_atTop (max Θ₀ 4)).and
    ((QD.Lib.RpowEventually.eventually_const_mul_rpow_lt_mul_rpow 16 (by norm_num : (1.05 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1)).and
    (eventually_one_le_mul_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 0.05) cbox)))
  -- the facts in `m`
  have hm_ev : ∀ᶠ m : ℝ in atTop, max (max m₀ 1) (max (Θ₂ / Ccnt) (max |Real.log c₁| |C₁|)) ≤ m ∧
      t₀ / p.b₀ ≤ Real.log m ∧ 2 * p.b₀ * Real.log m ≤ m ^ (1 : ℝ) ∧
      2 * p.b₀ * (Real.log C' + Real.log p.B) ≤ m :=
    (eventually_ge_atTop _).and ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop (t₀ / p.b₀))).and
      ((QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow (2 * p.b₀) (by norm_num : (0 : ℝ) < 1)).and
        (eventually_ge_atTop _)))
  obtain ⟨M₀, hM₀⟩ := exists_nat_of_eventually ((eventually_rpow_09 hm_ev).and ((eventually_ge_atTop 2).and
    ((QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow 1 (by norm_num : (0 : ℝ) < 0.9)).and
    ((QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow (4 / (cbox * Ccnt)) (by norm_num : (0 : ℝ) < 0.9)).and
    ((eventually_one_le_mul_rpow (mul_pos hcbox hCcnt) (by norm_num : (0 : ℝ) < 0.9) 4).and
    ((QD.Lib.RpowEventually.eventually_const_mul_rpow_lt_mul_rpow (100 * p.b₅ + 2) (by norm_num : (0.9 : ℝ) < 0.95)
      (by norm_num : (0 : ℝ) < 1)).and
    (eventually_one_le_mul_rpow (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 0.01) CG)))))))
  refine ⟨M₀, fun M hM => ?_⟩
  obtain ⟨⟨hmax, hlogm, h2log, h2C⟩, hM2, hlogM, hlog4, h4, h95, hCG⟩ := hM₀ M hM
  set m := (M : ℝ) ^ (0.9 : ℝ) with hm
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hm1 : 1 ≤ m := ((le_max_right _ _).trans (le_max_left _ _)).trans hmax
  have hm0 : 0 < m := by linarith
  have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlm : Real.log m = 0.9 * Real.log M := by rw [hm, Real.log_rpow hM0]
  have hMm : (M : ℝ) ≤ Real.exp m := by
    rw [← Real.exp_log hM0]; exact Real.exp_le_exp.2 (by linarith)
  refine ⟨by exact_mod_cast hM2, ((le_max_left _ _).trans (le_max_left _ _)).trans hmax, hMm, ?_, ?_, ?_, ?_⟩
  · -- `log(n + 1) ≤ M^{0.95}` for the first cube
    have hy := Real.exp_pos (100 * p.b₅ * m)
    have h1 : (⌈Real.exp (100 * p.b₅ * m)⌉₊ : ℝ) + 1 ≤ Real.exp (100 * p.b₅ * m + 2) := by
      have := Nat.ceil_lt_add_one hy.le
      have he : Real.exp (100 * p.b₅ * m + 2) = Real.exp (100 * p.b₅ * m) * Real.exp 2 := Real.exp_add _ _
      have h7 : (3 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp 2; linarith
      have h1' : 1 ≤ Real.exp (100 * p.b₅ * m) := Real.one_le_exp (by positivity)
      nlinarith
    refine (Real.log_le_log (by positivity) h1).trans ?_
    rw [Real.log_exp]
    have : (100 * p.b₅ + 2) * m < (M : ℝ) ^ (0.95 : ℝ) := by have := h95; rwa [one_mul] at this
    nlinarith
  · have e : Numbers.formBoundExp = 0.41 := rfl
    rw [e]
    calc CG * (M : ℝ) ^ (-0.41 : ℝ) ≤ (1 * (M : ℝ) ^ (0.01 : ℝ)) * (M : ℝ) ^ (-0.41 : ℝ) :=
          mul_le_mul_of_nonneg_right hCG (by positivity)
      _ = (M : ℝ) ^ (-0.40 : ℝ) := by rw [one_mul, ← Real.rpow_add hM0]; norm_num
  · have e : Numbers.sameSignExp = 0.43 := rfl
    rw [e]
    calc CG * (M : ℝ) ^ (-0.43 : ℝ) ≤ (1 * (M : ℝ) ^ (0.01 : ℝ)) * (M : ℝ) ^ (-0.43 : ℝ) :=
          mul_le_mul_of_nonneg_right hCG (by positivity)
      _ = (M : ℝ) ^ (-0.42 : ℝ) := by rw [one_mul, ← Real.rpow_add hM0]; norm_num
      _ ≤ (M : ℝ) ^ (-0.40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  exact fun j hj => levelFacts_of hsf hCcnt hcbox hc₁ hΘ₂ hmax hlogm h2log h2C hM2 hlog4 h4 hj

end QD.M9Transport
