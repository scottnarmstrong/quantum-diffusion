module

public import QD.Statements.M9.M9PrecedingClaim
public import QD.Proofs.M9Start.Norm
public import QD.Proofs.M9Start.Scales
public import QD.Lib.BulkInterval
public import QD.Lib.SiteFacts

/-!
# The levels, the observation cube, the norm bound and the energies

Paper: §14.3, proof of Lemma 14.4. The level `J_- ≤ ℓ_in^{1/b₃}` of `M9PrecedingClaim`, the side of the observation
cube, the norm clause of Definition 13.1 and the bulk interval containing the normalized energies.
-/

public section

open MeasureTheory Filter
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder Matrix.Norms.L2Operator Topology

namespace QD.M9Start

/-- `2 L^{-10} ≤ J^{-10}` when `2 ≤ J` and `J² ≤ L`. -/
lemma two_mul_rpow_le_of_sq {J L : ℝ} (hJ : 2 ≤ J) (h : J ^ (2 : ℝ) ≤ L) : 2 * L ^ (-10 : ℝ) ≤ J ^ (-10 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  have h1 : L ^ (-10 : ℝ) ≤ (J ^ (2 : ℝ)) ^ (-10 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hJ0 _) h (by norm_num)
  have e : (J ^ (2 : ℝ)) ^ (-10 : ℝ) = J ^ (-10 : ℝ) * J ^ (-10 : ℝ) := by
    rw [← Real.rpow_mul hJ0.le, ← Real.rpow_add hJ0]
    norm_num
  have h2 : J ^ (-10 : ℝ) ≤ J ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h3 : J ^ (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ two_pos hJ
  have h4 := Real.rpow_nonneg hJ0.le (-10)
  rw [e] at h1
  nlinarith only [h1, h2, h3, h4]

/-- The level `J_i` of `M9PrecedingClaim` below `L^{1/b₃}`, for `L ≥ J₀^{b₃}`: it precedes the current level, and the sides of
the
cubes used by the count are admissible for it. -/
lemma exists_level (hPre : QD.M9PrecedingClaim.Stmt) {B b₃ b₁ Ccnt : ℝ} (hb₁ : 1 ≤ b₁) (hb₃ : 90 ≤ b₃)
    (hB : 300 * 10 ^ 9 * b₁ * b₃ < B) (hC : 0 < Ccnt) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
    ∀ ℓ L : ℝ, Scale M (10 ^ 9 * (2 * B * b₁)) ℓ L n → L ≤ countTheta Ccnt (lengthJ M B k) →
    lengthJ M B 0 ^ b₃ ≤ L → ∃ i < k, 2 ≤ lengthJ M B i ∧ lengthJ M B i ^ b₃ ≤ L ∧
      lengthJ M B i ^ (90 : ℝ) ≤ n ∧ (n : ℝ) ≤ lengthJ M B i ^ (B ^ 3) := by
  have hb13 : 90 ≤ b₁ * b₃ := by
    have := mul_le_mul hb₁ hb₃ (by norm_num) (by linarith)
    linarith
  have hB1 : 1 < B := by nlinarith only [hB, hb13]
  obtain ⟨M₀, h⟩ := (hPre 1 B b₃ le_rfl hB1 hb₃).2 Ccnt hC
  refine ⟨max M₀ 1, fun M hM k hk n ℓ L hS hLΘ hL => ?_⟩
  rw [max_le_iff] at hM
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM.2
  have h1 := (hPre M B b₃ hM.2 hB1 hb₃).1 L hL
  obtain ⟨i, hi⟩ := h1.1.exists
  obtain ⟨-, hiL, hin⟩ := h1.2 i hi
  have hL2 := hS.two
  have hL0 : 0 < L := by linarith
  have hb₃0 : 0 < b₃ := by linarith
  have hJ2 : 2 ≤ lengthJ M B i := by
    refine le_trans ?_ (QD.Lib.BulkInterval.lengthJ_zero_le hB1.le i)
    have := Real.add_one_le_exp ((M : ℝ) ^ Numbers.lengthExp)
    have h2 : 1 ≤ (M : ℝ) ^ Numbers.lengthExp := Real.one_le_rpow hM1' (by unfold Numbers.lengthExp; norm_num)
    linarith
  have hJ0 : 0 ≤ lengthJ M B i := by linarith
  have hℓ4 := hS.four_le_ell
  have hn : (n : ℝ) ≤ L ^ (B ^ 2 / b₃) := by
    have h2 : ℓ ^ (100 : ℝ) ≤ L ^ (10 ^ 9 * (2 * B * b₁) * 100) := by
      rw [Real.rpow_mul hL0.le]
      exact Real.rpow_le_rpow (by linarith) hS.ell_le (by norm_num)
    have h3 : 2 * L ^ (10 ^ 9 * (2 * B * b₁) * 100) ≤ L ^ (10 ^ 9 * (2 * B * b₁) * 100 + 1) := by
      rw [Real.rpow_add hL0, Real.rpow_one, mul_comm]
      exact mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg hL0.le _)
    refine hS.side_le.trans ((mul_le_mul_of_nonneg_left h2 zero_le_two).trans (h3.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)))
    rw [le_div_iff₀ hb₃0]
    have h4 := mul_le_mul_of_nonneg_left hB.le (show 0 ≤ B by linarith)
    have h5 : b₃ ≤ 10 ^ 11 * B * (b₁ * b₃) := by
      have h6 : 1 ≤ 10 ^ 11 * B * b₁ := by
        have := one_le_mul_of_one_le_of_one_le hB1.le hb₁
        nlinarith only [this]
      have := mul_le_mul_of_nonneg_right h6 hb₃0.le
      linarith
    nlinarith only [h4, h5]
  obtain ⟨h90, hB3⟩ := hin n (hS.self_le_ell.trans (le_trans (by
    conv_lhs => rw [← Real.rpow_one ℓ]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) hS.le_side)) hn
  refine ⟨i, h M hM.1 k hk L hL hLΘ i hi, hJ2, ?_, h90, hB3⟩
  refine (Real.rpow_le_rpow hJ0 hiL hb₃0.le).trans_eq ?_
  rw [← Real.rpow_mul hL0.le, one_div_mul_cancel hb₃0.ne', Real.rpow_one]

/-- The observation cube of the small-orbital case has side at least `4 ℓ_in`. -/
lemma four_mul_le_nObs {M : ℕ} {Θ cbox : ℝ} (hΘ : 0 ≤ Θ) (hs : M8.IsSmallOrbitalCase M Θ) (hL : 2 ≤ M8.ellIn M Θ) :
    4 * M8.ellIn M Θ ≤ (M8.nObs M Θ cbox : ℝ) := by
  have e1 : M8.ellIn M Θ = Θ ^ ((10 : ℝ) ^ (-9 : ℤ)) := by
    unfold M8.ellIn
    exact ite_eq_left hs
  set L := M8.ellIn M Θ with hLdef
  have hL0 : 0 < L := by linarith
  have eΘ : Θ = L ^ (10 ^ 9 : ℕ) := by
    rw [e1, ← Real.rpow_natCast, ← Real.rpow_mul hΘ]
    have e : (10 : ℝ) ^ (-9 : ℤ) * ((10 ^ 9 : ℕ) : ℝ) = 1 := by norm_num
    rw [e, Real.rpow_one]
  have hpow : ∀ k : ℕ, k ≤ 10 ^ 9 → L ^ k ≤ Θ := fun k hk => by
    rw [eΘ]
    exact pow_le_pow_right₀ (by linarith) hk
  have h3 : 4 * L ≤ Θ := by
    refine le_trans ?_ (hpow 3 (by norm_num))
    have h4 : 4 ≤ L ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hL 2)
    rw [pow_succ L 2]
    exact mul_le_mul_of_nonneg_right h4 hL0.le
  have h20 : (2 : ℝ) ^ (20 : ℕ) ≤ Θ := (pow_le_pow_left₀ zero_le_two hL 20).trans (hpow 20 (by norm_num))
  have hΘ1 : 1 ≤ Θ := le_trans (by norm_num) h20
  have hΘ0 : 0 < Θ := by linarith
  have h5 : 2 * Θ ≤ Θ ^ (1.05 : ℝ) := by
    have e : Θ ^ (1.05 : ℝ) = Θ ^ (0.05 : ℝ) * Θ := by
      conv_rhs => arg 2; rw [← Real.rpow_one Θ]
      rw [← Real.rpow_add hΘ0]
      norm_num
    have h6 : 2 ≤ Θ ^ (0.05 : ℝ) := by
      have h7 := Real.rpow_le_rpow (by positivity) h20 (show (0 : ℝ) ≤ 0.05 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two] at h7
      norm_num at h7 ⊢
      exact h7
    rw [e]
    exact mul_le_mul_of_nonneg_right h6 hΘ
  set c : ℕ := M8.cellSide Θ with hc
  have hc1 : 1 ≤ c := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one]
    exact Real.one_le_rpow hΘ1 (by norm_num)
  have hc0 : (0 : ℝ) < c := Nat.cast_pos.2 hc1
  have hcΘ : (c : ℝ) ≤ Θ := by
    refine (Nat.floor_le (Real.rpow_nonneg hΘ _)).trans ?_
    conv_rhs => rw [← Real.rpow_one Θ]
    exact Real.rpow_le_rpow_of_exponent_le hΘ1 (by norm_num)
  have h8 := Nat.lt_floor_add_one (Θ ^ (1.05 : ℝ) / (c : ℝ))
  rw [div_lt_iff₀ hc0] at h8
  have e2 : M8.nObs M Θ cbox = c * ⌊Θ ^ (1.05 : ℝ) / (c : ℝ)⌋₊ := by
    unfold M8.nObs
    exact ite_eq_left hs
  rw [e2, Nat.cast_mul, mul_comm (c : ℝ)]
  linarith

/-- The norm clause `‖H_s‖ ≤ R` fails with probability at most `1/20`. -/
lemma norm_small {K : ℝ} (hK : 0 < K) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ n : ℕ, ∀ ℓ L : ℝ, Scale M K ℓ L n →
    ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n → ∀ c : Cond, (∀ x j, 0 ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W → ∀ s : ℝ≥0, s ≤ 1 →
    P {ω | ¬ matOpNorm (hermitianBM (walkMatrix c Λ) W s ω) ≤ M8.radius L} ≤ ENNReal.ofReal (1 / 20) := by
  have hr : (0 : ℝ) < (10 : ℝ) ^ (-16 : ℤ) := by positivity
  have h1 := (isLittleO_log_rpow_atTop hr).bound (show (0 : ℝ) < 1 / (11664 * (600 * K + 2)) by positivity)
  obtain ⟨M1, h2⟩ := exists_nat_of_eventually
    (h1.and ((eventually_le_radius (11664 * Real.log 5120)).and (eventually_ge_atTop 2)))
  refine ⟨max M1 1, fun M hM n ℓ L hS Λ hΛ c hc hdeg Ω mΩ P ℱ W hW s hs => ?_⟩
  rw [max_le_iff] at hM
  have hP : IsProbabilityMeasure P := hW.1
  obtain ⟨h3, h4, h5⟩ := h2 M hM.1 L hS.le_L
  have hL0 : 0 < L := by linarith
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM.2
  set R := M8.radius L with hR
  have hR0 : 0 ≤ R := Real.rpow_nonneg hL0.le _
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have h6 : Real.log L ≤ 1 / (11664 * (600 * K + 2)) * R := by
    rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at h3
    exact h3
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (by norm_num)).2 ?_
  refine (measure_norm_hermitianBM hW hs hc hdeg (by exact_mod_cast hM0) hR0).trans ?_
  have hn : (n : ℝ) ≤ 2 * L ^ (100 * K) := by
    refine hS.side_le.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [mul_comm, Real.rpow_mul hL0.le]
    exact Real.rpow_le_rpow (by linarith [hS.four_le_ell]) hS.ell_le (by norm_num)
  have hcard : (Λ.card : ℝ) = (n : ℝ) ^ 3 := by
    have h := QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ
    rw [Fintype.card_coe] at h
    exact_mod_cast h
  have h7 : ((Λ.card : ℝ) * M) ^ 2 ≤ 64 * L ^ (600 * K + 2) := by
    have h8 : (Λ.card : ℝ) * M ≤ (2 * L ^ (100 * K)) ^ 3 * L := by
      rw [hcard]
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 3) hS.le_L (Nat.cast_nonneg _) (by positivity)
    refine (pow_le_pow_left₀ (by positivity) h8 2).trans_eq ?_
    have e : L ^ (600 * K + 2) = (L ^ (100 * K)) ^ 6 * L ^ 2 := by
      rw [Real.rpow_add hL0, Real.rpow_two, ← Real.rpow_natCast (L ^ (100 * K)), ← Real.rpow_mul hL0.le]
      congr 2
      push_cast
      ring
    rw [e]
    ring
  have h9 : Real.exp (-R ^ 2 / (5832 * M)) ≤ Real.exp (-(R / 5832)) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
    have := mul_le_mul_of_nonneg_left hS.le_radius (mul_nonneg hR0 (show (0 : ℝ) ≤ 5832 by norm_num))
    nlinarith only [this]
  have h10 : L ^ (600 * K + 2) * Real.exp (-(R / 5832)) ≤ (5120 : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos hL0, ← Real.exp_add, ← Real.exp_log (show (0 : ℝ) < 5120⁻¹ by norm_num), Real.log_inv]
    refine Real.exp_le_exp.2 ?_
    have h11 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ 600 * K + 2 by positivity)
    have e : 1 / (11664 * (600 * K + 2)) * R * (600 * K + 2) = R / 11664 := by field_simp
    rw [e] at h11
    linarith
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h7 (by norm_num)) h9 (Real.exp_pos _).le (by positivity)).trans ?_
  have := mul_le_mul_of_nonneg_left h10 (show (0 : ℝ) ≤ 256 by norm_num)
  refine le_trans (le_of_eq (by ring)) (this.trans (by norm_num))

/-- The energies `E_*` of the normalized scalar shift and their rescalings `√s E_*` lie in a fixed bulk interval `[-β, β]` and,
with their rescalings, in the intervals `I_i` of the earlier levels. -/
lemma sqrt_mul_mem {a b β B Cbulk E x : ℝ} {M i : ℕ} (hE : E ∈ intervalJ (Set.Icc a b) M B Cbulk i)
    (hx1 : x ≤ 1) (hβ : |E| ≤ β) : √x * E ∈ intervalJ (Set.Icc a b) M B Cbulk i ∧ √x * E ∈ Set.Icc (-β) β := by
  have h : |√x * E| ≤ |E| := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.2 hx1)
  refine ⟨?_, abs_le.1 (h.trans hβ)⟩
  unfold intervalJ at hE ⊢
  have h1 : |E| ≤ bBulk (Set.Icc a b) + bulkEnlargement M B Cbulk i :=
    abs_le.2 ⟨by linarith [hE.1], hE.2⟩
  obtain ⟨h2, h3⟩ := abs_le.1 (h.trans h1)
  exact ⟨by linarith, h3⟩

/-- A bulk interval containing the enlargements `I_0` for large `M`. -/
lemma exists_bulk {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ β : ℝ, -2 < -β ∧ -β ≤ β ∧ β < 2 ∧ ∀ Cbulk : ℝ, 0 ≤ Cbulk → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ B : ℝ, 2 ≤ B →
      ∀ E : ℝ, E ∈ intervalJ (Set.Icc a b) M B Cbulk 0 → |E| ≤ β := by
  set A : ℝ := max |a| |b| with hA
  have hA2 : A < 2 := max_lt (abs_lt.2 ⟨ha, hab.trans_lt hb⟩) (abs_lt.2 ⟨ha.trans_le hab, hb⟩)
  have hA0 : 0 ≤ A := (abs_nonneg a).trans (le_max_left _ _)
  have hIcc : ∀ x ∈ Set.Icc a b, |x| ≤ A := fun x hx =>
    abs_le.2 ⟨le_trans (neg_le.1 ((neg_le_abs a).trans (le_max_left _ _))) hx.1,
      hx.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  refine ⟨(3 + A / 2) / 2, by linarith, by linarith, by linarith, fun Cbulk hC => ?_⟩
  have hr : Tendsto (fun M : ℕ => Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop two_pos).comp (Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (by unfold Numbers.lengthExp; norm_num)).comp tendsto_natCast_atTop_atTop))
  have hε : 0 < min (1 / 2 : ℝ) ((1 - A / 2) / (4 * (Cbulk + 1))) :=
    lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  obtain ⟨M₀, h⟩ := eventually_atTop.1 (hr.eventually (eventually_le_nhds hε))
  refine ⟨M₀, fun M hM B hB E hE => ?_⟩
  have h1 := le_min_iff.1 (h M hM)
  have h2 := QD.Lib.BulkInterval.abs_le_of_mem_intervalJ hab hIcc hE
  have h3 := QD.Lib.BulkInterval.bulkEnlargement_le (M := M) hB hC 0 h1.1
  have h4 : Cbulk * (2 * Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ)) ≤ (1 - A / 2) / 2 := by
    have h5 := mul_le_mul_of_nonneg_left h1.2 (show 0 ≤ 2 * (Cbulk + 1) by positivity)
    have e : 2 * (Cbulk + 1) * ((1 - A / 2) / (4 * (Cbulk + 1))) = (1 - A / 2) / 2 := by
      field_simp
      ring
    rw [e] at h5
    have h6 : 0 ≤ Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) := Real.rpow_nonneg (Real.exp_pos _).le _
    nlinarith only [h5, h6]
  linarith

/-- In the small-orbital case `ℓ_in ≤ Θ`. -/
lemma ellIn_le {M : ℕ} {Θ : ℝ} (hM : 2 ≤ M) (hΘ : 0 ≤ Θ) (hs : M8.IsSmallOrbitalCase M Θ) : M8.ellIn M Θ ≤ Θ := by
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hs' : (M : ℝ) ≤ Θ ^ ((10 : ℝ) ^ (-25 : ℤ)) := hs
  have hΘ1 : 1 ≤ Θ := by
    by_contra h
    have := Real.rpow_le_one hΘ (not_le.1 h).le (z := (10 : ℝ) ^ (-25 : ℤ)) (by positivity)
    linarith
  have e1 : M8.ellIn M Θ = Θ ^ ((10 : ℝ) ^ (-9 : ℤ)) := by
    unfold M8.ellIn
    exact ite_eq_left hs
  rw [e1]
  conv_rhs => rw [← Real.rpow_one Θ]
  exact Real.rpow_le_rpow_of_exponent_le hΘ1 (by norm_num)

/-- A level `J ≥ 2` with `J^{b₃} ≤ L` is small compared with `L`. -/
lemma level_bounds {J L b₃ : ℝ} (hJ : 2 ≤ J) (hb : 90 ≤ b₃) (h : J ^ b₃ ≤ L) :
    J ≤ L ∧ J ^ (2 : ℝ) ≤ L ∧ J ^ (40 : ℝ) ≤ L / 2 := by
  have hJ0 : 0 < J := by linarith
  have hpow : ∀ k : ℝ, k ≤ b₃ → J ^ k ≤ L := fun k hk =>
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hk).trans h
  refine ⟨?_, hpow 2 (by linarith), ?_⟩
  · have := hpow 1 (by linarith)
    rwa [Real.rpow_one] at this
  · have h41 := hpow 41 (by linarith)
    have e : J ^ (41 : ℝ) = J ^ (40 : ℝ) * J := by
      conv_rhs => arg 2; rw [← Real.rpow_one J]
      rw [← Real.rpow_add hJ0]
      norm_num
    have h2 : J ^ (40 : ℝ) * 2 ≤ L :=
      (mul_le_mul_of_nonneg_left hJ (Real.rpow_nonneg hJ0.le _)).trans (e.symm.le.trans h41)
    linarith only [h2]

/-- A cube of side `n ≥ max(1, t)` is a box with sides at least `t`. -/
lemma cube_sides {Λ : Finset (Fin 3 → ℤ)} {n : ℕ} {t : ℝ} (h : IsCubeOfSide Λ n) (hn : 1 ≤ n) (ht : t ≤ n) :
    IsBoxWithSidesAtLeast t Λ := by
  obtain ⟨a, rfl⟩ := h
  refine ⟨fun i => a i + 1, fun i => a i + n, fun i => ?_, rfl, fun i => ?_⟩
  · exact Int.add_le_add_left (by exact_mod_cast hn) _
  · have e : boxSide (fun i => a i + 1) (fun i => a i + n) i = n := by
      unfold boxSide
      ring
    rw [e]
    exact_mod_cast ht

end QD.M9Start
