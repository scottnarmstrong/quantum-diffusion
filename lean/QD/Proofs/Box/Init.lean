module

public import QD.Statements.M6.Short
public import QD.Statements.M6.Initial
public import QD.Defs.M8.Setup
public import QD.Lib.ProfileAnti
public import QD.Lib.OrbProfileTools
public import QD.Lib.GridSingleton
public import QD.Lib.Shells
public import QD.Lib.InvSqSum
public import QD.Lib.Schur
public import QD.Lib.Semicircle
public import QD.Lib.M8Shared

/-!
# Proposition 13.2: the initial event (§13.2)

In the first case of (13.1) the hypothesis of the proposition is read at a smaller order and a larger profile
constant. In the second case the initial estimate of Definition 13.1 is derived from Proposition 10.1 and the first part of
Proposition 10.3 on the singleton grid.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder NNReal ENNReal

namespace QD.Box

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The profile increases with the constant of the walk estimate. -/
lemma profile_mono_const {Cpr Cpr' q J : ℝ} (hC : 0 < Cpr) (hCC : Cpr ≤ Cpr') (hq : 0 < q) (hJ : 0 < J)
    (x y : Fin 3 → ℤ) : profile Cpr q J x y ≤ profile Cpr' q J x y := by
  have e : ∀ C : ℝ, profile C q J x y = profile 1 q (C * J) x y := by
    intro C
    unfold profile
    rw [one_mul, mul_right_comm, mul_comm (C * J)]
  rw [e Cpr, e Cpr']
  exact QD.Lib.OrbProfileTools.profile_mono_length one_pos hq (mul_pos hC hJ) (mul_le_mul_of_nonneg_right hCC hJ.le) x y

/-- **The initial event at a smaller order and a larger profile constant.** -/
lemma initialEstimate_mono {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Cpr Cpr' qin qn μ₀ E ℓ ℓin : ℝ}
    {Λobs : Finset (Fin 3 → ℤ)} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hC : 0 < Cpr) (hCC : Cpr ≤ Cpr')
    (hqn : 0 < qn) (hq : qn ≤ qin) (hℓ : 0 < ℓin)
    (h : M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs H) : M8.InitialEstimate S 𝒬 Cpr' qn μ₀ E ℓ ℓin Λobs H := by
  have hR : 0 ≤ M8.radius ℓin := Real.rpow_nonneg hℓ.le _
  refine ⟨h.1, fun j hj => ?_⟩
  obtain ⟨g, hg, hcr, hrest⟩ := h.2 j hj
  have h1 := QD.Lib.ProfileAnti.crude_anti hC hℓ hqn hq hR hcr
  exact ⟨g, hg, ⟨h1.1, h1.2.1, fun x y => (h1.2.2 x y).trans
    (mul_le_mul_of_nonneg_left (profile_mono_const hC hCC hqn hℓ _ _) hR)⟩, hrest⟩

/-- The row sums of the squared profile, by shells. -/
lemma sum_sqProfile_le {Cpr q h : ℝ} (hq : 4 ≤ q) (hL : 1 ≤ Cpr * q * h) (x : Λ) :
    ∑ y : Λ, M6.sqProfile Cpr q h x.1 y.1 ≤ 54 * (Cpr * q * h) ^ 4 := by
  set L := Cpr * q * h with hLd
  have hL0 : 0 < L := by linarith
  set F : ℕ → ℝ := fun j => L ^ 4 * ((1 + (j : ℝ)) ^ 5)⁻¹ with hF
  have hsymm : ∀ a b : Fin 3 → ℤ, supDist a b = supDist b a := by
    intro a b
    unfold supDist
    refine Finset.sup_congr rfl fun i _ => ?_
    omega
  have h1 : ∀ y : Λ, M6.sqProfile Cpr q h x.1 y.1 ≤ F (supDist y.1 x.1) := by
    intro y
    unfold M6.sqProfile
    rw [← hLd, hsymm x.1]
    set d : ℝ := ((supDist y.1 x.1 : ℕ) : ℝ) with hd
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    have hb : 1 ≤ 1 + d / L := le_add_of_nonneg_right (by positivity)
    have h2 : (1 + d / L) ^ (-q) ≤ L ^ 4 * ((1 + d) ^ 4)⁻¹ := by
      have h3 : (1 + d / L) ^ (-q) ≤ (1 + d / L) ^ (-(4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hb (by linarith)
      refine h3.trans ?_
      rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have e : L ^ 4 * ((1 + d) ^ 4)⁻¹ = (((1 + d) / L) ^ 4)⁻¹ := by
        rw [div_pow, inv_div, div_eq_mul_inv]
      rw [e]
      have h5 : (1 + d) / L ≤ 1 + d / L := by
        rw [div_le_iff₀ hL0, add_mul, one_mul, div_mul_cancel₀ _ hL0.ne']
        linarith
      have h6 : 0 < (1 + d) / L := div_pos (by linarith) hL0
      exact inv_anti₀ (pow_pos h6 4) (pow_le_pow_left₀ h6.le h5 4)
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    change (1 + d)⁻¹ * (L ^ 4 * ((1 + d) ^ 4)⁻¹) = L ^ 4 * ((1 + d) ^ 5)⁻¹
    rw [pow_succ' (1 + d) 4, mul_inv]
    ring
  refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
  rw [Finset.sum_coe_sort Λ (fun w => F (supDist w x.1))]
  obtain ⟨N, hN⟩ := QD.Lib.Shells.sum_radial_le Λ x.1 F (fun j => by simp only [hF]; positivity)
  refine hN.trans ?_
  have h4 : ∀ j ∈ Finset.range N, 27 * (1 + (j : ℝ)) ^ 2 * F j ≤ 27 * L ^ 4 * ((1 + (j : ℝ)) ^ 2)⁻¹ := by
    intro j _
    have hj : (1 : ℝ) ≤ 1 + j := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have h5 : (1 + (j : ℝ)) ^ 2 * ((1 + (j : ℝ)) ^ 5)⁻¹ ≤ ((1 + (j : ℝ)) ^ 2)⁻¹ := by
      have e : (1 + (j : ℝ)) ^ 2 * ((1 + (j : ℝ)) ^ 5)⁻¹ = ((1 + (j : ℝ)) ^ 3)⁻¹ := by
        have : (1 + (j : ℝ)) ≠ 0 := by positivity
        field_simp
      rw [e]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hj (by norm_num))
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 27 * L ^ 4 by positivity)
    exact le_trans (le_of_eq (by simp only [hF]; ring)) h6
  refine (Finset.sum_le_sum h4).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (QD.Lib.InvSqSum.sum_range_inv_sq_le N) (by positivity)).trans_eq ?_
  ring

/-- The distance of the repeated pair from the entry bounds (10.4). -/
lemma distSame_of_entries {Cpr q h τ η B : ℝ} (hq : 4 ≤ q) (hL : 1 ≤ Cpr * q * h) (hB : 0 ≤ B) (hτ : 0 ≤ τ + η)
    {X K : Matrix Λ Λ ℂ} (hX : ∀ x y, ‖(X - K) x y‖ ≤ B * M6.sqProfile Cpr q h x.1 y.1) :
    distSame τ η X K ≤ (τ + η) * (B * (54 * (Cpr * q * h) ^ 4)) := by
  unfold distSame
  refine mul_le_mul_of_nonneg_left ?_ hτ
  change ‖X - K‖ ≤ _
  have hsymm : ∀ a b : Fin 3 → ℤ, M6.sqProfile Cpr q h a b = M6.sqProfile Cpr q h b a := by
    intro a b
    have : supDist a b = supDist b a := by
      unfold supDist
      refine Finset.sup_congr rfl fun i _ => ?_
      omega
    unfold M6.sqProfile
    rw [this]
  refine QD.Lib.Schur.norm_le_of_row_col_sum _ (by positivity) (fun x => ?_) (fun y => ?_)
  · refine (Finset.sum_le_sum fun y _ => hX x y).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_sqProfile_le hq hL x) hB
  · refine (Finset.sum_le_sum fun x _ => hX x y).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hB
    simp_rw [fun x : Λ => hsymm x.1 y.1]
    exact sum_sqProfile_le hq hL y

lemma rms_le {Λobs : Finset (Fin 3 → ℤ)} {g : Λ → ℂ} {m : ℂ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ x, ‖g x - m‖ ≤ b)
    (hcard : (Finset.univ.filter fun x : Λ => x.1 ∈ Λobs).card ≤ Λobs.card) : rmsDeviation Λobs g m ≤ b := by
  unfold rmsDeviation boxMean
  refine (Real.sqrt_le_left hb).2 ?_
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (sq_nonneg _) ?_
  refine (Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (h x) 2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (sq_nonneg _)

lemma card_filter_le (Λobs : Finset (Fin 3 → ℤ)) :
    (Finset.univ.filter fun x : Λ => x.1 ∈ Λobs).card ≤ Λobs.card := by
  refine Finset.card_le_card_of_injOn (fun x => x.1) (fun x hx => ?_) Subtype.val_injective.injOn
  exact (Finset.mem_filter.1 hx).2

/-- The parameter `z_j` as a pair. -/
lemma param_eq (E ℓ : ℝ) (j : ℕ) : M8.param E ℓ j = ⟨√(M8.finTime ℓ) * E, M8.eta ℓ j⟩ := by
  unfold M8.param
  apply Complex.ext <;> simp

/-- The large-`M` conditions for the second case. -/
lemma init_large_M {C₂ c₁ C₁ Cq K b₂ μ₀ : ℝ} (hμ₀ : 0 < μ₀) (L₀ : ℝ) :
    ∀ᶠ M : ℕ in atTop,
      let L : ℝ := (M : ℝ) ^ ((10 : ℝ) ^ (-9 : ℤ))
      let R : ℝ := L ^ ((10 : ℝ) ^ (-16 : ℤ))
      2 ≤ L ∧ L₀ ≤ L ∧ C₂ ≤ R ∧ C₁ ≤ R ∧ c₁⁻¹ ≤ R ∧ Cq ≤ R ∧ (M : ℝ) ^ (-0.49 : ℝ) ≤ μ₀ ∧
        (M : ℝ) ^ (-0.47 : ℝ) ≤ 1 / 4 ∧ Cq * (M : ℝ) ^ (-0.5 : ℝ) ≤ μ₀ ∧
        K * (L ^ 2 * (M : ℝ) ^ (-0.5 : ℝ)) ≤ μ₀ ∧
        Real.log 4 + 100 * b₂ * Real.log M ≤ (M : ℝ) ^ (0.95 : ℝ) := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  set r : ℝ := (10 : ℝ) ^ (-9 : ℤ) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : 0 < 0.5 - r * 2 := by rw [hr]; norm_num
  have hL : Tendsto (fun x : ℝ => x ^ r) atTop atTop := tendsto_rpow_atTop hr0
  have hR : Tendsto (fun x : ℝ => (x ^ r) ^ ((10 : ℝ) ^ (-16 : ℤ))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp hL
  have h0 : ∀ a : ℝ, 0 < a → ∀ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, C * x ^ (-a) ≤ ε := by
    intro a ha C ε hε
    have h := (tendsto_rpow_neg_atTop ha).const_mul C
    rw [mul_zero] at h
    exact h.eventually_le_const hε
  have hlog : ∀ᶠ x : ℝ in atTop, Real.log 4 + 100 * b₂ * Real.log x ≤ x ^ (0.95 : ℝ) := by
    have h95 : (0 : ℝ) < 0.95 := by norm_num
    have h1 := ((isLittleO_log_rpow_atTop h95).const_mul_left (100 * b₂)).def (show (0 : ℝ) < 1 / 2 by norm_num)
    have h2 := (tendsto_rpow_atTop h95).eventually_ge_atTop (2 * Real.log 4)
    filter_upwards [h1, h2, eventually_ge_atTop (0 : ℝ)] with x h1 h2 hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _)] at h1
    have h3 := (Real.le_norm_self _).trans h1
    linarith
  refine hcast.eventually (p := fun x : ℝ => 2 ≤ x ^ r ∧ L₀ ≤ x ^ r ∧ C₂ ≤ (x ^ r) ^ ((10 : ℝ) ^ (-16 : ℤ)) ∧
    C₁ ≤ (x ^ r) ^ ((10 : ℝ) ^ (-16 : ℤ)) ∧ c₁⁻¹ ≤ (x ^ r) ^ ((10 : ℝ) ^ (-16 : ℤ)) ∧
    Cq ≤ (x ^ r) ^ ((10 : ℝ) ^ (-16 : ℤ)) ∧ x ^ (-0.49 : ℝ) ≤ μ₀ ∧ x ^ (-0.47 : ℝ) ≤ 1 / 4 ∧
    Cq * x ^ (-0.5 : ℝ) ≤ μ₀ ∧ K * ((x ^ r) ^ 2 * x ^ (-0.5 : ℝ)) ≤ μ₀ ∧
    Real.log 4 + 100 * b₂ * Real.log x ≤ x ^ (0.95 : ℝ)) ?_
  filter_upwards [hL.eventually_ge_atTop 2, hL.eventually_ge_atTop L₀, hR.eventually_ge_atTop C₂,
    hR.eventually_ge_atTop C₁, hR.eventually_ge_atTop c₁⁻¹, hR.eventually_ge_atTop Cq,
    h0 0.49 (by norm_num) 1 μ₀ hμ₀, h0 0.47 (by norm_num) 1 (1 / 4) (by norm_num),
    h0 0.5 (by norm_num) Cq μ₀ hμ₀, h0 (0.5 - r * 2) hr1 K μ₀ hμ₀, hlog, eventually_gt_atTop (0 : ℝ)]
    with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hx
  rw [one_mul] at h7 h8
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, h11⟩
  have e : (x ^ r) ^ 2 * x ^ (-0.5 : ℝ) = x ^ (-(0.5 - r * 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    congr 1
    push_cast
    ring
  rw [e]
  exact h10

/-- **The initial event in the second case** (§13.2), from Proposition 10.1 and Proposition 10.3, with the bound of the
diagonal
blocks of `G_{s₀}(z₀)`. -/
lemma init_large (hshort : QD.Short.Stmt) (hinit : QD.Initial.Stmt) {cstar a' b' : ℝ} (ha : -2 < a') (hab : a' ≤ b')
    (hb : b' < 2) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) :
    ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr → ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ qn : ℕ, 4 ≤ qn → ∀ b₂ μ₀ : ℝ, 0 < μ₀ →
      ∀ᶠ M : ℕ in atTop, ∀ ℓ : ℝ,
        let ℓin : ℝ := (M : ℝ) ^ ((10 : ℝ) ^ (-9 : ℤ))
        ℓin ^ (10 : ℕ) ≤ ℓ → ℓ ≤ (M : ℝ) ^ b₂ → ∀ E : ℝ, √(M8.finTime ℓ) * E ∈ Set.Icc a' b' →
        ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ (M8.sideLength ℓ) → ∀ Λobs : Finset (Fin 3 → ℤ), Λobs ⊆ Λ →
        ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
        ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
          (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
        ∀ s₀ : ℝ≥0, (s₀ : ℝ) = M8.startTime ℓin →
          let S := walkMatrix c Λ
          (9 / 10 : ℝ≥0∞) ≤ P {ω | M8.InitialEstimate S (cellAverage (M6.singletonGrid Λ)) Cpr qn μ₀ E ℓ ℓin Λobs
              (hermitianBM S W s₀ ω)} ∧
          P {ω | ¬ ∀ g : Λ → ℂ, IsUpperSolution (hermitianBM S W s₀ ω) S s₀ (M8.param E ℓ 0) g → ∀ x : Λ,
              ‖block (shiftedResolvent (hermitianBM S W s₀ ω) S s₀ (M8.param E ℓ 0) g) x x‖ ≤ C₁} ≤
            (1 / 10 : ℝ≥0∞) := by
  obtain ⟨Cs, hCs1, hsh⟩ := hshort a' b' ha hab hb cstar hc0 hc1 1 one_pos
  obtain ⟨Ci, hCi1, hin⟩ := hinit.1 a' b' ha hab hb cstar hc0 hc1 1 one_pos
  refine ⟨max Cs Ci, hCs1.trans (le_max_left _ _), fun Cpr hCpr => ?_⟩
  obtain ⟨c₁, C₁, L₀, hc₁, hC₁, hL₀, hsh⟩ := hsh Cpr ((le_max_left _ _).trans hCpr)
  obtain ⟨C₂, hC₂, hin⟩ := hin Cpr ((le_max_right _ _).trans hCpr)
  have hCpr1 : 1 ≤ Cpr := hCs1.trans ((le_max_left _ _).trans hCpr)
  have hCpr0 : 0 < Cpr := by linarith
  refine ⟨C₁, hC₁, fun qn hqn b₂ μ₀ hμ₀ => ?_⟩
  have hq4 : (4 : ℝ) ≤ qn := by exact_mod_cast hqn
  have hq0 : (0 : ℝ) < qn := by linarith
  have hb9 : (0 : ℝ) < (10 : ℝ) ^ (-9 : ℤ) := by positivity
  obtain ⟨Cq, hCq, hsh⟩ := hsh _ hb9 qn (by linarith)
  obtain ⟨Cq', hCq', hin⟩ := hin _ hb9 qn (by linarith)
  obtain ⟨M1, hsh⟩ := hsh 1 one_pos
  obtain ⟨M2, hin⟩ := hin 1 one_pos
  filter_upwards [eventually_ge_atTop M1, eventually_ge_atTop M2, eventually_ge_atTop 1,
    init_large_M (C₂ := C₂) (C₁ := C₁) (Cq := Cq') (K := 54 * Cq' * (Cpr * qn) ^ 4) (c₁ := c₁) (b₂ := b₂) hμ₀ L₀]
    with M hM1 hM2 hM hlarge
  intro ℓ ℓin h10ℓ hℓM E hE Λ hΛ Λobs hΛobs c hc hdeg Ω mΩ P ℱ W hW s₀ hs₀ S
  obtain ⟨hL2, hL0, hC2R, hC1R, hc1R, hCqR, h49, h47, hrms, hdist, hlog⟩ := hlarge
  change 2 ≤ ℓin at hL2
  change L₀ ≤ ℓin at hL0
  change C₂ ≤ M8.radius ℓin at hC2R
  change C₁ ≤ M8.radius ℓin at hC1R
  change c₁⁻¹ ≤ M8.radius ℓin at hc1R
  change Cq' ≤ M8.radius ℓin at hCqR
  change 54 * Cq' * (Cpr * qn) ^ 4 * (ℓin ^ 2 * (M : ℝ) ^ (-0.5 : ℝ)) ≤ μ₀ at hdist
  have hP : IsProbabilityMeasure P := hW.1
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hℓin : ℓin ≤ ℓ := (le_self_pow₀ (by linarith) (by norm_num)).trans h10ℓ
  have hℓ2 : 2 ≤ ℓ := hL2.trans hℓin
  have hℓ0 : 0 < ℓ := by linarith
  have hℓin0 : 0 < ℓin := by linarith
  have hR0 : 0 < M8.radius ℓin := Real.rpow_pos_of_pos hℓin0 _
  set n := M8.sideLength ℓ with hn
  have hn100 : ℓ ^ (100 : ℝ) ≤ n := Nat.le_ceil _
  have hℓ100 : ℓ ≤ ℓ ^ (100 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one ℓ]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hℓn : ℓ ≤ n := hℓ100.trans hn100
  have hn0 : (0 : ℝ) < n := hℓ0.trans_le hℓn
  have hnlog : Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) := by
    have h1 : (n : ℝ) < ℓ ^ (100 : ℝ) + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hℓ0.le _)
    have h2 : (1 : ℝ) ≤ ℓ ^ (100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h3 : (n : ℝ) + 1 ≤ 4 * ℓ ^ (100 : ℝ) := by linarith
    refine (Real.log_le_log (by positivity) h3).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hℓ0]
    have h4 : Real.log ℓ ≤ b₂ * Real.log M := by
      have h5 := Real.log_le_log hℓ0 hℓM
      rwa [Real.log_rpow (by positivity)] at h5
    linarith
  -- the parameters
  set sF := M8.finTime ℓ with hsF
  have hηlow : ∀ j, ℓ ^ (-2 : ℝ) ≤ M8.eta ℓ j := by
    intro j
    exact le_mul_of_one_le_left (Real.rpow_nonneg hℓ0.le _) (one_le_pow₀ one_le_two)
  have hηup : ∀ j ≤ M8.jFin ℓ ℓin, M8.eta ℓ j ≤ 2 * ℓin ^ (-10 : ℝ) := by
    intro j hj
    have h1 : M8.eta ℓ 0 ≤ 2 * ℓin ^ (-10 : ℝ) := by
      have e : M8.eta ℓ 0 = ℓ ^ (-2 : ℝ) := by simp [M8.eta]
      have h2 : ℓ ^ (-2 : ℝ) ≤ (ℓin ^ (10 : ℕ)) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (pow_pos hℓin0 _) h10ℓ (by norm_num)
      have h3 : (ℓin ^ (10 : ℕ)) ^ (-2 : ℝ) ≤ ℓin ^ (-10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hℓin0.le]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h4 := Real.rpow_nonneg hℓin0.le (-10)
      rw [e]
      linarith
    have hk : M8.jFin ℓ ℓin ≠ 0 → M8.eta ℓ (M8.jFin ℓ ℓin) ≤ 2 * ℓin ^ (-10 : ℝ) := by
      intro h0
      obtain ⟨m, hm⟩ : ∃ m, M8.jFin ℓ ℓin = m + 1 := ⟨M8.jFin ℓ ℓin - 1, by omega⟩
      have h3 : M8.eta ℓ m < ℓin ^ (-10 : ℝ) := by
        have hk : m < M8.jFin ℓ ℓin := by omega
        exact not_le.1 (Nat.notMem_of_lt_sInf hk)
      have e : M8.eta ℓ (m + 1) = 2 * M8.eta ℓ m := by
        unfold M8.eta
        rw [pow_succ]
        ring
      rw [hm, e]
      linarith
    have hmono : M8.eta ℓ j ≤ M8.eta ℓ (M8.jFin ℓ ℓin) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) (Real.rpow_nonneg hℓ0.le _)
    refine hmono.trans ?_
    rcases eq_or_ne (M8.jFin ℓ ℓin) 0 with h0 | h0
    · rw [h0]
      exact h1
    · exact hk h0
  have hs1 : (s₀ : ℝ) = 1 - ℓin ^ (-2 : ℝ) := hs₀
  have hτ : 1 - (s₀ : ℝ) = ℓin ^ (-2 : ℝ) := by rw [hs1]; ring
  have hτ0 : 0 < ℓin ^ (-2 : ℝ) := Real.rpow_pos_of_pos hℓin0 _
  have hs1' : (s₀ : ℝ) ≤ 1 := by linarith
  have h10 : ℓin ^ (-10 : ℝ) ≤ ℓin ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h21 : ℓin ^ (-2 : ℝ) ≤ 1 / 4 := by
    rw [Real.rpow_neg hℓin0.le, Real.rpow_two, one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith only [hL2])
  -- the lengths `h_j`
  have hh : ∀ j ≤ M8.jFin ℓ ℓin, 1 ≤ heightLength (1 - s₀) (M8.eta ℓ j) ∧
      heightLength (1 - s₀) (M8.eta ℓ j) ≤ ℓin := by
    intro j hj
    have hη0 : 0 < M8.eta ℓ j := (Real.rpow_pos_of_pos hℓ0 _).trans_le (hηlow j)
    have h1 := hηup j hj
    unfold heightLength
    rw [hτ]
    constructor
    · refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) ?_ (by norm_num)
      linarith
    · have e : (ℓin ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) = ℓin := by
        rw [← Real.rpow_mul hℓin0.le]
        norm_num
      refine (Real.rpow_le_rpow_of_nonpos hτ0 (le_add_of_nonneg_right hη0.le) (by norm_num)).trans_eq e
  -- the bad events at one parameter
  set H : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => hermitianBM S W s₀ ω with hHd
  set z : ℕ → ℂ := fun j => M8.param E ℓ j with hzd
  set p : ℝ≥0∞ := ENNReal.ofReal (((n : ℝ) + M) ^ (-(1 : ℝ))) with hp
  let Diag : ℕ → Set Ω := fun j => {ω | ¬ ∀ g, IsUpperSolution (H ω) S s₀ (z j) g → ∀ x : Λ,
    (matImPart (block (shiftedResolvent (H ω) S s₀ (z j) g) x x) - ((c₁ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
    (((C₁ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart (block (shiftedResolvent (H ω) S s₀ (z j) g) x x)).PosSemidef ∧
    matOpNorm (block (shiftedResolvent (H ω) S s₀ (z j) g) x x) ≤ C₁}
  let Good : ℕ → Ω → (Λ → ℂ) → Prop := fun j ω g =>
    let G := shiftedResolvent (H ω) S s₀ (z j) g
    let m := scStieltjes (z j)
    let h := heightLength (1 - s₀) (M8.eta ℓ j)
    (∀ x y, matOpNorm (block G x y) ≤ Cq' * profile Cpr qn h x.1 y.1) ∧
    (∀ x, ‖g x - m‖ ≤ Cq' * (M : ℝ) ^ (-0.5 : ℝ)) ∧
    distFromWalk S (cellAverage (M6.singletonGrid Λ)) s₀ (z j) (conj (z j)) m (conj m) g (fun x => conj (g x))
      (twoRes G Gᴴ) ≤ ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ)) ∧
    matOpNorm (H ω) ≤ C₂ ∧
    (∀ x y, ‖(twoRes G G - walkKernel S s₀ m m) x y‖ ≤ Cq' * (M : ℝ) ^ (-0.5 : ℝ) * M6.sqProfile Cpr qn h x.1 y.1) ∧
    (∀ i : Fin 3, displacementError (1 - s₀) (M8.eta ℓ j) i (twoRes G Gᴴ) (walkKernel S s₀ m (conj m)) ≤
      (M : ℝ) ^ (-0.47 : ℝ))
  let Bad : ℕ → Set Ω := fun j => {ω | ¬ ((∃ g, IsUpperSolution (H ω) S s₀ (z j) g) ∧
    ∀ g, IsUpperSolution (H ω) S s₀ (z j) g → Good j ω g)}
  have hzim : ∀ j, (z j).im = M8.eta ℓ j := fun j => by simp [hzd, M8.param]
  have hbounds : ∀ j ≤ M8.jFin ℓ ℓin, P (Bad j) ≤ p ∧ P (Diag j) ≤ p := by
    intro j hj
    set η := M8.eta ℓ j with hη
    set Ej : ℝ := √sF * E with hEj
    have hη0 : 0 < η := (Real.rpow_pos_of_pos hℓ0 _).trans_le (hηlow j)
    have hz : z j = ⟨Ej, η⟩ := param_eq E ℓ j
    have hηn : (n : ℝ) ^ (-2 : ℝ) ≤ η :=
      (Real.rpow_le_rpow_of_nonpos hℓ0 hℓn (by norm_num)).trans (hηlow j)
    have hη1 : η ≤ 1 := by
      have := hηup j hj
      linarith
    have hhj := hh j hj
    have hrange : heightLength (1 - s₀) η ≤ min ((M : ℝ) ^ ((10 : ℝ) ^ (-9 : ℤ))) (1 * n) := by
      rw [one_mul]
      exact le_min hhj.2 (hhj.2.trans (hℓin.trans hℓn))
    have h1 := hsh M hM1 n hnlog Λ hΛ c hc hdeg Ej hE.1 hE.2 η (Or.inr ⟨hηn, hη1⟩) Ω mΩ P ℱ W hW
    have h2 := hin M hM2 n hnlog Λ hΛ c hc hdeg Ej hE.1 hE.2 η (Or.inr ⟨hηn, hη1⟩) Ω mΩ P ℱ W hW
    dsimp only at h1 h2
    have h1' := h1.2 ℓin hL0 s₀ hs1 (hηup j hj) hrange
    constructor
    · refine le_trans (measure_mono fun ω hω => ?_) h2
      intro hall
      apply hω
      have h3 := hall s₀ ⟨hs1', fun h => absurd h hη0.ne', hrange⟩
      simp only [ite_eq_left hη0] at h3
      rw [← hz] at h3
      refine ⟨h3.1, fun g hg => ?_⟩
      obtain ⟨b1, b2, b3, b4, -, b6, b7, -⟩ := h3.2 g hg
      exact ⟨b1, b2, b3, b4, b6, b7⟩
    · refine le_trans (measure_mono fun ω hω => ?_) h1'
      intro hall
      apply hω
      intro g hg x
      simp only [ite_eq_left hη0] at hall
      rw [← hz] at hall
      exact hall g hg x
  -- the union over the parameters
  set J := M8.jFin ℓ ℓin with hJ
  have hJle : J ≤ ⌈ℓ ^ 2⌉₊ := by
    refine Nat.sInf_le ?_
    change ℓin ^ (-10 : ℝ) ≤ M8.eta ℓ ⌈ℓ ^ 2⌉₊
    have h1 : ℓin ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    refine h1.trans ?_
    unfold M8.eta
    rw [Real.rpow_neg hℓ0.le, Real.rpow_two, ← div_eq_mul_inv, one_le_div (by positivity)]
    have h2 : ∀ k : ℕ, (k : ℝ) ≤ (2 : ℝ) ^ k := fun k => by
      exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    exact (Nat.le_ceil _).trans (h2 _)
  have hcount : ((J + 1 : ℕ) : ℝ≥0∞) * (p + p) ≤ 1 / 10 := by
    have h1 : ((J + 1 : ℕ) : ℝ) ≤ 2 * ℓ ^ 2 := by
      have h2 : (J : ℝ) ≤ (⌈ℓ ^ 2⌉₊ : ℝ) := by exact_mod_cast hJle
      have h3 : (⌈ℓ ^ 2⌉₊ : ℝ) < ℓ ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
      have h4 : 4 ≤ ℓ ^ 2 := by nlinarith only [hℓ2]
      push_cast
      linarith
    have h5 : ((n : ℝ) + M) ^ (-(1 : ℝ)) ≤ (ℓ ^ (100 : ℕ))⁻¹ := by
      rw [Real.rpow_neg_one]
      refine inv_anti₀ (by positivity) ?_
      have : ℓ ^ (100 : ℕ) ≤ (n : ℝ) := by
        have h := hn100
        rwa [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
      exact this.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have h6 : 2 * ℓ ^ 2 * (2 * (ℓ ^ (100 : ℕ))⁻¹) ≤ 1 / 10 := by
      have h7 : (40 : ℝ) ≤ ℓ ^ 98 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hℓ2 98)
      have e : ℓ ^ 100 = ℓ ^ 2 * ℓ ^ 98 := by rw [← pow_add]
      have e' : 2 * ℓ ^ 2 * (2 * (ℓ ^ (100 : ℕ))⁻¹) = 4 / ℓ ^ 98 := by
        rw [e]
        field_simp
        ring
      rw [e', div_le_iff₀ (by positivity)]
      linarith
    have e1 : ((J + 1 : ℕ) : ℝ≥0∞) * (p + p) =
        ENNReal.ofReal (((J + 1 : ℕ) : ℝ) * (2 * ((n : ℝ) + M) ^ (-(1 : ℝ)))) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, two_mul,
        ENNReal.ofReal_add (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)]
    have e2 : (1 / 10 : ℝ≥0∞) = ENNReal.ofReal (1 / 10) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]
      norm_num
    rw [e1, e2]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ h6)
    exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h5 zero_le_two)
      (mul_nonneg zero_le_two (Real.rpow_nonneg (by positivity) _)) (by positivity)
  set U : Set Ω := ⋃ j ∈ Finset.range (J + 1), (Bad j ∪ Diag j) with hU
  have hPU : P U ≤ 1 / 10 := by
    refine (measure_biUnion_finset_le _ _).trans (le_trans ?_ hcount)
    refine (Finset.sum_le_card_nsmul _ _ (p + p) fun j hj => ?_).trans_eq ?_
    · have hj' : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      exact (measure_union_le _ _).trans (add_le_add (hbounds j hj').1 (hbounds j hj').2)
    · rw [Finset.card_range, nsmul_eq_mul]
  have hmem : ∀ ω, ω ∉ U → ∀ j ≤ J, ω ∉ Bad j ∧ ω ∉ Diag j := by
    intro ω hω j hj
    have hr : j ∈ Finset.range (J + 1) := Finset.mem_range.2 (Nat.lt_succ_iff.2 hj)
    exact ⟨fun h => hω (Set.mem_biUnion hr (Or.inl h)), fun h => hω (Set.mem_biUnion hr (Or.inr h))⟩
  have hinitial : ∀ ω, ω ∉ U → M8.InitialEstimate S (cellAverage (M6.singletonGrid Λ)) Cpr qn μ₀ E ℓ ℓin Λobs
      (H ω) := by
    intro ω hω
    have h0 := (hmem ω hω 0 (Nat.zero_le _)).1
    have hH : matOpNorm (H ω) ≤ M8.radius ℓin := by
      have h1 := not_not.1 h0
      obtain ⟨g, hg⟩ := h1.1
      exact (h1.2 g hg).2.2.2.1.trans hC2R
    refine ⟨hH, fun j hj => ?_⟩
    obtain ⟨hB, hD⟩ := hmem ω hω j hj
    obtain ⟨⟨g, hg⟩, hgood⟩ := not_not.1 hB
    obtain ⟨b1, b2, b3, -, b6, b7⟩ := hgood g hg
    have hdiag := not_not.1 hD g hg
    have hhj := hh j hj
    have hη0 : 0 < M8.eta ℓ j := (Real.rpow_pos_of_pos hℓ0 _).trans_le (hηlow j)
    refine ⟨g, ?_, ?_⟩
    · rw [← hs₀]
      exact hg
    unfold M8.InitialClauses
    rw [← hs₀]
    have hm : scStieltjes (conj (z j)) = conj (scStieltjes (z j)) := QD.Lib.Semicircle.scStieltjes_conj _
    have hM5 : 0 ≤ Cq' * (M : ℝ) ^ (-0.5 : ℝ) := mul_nonneg hCq'.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    refine ⟨⟨hH, fun x => ?_, fun x y => ?_⟩, ?_, ?_, ?_, fun i => ?_⟩
    · obtain ⟨d1, d2, -⟩ := hdiag x
      have hR1 : (M8.radius ℓin)⁻¹ ≤ c₁ := by
        rw [inv_le_comm₀ hR0 hc₁]
        exact hc1R
      constructor
      · have e : matImPart (block (shiftedResolvent (H ω) S s₀ (z j) g) x x) -
            (((M8.radius ℓin)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
            (matImPart (block (shiftedResolvent (H ω) S s₀ (z j) g) x x) - (c₁ : ℂ) • 1) +
              ((c₁ - (M8.radius ℓin)⁻¹ : ℝ) : ℂ) • 1 := by
          rw [Complex.ofReal_sub c₁, sub_smul]
          abel
        change (_ - _ : Matrix (Fin M) (Fin M) ℂ).PosSemidef
        rw [e]
        exact d1.add (Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (sub_nonneg.2 hR1)))
      · have e : ((M8.radius ℓin : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) -
            matImPart (block (shiftedResolvent (H ω) S s₀ (z j) g) x x) =
            ((C₁ : ℂ) • 1 - matImPart (block (shiftedResolvent (H ω) S s₀ (z j) g) x x)) +
              ((M8.radius ℓin - C₁ : ℝ) : ℂ) • 1 := by
          rw [Complex.ofReal_sub _ C₁, sub_smul]
          abel
        change (_ - _ : Matrix (Fin M) (Fin M) ℂ).PosSemidef
        rw [e]
        exact d2.add (Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (sub_nonneg.2 hC1R)))
    · refine (b1 x y).trans (mul_le_mul hCqR ?_ ?_ hR0.le)
      · exact QD.Lib.OrbProfileTools.profile_mono_length hCpr0 hq0 (by linarith) hhj.2 _ _
      · have h1 : (0 : ℝ) ≤ supDist x.1 y.1 := Nat.cast_nonneg _
        have h2 : 0 ≤ heightLength (1 - s₀) (M8.eta ℓ j) := by linarith
        unfold profile
        exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
          (Real.rpow_nonneg (add_nonneg zero_le_one (div_nonneg h1 (mul_nonneg (mul_nonneg hCpr0.le hq0.le) h2))) _)
    · change distFromWalk S (cellAverage (M6.singletonGrid Λ)) s₀ (z j) (conj (z j)) (scStieltjes (z j))
        (scStieltjes (conj (z j))) g (fun x => conj (g x)) _ ≤ _
      rw [hm]
      exact b3.trans (ENNReal.ofReal_le_ofReal h49)
    · change distSame (1 - s₀) (z j).im (twoRes _ _) (walkKernel S s₀ (scStieltjes (z j)) (scStieltjes (z j))) ≤ μ₀
      rw [hzim]
      set h := heightLength (1 - s₀) (M8.eta ℓ j) with hhd
      have hL1 : 1 ≤ Cpr * qn * h :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCpr1 (by linarith)) hhj.1
      have hsum : 0 < 1 - (s₀ : ℝ) + M8.eta ℓ j := by rw [hτ]; linarith
      refine (distSame_of_entries hq4 hL1 hM5 hsum.le b6).trans ?_
      have hh2 : (1 - (s₀ : ℝ) + M8.eta ℓ j) * h ^ 2 = 1 := by
        rw [hhd, heightLength, ← Real.rpow_natCast, ← Real.rpow_mul hsum.le]
        have e : -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
        rw [e, Real.rpow_neg_one, mul_inv_cancel₀ hsum.ne']
      have e : (1 - (s₀ : ℝ) + M8.eta ℓ j) * (Cq' * (M : ℝ) ^ (-0.5 : ℝ) * (54 * (Cpr * qn * h) ^ 4)) =
          54 * Cq' * (Cpr * qn) ^ 4 * (h ^ 2 * (M : ℝ) ^ (-0.5 : ℝ)) := by
        linear_combination (54 * Cq' * (Cpr * qn) ^ 4 * h ^ 2 * (M : ℝ) ^ (-0.5 : ℝ)) * hh2
      rw [e]
      refine le_trans ?_ hdist
      have h0 : 0 ≤ h := by linarith [hhj.1]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hhj.2 2)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
      exact mul_nonneg (mul_nonneg (by norm_num) hCq'.le) (by positivity)
    · exact (rms_le hM5 b2 (card_filter_le Λobs)).trans hrms
    · change displacementError (1 - s₀) (z j).im i _ (walkKernel S s₀ (scStieltjes (z j))
        (scStieltjes (conj (z j)))) ≤ 1 / 4
      rw [hzim, hm]
      exact (b7 i).trans h47
  constructor
  · have h1 : (1 : ℝ≥0∞) ≤ P {ω | M8.InitialEstimate S (cellAverage (M6.singletonGrid Λ)) Cpr qn μ₀ E ℓ ℓin Λobs
        (H ω)} + P U := by
      have h2 : (Set.univ : Set Ω) ⊆ {ω | M8.InitialEstimate S (cellAverage (M6.singletonGrid Λ)) Cpr qn μ₀ E ℓ ℓin
          Λobs (H ω)} ∪ U := by
        intro ω _
        by_cases hω : ω ∈ U
        · exact Or.inr hω
        · exact Or.inl (hinitial ω hω)
      have h3 := (measure_mono h2).trans (measure_union_le (μ := P) _ _)
      rwa [measure_univ] at h3
    have h4 := h1.trans (add_le_add le_rfl hPU)
    have e : (9 / 10 : ℝ≥0∞) + 1 / 10 = 1 := by
      rw [← ENNReal.add_div, show (9 : ℝ≥0∞) + 1 = 10 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]
    replace h4 := e.le.trans h4
    have h10 : (1 / 10 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num : (10 : ℝ≥0∞) ≠ 0)
    exact (ENNReal.add_le_add_iff_right h10).1 h4
  · refine le_trans (measure_mono fun ω hω => ?_) hPU
    by_contra hc
    refine hω fun g hg x => ?_
    have h1 := not_not.1 (hmem ω hc 0 (Nat.zero_le _)).2 g hg x
    exact h1.2.2

end QD.Box
