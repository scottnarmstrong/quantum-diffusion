module

public import QD.Statements.M6.M6MaximumClaim
public import QD.Statements.M6.M6TraceClaim
public import QD.Lib.Ito
public import QD.Lib.MatrixNorms
public import QD.Lib.FamilyVarianceScalar
public import QD.Lib.Walk
public import QD.Proofs.M6Repeated.Setup

/-!
# Lemma 10.6: the maximal inequality on the doubling intervals ((10.25), proof of Lemma 10.6)

"We apply (10.22) to each entry of the martingale in (10.16) on each doubling interval. By (10.20) the square
root of the integrated bracket is at most `C_q M^{-1}` times the profile `f` at the right endpoint […]. The difference at two
times is bounded by twice the maximum from the left endpoint. Summing and using monotonicity of `f_h` in `h` gives
(10.25) simultaneously in both times."

`forcing_bound`: for any Itô integral `I` of `Λ × Λ` matrices whose integrand has, entrywise, `∑_ι |B_ι(t)_{xy}|² ≤
(C_q h(t) f_{h(t)}(x,y)/M)²` up to the final time `T`, outside an event of probability at most `K |Λ|² · 2e^{-M^{0.96}/2}`
every increment satisfies `|(I_s - I_{s_a})_{xy}| ≤ 4K 2^q C_q M^{-0.52} f_{h(s)}(x,y)`. The doubling times are
`t_k = min(T, (1+η)(1 - 4^{-k}))`, so that `h(t_{k+1}) ≤ 2h(t_k)`; the last one is `T` once `K` exceeds the count of
`M6TraceClaim`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.M6Repeated

variable {Λ : Finset (Fin 3 → ℤ)}

/-! ### The doubling times -/

/-- The doubling times `t_k = min(T, (1+η)(1 - 4^{-k}))`. -/
noncomputable def dt (η T : ℝ) (k : ℕ) : ℝ :=
  min T ((1 + η) * (1 - 4⁻¹ ^ k))

lemma dt_zero {η T : ℝ} (hT : 0 ≤ T) : dt η T 0 = 0 := by
  simp [dt, hT]

lemma dt_nonneg {η T : ℝ} (hη : 0 ≤ η) (hT : 0 ≤ T) (k : ℕ) : 0 ≤ dt η T k :=
  le_min hT (mul_nonneg (by linarith) (sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))))

lemma dt_le (η T : ℝ) (k : ℕ) : dt η T k ≤ T :=
  min_le_left _ _

lemma dt_mono {η T : ℝ} (hη : 0 ≤ η) : Monotone (dt η T) := fun i j hij =>
  min_le_min_left _ (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) _) (by linarith))

lemma dt_last {η T : ℝ} {K : ℕ} (hKT : T ≤ (1 + η) * (1 - 4⁻¹ ^ K)) : dt η T K = T :=
  min_eq_left hKT

/-- `b'^{-1/2} ≤ 2 b^{-1/2}` when `b' ≥ b/4`. -/
lemma rpow_half_le {b b' : ℝ} (hb : 0 < b) (h : b / 4 ≤ b') : b' ^ (-(1 / 2 : ℝ)) ≤ 2 * b ^ (-(1 / 2 : ℝ)) := by
  have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < b / 4) h (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  refine h1.trans (le_of_eq ?_)
  have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [Real.div_rpow hb.le (by norm_num), h4]
  ring

/-- **Doubling**: `h(t_{k+1}) ≤ 2h(t_k)`. -/
lemma dt_double {η T : ℝ} (hη : 0 ≤ η) (hTlt : T < 1 + η) (k : ℕ) :
    heightLength (1 - dt η T (k + 1)) η ≤ 2 * heightLength (1 - dt η T k) η := by
  unfold heightLength
  have hc : (1 + η) * (1 - 4⁻¹ ^ (k + 1)) = (1 + η) - (1 + η) * 4⁻¹ ^ k / 4 := by ring
  have hc' : (1 + η) * (1 - 4⁻¹ ^ k) = (1 + η) - (1 + η) * 4⁻¹ ^ k := by ring
  have hp : 0 < (1 + η) * 4⁻¹ ^ k := mul_pos (by linarith) (by positivity)
  have hb : 0 < 1 - dt η T k + η := by linarith [dt_le η T k]
  refine rpow_half_le hb ?_
  unfold dt at hb ⊢
  rw [hc] at ⊢
  rw [hc'] at hb ⊢
  rcases min_cases T ((1 + η) - (1 + η) * 4⁻¹ ^ k) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at hb ⊢
    have h3 : min T (1 + η - (1 + η) * 4⁻¹ ^ k / 4) = T := min_eq_left (by linarith)
    rw [h3]
    linarith
  · rw [h1]
    have h3 := min_le_right T (1 + η - (1 + η) * 4⁻¹ ^ k / 4)
    linarith

/-- If the last doubling time falls short of `T`, then `h(0) 2^K ≤ h(T)`. -/
lemma height_two_pow {η T : ℝ} (hη : 0 ≤ η) (hTlt : T < 1 + η) {K : ℕ} (hKT : ¬ T ≤ (1 + η) * (1 - 4⁻¹ ^ K)) :
    heightLength 1 η * 2 ^ K ≤ heightLength (1 - T) η := by
  unfold heightLength
  have hb : 0 < 1 - T + η := by linarith
  have h1 : 1 - T + η ≤ (1 + η) * 4⁻¹ ^ K := by
    have : (1 + η) * (1 - 4⁻¹ ^ K) = (1 + η) - (1 + η) * 4⁻¹ ^ K := by ring
    linarith
  have h2 := Real.rpow_le_rpow_of_nonpos hb h1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  refine le_trans (le_of_eq ?_) h2
  have h4 : ((4 : ℝ)⁻¹ ^ K) ^ (-(1 / 2 : ℝ)) = 2 ^ K := by
    rw [show (4 : ℝ)⁻¹ ^ K = (((2 : ℝ) ^ K) ^ 2)⁻¹ by rw [inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num,
      Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by positivity)]
  rw [Real.mul_rpow (by linarith) (by positivity), h4]

/-! ### The weight -/

/-- The profile `f_{h(r)}(x,y)` at the time `r`. -/
noncomputable def prof (η Cpr q : ℝ) (x y : Λ) (r : ℝ) : ℝ :=
  M6.sqProfile Cpr q (heightLength (1 - r) η) x.1 y.1

/-- The bracket weight `(C_q h(r) f_{h(r)}(x,y)/M)²` of (10.20). -/
noncomputable def weight (η Cpr q Cq : ℝ) (M : ℕ) (x y : Λ) (r : ℝ) : ℝ :=
  (Cq * heightLength (1 - r) η * prof η Cpr q x y r / M) ^ 2

lemma prof_pos {η Cpr q : ℝ} (hCq : 0 < Cpr * q) {r : ℝ} (hr : 0 < 1 - r + η) (x y : Λ) : 0 < prof η Cpr q x y r := by
  unfold prof M6.sqProfile
  have hh : 0 < heightLength (1 - r) η := Real.rpow_pos_of_pos hr _
  have hd : (0 : ℝ) ≤ supDist x.1 y.1 := Nat.cast_nonneg _
  refine mul_pos (inv_pos.2 (by linarith)) (Real.rpow_pos_of_pos ?_ _)
  exact add_pos_of_pos_of_nonneg one_pos (div_nonneg hd (mul_pos hCq hh).le)

lemma height_mono {η r r' : ℝ} (hrr : r ≤ r') (hr' : 0 < 1 - r' + η) : heightLength (1 - r) η ≤ heightLength (1 - r') η :=
  Real.rpow_le_rpow_of_nonpos hr' (by linarith) (by norm_num)

lemma prof_mono {η Cpr q : ℝ} (hCq : 0 < Cpr * q) (hq : 0 ≤ q) {r r' : ℝ} (hrr : r ≤ r') (hr' : 0 < 1 - r' + η)
    (x y : Λ) : prof η Cpr q x y r ≤ prof η Cpr q x y r' :=
  sqProfile_mono hCq hq (Real.rpow_pos_of_pos (by linarith) _) (height_mono hrr hr') _ _

lemma continuousOn_weight {η Cpr q Cq T : ℝ} {M : ℕ} (hCq : 0 < Cpr * q) (hTlt : T < 1 + η) (x y : Λ) :
    ContinuousOn (weight η Cpr q Cq M x y) (Set.Iic T) := by
  have hb : ∀ r ∈ Set.Iic T, 0 < 1 - r + η := fun r hr => by
    have : r ≤ T := hr
    linarith
  have hh : ContinuousOn (fun r : ℝ => heightLength (1 - r) η) (Set.Iic T) :=
    ContinuousOn.rpow_const (by fun_prop) fun r hr => Or.inl (hb r hr).ne'
  have hd : (0 : ℝ) ≤ supDist x.1 y.1 := Nat.cast_nonneg _
  have hp : ContinuousOn (prof η Cpr q x y) (Set.Iic T) := by
    unfold prof M6.sqProfile
    refine continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_const.add (continuousOn_const.div
      (continuousOn_const.mul hh) fun r hr => (mul_pos hCq (Real.rpow_pos_of_pos (hb r hr) _)).ne')) fun r hr => Or.inl ?_)
    exact (add_pos_of_pos_of_nonneg one_pos (div_nonneg hd (mul_pos hCq (Real.rpow_pos_of_pos (hb r hr) _)).le)).ne'
  unfold weight
  exact (((continuousOn_const.mul hh).mul hp).div_const _).pow 2

/-- **One doubling interval**: the weight is integrable and positive, and the square root of its integral is at most
`2 · 2^q C_q f_{h(s₀)}/M`. -/
lemma interval_facts (hTr : QD.M6TraceClaim.Stmt) {η T Cpr q Cq : ℝ} {M : ℕ} (hM : 0 < M) (hη : 0 ≤ η)
    (hCpr : 1 ≤ Cpr) (hq : 1 ≤ q) (hCq : 0 < Cq) {s₀ s₁ : ℝ} (h01 : s₀ < s₁) (h1T : s₁ ≤ T)
    (hTlt : T < 1 + η) (hd : heightLength (1 - s₁) η ≤ 2 * heightLength (1 - s₀) η) (x y : Λ) :
    IntervalIntegrable (weight η Cpr q Cq M x y) MeasureTheory.volume s₀ s₁ ∧
      0 < ∫ r in s₀..s₁, weight η Cpr q Cq M x y r ∧
      √(∫ r in s₀..s₁, weight η Cpr q Cq M x y r) ≤ 2 * 2 ^ q * Cq * prof η Cpr q x y s₀ / M := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hCpq : 0 < Cpr * q := mul_pos (by linarith) (by linarith)
  have hb : ∀ r, r ≤ T → 0 < 1 - r + η := fun r hr => by linarith
  have hsub : Set.uIcc s₀ s₁ ⊆ Set.Iic T := by
    rw [Set.uIcc_of_le h01.le]
    exact fun r hr => hr.2.trans h1T
  have hint : IntervalIntegrable (weight η Cpr q Cq M x y) MeasureTheory.volume s₀ s₁ :=
    ((continuousOn_weight hCpq hTlt x y).mono hsub).intervalIntegrable
  refine ⟨hint, ?_, ?_⟩
  · refine intervalIntegral.intervalIntegral_pos_of_pos_on hint (fun r hr => ?_) h01
    have hrT : r ≤ T := hr.2.le.trans h1T
    unfold weight
    have := prof_pos hCpq (hb r hrT) x y
    have := Real.rpow_pos_of_pos (hb r hrT) (-(1 / 2 : ℝ))
    unfold heightLength
    positivity
  · obtain ⟨hhi, hhb, hfd⟩ := hTr.2.2 η s₀ s₀ s₁ hη le_rfl h01.le (hb s₁ h1T) hd
    set c : ℝ := Cq * 2 ^ q * prof η Cpr q x y s₀ / M with hc
    have hle : ∫ r in s₀..s₁, weight η Cpr q Cq M x y r ≤ ∫ r in s₀..s₁, c ^ 2 * heightLength (1 - r) η ^ 2 := by
      refine intervalIntegral.integral_mono_on h01.le hint (hhi.const_mul _) fun r hr => ?_
      have hrT : r ≤ T := hr.2.trans h1T
      have hdr : heightLength (1 - r) η ≤ 2 * heightLength (1 - s₀) η :=
        (height_mono hr.2 (hb s₁ h1T)).trans hd
      obtain ⟨-, -, h3⟩ := hTr.2.2 η s₀ s₀ r hη le_rfl hr.1 (hb r hrT) hdr
      have hf := h3 Cpr q hCpr hq x.1 y.1
      have hp0 := (prof_pos hCpq (hb r hrT) x y).le
      have hh0 : 0 ≤ heightLength (1 - r) η := (Real.rpow_pos_of_pos (hb r hrT) _).le
      unfold weight
      rw [hc]
      have e1 : (Cq * heightLength (1 - r) η * prof η Cpr q x y r / M) ^ 2 =
          (Cq * heightLength (1 - r) η / M) ^ 2 * prof η Cpr q x y r ^ 2 := by ring
      have e2 : (Cq * 2 ^ q * prof η Cpr q x y s₀ / M) ^ 2 * heightLength (1 - r) η ^ 2 =
          (Cq * heightLength (1 - r) η / M) ^ 2 * (2 ^ q * prof η Cpr q x y s₀) ^ 2 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hf 2) (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hle
    have hlog : 2 * Real.log 2 ≤ 4 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hc0 : 0 ≤ c := by
      have := prof_pos hCpq (hb s₀ (h01.le.trans h1T)) x y
      rw [hc]
      positivity
    have h4 : ∫ r in s₀..s₁, weight η Cpr q Cq M x y r ≤ (2 * c) ^ 2 := by
      refine hle.trans ((mul_le_mul_of_nonneg_left (hhb.trans hlog) (sq_nonneg c)).trans_eq ?_)
      ring
    refine (Real.sqrt_le_sqrt h4).trans_eq ?_
    rw [Real.sqrt_sq (by linarith), hc]
    ring

/-! ### Variance of `1 × 1` matrices and the chain of intervals -/

/-- **The chain of intervals**: increments from the start, from the bounds on each interval from its left endpoint. -/
lemma chain {Y : ℝ≥0 → ℂ} {τ : ℕ → ℝ} {c : ℝ} {K : ℕ} (hc : 0 ≤ c) (hτ0 : τ 0 = 0)
    (hτ : Monotone τ) {f : ℝ → ℝ} (hf0 : ∀ r, 0 ≤ r → r ≤ τ K → 0 ≤ f r)
    (hfm : ∀ r r', 0 ≤ r → r ≤ r' → r' ≤ τ K → f r ≤ f r')
    (hstep : ∀ k < K, ∀ r : ℝ≥0, τ k ≤ r → (r : ℝ) ≤ τ (k + 1) → ‖Y r - Y (τ k).toNNReal‖ ≤ c * f (τ k)) :
    ∀ k ≤ K, ∀ r : ℝ≥0, (r : ℝ) ≤ τ k → ‖Y r - Y 0‖ ≤ k * c * f r := by
  intro k
  induction k with
  | zero =>
    intro _ r hr
    rw [hτ0] at hr
    have : r = 0 := le_antisymm (by exact_mod_cast hr) zero_le
    subst this
    simp
  | succ k ih =>
    intro hk r hr
    have hτk0 : 0 ≤ τ k := hτ0 ▸ hτ (Nat.zero_le k)
    have hrK : (r : ℝ) ≤ τ K := hr.trans (hτ hk)
    have hfr := hf0 r r.coe_nonneg hrK
    by_cases hrk : (r : ℝ) ≤ τ k
    · refine (ih (by omega) r hrk).trans ?_
      push_cast
      nlinarith [mul_nonneg hc hfr]
    · push Not at hrk
      have h1 := hstep k (by omega) r hrk.le hr
      have h2 := ih (by omega) (τ k).toNNReal (by rw [Real.coe_toNNReal _ hτk0])
      rw [Real.coe_toNNReal _ hτk0] at h2
      have hm := hfm (τ k) r hτk0 hrk.le hrK
      calc ‖Y r - Y 0‖ ≤ ‖Y r - Y (τ k).toNNReal‖ + ‖Y (τ k).toNNReal - Y 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ c * f (τ k) + k * c * f (τ k) := add_le_add h1 h2
        _ = (k + 1) * c * f (τ k) := by ring
        _ ≤ (k + 1) * c * f r := mul_le_mul_of_nonneg_left hm (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) * c * f r := by push_cast; ring

/-! ### The maximal inequality on every doubling interval -/

/-- **(10.25) for one Itô integral**: outside an event of probability at most `K |Λ|² · 2e^{-M^{0.96}/2}`, every
increment of every entry up to `T` is at most `4K 2^q C_q M^{-0.52} f_{h(s)}(x,y)`. -/
theorem forcing_bound (hMax : QD.M6MaximumClaim.Stmt) (hTr : QD.M6TraceClaim.Stmt) {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {κ : Type} [Fintype κ] {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianFamily P ℱ W) {B : κ → ℝ≥0 → Ω → Matrix Λ Λ ℂ} {I : ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    (hI : IsItoIntegral P ℱ W B I) {η T Cpr q Cq : ℝ} {M K : ℕ} (hM : 0 < M) (hη : 0 ≤ η) (hT0 : 0 ≤ T)
    (hTlt : T < 1 + η) (hKT : T ≤ (1 + η) * (1 - 4⁻¹ ^ K)) (hCpr : 1 ≤ Cpr) (hq : 1 ≤ q) (hCq : 0 < Cq)
    (hvar : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ) ≤ T → ∀ x y, ∑ i, ‖B i t ω x y‖ ^ 2 ≤ weight η Cpr q Cq M x y t) :
    P {ω | ¬ ∀ s sa : ℝ≥0, (s : ℝ) ≤ T → sa ≤ s → ∀ x y,
        ‖I s ω x y - I sa ω x y‖ ≤ 4 * K * 2 ^ q * Cq * (M : ℝ) ^ (-0.52 : ℝ) * prof η Cpr q x y s} ≤
      ENNReal.ofReal (K * Fintype.card Λ ^ 2 * (2 * Real.exp (-(((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2))) := by
  classical
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hCpq : 0 < Cpr * q := mul_pos (by linarith) (by linarith)
  set u : ℝ := (M : ℝ) ^ (0.48 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hMr _
  set τ : ℕ → ℝ := dt η T with hτ
  have hτ0 : ∀ k, 0 ≤ τ k := dt_nonneg hη hT0
  have hτT : ∀ k, τ k ≤ T := dt_le η T
  have hb : ∀ r, r ≤ T → 0 < 1 - r + η := fun r hr => by linarith
  have hτc : ∀ k, ((τ k).toNNReal : ℝ) = τ k := fun k => Real.coe_toNNReal _ (hτ0 k)
  let L : Λ → Λ → Matrix Λ Λ ℂ →ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℂ := fun x y =>
    { toFun := fun Y => Matrix.of fun _ _ => Y x y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  set a : Λ → Λ → ℝ≥0 → ℝ := fun x y t => weight η Cpr q Cq M x y t with ha
  have hacont : ∀ x y, ContinuousOn (fun r : ℝ => a x y r.toNNReal) (Set.Iic T) := fun x y =>
    (continuousOn_weight hCpq hTlt x y).comp (NNReal.continuous_coe.comp continuous_real_toNNReal).continuousOn
      fun r hr => by
        change ((r.toNNReal : ℝ)) ≤ T
        rw [Real.coe_toNNReal']
        exact max_le hr hT0
  have hsub : ∀ k, Set.uIcc (τ k) (τ (k + 1)) ⊆ Set.Iic T := fun k r hr => hr.2.trans (sup_le (hτT _) (hτT _))
  set V : ℕ → Λ → Λ → ℝ := fun k x y => timeIntegral (a x y) (τ k).toNNReal (τ (k + 1)).toNNReal with hV
  have hVeq : ∀ k x y, V k x y = ∫ r in τ k..τ (k + 1), weight η Cpr q Cq M x y r := by
    intro k x y
    simp only [hV, timeIntegral, hτc, ha]
    refine intervalIntegral.integral_congr fun r hr => ?_
    have h0 : 0 ≤ r := (le_inf (hτ0 k) (hτ0 (k + 1))).trans hr.1
    simp only [Real.coe_toNNReal r h0]
  set Ev : Fin K × Λ × Λ → Set Ω := fun j => {ω | τ j.1 < τ (j.1 + 1) ∧
      ENNReal.ofReal (u * √(V j.1 j.2.1 j.2.2)) ≤
        ⨆ s ∈ Set.Icc (τ j.1).toNNReal (τ (j.1 + 1)).toNNReal,
          ‖L j.2.1 j.2.2 (I s ω) - L j.2.1 j.2.2 (I (τ j.1).toNNReal ω)‖ₑ} with hEv
  have hPEv : ∀ j, P (Ev j) ≤ ENNReal.ofReal (2 * Real.exp (-(u ^ 2) / 2)) := by
    rintro ⟨k, x, y⟩
    by_cases hk : τ k < τ (k + 1)
    swap
    · have e : Ev ⟨k, x, y⟩ = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hk hω.1
      rw [e, measure_empty]
      exact zero_le
    obtain ⟨-, hpos, -⟩ := interval_facts hTr hM hη hCpr hq hCq hk (hτT (k + 1)) hTlt (dt_double hη hTlt k) x y
    have haint : IntervalIntegrable (fun r : ℝ => a x y r.toNNReal) volume ((τ k).toNNReal : ℝ)
        ((τ (k + 1)).toNNReal : ℝ) := by
      rw [hτc, hτc]
      exact ((hacont x y).mono (hsub k)).intervalIntegrable
    have hvar' : ∀ᵐ ω ∂P, ∀ s, (τ k).toNNReal ≤ s → s ≤ (τ (k + 1)).toNNReal →
        familyVariance (fun i => L x y (B i s ω)) ≤ a x y s := by
      filter_upwards [hvar] with ω hω s _ hs
      have hsT : (s : ℝ) ≤ T := by
        have h1 := NNReal.coe_le_coe.2 hs
        rw [hτc] at h1
        exact h1.trans (hτT _)
      exact (QD.Lib.familyVariance_scalar_le (fun i => B i s ω x y)).trans (hω s hsT x y)
    have hV0 : 0 < timeIntegral (a x y) (τ k).toNNReal (τ (k + 1)).toNNReal := by
      change 0 < V k x y
      rw [hVeq]
      exact hpos
    have h1 := hMax Ω mΩ P ℱ κ W hW (Fin 1) (Fin 1) (fun i t ω => L x y (B i t ω)) (fun t ω => L x y (I t ω))
      (QD.Lib.Ito.isItoIntegral_linearMap hI (L x y)) (τ k).toNNReal (τ (k + 1)).toNNReal (a x y)
      (Real.toNNReal_le_toNNReal hk.le) haint hV0 hvar' u hu0
    refine le_trans (measure_mono fun ω hω => hω.2) (h1.trans_eq ?_)
    simp only [Fintype.card_fin]
    norm_num
  have hbad : {ω | ¬ ∀ s sa : ℝ≥0, (s : ℝ) ≤ T → sa ≤ s → ∀ x y,
      ‖I s ω x y - I sa ω x y‖ ≤ 4 * K * 2 ^ q * Cq * (M : ℝ) ^ (-0.52 : ℝ) * prof η Cpr q x y s} ⊆ ⋃ j, Ev j := by
    intro ω hω
    by_contra hnot
    refine hω fun s sa hsT hsa x y => ?_
    set c : ℝ := 2 * 2 ^ q * Cq * (M : ℝ) ^ (-0.52 : ℝ) with hc
    have hc0 : 0 ≤ c := by positivity
    have hstep : ∀ k < K, ∀ r : ℝ≥0, τ k ≤ r → (r : ℝ) ≤ τ (k + 1) →
        ‖I r ω x y - I (τ k).toNNReal ω x y‖ ≤ c * prof η Cpr q x y (τ k) := by
      intro k hk r hr1 hr2
      by_cases hkk : τ k < τ (k + 1)
      swap
      · have e1 : (r : ℝ) = τ k := le_antisymm (hr2.trans (not_lt.1 hkk)) hr1
        have hr' : r = (τ k).toNNReal := by rw [← e1, Real.toNNReal_coe]
        rw [hr', sub_self, norm_zero]
        have := prof_pos hCpq (hb _ (hτT k)) x y
        positivity
      obtain ⟨-, -, hsq⟩ := interval_facts hTr hM hη hCpr hq hCq hkk (hτT (k + 1)) hTlt (dt_double hη hTlt k) x y
      have h1 : ¬ ENNReal.ofReal (u * √(V k x y)) ≤ ⨆ s ∈ Set.Icc (τ k).toNNReal (τ (k + 1)).toNNReal,
          ‖L x y (I s ω) - L x y (I (τ k).toNNReal ω)‖ₑ :=
        fun h => hnot (Set.mem_iUnion.2 ⟨⟨⟨k, hk⟩, x, y⟩, hkk, h⟩)
      have hmem : r ∈ Set.Icc (τ k).toNNReal (τ (k + 1)).toNNReal :=
        ⟨Real.toNNReal_le_iff_le_coe.2 hr1, (Real.le_toNNReal_iff_coe_le (hτ0 _)).2 hr2⟩
      have h2 : ‖L x y (I r ω) - L x y (I (τ k).toNNReal ω)‖ₑ < ENNReal.ofReal (u * √(V k x y)) :=
        lt_of_le_of_lt (le_iSup₂ (f := fun s (_ : s ∈ Set.Icc (τ k).toNNReal (τ (k + 1)).toNNReal) =>
          ‖L x y (I s ω) - L x y (I (τ k).toNNReal ω)‖ₑ) r hmem) (not_le.1 h1)
      rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)] at h2
      have h3 : ‖I r ω x y - I (τ k).toNNReal ω x y‖ ≤ ‖L x y (I r ω) - L x y (I (τ k).toNNReal ω)‖ :=
        QD.Lib.Walk.norm_entry_le_norm (L x y (I r ω) - L x y (I (τ k).toNNReal ω)) 0 0
      rw [hVeq] at h2
      refine h3.trans (h2.le.trans ((mul_le_mul_of_nonneg_left hsq hu0.le).trans_eq ?_))
      rw [hu, hc, show (-0.52 : ℝ) = 0.48 - 1 by norm_num, Real.rpow_sub hMr, Real.rpow_one]
      ring
    have hτK : τ K = T := dt_last hKT
    have hch := chain (Y := fun r => I r ω x y) hc0 (dt_zero hT0) (dt_mono hη)
      (fun r _ hr => (prof_pos hCpq (hb r (hτK ▸ hr)) x y).le)
      (fun r r' _ hrr hr' => prof_mono hCpq (by linarith) hrr (hb r' (hτK ▸ hr')) x y) hstep K le_rfl
    have hsaT : (sa : ℝ) ≤ T := (NNReal.coe_le_coe.2 hsa).trans hsT
    have h1 := hch s (hsT.trans_eq hτK.symm)
    have h2 := hch sa (hsaT.trans_eq hτK.symm)
    have hm := prof_mono hCpq (by linarith) (NNReal.coe_le_coe.2 hsa) (hb s hsT) x y
    have hK0 : (0 : ℝ) ≤ K * c := by positivity
    calc ‖I s ω x y - I sa ω x y‖ ≤ ‖I s ω x y - I 0 ω x y‖ + ‖I sa ω x y - I 0 ω x y‖ := by
          rw [norm_sub_rev (I sa ω x y)]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ K * c * prof η Cpr q x y s + K * c * prof η Cpr q x y sa := add_le_add h1 h2
      _ ≤ K * c * prof η Cpr q x y s + K * c * prof η Cpr q x y s := by gcongr
      _ = 4 * K * 2 ^ q * Cq * (M : ℝ) ^ (-0.52 : ℝ) * prof η Cpr q x y s := by rw [hc]; ring
  refine (measure_mono hbad).trans ((measure_iUnion_fintype_le P Ev).trans
    ((Finset.sum_le_sum fun j _ => hPEv j).trans_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  ring

end QD.M6Repeated
