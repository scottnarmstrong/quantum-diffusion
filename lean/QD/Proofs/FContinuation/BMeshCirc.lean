module

public import QD.Proofs.FContinuation.BMeshCont
public import QD.Proofs.FContinuation.BMeshForm
public import QD.Lib.Walk
public import QD.Lib.Transforms
public import QD.Lib.PairBounds
public import QD.Lib.FContinuationShared

/-!
# Proposition 11.5, Step 4: the centred matrix at two final times, and the diagonal

proof of Proposition 11.5. The scalar multipliers `c_τ = τ/(Δ + τv_*)` and `α_τ = Δ/(Δ + τv_*)` of (11.2)
change by `O(δ)` between `τ' = τ₂ - δ` and `τ₂` when `|Δ + τv_*| ≥ 1/K` (`scalar_bounds`, "bounded by `C/(|Δ| + τ')`"), hence so
does `C°_τ` when the datum moves from `𝒴` at `τ'` to `Y` at `τ₂` (`norm_centredCirc_sub_le`). Restoring the diagonal
`α_τ diag(T_τᵗ𝟙)` of two data costs at most `C_s² ‖𝒬ᵗ(v₂ - v₁)‖_∞` in `‖·‖_τ` when `|Δ| + τ ≤ C_s |Δ + τv_*|`
(`relNorm_restore_le`; "`|α_τ| ≤ C|Δ|/(|Δ| + τ)` and `ℰ_τ ⪰ |Δ|/(|Δ| + τ)`"). The averaging matrix of a grid has norm at most one
and averages bounded vectors (`QD.Lib.PairBounds.norm_cellAverage_le`, `QD.Lib.FContinuationShared.norm_cellAverage_mulVec_apply_le`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ENNReal ComplexOrder

namespace QD.FContinuation

open QD.Lib

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The scalar multipliers -/

/-- `x/(ab) ≤ x K²` for `Ka, Kb ≥ 1`. -/
lemma div_mul_le_of {x a b K : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K) (ha : 1 ≤ K * a) (hb : 1 ≤ K * b) :
    x / (a * b) ≤ x * K ^ 2 := by
  have ha0 : 0 < a := by
    by_contra h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hK (not_lt.1 h)]
  have hb0 : 0 < b := by
    by_contra h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hK (not_lt.1 h)]
  rw [div_le_iff₀ (mul_pos ha0 hb0)]
  have h := mul_le_mul ha hb zero_le_one (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h hx]

/-- **The scalar multipliers** at `τ₂ = τ' + δ` and `τ'`. -/
lemma scalar_bounds {Δ v : ℂ} {τ' δ K : ℝ} (hτ' : 0 ≤ τ') (hδ : 0 ≤ δ) (h1 : τ' + δ ≤ 1) (hK : 1 ≤ K)
    (hΔ : ‖Δ‖ ≤ K) (hv : ‖v‖ ≤ K) (hd₂ : 1 ≤ K * ‖Δ + ((τ' + δ : ℝ) : ℂ) * v‖) (hd' : 1 ≤ K * ‖Δ + (τ' : ℂ) * v‖) :
    ‖((τ' + δ : ℝ) : ℂ) / (Δ + ((τ' + δ : ℝ) : ℂ) * v)‖ ≤ K ∧ ‖(τ' : ℂ) / (Δ + (τ' : ℂ) * v)‖ ≤ K ∧
      ‖Δ / (Δ + (τ' : ℂ) * v)‖ ≤ K ^ 2 ∧
      ‖((τ' + δ : ℝ) : ℂ) / (Δ + ((τ' + δ : ℝ) : ℂ) * v) - (τ' : ℂ) / (Δ + (τ' : ℂ) * v)‖ ≤ δ * K ^ 3 ∧
      ‖Δ / (Δ + ((τ' + δ : ℝ) : ℂ) * v) - Δ / (Δ + (τ' : ℂ) * v)‖ ≤ δ * K ^ 4 := by
  set D₂ := Δ + ((τ' + δ : ℝ) : ℂ) * v
  set D' := Δ + (τ' : ℂ) * v
  have hK0 : 0 ≤ K := by linarith
  have hn₂ : D₂ ≠ 0 := fun h => by rw [h, norm_zero, mul_zero] at hd₂; linarith
  have hn' : D' ≠ 0 := fun h => by rw [h, norm_zero, mul_zero] at hd'; linarith
  have hp₂ : 0 < ‖D₂‖ := norm_pos_iff.2 hn₂
  have hp' : 0 < ‖D'‖ := norm_pos_iff.2 hn'
  have one : ∀ {x d : ℝ}, 0 ≤ x → 0 < d → 1 ≤ K * d → x / d ≤ x * K := fun {x d} hx hd h => by
    rw [div_le_iff₀ hd]
    nlinarith
  have hτ2n : ‖((τ' + δ : ℝ) : ℂ)‖ = τ' + δ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hτn : ‖(τ' : ℂ)‖ = τ' := by rw [Complex.norm_real, Real.norm_of_nonneg hτ']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_div, hτ2n]
    exact (one (by linarith) hp₂ hd₂).trans (by nlinarith)
  · rw [norm_div, hτn]
    exact (one hτ' hp' hd').trans (by nlinarith)
  · rw [norm_div]
    refine (one (norm_nonneg _) hp' hd').trans ?_
    nlinarith
  · rw [div_sub_div _ _ hn₂ hn', norm_div, norm_mul]
    have e : ((τ' + δ : ℝ) : ℂ) * D' - D₂ * (τ' : ℂ) = (δ : ℂ) * Δ := by
      simp only [D₂, D']
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ]
    refine (div_mul_le_of (by positivity) hK0 hd₂ hd').trans ?_
    have := mul_le_mul_of_nonneg_left hΔ hδ
    nlinarith [sq_nonneg K]
  · rw [div_sub_div _ _ hn₂ hn', norm_div, norm_mul]
    have e : Δ * D' - D₂ * Δ = -((δ : ℂ) * v * Δ) := by
      simp only [D₂, D']
      push_cast
      ring
    rw [e, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ]
    refine (div_mul_le_of (by positivity) hK0 hd₂ hd').trans ?_
    have h3 : δ * ‖v‖ * ‖Δ‖ ≤ δ * K * K :=
      mul_le_mul (mul_le_mul_of_nonneg_left hv hδ) hΔ (norm_nonneg _) (by positivity)
    have h4 : δ * ‖v‖ * ‖Δ‖ * K ^ 2 ≤ δ * K * K * K ^ 2 := mul_le_mul_of_nonneg_right h3 (by positivity)
    nlinarith

/-! ### The centred matrix -/

/-- `T_τ` with the multiplier `c` and `W = diag(v - v_*) 𝒬`. -/
lemma transformT_eq (𝒬 : Matrix n n ℂ) (τ : ℝ) (Δ vs : ℂ) (v : n → ℂ) :
    transformT 𝒬 τ Δ vs v = 1 + ((τ : ℂ) / (Δ + τ * vs)) • (Matrix.diagonal (fun x => v x - vs) * 𝒬) := rfl

/-- `diag(T_τᵗ 𝟙)` with the multiplier `c`. -/
lemma diag_transformT (c : ℂ) (W : Matrix n n ℂ) :
    Matrix.diagonal ((1 + c • W)ᵀ *ᵥ fun _ => 1) = 1 + c • Matrix.diagonal (Wᵀ *ᵥ fun _ => 1) := by
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
  rfl

/-- **The change of `C°_τ`** between `(τ₂, Y)` and `(τ', 𝒴)` for one trace `v`, with all sizes at most `B ≥ 1` and all
changes at most `ε`. -/
lemma norm_centredCirc_sub_le {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1) {c₂ c' α₂ α' : ℂ} {W Y 𝒴 : Matrix n n ℂ}
    {τ₂ τ' B ε : ℝ} (hB : 1 ≤ B) (hW : ‖W‖ ≤ B) (hu : ∀ x, ‖(Wᵀ *ᵥ fun _ => (1 : ℂ)) x‖ ≤ B) (hc₂ : ‖c₂‖ ≤ B)
    (hc' : ‖c'‖ ≤ B) (hα' : ‖α'‖ ≤ B) (hcd : ‖c₂ - c'‖ ≤ ε) (hαd : ‖α₂ - α'‖ ≤ ε) (hX₂ : ‖(τ₂ : ℂ) • Y‖ ≤ B)
    (hX' : ‖(τ' : ℂ) • 𝒴‖ ≤ B) (hXd : ‖(τ₂ : ℂ) • Y - (τ' : ℂ) • 𝒴‖ ≤ ε) :
    ‖(centredC S τ₂ Y (1 + c₂ • W) - α₂ • Matrix.diagonal ((1 + c₂ • W)ᵀ *ᵥ fun _ => 1)) -
      (centredC S τ' 𝒴 (1 + c' • W) - α' • Matrix.diagonal ((1 + c' • W)ᵀ *ᵥ fun _ => 1))‖ ≤ 15 * B ^ 4 * ε := by
  have hB0 : 0 ≤ B := by linarith
  have hε : 0 ≤ ε := (norm_nonneg _).trans hcd
  have hB2 : 1 + B * B ≤ 2 * B ^ 2 := by nlinarith
  have hcW : ∀ c : ℂ, ‖c‖ ≤ B → ‖c • W‖ ≤ B * B := fun c hc => by
    rw [norm_smul]
    exact mul_le_mul hc hW (norm_nonneg _) hB0
  have hT : ∀ c : ℂ, ‖c‖ ≤ B → ‖1 + c • W‖ ≤ 2 * B ^ 2 := fun c hc =>
    (norm_one_add_le (hcW c hc)).trans hB2
  have hSW : ∀ c : ℂ, ‖c‖ ≤ B → ‖(transformS S (1 + c • W))ᵀ‖ ≤ 2 * B ^ 2 := fun c hc => by
    refine (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans ?_
    rw [transformS, add_sub_cancel_left]
    refine (norm_one_add_le ((norm_mul_le _ _).trans ?_)).trans hB2
    exact (mul_le_of_le_one_left (norm_nonneg _) hS).trans (hcW c hc)
  have hdW : ‖(c₂ - c') • W‖ ≤ ε * B := by
    rw [norm_smul]
    exact mul_le_mul hcd hW (norm_nonneg _) hε
  have hTd : ‖(1 + c₂ • W) - (1 + c' • W)‖ ≤ ε * B := by
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    exact hdW
  have hSd : ‖(transformS S (1 + c₂ • W))ᵀ - (transformS S (1 + c' • W))ᵀ‖ ≤ ε * B := by
    rw [← Matrix.transpose_sub]
    refine (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans ?_
    rw [transformS, transformS, add_sub_cancel_left, add_sub_cancel_left, add_sub_add_left_eq_sub, ← mul_sub,
      ← sub_smul]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hS).trans hdW)
  have hBm : ∀ (t : ℝ) (X : Matrix n n ℂ), ‖(t : ℂ) • X‖ ≤ B → ‖1 - (t : ℂ) • (X * cplx S)‖ ≤ 2 * B := by
    intro t X h
    rw [← smul_mul_assoc]
    refine (norm_one_sub_le ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hS).trans h))).trans ?_
    linarith
  have hBd : ‖(1 - (τ₂ : ℂ) • (Y * cplx S)) - (1 - (τ' : ℂ) • (𝒴 * cplx S))‖ ≤ ε := by
    rw [sub_sub_sub_cancel_left, ← smul_mul_assoc, ← smul_mul_assoc, ← sub_mul]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hS).trans ?_)
    rw [norm_sub_rev]
    exact hXd
  have hC := norm_mul3_sub_le (hSW c₂ hc₂) (hBm τ₂ Y hX₂) (hT c₂ hc₂) (hSW c' hc') (hBm τ' 𝒴 hX') hSd hBd hTd
  -- the diagonals
  have hD : ∀ c : ℂ, ‖c‖ ≤ B → ‖Matrix.diagonal ((1 + c • W)ᵀ *ᵥ fun _ => 1)‖ ≤ 2 * B ^ 2 := fun c hc => by
    rw [diag_transformT]
    refine (norm_one_add_le ?_).trans hB2
    rw [norm_smul]
    exact mul_le_mul hc (norm_diagonal_le hB0 hu) (norm_nonneg _) hB0
  have hDd : ‖Matrix.diagonal ((1 + c₂ • W)ᵀ *ᵥ fun _ => 1) - Matrix.diagonal ((1 + c' • W)ᵀ *ᵥ fun _ => 1)‖ ≤
      ε * B := by
    rw [diag_transformT, diag_transformT, add_sub_add_left_eq_sub, ← sub_smul, norm_smul]
    exact mul_le_mul hcd (norm_diagonal_le hB0 hu) (norm_nonneg _) hε
  have hα : ‖α₂ • Matrix.diagonal ((1 + c₂ • W)ᵀ *ᵥ fun _ => 1) - α' • Matrix.diagonal ((1 + c' • W)ᵀ *ᵥ fun _ => 1)‖
      ≤ ε * (2 * B ^ 2) + B * (ε * B) := by
    have e : α₂ • Matrix.diagonal ((1 + c₂ • W)ᵀ *ᵥ fun _ => 1) - α' • Matrix.diagonal ((1 + c' • W)ᵀ *ᵥ fun _ => 1) =
        (α₂ - α') • Matrix.diagonal ((1 + c₂ • W)ᵀ *ᵥ fun _ => 1) +
          α' • (Matrix.diagonal ((1 + c₂ • W)ᵀ *ᵥ fun _ => 1) - Matrix.diagonal ((1 + c' • W)ᵀ *ᵥ fun _ => 1)) := by
      rw [sub_smul, smul_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul]
    · exact mul_le_mul hαd (hD c₂ hc₂) (norm_nonneg _) hε
    · exact mul_le_mul hα' hDd (norm_nonneg _) hB0
  have e : (centredC S τ₂ Y (1 + c₂ • W) - α₂ • Matrix.diagonal ((1 + c₂ • W)ᵀ *ᵥ fun _ => 1)) -
      (centredC S τ' 𝒴 (1 + c' • W) - α' • Matrix.diagonal ((1 + c' • W)ᵀ *ᵥ fun _ => 1)) =
      (centredC S τ₂ Y (1 + c₂ • W) - centredC S τ' 𝒴 (1 + c' • W)) -
        (α₂ • Matrix.diagonal ((1 + c₂ • W)ᵀ *ᵥ fun _ => 1) - α' • Matrix.diagonal ((1 + c' • W)ᵀ *ᵥ fun _ => 1)) := by
    abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  unfold centredC
  have hB4 : B ^ 2 ≤ B ^ 4 := pow_le_pow_right₀ hB (by norm_num)
  have h1 : ε * B * (2 * B) * (2 * B ^ 2) + 2 * B ^ 2 * ε * (2 * B ^ 2) + 2 * B ^ 2 * (2 * B) * (ε * B) =
      12 * B ^ 4 * ε := by ring
  have h2 : ε * (2 * B ^ 2) + B * (ε * B) = 3 * B ^ 2 * ε := by ring
  have h3 : 3 * B ^ 2 * ε ≤ 3 * B ^ 4 * ε := by nlinarith
  linarith

/-! ### Restoring the diagonal -/

/-- **Restoring the diagonal** (proof of Proposition 11.5): for two traces `v₂`, `v₁` at the same `τ`,
the diagonals
`α_τ diag(T_τᵗ𝟙)` differ by a matrix of relative norm at most `C_s² ‖𝒬ᵗ(v₂ - v₁)‖_∞`. -/
lemma relNorm_restore_le {S : Matrix n n ℝ} (hL : (1 - cplx S).PosSemidef) (𝒬 : Matrix n n ℂ) {τ : ℝ} {Δ vs : ℂ}
    {v₂ v₁ : n → ℂ} {Cs dv : ℝ} (hτ : 0 ≤ τ) (hdv : 0 ≤ dv) (hCs : ‖Δ‖ + τ ≤ Cs * ‖Δ + (τ : ℂ) * vs‖)
    (hq : ∀ x, ‖(𝒬ᵀ *ᵥ fun y => v₂ y - v₁ y) x‖ ≤ dv) :
    relNorm (energyForm S τ ‖Δ‖)
        (alphaTau τ Δ vs • Matrix.diagonal ((transformT 𝒬 τ Δ vs v₂)ᵀ *ᵥ fun _ => 1) -
          alphaTau τ Δ vs • Matrix.diagonal ((transformT 𝒬 τ Δ vs v₁)ᵀ *ᵥ fun _ => 1)) ≤
      ENNReal.ofReal (Cs ^ 2 * dv) := by
  set c : ℂ := (τ : ℂ) / (Δ + τ * vs)
  have e : alphaTau τ Δ vs • Matrix.diagonal ((transformT 𝒬 τ Δ vs v₂)ᵀ *ᵥ fun _ => 1) -
      alphaTau τ Δ vs • Matrix.diagonal ((transformT 𝒬 τ Δ vs v₁)ᵀ *ᵥ fun _ => 1) =
      Matrix.diagonal (fun x => alphaTau τ Δ vs * c * (𝒬ᵀ *ᵥ fun y => v₂ y - v₁ y) x) := by
    have hw : ∀ v : n → ℂ, (Matrix.diagonal (fun x => v x - vs) * 𝒬)ᵀ *ᵥ (fun _ => (1 : ℂ)) =
        𝒬ᵀ *ᵥ (fun x => v x - vs) := by
      intro v
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec]
      congr 1
      ext x
      simp [Matrix.mulVec_diagonal]
    have hd : ∀ v : n → ℂ, Matrix.diagonal ((transformT 𝒬 τ Δ vs v)ᵀ *ᵥ fun _ => 1) =
        1 + c • Matrix.diagonal (𝒬ᵀ *ᵥ fun x => v x - vs) := by
      intro v
      rw [transformT_eq, diag_transformT, hw]
    have hsub : ∀ x, (𝒬ᵀ *ᵥ (fun y => v₂ y - vs)) x - (𝒬ᵀ *ᵥ fun y => v₁ y - vs) x =
        (𝒬ᵀ *ᵥ fun y => v₂ y - v₁ y) x := by
      intro x
      have e1 : (fun y => v₂ y - vs) - (fun y => v₁ y - vs) = fun y => v₂ y - v₁ y := by
        ext y
        simp
      rw [← Pi.sub_apply, ← Matrix.mulVec_sub, e1]
    rw [hd, hd, ← smul_sub, add_sub_add_left_eq_sub, ← smul_sub, Matrix.diagonal_sub, ← Matrix.diagonal_smul,
      ← Matrix.diagonal_smul]
    congr 1
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, hsub]
    ring
  rw [e]
  rcases (norm_nonneg Δ).eq_or_lt with h0 | h0
  · have hΔ : Δ = 0 := norm_eq_zero.1 h0.symm
    simp [alphaTau, hΔ, Matrix.diagonal_zero, Transforms.relNorm_zero]
  · have hD : 0 < ‖Δ + (τ : ℂ) * vs‖ := by
      by_contra h
      have : ‖Δ + (τ : ℂ) * vs‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
      rw [this, mul_zero] at hCs
      linarith
    have hr : 0 < ‖Δ‖ / (‖Δ‖ + τ) := div_pos h0 (by linarith)
    have hM : 0 ≤ ‖alphaTau τ Δ vs * c‖ * dv := by positivity
    refine (relNorm_diagonal_le hM hr (fun x => ?_) (energyForm_lower hL h0 hτ)).trans (ENNReal.ofReal_le_ofReal ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hq x) (norm_nonneg _)
    · have hαc : ‖alphaTau τ Δ vs * c‖ = ‖Δ‖ * τ / ‖Δ + (τ : ℂ) * vs‖ ^ 2 := by
        rw [alphaTau, norm_mul, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hτ]
        ring
      rw [hαc, div_div_eq_mul_div, div_le_iff₀ h0]
      have hsq : (‖Δ‖ + τ) ^ 2 ≤ Cs ^ 2 * ‖Δ + (τ : ℂ) * vs‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by linarith) hCs 2
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hD 2)]
      have h1 : τ * (‖Δ‖ + τ) ≤ (‖Δ‖ + τ) ^ 2 := by nlinarith
      calc ‖Δ‖ * τ * dv * (‖Δ‖ + τ) = (‖Δ‖ * dv) * (τ * (‖Δ‖ + τ)) := by ring
        _ ≤ (‖Δ‖ * dv) * (Cs ^ 2 * ‖Δ + (τ : ℂ) * vs‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans hsq) (mul_nonneg h0.le hdv)
        _ = Cs ^ 2 * dv * ‖Δ‖ * ‖Δ + (τ : ℂ) * vs‖ ^ 2 := by ring

/-! ### The averaging matrix of a grid -/

end QD.FContinuation
