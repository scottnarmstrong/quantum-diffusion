module

public import QD.Proofs.Schatten.Far
public import QD.Proofs.Schatten.Bridge

/-!
# Arithmetic for the final estimates of Lemma 8.18

The bounds of the factors `Φ_j` used in Step 3 ((8.22) and the Schatten test), the constants of the cut, the forcing as a
function of the concatenations, the rank, and the coefficients of the linear term and the martingale (proof of Lemma 8.18).
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QD.Schatten

open QD.Lib.SchattenNorm

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Equality of the noise directions is decidable (instance search does not see it through the product with `Bool`). -/
instance instDecidableEqCubeDirection : DecidableEq (CubeDirection Λ M) :=
  @instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ (@instDecidableEqProd _ _ (inferInstance : DecidableEq (SiteOffIndex Λ M)) inferInstance)
      inferInstance)

/-- The bound of `‖P Φ_j‖_{2q_pol}` used in Step 3: the Schatten test for `j = k`, (8.22) for `|j| ≤ q`. -/
noncomputable def bndF (f h Cop : ℝ) (q : ℕ) (k j : Fin 3 → ℕ) : ℝ :=
  if j = k then f * h ^ 2 else if multiIndexAbs j ≤ q then
    Cop * f ^ (1 / 10 + 9 / 10 * (multiIndexAbs j : ℝ) / q) * h ^ 2 else f * h ^ 2

lemma bndF_self (f h Cop : ℝ) (q : ℕ) (k : Fin 3 → ℕ) : bndF f h Cop q k k = f * h ^ 2 := by
  simp [bndF]

lemma bndF_facts {f h Cop : ℝ} {q : ℕ} {k : Fin 3 → ℕ} (hf : 1 ≤ f) (hCop : 0 ≤ Cop) (hqk : q ≤ multiIndexAbs k)
    (j : Fin 3 → ℕ) :
    0 ≤ 6 * bndF f h Cop q k j ∧ 6 * bndF f h Cop q k j ≤ 6 * (Cop + 1) * f * h ^ 2 ∧
      (multiIndexAbs j < q → 6 * bndF f h Cop q k j ≤ 6 * Cop * f ^ (1 - (9 / 10 : ℝ) / q) * h ^ 2) := by
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  have hf0 : 0 ≤ f := by linarith
  have hfh : 0 ≤ Cop * (f * h ^ 2) := mul_nonneg hCop (mul_nonneg hf0 hh2)
  unfold bndF
  by_cases hjk : j = k
  · subst hjk
    simp only [ite_true]
    exact ⟨by positivity, by nlinarith, fun hlt => by omega⟩
  · by_cases hjq : multiIndexAbs j ≤ q
    · simp only [hjk, hjq, ite_true, ite_false]
      have h1 := rpow_opexp_le_one hf hjq
      have h0 : 0 ≤ f ^ (1 / 10 + 9 / 10 * (multiIndexAbs j : ℝ) / q) := Real.rpow_nonneg hf0 _
      refine ⟨by positivity, ?_, fun hlt => ?_⟩
      · have h2 : Cop * f ^ (1 / 10 + 9 / 10 * (multiIndexAbs j : ℝ) / q) ≤ (Cop + 1) * f := by nlinarith
        have := mul_le_mul_of_nonneg_right h2 hh2
        linarith
      · have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rpow_opexp_le_mix hf hlt) hCop) hh2
        linarith
    · simp only [hjk, hjq, ite_false]
      exact ⟨by positivity, by nlinarith, fun hlt => by omega⟩

lemma parts_le {a b c d L : ℝ} (h : a + b + c + d ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a ≤ L ∧ b ≤ L ∧ c ≤ L ∧ d ≤ L :=
  ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma ka_le {Ka R L : ℝ} (h1 : 64 * Ka ^ 2 ≤ L) (hR : R ^ 2 ≤ L) : Ka * R ≤ L / 8 := by
  have hL : 0 ≤ L := le_trans (by positivity) hR
  have h6 : (Ka * R) ^ 2 ≤ (L / 8) ^ 2 := by
    rw [mul_pow]
    have := mul_le_mul h1 hR (by positivity) hL
    nlinarith
  nlinarith

lemma kb_le {κ Cop CqC f : ℝ} {q : ℕ} (hf : 0 < f) (hK : 4 * (2 * κ * (6 * Cop) * CqC) ≤ f ^ ((9 / 10 : ℝ) / q)) :
    2 * κ * (6 * Cop) * CqC * f ^ (1 - (9 / 10 : ℝ) / q) ≤ f / 4 := by
  have h8 : f ^ ((9 / 10 : ℝ) / q) * f ^ (1 - (9 / 10 : ℝ) / q) = f := by
    rw [← Real.rpow_add hf]
    simp
  have h9 := Real.rpow_nonneg hf.le (1 - (9 / 10 : ℝ) / q)
  have := mul_le_mul_of_nonneg_right hK h9
  linarith

lemma cut_total {r E τ K T : ℝ} (hr : r ≤ E + τ) (hE : E ≤ (K + 3 / 4) * T) (hτ : τ ≤ 1 / 4) (hT : 1 ≤ T) :
    r ≤ (K + 1) * T := by
  linarith

lemma one_le_T {ht f h : ℝ} (hht : 1 ≤ ht) (hf : 1 ≤ f) (hh : 1 ≤ h) : 1 ≤ ht * f * h ^ 2 := by
  have h1 : 1 ≤ ht * f := one_le_mul_of_one_le_of_one_le hht hf
  have h2 : 1 ≤ h ^ 2 := one_le_pow₀ hh
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ ht * f * h ^ 2 := mul_le_mul h1 h2 zero_le_one (by linarith)

lemma forcing_eq {qp : ℝ} (hq : 0 < qp) {γK : ℝ} (hγ : 0 ≤ γK) (B : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    max (schattenNorm qp (∑ i, (((γK : ℝ) : ℂ) • B i)ᴴ * (((γK : ℝ) : ℂ) • B i)))
      (schattenNorm qp (∑ i, (((γK : ℝ) : ℂ) • B i) * (((γK : ℝ) : ℂ) • B i)ᴴ)) =
      max ((γK * cnorm qp B) ^ 2) ((γK * rnorm qp B) ^ 2) := by
  have h1 := schattenNorm_sum_conjTranspose_mul hq (fun i => ((γK : ℝ) : ℂ) • B i)
  have h2 := schattenNorm_sum_mul_conjTranspose hq (fun i => ((γK : ℝ) : ℂ) • B i)
  rw [h1, h2, cnorm_smul hq, rnorm_smul hq, Complex.norm_real, Real.norm_of_nonneg hγ]

lemma restrict_schatten_le (Λ' : Finset (Fin 3 → ℤ)) (left : Bool) (X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {p B : ℝ}
    (h1 : schattenNorm p (orbProjSet M Λ' * X) ≤ B) (h2 : schattenNorm p (X * orbProjSet M Λ') ≤ B) :
    schattenNorm p ((if left then orbProjSet M Λ' else 1) * X * (if left then 1 else orbProjSet M Λ')) ≤ B := by
  cases left
  · simpa using h2
  · simpa using h1

lemma gamma1_le {Γ1 rk N f γK h : ℝ} (hΓ : Γ1 ≤ 2 * rk * N) (hrk0 : 0 ≤ rk) (hrk : rk ≤ f ^ (1 / 20 : ℝ))
    (hN0 : 0 ≤ N) (hN : N ≤ γK * (f * h ^ 2)) : Γ1 ≤ 2 * f ^ (1 / 20 : ℝ) * (γK * (f * h ^ 2)) :=
  hΓ.trans (mul_le_mul (mul_le_mul_of_nonneg_left hrk two_pos.le) hN hN0 (by linarith))

lemma rank_rpow_le (Λ' : Finset (Fin 3 → ℤ)) (left : Bool) (X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (q : ℕ) :
    ((((if left then orbProjSet M Λ' else 1) * X * (if left then 1 else orbProjSet M Λ')).rank : ℝ)) ^ (1 / (2 * q : ℝ)) ≤
      ((M : ℝ) * Λ'.card) ^ (1 / (2 * (q : ℝ))) := by
  apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by positivity)
  have := rank_restrict_le Λ' left X
  exact_mod_cast this

lemma restrict_one (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) {γ : ℕ → ℝ} (k : Fin 3 → ℕ) (hγ : γ (multiIndexAbs k) ≠ 0)
    (Pl Pr X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Pl * M4.weightedDisplaced S g₀ (fun _ => 1) k X * Pr =
      ((γ (multiIndexAbs k) : ℝ) : ℂ) • (Pl * M4.weightedDisplaced S g₀ γ k X * Pr) := by
  rw [weightedDisplaced_one S g₀ k hγ, Matrix.mul_smul, Matrix.smul_mul]

lemma drift_coef_le {a c R υ f h : ℝ} (hac : a ≤ c) (hR : 0 ≤ R) (hυ : 0 ≤ υ) (hf : 0 ≤ f) :
    a * R ^ 201 * υ * f ^ (105 / 100 : ℝ) * h ^ 2 ≤ c * R ^ 201 * υ * f ^ (105 / 100 : ℝ) * h ^ 2 := by
  have h0 : 0 ≤ R ^ 201 * υ * f ^ (105 / 100 : ℝ) * h ^ 2 := by positivity
  calc a * R ^ 201 * υ * f ^ (105 / 100 : ℝ) * h ^ 2 = a * (R ^ 201 * υ * f ^ (105 / 100 : ℝ) * h ^ 2) := by ring
    _ ≤ c * (R ^ 201 * υ * f ^ (105 / 100 : ℝ) * h ^ 2) := mul_le_mul_of_nonneg_right hac h0
    _ = c * R ^ 201 * υ * f ^ (105 / 100 : ℝ) * h ^ 2 := by ring

lemma mart_coef_le {a c Mr R f h : ℝ} (hac : a ≤ c) (hM : 0 ≤ Mr) (hf : 0 ≤ f) :
    a * Mr⁻¹ * R ^ 6 * f ^ (-(8 / 10 : ℝ)) * h ^ 2 ≤ c * Mr⁻¹ * R ^ 6 * f ^ (-(8 / 10 : ℝ)) * h ^ 2 := by
  have h0 : 0 ≤ Mr⁻¹ * R ^ 6 * f ^ (-(8 / 10 : ℝ)) * h ^ 2 := by
    have := Real.rpow_nonneg hf (-(8 / 10 : ℝ))
    have : 0 ≤ R ^ 6 := by positivity
    positivity
  calc a * Mr⁻¹ * R ^ 6 * f ^ (-(8 / 10 : ℝ)) * h ^ 2 = a * (Mr⁻¹ * R ^ 6 * f ^ (-(8 / 10 : ℝ)) * h ^ 2) := by ring
    _ ≤ c * (Mr⁻¹ * R ^ 6 * f ^ (-(8 / 10 : ℝ)) * h ^ 2) := mul_le_mul_of_nonneg_right hac h0
    _ = c * Mr⁻¹ * R ^ 6 * f ^ (-(8 / 10 : ℝ)) * h ^ 2 := by ring

lemma kn_le {γ : ℕ → ℝ} {k : Fin 3 → ℕ} {op : (Fin 3 → ℕ) → ℝ} {c : ℝ} (hc : 0 ≤ c) {Y : ℝ}
    (hY : ∑ x ∈ splits k, splitCoeff γ x.1 x.2 (k - x.1 - x.2) * min (op x.1) (op (k - x.1 - x.2)) ≤ Y) :
    ∑ x ∈ splits k, splitCoeff γ x.1 x.2 (k - x.1 - x.2) * (c * min (op x.1) (op (k - x.1 - x.2))) ≤ c * Y := by
  have e : ∑ x ∈ splits k, splitCoeff γ x.1 x.2 (k - x.1 - x.2) * (c * min (op x.1) (op (k - x.1 - x.2))) =
      c * ∑ x ∈ splits k, splitCoeff γ x.1 x.2 (k - x.1 - x.2) * min (op x.1) (op (k - x.1 - x.2)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hY hc

lemma km_le {Cop CqC f h S3 M3 O L R : ℝ} {P : Prop} [Decidable P] (hCop : 0 ≤ Cop) (hS3 : S3 ≤ CqC)
    (hf : 1 ≤ f) (hM : ¬ P → M3 ≤ CqC * L ^ (-10 : ℤ) ∧ 0 ≤ M3 ∧ f ≤ L) (hO : O = R * (28 * R * f * h ^ 2))
    (hR : 0 ≤ R) (hR2 : R ^ 2 ≤ L) (hL : 28 * CqC ≤ L) (hL1 : 1 ≤ L) :
    Cop * f ^ (55 / 100 : ℝ) * h ^ 2 * S3 + (if P then 0 else O) * M3 ≤ (Cop * CqC + 1) * f ^ (55 / 100 : ℝ) * h ^ 2 := by
  have hf0 : 0 ≤ f := by linarith
  have hfe : 1 ≤ f ^ (55 / 100 : ℝ) := Real.one_le_rpow hf (by norm_num)
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  have h1 : Cop * f ^ (55 / 100 : ℝ) * h ^ 2 * S3 ≤ Cop * f ^ (55 / 100 : ℝ) * h ^ 2 * CqC :=
    mul_le_mul_of_nonneg_left hS3 (by positivity)
  have h2 : (if P then 0 else O) * M3 ≤ f ^ (55 / 100 : ℝ) * h ^ 2 := by
    split_ifs with hP
    · rw [zero_mul]
      positivity
    · obtain ⟨hM1, hM0, hfL⟩ := hM hP
      have hL0 : 0 < L := by linarith
      have hR0 : 0 ≤ R ^ 2 := sq_nonneg R
      have hA : 28 * CqC * R ^ 2 * f ≤ L ^ 3 := by
        calc 28 * CqC * R ^ 2 * f ≤ L * L * L := by
              apply mul_le_mul (mul_le_mul hL hR2 hR0 (by linarith)) hfL hf0 (by positivity)
          _ = L ^ 3 := by ring
      have hB : L ^ 3 * L ^ (-10 : ℤ) ≤ 1 := by
        rw [← zpow_natCast, ← zpow_add₀ hL0.ne']
        exact zpow_le_one_of_nonpos₀ hL1 (by norm_num)
      have hz : 0 ≤ L ^ (-10 : ℤ) := by positivity
      calc O * M3 ≤ O * (CqC * L ^ (-10 : ℤ)) := mul_le_mul_of_nonneg_left hM1 (by rw [hO]; positivity)
        _ = (28 * CqC * R ^ 2 * f) * L ^ (-10 : ℤ) * h ^ 2 := by rw [hO]; ring
        _ ≤ L ^ 3 * L ^ (-10 : ℤ) * h ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hz) hh2
        _ ≤ 1 * h ^ 2 := mul_le_mul_of_nonneg_right hB hh2
        _ ≤ f ^ (55 / 100 : ℝ) * h ^ 2 := mul_le_mul_of_nonneg_right hfe hh2
  calc Cop * f ^ (55 / 100 : ℝ) * h ^ 2 * S3 + (if P then 0 else O) * M3
      ≤ Cop * f ^ (55 / 100 : ℝ) * h ^ 2 * CqC + f ^ (55 / 100 : ℝ) * h ^ 2 := add_le_add h1 h2
    _ = (Cop * CqC + 1) * f ^ (55 / 100 : ℝ) * h ^ 2 := by ring

omit [DecidableEq ι] in
lemma noise_smul_le {n : Type} [Fintype n] {c : ℝ} (hc : 0 ≤ c) (X : ι → Matrix n n ℂ) (u v : n → ℂ) {K a b : ℝ}
    (h : √(∑ i, ‖star u ⬝ᵥ (X i *ᵥ v)‖ ^ 2) ≤ K * a * b) :
    √(∑ i, ‖star u ⬝ᵥ ((((c : ℝ) : ℂ) • X i) *ᵥ v)‖ ^ 2) ≤ c * K * a * b := by
  rw [sqrt_sum_smul, Complex.norm_real, Real.norm_of_nonneg hc]
  calc c * √(∑ i, ‖star u ⬝ᵥ (X i *ᵥ v)‖ ^ 2) ≤ c * (K * a * b) := mul_le_mul_of_nonneg_left h hc
    _ = c * K * a * b := by ring

lemma restrict_one_schatten (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) {γ : ℕ → ℝ} (k : Fin 3 → ℕ) (hγ : 0 < γ (multiIndexAbs k))
    (Pl Pr X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {p B : ℝ} (hp : 0 < p)
    (h : schattenNorm p (Pl * M4.weightedDisplaced S g₀ γ k X * Pr) ≤ B) :
    schattenNorm p (Pl * M4.weightedDisplaced S g₀ (fun _ => 1) k X * Pr) ≤ γ (multiIndexAbs k) * B := by
  rw [restrict_one S g₀ k hγ.ne', schattenNorm_smul hp, Complex.norm_real, Real.norm_of_nonneg hγ.le]
  exact mul_le_mul_of_nonneg_left h hγ.le

lemma restrict_one_norm (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) {γ : ℕ → ℝ} (k : Fin 3 → ℕ) (hγ : 0 < γ (multiIndexAbs k))
    (Pl Pr X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {B : ℝ} (h : ‖Pl * M4.weightedDisplaced S g₀ γ k X * Pr‖ ≤ B) :
    ‖Pl * M4.weightedDisplaced S g₀ (fun _ => 1) k X * Pr‖ ≤ γ (multiIndexAbs k) * B := by
  rw [restrict_one S g₀ k hγ.ne', norm_smul, Complex.norm_real, Real.norm_of_nonneg hγ.le]
  exact mul_le_mul_of_nonneg_left h hγ.le

lemma disp_le {C R f h : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (hf : 0 ≤ f) {X : ℝ} (hX : X ≤ 28 * R * f * h ^ 2) :
    X ≤ (C + 28) * R ^ 4 * f * h ^ 2 := by
  have h1 : R ≤ R ^ 4 := le_self_pow₀ hR (by norm_num)
  have h2 : 28 * R ≤ (C + 28) * R ^ 4 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hf (sq_nonneg h))
  nlinarith

lemma site_le {C R h : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (hh : 0 ≤ h) {X : ℝ} (hX : X ≤ 5 * R ^ 2 * h) :
    X ≤ (C + 28) * R ^ 4 * h := by
  have h1 : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR (by norm_num)
  have h2 : 5 * R ^ 2 ≤ (C + 28) * R ^ 4 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 hh
  linarith

lemma le_one_of_mul_le {υ f : ℝ} (h : υ * f ≤ 1) (hf : 1 ≤ f) (hυ : 0 ≤ υ) : υ ≤ 1 := by
  nlinarith

lemma sum_le_both {a b c : ℝ} (h : a + b ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) : b ≤ c ∧ a ≤ c :=
  ⟨by linarith, by linarith⟩

lemma threeM_nonneg {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (k : Fin 3 → ℕ) : 0 ≤ threeM γ k :=
  Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact le_rfl
    · exact splitCoeff_nonneg' hγ x k

lemma threeS_nonneg {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (k : Fin 3 → ℕ) : 0 ≤ threeS γ k :=
  Finset.sum_nonneg fun x _ => splitCoeff_nonneg' hγ x k

lemma half_le {X Cop f h : ℝ} {q j : ℕ} (hX : X ≤ Cop * f ^ (1 / 10 + 9 / 10 * (j : ℝ) / q) * h ^ 2) (hf : 1 ≤ f)
    (hCop : 0 ≤ Cop) (hj : 2 * j ≤ q) : X ≤ Cop * f ^ (55 / 100 : ℝ) * h ^ 2 :=
  hX.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rpow_opexp_le_half hf hj) hCop) (sq_nonneg h))

lemma log_mono_of_eq_integral {u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : Real.log (u b) - Real.log (u a) = ∫ t in a..b, u t ^ 2 / 2) : Real.log (u a) ≤ Real.log (u b) := by
  have : 0 ≤ ∫ t in a..b, u t ^ 2 / 2 := intervalIntegral.integral_nonneg hab fun t _ => by positivity
  linarith

lemma final_add {D F Ξ A B : ℝ} (hD : D / Ξ ≤ B) (hF : F / Ξ ≤ A) : (D + F) / Ξ ≤ A + B := by
  rw [add_div]
  linarith

end QD.Schatten
