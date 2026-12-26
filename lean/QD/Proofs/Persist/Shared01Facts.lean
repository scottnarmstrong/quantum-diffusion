module

public import QD.Proofs.Persist.PartBudget
public import QD.Proofs.Persist.Integrated
public import QD.Proofs.Persist.RangeOne
public import QD.Defs.M4.Setting
public import QD.Statements.M2.M2NetsClaim
public import QD.Lib.MomentDuhamel
public import QD.Lib.FContinuationShared

/-!
# Persistence: facts shared by the parts (fourth-power, column)

Proposition 8.11 (Steps 3 and 4). Small facts used by the proofs of `QD.Persist.PartsBound 0`
and `1`: `h` is nondecreasing (`QD.Lib.Moment.heightLength_mono`); the hypotheses of `QD.Persist.fourth_ok` and `QD.Persist.column_ok` that come from
the setting and the system (`sys_hyps`); the net of mesh `1/(100R²)` with `|N| ≤ exp(400MR²)` (`exists_net`); the count of the
events (`count_le`, `ennreal_count_le`); the error terms `K ∫ h² + 2x(|T|+1) ≤ 1/8` up to the exit (`int_err_le`); the variance cut
(`varCut_facts`); a normalization with a nonnegative damping rate is positive and nondecreasing (`pos_mono_of_rate`).
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace QD.Persist

lemma hf_pos {η a : ℝ} (hpos : 0 < 1 - a + η) : 0 < heightLength (1 - a) η := by
  unfold heightLength
  exact Real.rpow_pos_of_pos hpos _

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The hypotheses of `fourth_ok`/`column_ok` from the setting and the system**, at a time of `[s_in, s_fin]`. -/
lemma sys_hyps {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : MeasureTheory.Filtration ℝ≥0 mΩ}
    {c : Cond} {cstar : ℝ} {n : ℕ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {I : Set ℝ} {ν₀ L : ℝ} {z : ℂ} {s₀ : ℝ}
    {sIn sFin : ℝ≥0} {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → Λ → ℂ}
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {T : Finset ℝ≥0} {cont : Bool} {J Cd Cw η : ℝ}
    {qpol qstar qmaxIn : ℕ} {further : List (ℕ × ℝ)} {qmax : ℝ≥0 → ℕ}
    (hset : M4.IsOrbitalSetting P ℱ c cstar n W I ν₀ L z s₀ sIn sFin H₀ g₀ H' T)
    (hcs : cont = true → ∀ ω, M4.ContinuationSystem J L (M3.lengthR L ν₀) sIn T (H' sIn ω) qstar Cd further)
    (hjs : cont = false → M4.JumpSystem (Λ := Λ) (M := M) ν₀ sFin L qpol qstar T qmax qmaxIn)
    (hP1 : cont = true → ∀ ω, M4.PersistP1 η J Cd Cw n (walkMatrix c Λ) (g₀ ω)) (hCd : cont = true → 100 ≤ Cd)
    (ω : Ω) {t : ℝ≥0} (ht1 : sIn ≤ t) (ht2 : t ≤ sFin) :
    (cont = true → L = J ∧ timeOf J ≤ sIn ∧ (M : ℝ) ≤ M3.lengthR L ν₀ ∧ IsRangeOne (H' t ω) ∧ 1 ≤ qstar ∧ 1 ≤ Cd ∧
      (∀ F ∈ further, qstar ≤ F.1 ∧ Cd ≤ F.2) ∧ M4.PersistP1 η J Cd Cw n (walkMatrix c Λ) (g₀ ω) ∧ 100 ≤ Cd) ∧
    (cont = false → ν₀ = 1 / 10 ^ 16 ∧ (sFin : ℝ) < 1 ∧ 1 ≤ qpol ∧
      ((M : ℝ) * Λ.card) ^ (1 / (2 * (qpol : ℝ))) ≤ L ^ (5 / 10 ^ 6 : ℝ) ∧ 1 ≤ qstar ∧ qstar ≤ qmax t) := by
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hcs hc ω
    subst c4
    exact ⟨c1, c2, c3, isRangeOne_input_path hset.2.2.2.2.2.2.2.2 ht1 ht2 ω c5, c6, c7, c8, hP1 hc ω, hCd hc⟩
  · obtain ⟨j1, j2, j3, j4, j5, j6, j7⟩ := hjs hc
    refine ⟨j1, j2, j3, j4, j5, ?_⟩
    rw [j6 t]
    have := Finset.card_le_card (Finset.filter_subset (fun u => u ≤ t) T)
    omega

/-- **The net** of mesh `ε = 1/(100R²)`: `|N| ≤ exp(400MR²)`. -/
lemma exists_net (hnets : QD.M2NetsClaim.Stmt) (M : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ N : Finset (EuclideanSpace ℂ (Fin M)), IsSphereNet M (1 / (100 * R ^ 2)) N ∧
      (N.card : ℝ) ≤ Real.exp (400 * M * R ^ 2) := by
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hε0 : 0 < 1 / (100 * R ^ 2) := by positivity
  have hε1 : 1 / (100 * R ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨N, hN, hcard⟩ := (hnets M _ hε0 hε1).1
  exact ⟨N, hN, net_card_le_exp hcard⟩

/-- The mesh `1/(100R²)`: `ε R² ≤ 1/100`. -/
lemma mesh_mul_sq {R : ℝ} (hR : 1 ≤ R) : 1 / (100 * R ^ 2) * R ^ 2 ≤ 1 / 100 := by
  have : 0 < R ^ 2 := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- **The count**: `2|Λ| |N| m ≤ exp((405 + k) M u)` when `R, R² ≤ u`, `|N| ≤ exp(400MR²)`, `m ≤ exp(k u)`. -/
lemma count_le {n : ℕ} {R u k m Nc : ℝ} (hcube : IsCubeOfSide Λ n) (hM : 1 ≤ M)
    (hlog : Real.log ((n : ℝ) + M) ≤ R) (hRu : R ≤ u) (hR2 : R ^ 2 ≤ u) (hu : 1 ≤ u)
    (hN : Nc ≤ Real.exp (400 * M * R ^ 2)) (hm : m ≤ Real.exp (k * u)) (hk : 0 ≤ k) (hm0 : 0 ≤ m)
    (hN0 : 0 ≤ Nc) : 2 * (Λ.card : ℝ) * Nc * m ≤ Real.exp ((405 + k) * M * u) := by
  have hΛ := card_le_exp_of_log hcube hM hlog
  have h2 : (2 : ℝ) ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ M := by linarith
  calc 2 * (Λ.card : ℝ) * Nc * m ≤ Real.exp u * Real.exp (3 * R) * Real.exp (400 * M * R ^ 2) * Real.exp (k * u) := by
        gcongr
    _ = Real.exp (u + 3 * R + 400 * M * R ^ 2 + k * u) := by simp only [Real.exp_add]
    _ ≤ Real.exp ((405 + k) * M * u) := by
        refine Real.exp_le_exp.2 ?_
        have e1 : 400 * M * R ^ 2 ≤ 400 * M * u := by
          have := mul_le_mul_of_nonneg_left hR2 hM0
          linarith
        have hu0 : 0 ≤ u := by linarith
        have e2 : u ≤ M * u := le_mul_of_one_le_left hu0 hM1
        have e3 : k * u ≤ k * (M * u) := mul_le_mul_of_nonneg_left e2 hk
        nlinarith

/-- **The count in `ℝ≥0∞`.** -/
lemma ennreal_count_le {a b : ℕ} {e B : ℝ} (h : (a : ℝ) * b * e ≤ B) (p : ℝ≥0∞) :
    (a : ℝ≥0∞) * ((b : ℝ≥0∞) * ENNReal.ofReal e * p) ≤ ENNReal.ofReal B * p := by
  rw [← mul_assoc, ← mul_assoc]
  gcongr
  calc (a : ℝ≥0∞) * b * ENNReal.ofReal e = ENNReal.ofReal ((a : ℝ) * b * e) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal h

/-- **The error terms up to the exit**: `K ∫_{s_in}^t h² + 2x(|T|+1) ≤ 1/8`, from `∫ h² ≤ 2 log n ≤ 2R`. -/
lemma int_err_le {η sIn sFin t : ℝ} {ok : ℝ → Prop} {n : ℕ} {R K x Tc D : ℝ} (hn : 1 ≤ n)
    (hokN : ∀ s, ok s → heightLength (1 - s) η ≤ n) (hlog : Real.log n ≤ R) (h1 : 1 ≤ heightLength (1 - sIn) η)
    (hpos : 0 < 1 - sFin + η) (hK0 : 0 ≤ K) (hKR : K * (2 * R) ≤ 1 / 16) (hx0 : 0 ≤ x)
    (hx : 2 * x * (D + 1) ≤ 1 / 16) (hTc : Tc ≤ D) (ht : sIn < t) (htex : t ≤ M4.exitTime sIn sFin ok) :
    K * (∫ s in sIn..t, heightLength (1 - s) η ^ 2) + 2 * x * (Tc + 1) ≤ 1 / 8 := by
  have htF : t ≤ sFin := htex.trans QD.Lib.RegularStop.exitTime_le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hI := integral_hsq_le_exit hn0 hokN ht htex (by linarith) h1
  have e1 : K * (∫ s in sIn..t, heightLength (1 - s) η ^ 2) ≤ K * (2 * R) :=
    mul_le_mul_of_nonneg_left (hI.trans (by linarith)) hK0
  have e2 : 2 * x * (Tc + 1) ≤ 2 * x * (D + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- **The variance cut** `v = K' h² 𝟙_{h ≤ n}` on `[a, w]`: integrable, nonnegative, `∫ v ≤ 2K'R ≤ V`. -/
lemma varCut_facts {η a w K' R V : ℝ} {n : ℕ} (hn : 1 ≤ n) (haw : a ≤ w) (hpos : 0 < 1 - w + η) (hK : 0 ≤ K')
    (hlog : Real.log n ≤ R) (h1 : 1 ≤ heightLength (1 - a) η) (hV : 2 * K' * R ≤ V) :
    IntervalIntegrable (fun s => if heightLength (1 - s) η ≤ n then K' * heightLength (1 - s) η ^ 2 else 0)
        volume a w ∧
      (∀ s ∈ Icc a w, 0 ≤ if heightLength (1 - s) η ≤ n then K' * heightLength (1 - s) η ^ 2 else 0) ∧
      ∫ s in a..w, (if heightLength (1 - s) η ≤ n then K' * heightLength (1 - s) η ^ 2 else 0) ≤ V := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hi, hI⟩ := integral_varCut_le haw hpos hn0 hK
  refine ⟨hi, fun s _ => by split_ifs <;> positivity, hI.trans ?_⟩
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hla : 0 ≤ Real.log (heightLength (1 - a) η) := Real.log_nonneg h1
  have hmax : max 0 (Real.log n - Real.log (heightLength (1 - a) η)) ≤ R := max_le (by linarith) (by linarith)
  calc 2 * K' * max 0 (Real.log n - Real.log (heightLength (1 - a) η)) ≤ 2 * K' * R :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
    _ ≤ V := hV

/-- **A normalization with a nonnegative damping rate** `Ξ = c ξ` is positive and nondecreasing, and so is `ξ`. -/
lemma pos_mono_of_rate {Ξ ξ r : ℝ → ℝ} {c a w : ℝ} (hc : 0 < c) (hΞ : ∀ u, a ≤ u → u ≤ w → Ξ u = c * ξ u)
    (hpos : ∀ u, a ≤ u → u ≤ w → 0 < Ξ u) (hr : ∀ u, 0 ≤ r u)
    (hrate : ∀ t₁ t₂, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ w → ∫ u in t₁..t₂, r u ≤ Real.log (Ξ t₂) - Real.log (Ξ t₁)) :
    (∀ u, a ≤ u → u ≤ w → 0 < ξ u) ∧ (∀ u u', a ≤ u → u ≤ u' → u' ≤ w → ξ u ≤ ξ u') := by
  have hξ : ∀ u, a ≤ u → u ≤ w → 0 < ξ u := fun u h1 h2 => by
    have := hpos u h1 h2
    rw [hΞ u h1 h2] at this
    exact pos_of_mul_pos_right this hc.le
  refine ⟨hξ, fun u u' h1 h2 h3 => ?_⟩
  have hr0 : 0 ≤ ∫ s in u..u', r s := intervalIntegral.integral_nonneg h2 fun s _ => hr s
  have hl := hrate u u' h1 h2 h3
  have hle : Real.log (Ξ u) ≤ Real.log (Ξ u') := by linarith
  rw [Real.log_le_log_iff (hpos u h1 (h2.trans h3)) (hpos u' (h1.trans h2) h3), hΞ u h1 (h2.trans h3),
    hΞ u' (h1.trans h2) h3] at hle
  exact le_of_mul_le_mul_left hle hc

end QD.Persist
