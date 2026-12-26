module

public import QD.Defs.M2.ItoIntegral
public import QD.Lib.MomentDuhamel
public import QD.Proofs.M6Repeated.Pathwise

/-!
# Lemma 10.6: one path of the decomposition (10.16) (proof of Lemma 10.6)

`path_entries`: from `X_t = X_0 + (N_t - N_0) + ∫_0^t (X S X + Ψ)` on `[0, s]` with `N` continuous, the path `X` is continuous on
`[0, s]`, the entries of `XSX` and `Ψ` are integrable on `[s_a, s]`, and
`(X_s - X_{s_a} - ∫_{s_a}^s XSX)_{xy} = (N_s - N_{s_a})_{xy} + ∫_{s_a}^s Ψ_{xy}`.
`drift_entry_le`: the integrated drift `∫_{s_a}^s Ψ` from the bound `C h² f_{h(u)}/M²` ((10.20)).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Matrix

namespace QD.M6Repeated

variable {Λ : Finset (Fin 3 → ℤ)}

lemma toNNReal_le_of_le {u : ℝ} {s : ℝ≥0} (hu : u ≤ s) : u.toNNReal ≤ s :=
  Real.toNNReal_le_iff_le_coe.2 hu

/-- A matrix path is continuous on a set if its entries are. -/
lemma continuousOn_matrix_of_entries {Y : ℝ → Matrix Λ Λ ℂ} {A : Set ℝ} (h : ∀ x y, ContinuousOn (fun u => Y u x y) A) :
    ContinuousOn Y A :=
  continuousOn_pi.2 fun x => continuousOn_pi.2 fun y => h x y

/-- **One path of (10.16).** -/
lemma path_entries {X NX Ψ : ℝ≥0 → Matrix Λ Λ ℂ} {Sc : Matrix Λ Λ ℂ} {s : ℝ≥0}
    (hint : IntervalIntegrable (fun u : ℝ => Matrix.of.symm (X u.toNNReal * Sc * X u.toNNReal + Ψ u.toNNReal)) volume
      0 s)
    (hdec : ∀ t ≤ s, X t = X 0 + (NX t - NX 0) +
      Matrix.of (timeIntegral (fun u => Matrix.of.symm (X u * Sc * X u + Ψ u)) 0 t))
    (hN : Continuous NX) :
    ContinuousOn (fun u : ℝ => X u.toNNReal) (Icc 0 s) ∧
    ∀ sa ≤ s, ∀ x y, IntervalIntegrable (fun u : ℝ => (X u.toNNReal * Sc * X u.toNNReal) x y) volume sa s ∧
      IntervalIntegrable (fun u : ℝ => Ψ u.toNNReal x y) volume sa s ∧
      (X s - X sa) x y - timeIntegral (fun u => (X u * Sc * X u) x y) sa s =
        (NX s - NX sa) x y + ∫ u in (sa : ℝ)..s, Ψ u.toNNReal x y := by
  set D : ℝ → Λ → Λ → ℂ := fun u => Matrix.of.symm (X u.toNNReal * Sc * X u.toNNReal + Ψ u.toNNReal) with hD
  have hDe : ∀ x y, IntervalIntegrable (fun u => D u x y) volume 0 s := fun x y =>
    QD.Lib.Moment.pi_entry_intervalIntegrable hint x y
  -- the entries of the decomposition
  have hentry : ∀ t ≤ s, ∀ x y, X t x y = X 0 x y + (NX t - NX 0) x y + ∫ u in (0 : ℝ)..t, D u x y := by
    intro t ht x y
    have hint' : IntervalIntegrable D volume 0 t :=
      hint.mono_set (by
        rw [uIcc_of_le t.coe_nonneg, uIcc_of_le s.coe_nonneg]
        exact Icc_subset_Icc le_rfl (NNReal.coe_le_coe.2 ht))
    have h1 := congrArg (fun Z : Matrix Λ Λ ℂ => Z x y) (hdec t ht)
    simp only [Matrix.add_apply, Matrix.of_apply] at h1
    rw [h1, timeIntegral, NNReal.coe_zero, QD.Lib.Moment.pi_integral_apply hint' x y]
  -- continuity
  have hcont : ContinuousOn (fun u : ℝ => X u.toNNReal) (Icc 0 s) := by
    refine continuousOn_matrix_of_entries fun x y => ?_
    have hprim : ContinuousOn (fun t : ℝ => ∫ u in (0 : ℝ)..t, D u x y) (Icc 0 s) := by
      have := intervalIntegral.continuousOn_primitive_interval' (hDe x y) left_mem_uIcc
      rwa [uIcc_of_le s.coe_nonneg] at this
    have hNc : Continuous fun u : ℝ => (NX u.toNNReal - NX 0) x y :=
      ((hN.comp continuous_real_toNNReal).sub continuous_const).matrix_elem x y
    have hsum : ContinuousOn (fun u : ℝ => X 0 x y + (NX u.toNNReal - NX 0) x y + ∫ v in (0 : ℝ)..u, D v x y)
        (Icc 0 s) := (continuousOn_const.add hNc.continuousOn).add hprim
    refine hsum.congr fun u hu => ?_
    have h1 := hentry u.toNNReal (toNNReal_le_of_le hu.2) x y
    rw [Real.coe_toNNReal u hu.1] at h1
    exact h1
  refine ⟨hcont, fun sa hsa x y => ?_⟩
  have hsub : uIcc (sa : ℝ) s ⊆ Icc 0 s := by
    rw [uIcc_of_le (NNReal.coe_le_coe.2 hsa)]
    exact Icc_subset_Icc sa.coe_nonneg le_rfl
  have hXSX : IntervalIntegrable (fun u : ℝ => (X u.toNNReal * Sc * X u.toNNReal) x y) volume sa s := by
    refine ContinuousOn.intervalIntegrable ?_
    have h1 : Continuous fun Y : Matrix Λ Λ ℂ => (Y * Sc * Y) x y :=
      ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_id).matrix_elem x y
    exact (h1.comp_continuousOn hcont).mono hsub
  have hDsa : IntervalIntegrable (fun u => D u x y) volume sa s :=
    (hDe x y).mono_set (by rw [uIcc_of_le s.coe_nonneg]; exact hsub)
  have hΨ : IntervalIntegrable (fun u : ℝ => Ψ u.toNNReal x y) volume sa s := by
    refine (hDsa.sub hXSX).congr fun u _ => ?_
    simp [hD]
  refine ⟨hXSX, hΨ, ?_⟩
  have h0s := hentry s le_rfl x y
  have h0a := hentry sa hsa x y
  have hsplit : (∫ u in (0 : ℝ)..s, D u x y) - (∫ u in (0 : ℝ)..sa, D u x y) = ∫ u in (sa : ℝ)..s, D u x y :=
    intervalIntegral.integral_interval_sub_left (hDe x y) ((hDe x y).mono_set (by
      rw [uIcc_of_le sa.coe_nonneg, uIcc_of_le s.coe_nonneg]
      exact Icc_subset_Icc le_rfl (NNReal.coe_le_coe.2 hsa)))
  have hDsum : ∫ u in (sa : ℝ)..s, D u x y =
      (∫ u in (sa : ℝ)..s, (X u.toNNReal * Sc * X u.toNNReal) x y) + ∫ u in (sa : ℝ)..s, Ψ u.toNNReal x y := by
    refine (intervalIntegral.integral_congr fun u _ => ?_).trans (intervalIntegral.integral_add hXSX hΨ)
    simp [hD]
  have hT : timeIntegral (fun u => (X u * Sc * X u) x y) sa s =
      ∫ u in (sa : ℝ)..s, (X u.toNNReal * Sc * X u.toNNReal) x y := rfl
  rw [Matrix.sub_apply, Matrix.sub_apply, hT]
  rw [Matrix.sub_apply] at h0s h0a
  linear_combination h0s - h0a + hsplit + hDsum

/-- **The integrated drift**: `|∫_{s_a}^s Ψ_{xy}| ≤ C (log 2 + 2 log h(s)) f_{h(s)}(x,y)/M²` from `∑_𝒜 |Ψ_𝒜| ≤ C h² f/M²`. -/
lemma drift_entry_le {Ψ : ℝ → ℂ} {η Cpr q Cq : ℝ} {M : ℕ} (hM : 0 < M) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hCq : 0 ≤ Cq) (hCpq : 0 < Cpr * q) (hq : 0 ≤ q) (x y : Λ) {sa s : ℝ} (hsa : 0 ≤ sa) (hsas : sa ≤ s)
    (hs : 0 < 1 - s + η)
    (hΨ : ∀ u ∈ Icc sa s, ‖Ψ u‖ ≤ Cq * heightLength (1 - u) η ^ 2 * prof η Cpr q x y u / (M : ℝ) ^ 2) :
    ‖∫ u in sa..s, Ψ u‖ ≤
      Cq * (Real.log 2 + 2 * Real.log (heightLength (1 - s) η)) / (M : ℝ) ^ 2 * prof η Cpr q x y s := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  obtain ⟨hhi, hhb⟩ := integral_height_sq hη hη1 (hsa.trans hsas) hs le_rfl
  set c : ℝ := Cq * prof η Cpr q x y s / (M : ℝ) ^ 2 with hc
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg hCq (prof_pos hCpq hs x y).le) (sq_nonneg _)
  have hi2 : IntervalIntegrable (fun r => heightLength (1 - r) η ^ 2) volume sa s :=
    hhi.mono_set (by rw [uIcc_of_le (hsa.trans hsas), uIcc_of_le hsas]; exact Icc_subset_Icc hsa le_rfl)
  have h1 : ‖∫ u in sa..s, Ψ u‖ ≤ ∫ u in sa..s, c * heightLength (1 - u) η ^ 2 := by
    refine intervalIntegral.norm_integral_le_of_norm_le hsas (ae_of_all _ fun u hu => ?_) (hi2.const_mul c)
    have hu : u ∈ Icc sa s := ⟨hu.1.le, hu.2⟩
    refine (hΨ u hu).trans ?_
    have hpm := prof_mono hCpq hq hu.2 hs x y
    have hpos : 0 ≤ heightLength (1 - u) η ^ 2 := sq_nonneg _
    rw [hc, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (pow_pos hMr 2)]
    calc Cq * heightLength (1 - u) η ^ 2 * prof η Cpr q x y u
        ≤ Cq * heightLength (1 - u) η ^ 2 * prof η Cpr q x y s :=
          mul_le_mul_of_nonneg_left hpm (mul_nonneg hCq hpos)
      _ = Cq * prof η Cpr q x y s * heightLength (1 - u) η ^ 2 := by ring
  have h2 : ∫ u in sa..s, heightLength (1 - u) η ^ 2 ≤ ∫ u in (0 : ℝ)..s, heightLength (1 - u) η ^ 2 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hhi.mono_set (by rw [uIcc_of_le (hsa.trans hsas), uIcc_of_le hsa]; exact Icc_subset_Icc le_rfl hsas)) hi2
    rw [← hsplit, le_add_iff_nonneg_left]
    exact intervalIntegral.integral_nonneg hsa fun u _ => sq_nonneg _
  rw [intervalIntegral.integral_const_mul] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left (h2.trans hhb) hc0).trans_eq ?_)
  rw [hc]
  ring

/-- The conclusion of (10.25) on one path up to the time `s`, with the bound `B`, and the continuity of the path. -/
def ForcingGood (Sc : Matrix Λ Λ ℂ) (X : ℝ≥0 → Matrix Λ Λ ℂ) (s : ℝ≥0) (B : Λ → Λ → ℝ) : Prop :=
  ContinuousOn (fun u : ℝ => X u.toNNReal) (Icc 0 s) ∧
  ∀ sa ≤ s, ∀ x y, IntervalIntegrable (fun u : ℝ => (X u.toNNReal * Sc * X u.toNNReal) x y) volume sa s ∧
    ‖(X s - X sa) x y - timeIntegral (fun u => (X u * Sc * X u) x y) sa s‖ ≤ B x y

/-- The conclusion depends only on the path on `[0, s]`. -/
lemma ForcingGood.congr {Sc : Matrix Λ Λ ℂ} {X Y : ℝ≥0 → Matrix Λ Λ ℂ} {s : ℝ≥0} {B : Λ → Λ → ℝ}
    (h : ForcingGood Sc X s B) (hXY : ∀ u ≤ s, X u = Y u) : ForcingGood Sc Y s B := by
  obtain ⟨hc, hb⟩ := h
  have hc' : ContinuousOn (fun u : ℝ => Y u.toNNReal) (Icc 0 s) :=
    hc.congr fun u hu => (hXY _ (toNNReal_le_of_le hu.2)).symm
  refine ⟨hc', fun sa hsa x y => ?_⟩
  have hsub : uIcc (sa : ℝ) s ⊆ Icc 0 s := by
    rw [uIcc_of_le (NNReal.coe_le_coe.2 hsa)]
    exact Icc_subset_Icc sa.coe_nonneg le_rfl
  have hEq : EqOn (fun u : ℝ => (X u.toNNReal * Sc * X u.toNNReal) x y)
      (fun u : ℝ => (Y u.toNNReal * Sc * Y u.toNNReal) x y) (uIcc (sa : ℝ) s) := fun u hu => by
    simp only [hXY _ (toNNReal_le_of_le (hsub hu).2)]
  obtain ⟨hi, hn⟩ := hb sa hsa x y
  refine ⟨?_, ?_⟩
  · have h1 : Continuous fun Z : Matrix Λ Λ ℂ => (Z * Sc * Z) x y :=
      ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_id).matrix_elem x y
    exact ContinuousOn.intervalIntegrable ((h1.comp_continuousOn hc').mono hsub)
  · have hT : timeIntegral (fun u => (X u * Sc * X u) x y) sa s = timeIntegral (fun u => (Y u * Sc * Y u) x y) sa s :=
      intervalIntegral.integral_congr hEq
    rw [← hT, ← hXY s le_rfl, ← hXY sa hsa]
    exact hn

/-- **(10.25) on one path**, from the decomposition, the noise bound and the drift bound. -/
lemma forcingGood_of_path {X NX Ψ : ℝ≥0 → Matrix Λ Λ ℂ} {Sc : Matrix Λ Λ ℂ} {s : ℝ≥0}
    (hint : IntervalIntegrable (fun u : ℝ => Matrix.of.symm (X u.toNNReal * Sc * X u.toNNReal + Ψ u.toNNReal)) volume
      0 s)
    (hdec : ∀ t ≤ s, X t = X 0 + (NX t - NX 0) +
      Matrix.of (timeIntegral (fun u => Matrix.of.symm (X u * Sc * X u + Ψ u)) 0 t))
    (hN : Continuous NX) {η Cpr q Cq A : ℝ} {M : ℕ} (hM : 0 < M) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hCq : 0 ≤ Cq) (hCpq : 0 < Cpr * q) (hq : 0 ≤ q) (hs : 0 < 1 - s + η)
    (hnoise : ∀ sa ≤ s, ∀ x y, ‖NX s x y - NX sa x y‖ ≤ A * prof η Cpr q x y s)
    (hΨ : ∀ u ≤ s, ∀ x y, ‖Ψ u x y‖ ≤ Cq * heightLength (1 - u) η ^ 2 * prof η Cpr q x y u / (M : ℝ) ^ 2) :
    ForcingGood Sc X s fun x y =>
      (A + Cq * (Real.log 2 + 2 * Real.log (heightLength (1 - s) η)) / (M : ℝ) ^ 2) * prof η Cpr q x y s := by
  obtain ⟨hc, hb⟩ := path_entries hint hdec hN
  refine ⟨hc, fun sa hsa x y => ?_⟩
  obtain ⟨hi, -, he⟩ := hb sa hsa x y
  refine ⟨hi, ?_⟩
  rw [he]
  beta_reduce
  rw [add_mul]
  refine (norm_add_le _ _).trans (add_le_add (by simpa using hnoise sa hsa x y) ?_)
  refine drift_entry_le hM hη hη1 hCq hCpq hq x y sa.coe_nonneg (NNReal.coe_le_coe.2 hsa) hs fun u hu => ?_
  have hu0 : 0 ≤ u := sa.coe_nonneg.trans hu.1
  have h1 := hΨ u.toNNReal (toNNReal_le_of_le hu.2) x y
  rwa [Real.coe_toNNReal u hu0] at h1

end QD.M6Repeated
