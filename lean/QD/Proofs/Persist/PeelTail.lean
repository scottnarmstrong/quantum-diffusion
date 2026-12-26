module

public import QD.Proofs.Persist.Peel

/-!
# Persistence, Step 4: the tail bound for an unnormalized martingale, by peeling

Proposition 8.11. A real Itô integral `N` whose integrand has variance at most `(c ξ)² v` on
`[s₀, s₁]`, with `c > 0` known at `s₀`, `ξ > 0` deterministic and nondecreasing and `v ≥ 0` deterministic with `∫ v ≤ V`, leaves
the band `|N_s - N_{s₀}| ≤ 2 x c ξ(s)` with conditional probability at most `2 exp(-x²/(16V))`, when `x² ≥ 16V`. Lemma 6.6 (for
`1 × 1` matrices) is applied on each piece of `QD.Persist.pieceStart`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Matrix Matrix.Norms.L2Operator

namespace QD.Persist

/-! ### Real numbers as `1 × 1` matrices -/

/-- A real number as a `1 × 1` complex matrix. -/
noncomputable def toUnitMat : ℝ →ₗ[ℝ] Matrix Unit Unit ℂ where
  toFun r := Matrix.of fun _ _ => (r : ℂ)
  map_add' r r' := by ext; simp
  map_smul' c r := by ext; simp

lemma abs_le_norm_toUnitMat (r : ℝ) : |r| ≤ ‖toUnitMat r‖ := by
  have h := QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le (toUnitMat r) (fun _ => 1)
  have e : (toUnitMat r *ᵥ fun _ => (1 : ℂ)) () = (r : ℂ) := by
    simp [toUnitMat, Matrix.mulVec, dotProduct]
  simp only [Fintype.univ_punit, Finset.sum_singleton, e, norm_one, one_pow, mul_one, Complex.norm_real,
    Real.norm_eq_abs] at h
  exact (pow_le_pow_iff_left₀ (abs_nonneg r) (norm_nonneg _) two_ne_zero).1 h

lemma matOpNorm_unit_le (A : Matrix Unit Unit ℂ) : matOpNorm A ≤ ‖A () ()‖ := by
  have h := QD.Lib.MatrixNorms.norm_sq_le_sum A
  simp only [Fintype.univ_punit, Finset.sum_singleton] at h
  have e : matOpNorm A = ‖A‖ := (Matrix.cstar_norm_def A).symm
  rw [e]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

lemma familyVariance_toUnitMat_le {κ : Type*} [Fintype κ] (b : κ → ℝ) :
    familyVariance (fun i => toUnitMat (b i)) ≤ ∑ i, b i ^ 2 := by
  have h1 : (∑ i, toUnitMat (b i) * (toUnitMat (b i))ᴴ) () () = ((∑ i, b i ^ 2 : ℝ) : ℂ) := by
    simp [toUnitMat, Matrix.sum_apply, Matrix.mul_apply, sq]
  have h2 : (∑ i, (toUnitMat (b i))ᴴ * toUnitMat (b i)) () () = ((∑ i, b i ^ 2 : ℝ) : ℂ) := by
    simp [toUnitMat, Matrix.sum_apply, Matrix.mul_apply, sq]
  have hnn : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hn : ‖((∑ i, b i ^ 2 : ℝ) : ℂ)‖ = ∑ i, b i ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  refine max_le ?_ ?_
  · exact (matOpNorm_unit_le _).trans (by rw [h1, hn])
  · exact (matOpNorm_unit_le _).trans (by rw [h2, hn])

/-! ### Integrability -/

/-- `ξ² v` is integrable for `ξ ≥ 0` nondecreasing and `v` integrable. -/
lemma intervalIntegrable_sq_mul {ξ v : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q) (hξ : MonotoneOn ξ (Icc p q))
    (hξ0 : ∀ s ∈ Icc p q, 0 ≤ ξ s) (hv : IntervalIntegrable v volume p q) :
    IntervalIntegrable (fun s => ξ s ^ 2 * v s) volume p q := by
  have huIcc : uIcc p q = Icc p q := uIcc_of_le hpq
  have hξI : IntervalIntegrable ξ volume p q := (hξ.mono (by rw [huIcc])).intervalIntegrable
  refine intervalIntegrable_iff.2 ?_
  refine Integrable.bdd_mul (c := ξ q ^ 2) (intervalIntegrable_iff.1 hv)
    ((intervalIntegrable_iff.1 hξI).aestronglyMeasurable.pow 2) ?_
  rw [uIoc_of_le hpq]
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun s hs => ?_)
  have hs' : s ∈ Icc p q := ⟨hs.1.le, hs.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (hξ0 s hs') (hξ hs' ⟨hpq, le_rfl⟩ hs.2) 2

/-! ### The tail bound -/

variable {Ω κ : Type} {mΩ : MeasurableSpace Ω} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- **The tail bound by peeling.** -/
theorem tail_peel (hMax : QD.M2Maximal.Stmt) (hW : IsBrownianFamily P ℱ W) {β : κ → ℝ≥0 → Ω → ℝ}
    {N : ℝ≥0 → Ω → ℝ} (hN : IsItoIntegral P ℱ W β N) {s₀ s₁ : ℝ≥0} (hs : s₀ ≤ s₁) {ξ v : ℝ → ℝ}
    (hξ0 : 0 < ξ s₀) (hξ : MonotoneOn ξ (Icc (s₀ : ℝ) s₁)) (hv : IntervalIntegrable v volume s₀ s₁)
    (hv0 : ∀ s ∈ Icc (s₀ : ℝ) s₁, 0 ≤ v s) {V : ℝ} (hV : ∫ s in (s₀ : ℝ)..s₁, v s ≤ V) (hV0 : 0 < V)
    {c : Ω → ℝ} (hc : Measurable[ℱ s₀] c) (hc0 : ∀ ω, 0 < c ω)
    (hvar : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, s₀ ≤ s → s ≤ s₁ → ∑ i, β i s ω ^ 2 ≤ (c ω * ξ s) ^ 2 * v s)
    {x : ℝ} (hx0 : 0 < x) (hx : 16 * V ≤ x ^ 2) {A : Set Ω} (hA : MeasurableSet[ℱ s₀] A) :
    P (A ∩ {ω | ∃ s : ℝ≥0, s₀ ≤ s ∧ s ≤ s₁ ∧ 2 * x * (c ω * ξ s) < |N s ω - N s₀ ω|}) ≤
      ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A := by
  -- the number of pieces
  obtain ⟨K, hK'⟩ := pow_unbounded_of_one_lt (ξ s₁ / ξ s₀) (one_lt_two : (1 : ℝ) < 2)
  have hKlt : ξ s₁ < 2 ^ K * ξ s₀ := by rwa [div_lt_iff₀ hξ0] at hK'
  set a := pieceStart ξ s₀ s₁ with ha
  have hK : a K = s₁ := pieceStart_eq_of_lt hξ hKlt
  have hle0 : ∀ j, s₀ ≤ a j := le_pieceStart hs
  have hle1 : ∀ j, a j ≤ s₁ := pieceStart_le
  have hmono : ∀ j, a j ≤ a (j + 1) := fun j => pieceStart_mono hξ0 (Nat.le_succ j)
  have hIcc : ∀ j, Icc ((a j : ℝ)) (a (j + 1)) ⊆ Icc (s₀ : ℝ) s₁ := fun j =>
    Icc_subset_Icc (NNReal.coe_le_coe.2 (hle0 j)) (NNReal.coe_le_coe.2 (hle1 (j + 1)))
  have hξpos : ∀ s ∈ Icc (s₀ : ℝ) s₁, ξ s₀ ≤ ξ s := fun s hs' =>
    hξ ⟨le_rfl, NNReal.coe_le_coe.2 hs⟩ hs' hs'.1
  have hvj : ∀ j, IntervalIntegrable v volume (a j) (a (j + 1)) := fun j =>
    hv.mono_set (by
      rw [uIcc_of_le (NNReal.coe_le_coe.2 hs), uIcc_of_le (NNReal.coe_le_coe.2 (hmono j))]; exact hIcc j)
  -- the variances of the pieces
  set Wj : ℕ → ℝ := fun j => ∫ s in (a j : ℝ)..(a (j + 1)), v s with hWj
  have hWj0 : ∀ j, 0 ≤ Wj j := fun j =>
    intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 (hmono j)) fun s hs' => hv0 s (hIcc j hs')
  set cj : ℕ → ℝ := fun j => Wj j + V / (K + 1) with hcj
  have hcj0 : ∀ j, 0 < cj j := fun j => add_pos_of_nonneg_of_pos (hWj0 j) (by positivity)
  -- the events of the pieces
  let u : ℕ → Ω → ℝ := fun j ω => x * c ω * 2 ^ j * ξ s₀
  let I : ℝ≥0 → Ω → Matrix Unit Unit ℂ := fun t ω => toUnitMat (N t ω)
  let E : ℕ → Set Ω := fun j => {ω | ENNReal.ofReal (u j ω) ≤
    ⨆ s ∈ Icc (a j) (a (j + 1)), ‖I s ω - I (a j) ω‖ₑ}
  have hIto : IsItoIntegral P ℱ W (fun i t ω => toUnitMat (β i t ω)) I :=
    QD.Lib.Ito.isItoIntegral_linearMap hN toUnitMat
  have hu0' : ∀ j ω, 0 < u j ω := fun j ω => mul_pos (mul_pos (mul_pos hx0 (hc0 ω)) (by positivity)) hξ0
  -- each piece, by Lemma 6.6
  have hpiece : ∀ j, P (A ∩ E j) ≤ ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / 8 / cj j))) * P A := by
    intro j
    have hF : ℱ s₀ ≤ ℱ (a j) := ℱ.mono (hle0 j)
    let b : ℝ≥0 → Ω → ℝ := fun s ω => (c ω * ξ s) ^ 2 * v s
    let v₀ : Ω → ℝ := fun ω => (c ω * 2 ^ (j + 1) * ξ s₀) ^ 2 * cj j
    have hcm : Measurable[ℱ (a j)] c := hc.mono hF le_rfl
    have hb : ∀ s, Measurable[ℱ (a j)] (b s) := fun s => ((hcm.mul_const _).pow_const 2).mul_const _
    have hv₀ : Measurable[ℱ (a j)] v₀ := (((hcm.mul_const _).mul_const _).pow_const 2).mul_const _
    have hv₀0 : ∀ ω, 0 < v₀ ω := fun ω => mul_pos (pow_pos (mul_pos (mul_pos (hc0 ω) (by positivity)) hξ0) 2) (hcj0 j)
    have hu : Measurable[ℱ (a j)] (u j) := ((hcm.const_mul x).mul_const _).mul_const _
    have hu0 : ∀ ω, 0 < u j ω := fun ω => mul_pos (mul_pos (mul_pos hx0 (hc0 ω)) (by positivity)) hξ0
    have haj : (a j : ℝ) ≤ a (j + 1) := NNReal.coe_le_coe.2 (hmono j)
    have hcond : ∀ᵐ ω ∂P, IntervalIntegrable (fun s : ℝ => b s.toNNReal ω) volume (a j) (a (j + 1)) ∧
        timeIntegral (fun s => b s ω) (a j) (a (j + 1)) ≤ v₀ ω ∧
        ∀ s, a j ≤ s → s ≤ a (j + 1) → familyVariance (fun i => toUnitMat (β i s ω)) ≤ b s ω := by
      filter_upwards [hvar] with ω hω
      have hcongr : EqOn (fun s : ℝ => b s.toNNReal ω) (fun s => c ω ^ 2 * (ξ s ^ 2 * v s)) (uIcc (a j : ℝ) (a (j + 1))) := by
        intro s hs'
        rw [uIcc_of_le haj] at hs'
        have hs0 : (0 : ℝ) ≤ s := (a j).2.trans hs'.1
        simp only [b, Real.coe_toNNReal _ hs0]
        ring
      have hint : IntervalIntegrable (fun s => c ω ^ 2 * (ξ s ^ 2 * v s)) volume (a j) (a (j + 1)) :=
        (intervalIntegrable_sq_mul haj (hξ.mono (hIcc j))
          (fun s hs' => hξ0.le.trans (hξpos s (hIcc j hs'))) (hvj j)).const_mul _
      refine ⟨hint.congr (hcongr.symm.mono uIoc_subset_uIcc), ?_, fun s hs1 hs2 => ?_⟩
      · rw [timeIntegral, intervalIntegral.integral_congr hcongr]
        have hbound : ∫ s in (a j : ℝ)..(a (j + 1)), c ω ^ 2 * (ξ s ^ 2 * v s) ≤
            ∫ s in (a j : ℝ)..(a (j + 1)), (c ω * 2 ^ (j + 1) * ξ s₀) ^ 2 * v s := by
          refine intervalIntegral.integral_mono_ae_restrict haj hint ((hvj j).const_mul _) ?_
          have hne : ∀ᵐ s ∂(volume.restrict (Icc (a j : ℝ) (a (j + 1)))), s ≠ (a (j + 1) : ℝ) :=
            ae_restrict_of_ae (Measure.ae_ne volume _)
          filter_upwards [hne, ae_restrict_mem measurableSet_Icc] with s hs1 hs2
          have hs0 : (0 : ℝ) ≤ s := (a j).2.trans hs2.1
          have hlt : s.toNNReal < a (j + 1) := by
            rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs0]
            exact lt_of_le_of_ne hs2.2 hs1
          have hst : s₀ ≤ s.toNNReal := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]
            exact (NNReal.coe_le_coe.2 (hle0 j)).trans hs2.1
          have h1 := lt_of_lt_pieceStart hst hlt
          rw [Real.coe_toNNReal _ hs0] at h1
          have h2 : ξ s₀ ≤ ξ s := hξpos s (hIcc j hs2)
          have hvs := hv0 s (hIcc j hs2)
          have hsq : ξ s ^ 2 ≤ (2 ^ (j + 1) * ξ s₀) ^ 2 := pow_le_pow_left₀ (hξ0.le.trans h2) h1.le 2
          calc c ω ^ 2 * (ξ s ^ 2 * v s) ≤ c ω ^ 2 * ((2 ^ (j + 1) * ξ s₀) ^ 2 * v s) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq hvs) (sq_nonneg _)
            _ = (c ω * 2 ^ (j + 1) * ξ s₀) ^ 2 * v s := by ring
        refine hbound.trans ?_
        rw [intervalIntegral.integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have : Wj j ≤ cj j := le_add_of_nonneg_right (by positivity)
        exact this
      · exact (familyVariance_toUnitMat_le _).trans (hω s ((hle0 j).trans hs1) (hs2.trans (hle1 (j + 1))))
    have hmax := hMax Ω mΩ P ℱ κ W hW Unit Unit (fun i t ω => toUnitMat (β i t ω)) I hIto (a j) (a (j + 1)) b v₀
      (hmono j) hb hv₀ hv₀0 hcond (u j) hu hu0 A (hF _ hA)
    refine hmax.trans (le_of_eq ?_)
    have hconst : ∀ ω, ((Fintype.card Unit + Fintype.card Unit : ℝ) * Real.exp (-(u j ω ^ 2) / (2 * v₀ ω))) =
        2 * Real.exp (-(x ^ 2 / 8 / cj j)) := by
      intro ω
      have hcω := (hc0 ω).ne'
      have hcjne := (hcj0 j).ne'
      have hξne := hξ0.ne'
      congr 1
      · simp only [Fintype.card_unit, Nat.cast_one]; norm_num
      · congr 1
        simp only [u, v₀]
        field_simp
        ring
    simp_rw [hconst]
    rw [setLIntegral_const, mul_comm]
  -- the inclusion of the event in the union of the events of the pieces
  have hsub : A ∩ {ω | ∃ s : ℝ≥0, s₀ ≤ s ∧ s ≤ s₁ ∧ 2 * x * (c ω * ξ s) < |N s ω - N s₀ ω|} ⊆
      ⋃ j ∈ Finset.range K, A ∩ E j := by
    rintro ω ⟨hωA, s, hs0, hs1, hsN⟩
    by_contra hcon
    simp only [mem_iUnion, mem_inter_iff, Finset.mem_range, not_exists, not_and] at hcon
    have hpath := peel_path hs hξ0 hξ hK (fun t => N t ω) (y := x * c ω * ξ s₀)
      (by have := hc0 ω; positivity) (fun j hj t ht1 ht2 => ?_) s hs0 hs1
    · have e : 2 * (x * c ω * ξ s₀) * (ξ s / ξ s₀) = 2 * x * (c ω * ξ s) := by
        field_simp
      rw [e] at hpath
      exact (not_lt.2 hpath) hsN
    · have hnot : ¬ ENNReal.ofReal (u j ω) ≤ ⨆ s ∈ Icc (a j) (a (j + 1)), ‖I s ω - I (a j) ω‖ₑ :=
        hcon j hj hωA
      push Not at hnot
      have hle : ‖I t ω - I (a j) ω‖ₑ < ENNReal.ofReal (u j ω) :=
        lt_of_le_of_lt (le_iSup₂ (f := fun s (_ : s ∈ Icc (a j) (a (j + 1))) => ‖I s ω - I (a j) ω‖ₑ) t ⟨ht1, ht2⟩) hnot
      rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (hu0' j ω)] at hle
      have hI : I t ω - I (a j) ω = toUnitMat (N t ω - N (a j) ω) := by simp [I, map_sub]
      rw [hI] at hle
      have := (abs_le_norm_toUnitMat _).trans hle.le
      calc |N t ω - N (a j) ω| ≤ u j ω := this
        _ = x * c ω * ξ s₀ * 2 ^ j := by simp only [u]; ring
  -- summing the pieces
  have hsumW : ∑ j ∈ Finset.range K, Wj j = ∫ s in (s₀ : ℝ)..s₁, v s := by
    have := intervalIntegral.sum_integral_adjacent_intervals (a := fun j => (a j : ℝ)) (n := K) (f := v)
      (μ := volume) (fun j _ => hvj j)
    have h0 : a 0 = s₀ := pieceStart_zero hs
    rw [this, hK, h0]
  have hsumc : ∑ j ∈ Finset.range K, cj j ≤ 2 * V := by
    simp only [hcj, Finset.sum_add_distrib, hsumW, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (K : ℝ) * (V / (K + 1)) ≤ V := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hexp := sum_exp_neg_div_le cj (a := x ^ 2 / 8) (fun j _ => hcj0 j) hsumc (by linarith)
  have e2 : x ^ 2 / 8 / (2 * V) = x ^ 2 / (16 * V) := by field_simp; ring
  rw [e2] at hexp
  calc P (A ∩ {ω | ∃ s : ℝ≥0, s₀ ≤ s ∧ s ≤ s₁ ∧ 2 * x * (c ω * ξ s) < |N s ω - N s₀ ω|})
      ≤ P (⋃ j ∈ Finset.range K, A ∩ E j) := measure_mono hsub
    _ ≤ ∑ j ∈ Finset.range K, P (A ∩ E j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range K, ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / 8 / cj j))) * P A :=
        Finset.sum_le_sum fun j _ => hpiece j
    _ = ENNReal.ofReal (∑ j ∈ Finset.range K, 2 * Real.exp (-(x ^ 2 / 8 / cj j))) * P A := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        rw [← Finset.mul_sum]
        linarith

end QD.Persist
