module

public import QD.Statements.M2.M2Ito
public import QD.Statements.M6.M6MaximumClaim
public import QD.Lib.Ito
public import QD.Lib.ItoTools
public import QD.Lib.Lattice
public import QD.Lib.Walk
public import QD.Lib.Direction
public import QD.Lib.MatrixNorms
public import QD.Lib.FamilyVarianceScalar
public import QD.Proofs.M6TraceClaim.Cond

/-!
# `M6TraceClaim`: the trace field up to the exit from the closed set of good inputs
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.M6TraceClaim

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The integral of `(1 + η - r)^{-3/4}`. -/
lemma integral_weight_le {η t : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ht0 : 0 ≤ t) (ht : t < 1 + η) :
    IntervalIntegrable (fun r : ℝ => (1 + η - r) ^ (-(3 / 4) : ℝ)) volume 0 t ∧
      ∫ r in (0 : ℝ)..t, (1 + η - r) ^ (-(3 / 4) : ℝ) ≤ 8 := by
  have hcont : ContinuousOn (fun r : ℝ => (1 + η - r) ^ (-(3 / 4) : ℝ)) (Set.uIcc 0 t) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun r hr => Or.inl ?_
    rw [Set.uIcc_of_le ht0] at hr
    have := hr.2
    exact ne_of_gt (by linarith)
  refine ⟨hcont.intervalIntegrable, ?_⟩
  rw [intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ (-(3 / 4) : ℝ)), sub_zero,
    integral_rpow (Or.inl (by norm_num))]
  rw [show (-(3 / 4) : ℝ) + 1 = 1 / 4 by norm_num]
  have h1 : 0 ≤ (1 + η - t) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h2 : (1 + η) ^ (1 / 4 : ℝ) ≤ 2 := by
    refine (Real.rpow_le_rpow (by linarith) (show 1 + η ≤ 2 by linarith) (by norm_num)).trans ?_
    conv_rhs => rw [← Real.rpow_one 2]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- The weight dominates `h` and equals `h^{3/2}`. -/
lemma height_weight {η r : ℝ} (hη1 : η ≤ 1) (hb0 : 0 < 1 - r + η) (hr0 : 0 ≤ r) :
    heightLength (1 - r) η ≤ 2 * (1 + η - r) ^ (-(3 / 4) : ℝ) ∧
      heightLength (1 - r) η ^ (3 / 2 : ℝ) = (1 + η - r) ^ (-(3 / 4) : ℝ) := by
  have e : 1 + η - r = 1 - r + η := by ring
  constructor
  · change (1 - r + η) ^ (-(1 / 2 : ℝ)) ≤ 2 * (1 + η - r) ^ (-(3 / 4) : ℝ)
    rw [e, show (-(1 / 2) : ℝ) = 1 / 4 + -(3 / 4) by norm_num, Real.rpow_add hb0]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hb0.le _)
    refine (Real.rpow_le_rpow hb0.le (show 1 - r + η ≤ 2 by linarith) (by norm_num)).trans ?_
    conv_rhs => rw [← Real.rpow_one 2]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  · change ((1 - r + η) ^ (-(1 / 2 : ℝ))) ^ (3 / 2 : ℝ) = (1 + η - r) ^ (-(3 / 4) : ℝ)
    rw [e, ← Real.rpow_mul hb0.le]
    norm_num

/-- The integral of the variance bound over the time interval. -/
lemma variance_time {η T Cq : ℝ} {M : ℕ} (hM : 0 < M) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hTlt : T < 1 + η) (hTη : η = 0 → T < 1) (hCq : 0 < Cq) (f : ℝ → ℝ) (hf : Continuous f)
    (hfe : ∀ r, 0 ≤ r → r ≤ T → f r = Cq * heightLength (1 - r) η / (M : ℝ) ^ 2) :
    IntervalIntegrable f volume 0 T ∧ ∫ r in (0 : ℝ)..T, f r ≤ 16 * Cq / (M : ℝ) ^ 2 ∧
      (0 < T → 0 < ∫ r in (0 : ℝ)..T, f r) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hbase : ∀ r, r ≤ T → 0 < 1 - r + η := by
    intro r hr
    rcases hη0.lt_or_eq with h0 | h0
    · linarith
    · have := hTη h0.symm
      linarith
  obtain ⟨hwi, hwb⟩ := integral_weight_le hη0 hη1 hT0 hTlt
  have hint : IntervalIntegrable f volume 0 T := hf.intervalIntegrable _ _
  refine ⟨hint, ?_, fun hTpos => ?_⟩
  · have h1 : ∫ r in (0 : ℝ)..T, f r ≤ ∫ r in (0 : ℝ)..T, 2 * Cq / (M : ℝ) ^ 2 * (1 + η - r) ^ (-(3 / 4) : ℝ) := by
      refine intervalIntegral.integral_mono_on hT0 hint (hwi.const_mul _) fun r hr => ?_
      rw [hfe r hr.1 hr.2]
      have h2 := mul_le_mul_of_nonneg_left
        (height_weight hη1 (hbase r hr.2) hr.1).1 hCq.le
      refine (div_le_div_of_nonneg_right h2 (sq_nonneg _)).trans_eq ?_
      ring
    refine h1.trans ?_
    rw [intervalIntegral.integral_const_mul]
    have h3 := mul_le_mul_of_nonneg_left hwb (show 0 ≤ 2 * Cq / (M : ℝ) ^ 2 by positivity)
    refine h3.trans_eq ?_
    ring
  · refine intervalIntegral.intervalIntegral_pos_of_pos_on hint (fun r hr => ?_) hTpos
    rw [hfe r hr.1.le hr.2.le]
    have h1 : 0 < heightLength (1 - r) η := Real.rpow_pos_of_pos (hbase r hr.2.le) _
    positivity

/-- The integrated drift. -/
lemma drift_integral {η t Cq : ℝ} {M : ℕ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ht0 : 0 ≤ t) (ht : t < 1 + η)
    (hCq : 0 ≤ Cq) (f : ℝ → ℂ) (hf : ∀ r, 0 < r → r ≤ t → ‖f r‖ ≤ Cq / (M : ℝ) ^ 2 * (1 + η - r) ^ (-(3 / 4) : ℝ)) :
    ‖∫ r in (0 : ℝ)..t, f r‖ ≤ 8 * Cq / (M : ℝ) ^ 2 := by
  obtain ⟨hwi, hwb⟩ := integral_weight_le hη0 hη1 ht0 ht
  have h1 : ‖∫ r in (0 : ℝ)..t, f r‖ ≤ ∫ r in (0 : ℝ)..t, Cq / (M : ℝ) ^ 2 * (1 + η - r) ^ (-(3 / 4) : ℝ) :=
    intervalIntegral.norm_integral_le_of_norm_le ht0 (ae_of_all _ fun r hr => hf r hr.1 hr.2) (hwi.const_mul _)
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hwb (show 0 ≤ Cq / (M : ℝ) ^ 2 by positivity)).trans_eq ?_
  ring

/-- The size of the noise off the exceptional event. -/
lemma noise_size {X : Matrix (Fin 1) (Fin 1) ℂ} {V Cq : ℝ} {M : ℕ} (hM : 0 < M) (hCq : 0 ≤ Cq)
    (hX : ‖X‖ₑ < ENNReal.ofReal ((M : ℝ) ^ (0.48 : ℝ) * √V)) (hV : V ≤ 16 * Cq / (M : ℝ) ^ 2) :
    ‖X 0 0‖ ≤ 4 * √Cq * (M : ℝ) ^ (-0.52 : ℝ) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [← ofReal_norm] at hX
  have h3 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).1 hX
  have h4 : ‖X 0 0‖ ≤ ‖X‖ := QD.Lib.Walk.norm_entry_le_norm X 0 0
  have h5 : √V ≤ 4 * √Cq / M := by
    refine (Real.sqrt_le_left (by positivity)).2 (hV.trans_eq ?_)
    rw [div_pow, mul_pow, Real.sq_sqrt hCq]
    ring
  refine h4.trans (h3.le.trans
    ((mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hMr.le _)).trans_eq ?_))
  have e : (M : ℝ) ^ (0.48 : ℝ) / (M : ℝ) = (M : ℝ) ^ (-0.52 : ℝ) := by
    rw [show (-0.52 : ℝ) = 0.48 - 1 by norm_num, Real.rpow_sub hMr, Real.rpow_one]
  rw [← e]
  ring

lemma Data.len_eq (P : Data Λ M) {t : ℝ} (ht : t ≤ P.T) : P.len t = heightLength (1 - t) P.z.im := by
  unfold Data.len
  rw [min_eq_left ht]

lemma Data.continuous_len (P : Data Λ M) (hT : ∀ t, t ≤ P.T → 0 < 1 - t + P.z.im) : Continuous P.len := by
  unfold Data.len heightLength
  exact Continuous.rpow_const (by fun_prop) fun t => Or.inl (hT _ (min_le_right t P.T)).ne'

/-- The trace field up to the exit from the good inputs: Itô's formula, the maximal bound and the integrated drift. -/
lemma trace_run (hIto : QD.M2Ito.Stmt) (hMax : QD.M6MaximumClaim.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar)
    (hcs' : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {n : ℕ} (hΛ : IsCubeOfSide Λ n) (cd : Cond)
    (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 0 < M) (z m : ℂ)
    (hzre : z.re ∈ Set.Icc a b') (hη0 : 0 ≤ z.im) (hη1 : z.im ≤ 1) (T ε c C Cq : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hTlt : T < 1 + z.im) (hTη : z.im = 0 → T < 1) (hc : 0 < c) (hCq : 0 < Cq) (D : Data Λ M)
    (hD : D = ⟨walkMatrix cd Λ, z, m, T, ε, c, C, Cq⟩) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    (hW' : IsBrownianFamily P ℱ.rightCont W) (X : ℝ≥0 → Ω → CubeDirection Λ M → ℝ)
    (hX : X = fun u ω ι => W ι.toLattice u ω) (gp : ℝ≥0 → Ω → Λ → ℂ) (Live : ℝ≥0 → Ω → Prop)
    (hclosed : IsClosed D.good) (hstart : ∃ G J, D.Cond 0 (input D.S 0) (fun _ => m) G J)
    (huniq : ∀ t : ℝ, t ≤ T → ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian → ∀ g g' G G' J J',
      D.Cond t H' g G J → D.Cond t H' g' G' J' → g = g')
    (hsol : ∀ ω s, Live s ω → (s : ℝ) ≤ T ∧ ∀ v : ℝ≥0, v ≤ s → ∃ G J, D.Cond v (input D.S (X v ω)) (gp v ω) G J) :
    P {ω | ¬ ∀ s : ℝ≥0, Live s ω → ∀ x, ‖gp s ω x - m‖ ≤ (4 * √Cq + 8 * Cq) * (M : ℝ) ^ (-0.52 : ℝ)} ≤
      ENNReal.ofReal (Fintype.card Λ * (2 * Real.exp (-(((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2))) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hDS : D.S = walkMatrix cd Λ := by rw [hD]
  have hDz : D.z = z := by rw [hD]
  have hDT : D.T = T := by rw [hD]
  have hDc : D.c = c := by rw [hD]
  have hDCq : D.Cq = Cq := by rw [hD]
  set S : Matrix Λ Λ ℝ := walkMatrix cd Λ with hS
  have hbase : ∀ t : ℝ, t ≤ T → 0 < 1 - t + z.im := by
    intro t ht
    rcases hη0.lt_or_eq with h0 | h0
    · linarith
    · have := hTη h0.symm
      linarith
  have hlenEq : ∀ t : ℝ, t ≤ T → D.len t = heightLength (1 - t) z.im := by
    intro t ht
    rw [D.len_eq (hDT ▸ ht), hDz]
  have hlen0 : ∀ t : ℝ, t ≤ T → 0 < D.len t := by
    intro t ht
    rw [hlenEq t ht]
    exact Real.rpow_pos_of_pos (hbase _ ht) _
  have hspec : ∀ t : ℝ, t ≤ T → ∀ H' g G J, D.Cond t H' g G J →
      G = shiftedResolvent H' S t z g ∧ J = traceSolve S t G ∧
        IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S)) ∧
        (if 0 < z.im then IsUpperSolution H' S t z g else IsPositiveBranch H' S t z.re g) := by
    intro t ht H' g G J h
    have h1 := h.spec D z.re (by rw [hDz]) (by rw [hDz]; exact hη0) (hDc ▸ hc) (hlen0 t ht) (ht.trans hT1)
      (fun h0 => lt_of_le_of_lt ht (hTη (hDz ▸ h0)))
    rw [hDS, hDz] at h1
    exact ⟨h1.1, h1.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
  set sT : ℝ≥0 := T.toNNReal with hsT
  have hsTc : (sT : ℝ) = T := Real.coe_toNNReal _ hT0
  have hWc : IsBrownianFamily P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) :=
    QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective
  have hWc' : IsBrownianFamily P ℱ.rightCont (fun ι : CubeDirection Λ M => W ι.toLattice) :=
    QD.Lib.ItoTools.brownian_subfamily hW' QD.Lib.toLattice_injective
  set H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun u ω => input S (X u ω) with hH
  have hHherm : ∀ u ω, (H u ω).IsHermitian := fun u ω => isHermitian_input S (X u ω)
  have hinput0 : input S (0 : CubeDirection Λ M → ℝ) = (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
    simp [input]
  -- the exit time and the trace field
  set Y : ℝ≥0 → Ω → ℝ × (CubeDirection Λ M → ℝ) := fun u ω => ((u : ℝ), X u ω) with hY
  have hXm : ∀ u, Measurable[ℱ u] (X u) := fun u => by
    rw [hX]
    exact @Measurable.of_eval _ _ _ (ℱ u) _ _ fun ι => hWc.2.2.2.1 ι u
  have hYm : ∀ u, Measurable[ℱ u] (Y u) := fun u => measurable_const.prodMk (hXm u)
  obtain ⟨σ, hσ, hσ1, hσ2⟩ := QD.Lib.ExitTime.exists_exit ℱ Y hYm D.good hclosed sT
  classical
  set gs : ℝ≥0 → Ω → Λ → ℂ := fun (u : ℝ≥0) (ω : Ω) =>
    if hex : ∃ g G J, D.Cond (u : ℝ) (H u ω) g G J then hex.choose else 0 with hgs
  have hgsC : ∀ (u : ℝ≥0) (ω : Ω), (∃ g G J, D.Cond (u : ℝ) (H u ω) g G J) →
      ∃ G J, D.Cond (u : ℝ) (H u ω) (gs u ω) G J := by
    intro u ω hex
    have e : gs u ω = hex.choose := dite_eq_left hex
    rw [e]
    exact hex.choose_spec
  -- good paths
  have hgood : ∀ᵐ ω ∂P, (∀ ι : CubeDirection Λ M, Continuous fun u => X u ω ι) ∧ X 0 ω = 0 := by
    have h1 : ∀ᵐ ω ∂P, ∀ ι : CubeDirection Λ M, Continuous fun u => W ι.toLattice u ω :=
      ae_all_iff.2 fun ι => (hWc.2.1 ι).cont
    have h2 : ∀ᵐ ω ∂P, ∀ ι : CubeDirection Λ M, W ι.toLattice 0 ω = 0 :=
      ae_all_iff.2 fun ι => (hWc.2.1 ι).toIsPreBrownianReal.eval_zero_ae_eq_zero
    filter_upwards [h1, h2] with ω h3 h4
    rw [hX]
    exact ⟨h3, funext h4⟩
  have hin : ∀ ω, (∀ ι : CubeDirection Λ M, Continuous fun u => X u ω ι) → X 0 ω = 0 → ∀ u ≤ σ ω, Y u ω ∈ D.good := by
    intro ω h3 h4
    refine hσ2 ω (NNReal.continuous_coe.prodMk (continuous_pi h3)) ?_
    have e : Y 0 ω = (0, 0) := Prod.ext NNReal.coe_zero h4
    rw [e]
    obtain ⟨G, J, h⟩ := hstart
    exact ⟨⟨le_rfl, hDT ▸ hT0⟩, fun _ => m, G, J, h⟩
  have hex : ∀ ω, (∀ ι : CubeDirection Λ M, Continuous fun u => X u ω ι) → X 0 ω = 0 → ∀ u ≤ σ ω,
      (u : ℝ) ≤ T ∧ ∃ G J, D.Cond (u : ℝ) (H u ω) (gs u ω) G J := by
    intro ω h3 h4 u hu
    obtain ⟨hI, h⟩ := hin ω h3 h4 u hu
    refine ⟨hDT ▸ hI.2, hgsC u ω ?_⟩
    rw [hDS] at h
    exact h
  -- Itô's formula
  have hsT1 : (sT : ℝ) ≤ 1 := hsTc ▸ hT1
  have hHm : Measurable[ℱ.rightCont 0] (H 0) := by
    refine @Measurable.of_eval _ _ _ (ℱ.rightCont 0) _ _ fun i =>
      @Measurable.of_eval _ _ _ (ℱ.rightCont 0) _ _ fun j => ?_
    have hcont : Continuous fun v : CubeDirection Λ M → ℝ => input S v i j := by
      unfold input
      refine Continuous.matrix_elem (continuous_finsetSum _ fun ι _ => ?_) i j
      exact (Complex.continuous_ofReal.comp (continuous_apply ι)).smul continuous_const
    have h0 : Measurable[ℱ.rightCont 0] (X 0) := by
      rw [hX]
      exact @Measurable.of_eval _ _ _ (ℱ.rightCont 0) _ _ fun ι => hWc'.2.2.2.1 ι 0
    exact hcont.measurable.comp h0
  have hdriftint : ∀ t : ℝ≥0, Matrix.of (timeIntegral (fun _ => Matrix.of.symm
      (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) 0 t) = 0 := by
    intro t
    have e : timeIntegral (fun _ => Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) 0 t = 0 :=
      intervalIntegral.integral_zero
    rw [e]
    rfl
  have hinterval : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ t → t ≤ sT → H t ω = H 0 ω +
      ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice 0 ω : ℝ) : ℂ) • direction S ι +
        Matrix.of (timeIntegral (fun _ => Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) 0 t) := by
    refine ae_of_all _ fun ω t _ _ => ?_
    rw [hdriftint, add_zero, hH, hX]
    unfold input
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [← add_smul]
    push_cast
    ring_nf
  have hbranch : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (0 ≤ t ∧ t ≤ sT ∧ (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0)) →
      (if 0 < z.im then IsUpperSolution (H t ω) S t z (gs t ω) else IsPositiveBranch (H t ω) S t z.re (gs t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H t ω) S t z (gs t ω))
        (shiftedResolvent (H t ω) S t z (gs t ω)) * cplx S)) := by
    filter_upwards [hgood] with ω hω t ht
    obtain ⟨htT, G, J, hcg⟩ := hex ω hω.1 hω.2 t (WithTop.coe_le_coe.1 ht.2.2)
    obtain ⟨hG, -, hU, hbr⟩ := hspec t htT _ _ _ _ hcg
    exact ⟨hbr, hG ▸ hU⟩
  obtain ⟨H₀, g₀, -, -, hagree, NG, Ng, -, hNg, hdec⟩ := hIto cstar hcs hcs' a b' ha hab hb' n Λ hΛ cd hcd hdeg M hM
    z hzre hη0 hη1 Ω mΩ P ℱ.rightCont W hW' 0 sT (fun ω => (σ ω : WithTop ℝ≥0)) zero_le hsT1 hσ H (fun _ _ => 0) gs
    hHm (ae_of_all _ fun ω => hHherm 0 ω) (isStronglyProgressive_const _ _) (fun _ _ => Matrix.isHermitian_zero)
    (ae_of_all _ fun _ _ => intervalIntegrable_const) hinterval hbranch
  -- the processes of the maximal bound
  let L : Λ → (Λ → ℂ) →ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℂ := fun x =>
    { toFun := fun v => Matrix.of fun _ _ => v x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  set a' : ℝ≥0 → ℝ := fun s => Cq * D.len s / (M : ℝ) ^ 2 with ha'
  have hcontlen : Continuous fun r : ℝ => Cq * D.len r / (M : ℝ) ^ 2 := by
    have h1 : Continuous D.len := D.continuous_len fun t ht => by
      rw [hDz]
      exact hbase t (hDT ▸ ht)
    exact (continuous_const.mul h1).div_const _
  obtain ⟨haint0, hVb, hVp⟩ := variance_time hM hη0 hη1 hT0 hT1 hTlt hTη hCq _ hcontlen
    (fun r _ hr => by rw [hlenEq r hr])
  have haEq : Set.EqOn (fun r : ℝ => Cq * D.len r / (M : ℝ) ^ 2) (fun r : ℝ => a' r.toNNReal) (Set.uIcc 0 T) := by
    intro r hr
    rw [Set.uIcc_of_le hT0] at hr
    simp only [ha', Real.coe_toNNReal r hr.1]
  have haint : IntervalIntegrable (fun r : ℝ => a' r.toNNReal) volume ((0 : ℝ≥0) : ℝ) (sT : ℝ) := by
    rw [NNReal.coe_zero, hsTc]
    exact (hcontlen.continuousOn.congr haEq.symm).intervalIntegrable
  have htimeEq : timeIntegral a' 0 sT = ∫ r in (0 : ℝ)..T, Cq * D.len r / (M : ℝ) ^ 2 := by
    rw [timeIntegral, NNReal.coe_zero, hsTc]
    exact intervalIntegral.integral_congr haEq.symm
  have htimeB : timeIntegral a' 0 sT ≤ 16 * Cq / (M : ℝ) ^ 2 := htimeEq ▸ hVb
  have htimeP : 0 < T → 0 < timeIntegral a' 0 sT := fun h => htimeEq ▸ hVp h
  set liv : ℝ≥0 → Ω → Prop := fun t ω => 0 ≤ t ∧ t ≤ sT ∧ (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) with hliv
  set B : Λ → CubeDirection Λ M → ℝ≥0 → Ω → Matrix (Fin 1) (Fin 1) ℂ := fun x ι s ω =>
    L x ({ω' | liv s ω'}.indicator
      (fun ω' => traceCoeff S s (shiftedResolvent (H₀ s ω') S s z (g₀ s ω')) (direction S ι)) ω) with hBdef
  have hIint : ∀ x, IsItoIntegral P ℱ.rightCont (fun ι : CubeDirection Λ M => W ι.toLattice) (B x)
      (fun t ω => L x (Ng t ω)) := fun x => QD.Lib.Ito.isItoIntegral_linearMap hNg (L x)
  set u : ℝ := (M : ℝ) ^ (0.48 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hMr _
  set Ev : Λ → Set Ω := fun x => {ω | 0 < T ∧ ENNReal.ofReal (u * √(timeIntegral a' 0 sT)) ≤
    ⨆ s ∈ Set.Icc 0 sT, ‖L x (Ng s ω) - L x (Ng 0 ω)‖ₑ} with hEv
  have hPEv : ∀ x, P (Ev x) ≤ ENNReal.ofReal (2 * Real.exp (-(u ^ 2) / 2)) := by
    intro x
    by_cases hTpos : 0 < T
    swap
    · have e : Ev x = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hTpos hω.1
      rw [e, measure_empty]
      exact zero_le
    have hvar : ∀ᵐ ω ∂P, ∀ s, 0 ≤ s → s ≤ sT → familyVariance (fun ι => B x ι s ω) ≤ a' s := by
      filter_upwards [hgood, hagree] with ω hω hag s _ hs
      have hsT' : (s : ℝ) ≤ T := hsTc ▸ NNReal.coe_le_coe.2 hs
      refine (QD.Lib.familyVariance_scalar_le (fun ι => ({ω' | liv s ω'}.indicator
        (fun ω' => traceCoeff S s (shiftedResolvent (H₀ s ω') S s z (g₀ s ω')) (direction S ι)) ω) x)).trans ?_
      by_cases hl : liv s ω
      swap
      · have e : ∀ ι : CubeDirection Λ M, ({ω' | liv s ω'}.indicator
            (fun ω' => traceCoeff S s (shiftedResolvent (H₀ s ω') S s z (g₀ s ω')) (direction S ι)) ω) = 0 :=
          fun ι => Set.indicator_of_notMem (by exact hl) _
        have h0 : ∑ ι : CubeDirection Λ M, ‖({ω' | liv s ω'}.indicator
            (fun ω' => traceCoeff S s (shiftedResolvent (H₀ s ω') S s z (g₀ s ω')) (direction S ι)) ω) x‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun ι _ => by rw [e ι, Pi.zero_apply, norm_zero, zero_pow two_ne_zero]
        rw [h0]
        have h1 := hlen0 _ hsT'
        simp only [ha']
        positivity
      obtain ⟨-, G, J, hcg⟩ := hex ω hω.1 hω.2 s (WithTop.coe_le_coe.1 hl.2.2)
      obtain ⟨hG, hJ, -⟩ := hspec s hsT' _ _ _ _ hcg
      have h2 := hcg.bracket x
      rw [hJ, hG, hDS, hDCq] at h2
      have e : ∀ ι : CubeDirection Λ M, ({ω' | liv s ω'}.indicator
          (fun ω' => traceCoeff S s (shiftedResolvent (H₀ s ω') S s z (g₀ s ω')) (direction S ι)) ω) =
          traceCoeff S s (shiftedResolvent (H s ω) S s z (gs s ω)) (direction S ι) := by
        intro ι
        rw [Set.indicator_of_mem (by exact hl), (hag s hl).1, (hag s hl).2]
      simp only [e]
      exact h2
    have h1 := hMax Ω mΩ P ℱ.rightCont (CubeDirection Λ M) (fun ι => W ι.toLattice) hWc' (Fin 1) (Fin 1) (B x)
      (fun t ω => L x (Ng t ω)) (hIint x) 0 sT a' zero_le haint (htimeP hTpos) hvar u hu0
    refine le_trans (measure_mono fun ω hω => hω.2) (h1.trans_eq ?_)
    simp only [Fintype.card_fin]
    norm_num
  -- the deterministic estimate on a good path
  have hbad : {ω | ¬ ∀ s : ℝ≥0, Live s ω → ∀ x, ‖gp s ω x - m‖ ≤ (4 * √Cq + 8 * Cq) * (M : ℝ) ^ (-0.52 : ℝ)}
      ≤ᵐ[P] ⋃ x, Ev x := by
    filter_upwards [hgood, hagree, hdec] with ω hω hag hde hbadω
    by_contra hnot
    refine hbadω fun s hs x => ?_
    obtain ⟨hsT', hall⟩ := hsol ω s hs
    rw [hDS] at hall
    have hsT'' : s ≤ sT := by
      rw [← NNReal.coe_le_coe, hsTc]
      exact hsT'
    have hsσ : s ≤ σ ω := hσ1 ω s hsT'' fun v hv => by
      obtain ⟨G, J, h⟩ := hall v hv
      have hvT : (v : ℝ) ≤ T := (NNReal.coe_le_coe.2 hv).trans hsT'
      refine ⟨⟨v.coe_nonneg, hDT.symm ▸ hvT⟩, gp v ω, G, J, ?_⟩
      rw [hDS]
      exact h
    have hl : ∀ v ≤ s, liv v ω := fun v hv =>
      ⟨zero_le, hv.trans hsT'', WithTop.coe_le_coe.2 (hv.trans hsσ)⟩
    have heq : ∀ v ≤ s, gs v ω = gp v ω := by
      intro v hv
      obtain ⟨G, J, h⟩ := hall v hv
      obtain ⟨G', J', h'⟩ := hgsC v ω ⟨_, _, _, h⟩
      exact huniq v ((NNReal.coe_le_coe.2 hv).trans hsT') (H v ω) (hHherm v ω) _ _ _ _ _ _ h' h
    have hg0 : gs 0 ω = fun _ => m := by
      obtain ⟨G, J, h⟩ := hgsC 0 ω (by
        obtain ⟨G, J, h⟩ := hall 0 zero_le
        exact ⟨_, _, _, h⟩)
      obtain ⟨G', J', h'⟩ := hstart
      have h2 : H 0 ω = 0 := by
        change input S (X 0 ω) = 0
        rw [hω.2, hinput0]
      rw [h2, NNReal.coe_zero] at h
      rw [hDS, hinput0] at h'
      exact huniq 0 hT0 0 Matrix.isHermitian_zero _ _ _ _ _ _ h h'
    obtain ⟨-, hint, -, hg, -⟩ := hde s (hl s le_rfl)
    set gd : ℝ → Λ → ℂ := fun r =>
      ∑ bA : Root Λ, rootTraceDrift S r.toNNReal (shiftedResolvent (H r.toNNReal ω) S r.toNNReal z (gs r.toNNReal ω)) bA +
        inputTraceDrift S r.toNNReal (shiftedResolvent (H r.toNNReal ω) S r.toNNReal z (gs r.toNNReal ω)) 0 with hgd
    change IntervalIntegrable gd volume ((0 : ℝ≥0) : ℝ) s at hint
    have hg' : gs s ω = gs 0 ω + (Ng s ω - Ng 0 ω) + ∫ r in ((0 : ℝ≥0) : ℝ)..(s : ℝ), gd r := hg
    rw [NNReal.coe_zero] at hint hg'
    have hsw : (s : ℝ) < 1 + z.im := lt_of_le_of_lt hsT' hTlt
    have hdr : ‖∫ r in (0 : ℝ)..(s : ℝ), gd r x‖ ≤ 8 * Cq / (M : ℝ) ^ 2 := by
      refine drift_integral hη0 hη1 s.coe_nonneg hsw hCq.le _ fun r hr0 hr => ?_
      have hrv : r.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hr
      have hrc : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr0.le
      have hrT : r ≤ T := hr.trans hsT'
      obtain ⟨G, J, hcg⟩ := hall r.toNNReal hrv
      obtain ⟨hG, hJ, -⟩ := hspec r.toNNReal (hrc.symm ▸ hrT) _ _ _ _ hcg
      have h2 := hcg.drift x
      rw [hJ, hG, hDS, hDCq] at h2
      have e2 : D.len r.toNNReal ^ (3 / 2 : ℝ) = (1 + z.im - r) ^ (-(3 / 4) : ℝ) := by
        rw [hrc, hlenEq r hrT]
        exact (height_weight hη1 (hbase r hrT) hr0.le).2
      have e3 : inputTraceDrift S r.toNNReal
          (shiftedResolvent (H r.toNNReal ω) S r.toNNReal z (gs r.toNNReal ω)) 0 = 0 := by
        have e4 : siteTraces (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by
          funext y
          simp [siteTraces, siteTrace]
        rw [inputTraceDrift, Matrix.mul_zero, Matrix.zero_mul, e4, Matrix.mulVec_zero, neg_zero]
      simp only [hgd, e3, add_zero, Finset.sum_apply]
      rw [heq _ hrv]
      refine (norm_sum_le _ _).trans (h2.trans_eq ?_)
      rw [e2]
      ring
    have hnoise : ‖Ng s ω x - Ng 0 ω x‖ ≤ 4 * √Cq * (M : ℝ) ^ (-0.52 : ℝ) := by
      rcases eq_or_lt_of_le hT0 with hTz | hTpos
      · have hs0 : s = 0 := by
          have : (s : ℝ) ≤ 0 := hTz ▸ hsT'
          exact le_antisymm (by exact_mod_cast this) zero_le
        rw [hs0, sub_self, norm_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg hMr.le _)
      have h1 : ¬ ENNReal.ofReal (u * √(timeIntegral a' 0 sT)) ≤
          ⨆ v ∈ Set.Icc 0 sT, ‖L x (Ng v ω) - L x (Ng 0 ω)‖ₑ :=
        fun hc' => hnot (Set.mem_iUnion.2 ⟨x, hTpos, hc'⟩)
      have h2 : ‖L x (Ng s ω) - L x (Ng 0 ω)‖ₑ < ENNReal.ofReal (u * √(timeIntegral a' 0 sT)) :=
        lt_of_le_of_lt (le_iSup₂ (f := fun v (_ : v ∈ Set.Icc 0 sT) => ‖L x (Ng v ω) - L x (Ng 0 ω)‖ₑ) s
          ⟨zero_le, hsT''⟩) (not_le.1 h1)
      exact noise_size hM hCq.le h2 htimeB
    have hsub : gp s ω x - m = (Ng s ω x - Ng 0 ω x) + ∫ r in (0 : ℝ)..(s : ℝ), gd r x := by
      have h1 : ∫ r in (0 : ℝ)..(s : ℝ), gd r x = (∫ r in (0 : ℝ)..(s : ℝ), gd r) x :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Λ => ℂ) x).intervalIntegral_comp_comm hint
      rw [h1, ← heq s le_rfl, hg', hg0]
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have hM52 : (M : ℝ) ^ (-2 : ℝ) ≤ (M : ℝ) ^ (-0.52 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hM1r (by norm_num)
    have hdr' : 8 * Cq / (M : ℝ) ^ 2 ≤ 8 * Cq * (M : ℝ) ^ (-0.52 : ℝ) := by
      rw [Real.rpow_neg hMr.le, Real.rpow_two] at hM52
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hM52 (by positivity)
    rw [hsub]
    refine (norm_add_le _ _).trans ((add_le_add hnoise (hdr.trans hdr')).trans_eq ?_)
    ring
  refine (measure_mono_ae hbad).trans ((measure_iUnion_fintype_le P Ev).trans ?_)
  refine (Finset.sum_le_sum fun x _ => hPEv x).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
    (Nat.cast_nonneg _)]

end QD.M6TraceClaim
