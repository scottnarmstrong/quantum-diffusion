module

public import QD.Statements.M11.M11Projection
public import QD.Lib.M11CorrectorFields.L2Proj
public import QD.Proofs.M11Projection.Cov
public import QD.Proofs.M11Projection.Fourier
public import QD.Proofs.M11Projection.Indep
public import QD.Lib.BulkInterval
public import Mathlib.Probability.Moments.Variance

/-!
# Lemma 16.8 

`QD.M11Projection.proof`, from Lemma 16.4 (translation invariance, independence) and `ExistPhiRPoly`.

* `QD.Proofs.M11Projection.Group`: `∂`, `∂*`, `Φ_R(𝓛)`, `Υ_R(𝓛)` as elements of `ℝ[ℤ³]`;
* `Fourier`: the symbol and `∑_z k_R(z)² ≤ 216 R⁻³`;
* `Cov`: the contraction bound and the bound by the range of the covariance;
* `Indep`: the covariances vanish beyond `2R_in + 2 + R_dep`;
* `Proj`: `𝒫 - 𝒫_R = 𝒫 Φ_R(𝓛)` on edge fields.

The constant is `C = 800`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

namespace QD.M11Projection

open QD.Lib.M11CorrectorFields

variable {M : ℕ}

/-- The estimate (16.25) for `Φ_R(𝓛)` on one component. -/
lemma integral_sq_kPhi_le (hin : QD.M11Inputs.Stmt) (hpoly : QD.ExistPhiRPoly.Stmt) {μ : Measure Cond} {cstar : ℝ}
    {Rdep : ℕ} (hμ : IsAdmissibleLaw μ cstar Rdep) (hM : 1 ≤ M) [IsProbabilityMeasure (inputLaw μ : Measure (Input M))]
    (hsh : ∀ z, MeasurePreserving (inputShift z) (inputLaw μ : Measure (Input M)) (inputLaw μ)) {Rin : ℝ}
    (hRin : (Rdep : ℝ) + 2 ≤ Rin) {R : ℕ} (hR : 2 ≤ R) {f : Input M → ℝ} (hf : HasInputRadius Rin f)
    (hf2 : MemLp f 2 (inputLaw μ)) :
    ∫ ω, actHom QD.Lib.InputShift.inputShift_zero QD.Lib.InputShift.inputShift_inputShift (kPhi R)
        (fun ω => f ω - ∫ ω', f ω' ∂inputLaw μ) ω ^ 2 ∂inputLaw μ ≤
      (400 * min 1 ((Rin / R) ^ (3 / 2 : ℝ))) ^ 2 * ∫ ω, f ω ^ 2 ∂inputLaw μ := by
  set P : Measure (Input M) := inputLaw μ with hP
  set m := ∫ ω', f ω' ∂P with hm
  set g : Input M → ℝ := fun ω => f ω - m with hg
  have hg2 : MemLp g 2 P := hf2.sub (memLp_const m)
  have hRdep : (0 : ℝ) ≤ Rdep := Nat.cast_nonneg _
  have hRin0 : 0 ≤ Rin := by linarith
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 (by omega)
  have hvar : ∫ ω, g ω ^ 2 ∂P ≤ ∫ ω, f ω ^ 2 ∂P := by
    have h := variance_le_expectation_sq (μ := P) hf2.aestronglyMeasurable
    rwa [variance_eq_integral hf2.aestronglyMeasurable.aemeasurable] at h
  have hg0 : 0 ≤ ∫ ω, g ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hcontr :
      ∫ ω, actHom QD.Lib.InputShift.inputShift_zero QD.Lib.InputShift.inputShift_inputShift (kPhi R) g ω ^ 2 ∂P ≤
        ∫ ω, g ω ^ 2 ∂P := by
    refine integral_sq_act_le _ _ hsh (fun t ht0 ht => ?_) hg2
    obtain ⟨h1, h2, -⟩ := phiR_bounds hR ht0 ht
    rw [((hpoly R hR).1 t ht0 ht).1, abs_of_nonneg h1]
    exact h2
  set N := ⌊2 * Rin + 2 + Rdep⌋₊ with hN
  set S : Finset Site := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N with hS
  have hNle : (N : ℝ) ≤ 4 * Rin := (Nat.floor_le (by positivity)).trans (by linarith)
  have hcov : ∀ x ∉ S, ∫ ω, g ω * g (inputShift x ω) ∂P = 0 := by
    intro x hx
    have hfar : 2 * Rin + 2 + Rdep < Site.norm x := by
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ Finset.Icc (-(N : ℤ)) N := by
        by_contra h
        push Not at h
        exact hx (Fintype.mem_piFinset.2 h)
      have h1 : (N : ℤ) + 1 ≤ |x i| := by
        rw [Finset.mem_Icc, ← abs_le, not_le] at hi
        exact hi
      have h2 : (N : ℝ) + 1 ≤ |(x i : ℝ)| := by exact_mod_cast h1
      have h3 : |(x i : ℝ)| ≤ Site.norm x := PiLp.norm_apply_le (Site.toE x) i
      exact (Nat.lt_floor_add_one _).trans_le (h2.trans h3)
    have hind := indepFun_shift hin hμ hM hsh hf hf2.aestronglyMeasurable hfar
    have hind' : IndepFun g (fun ω => g (inputShift x ω)) P :=
      hind.comp (measurable_id.sub_const m) (measurable_id.sub_const m)
    have h0 : ∫ ω, g ω ∂P = 0 := by
      rw [hg, integral_sub (hf2.integrable one_le_two) (integrable_const m), integral_const, probReal_univ,
        one_smul, ← hm, sub_self]
    have h := hind'.integral_mul_eq_mul_integral hg2.aestronglyMeasurable
      (hg2.comp_measurePreserving (hsh x)).aestronglyMeasurable
    rw [h0, zero_mul] at h
    exact h
  have hdecay := integral_sq_act_le_card QD.Lib.InputShift.inputShift_zero QD.Lib.InputShift.inputShift_inputShift
    hsh hg2 S hcov (kPhi R)
  have hcard : (S.card : ℝ) ≤ (9 * Rin) ^ 3 := by
    have h : S.card = (2 * N + 1) ^ 3 := by
      rw [hS, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
      congr 1
      omega
    rw [h, Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 3
    push_cast
    linarith
  have hdecay' :
      ∫ ω, actHom QD.Lib.InputShift.inputShift_zero QD.Lib.InputShift.inputShift_inputShift (kPhi R) g ω ^ 2 ∂P ≤
        (54 * (Rin / R)) ^ 3 * ∫ ω, g ω ^ 2 ∂P := by
    refine hdecay.trans (mul_le_mul_of_nonneg_right ?_ hg0)
    refine (mul_le_mul hcard (sum_sq_kPhi_le hpoly hR) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity)).trans_eq ?_
    field_simp
    ring
  set y : ℝ := (Rin / R) ^ (3 / 2 : ℝ) with hy
  have hx0 : 0 ≤ Rin / R := div_nonneg hRin0 hR0.le
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx0 _
  have hy2 : y ^ 2 = (Rin / R) ^ 3 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0, ← Real.rpow_natCast]
    norm_num
  rcases le_total y 1 with h | h
  · rw [min_eq_right h]
    refine hdecay'.trans (mul_le_mul ?_ hvar hg0 (sq_nonneg _))
    rw [mul_pow, mul_pow, hy2]
    exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hx0 3)
  · rw [min_eq_left h]
    refine hcontr.trans (hvar.trans (le_mul_of_one_le_left (integral_nonneg fun _ => sq_nonneg _) ?_))
    norm_num

/-- `‖F‖_st² = ∑_k 𝔼 F_k²`. -/
lemma stNorm_eq_sqrt_sum {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] {P : Measure Ω} {F : Ω → κ → ℝ}
    (hF : ∀ k, MemLp (fun ω => F ω k) 2 P) : stNorm P F = √(∑ k, ∫ ω, F ω k ^ 2 ∂P) := by
  simp only [stNorm, stInner, ← sq]
  rw [integral_finsetSum _ fun k _ => (hF k).integrable_sq]

/-- A componentwise bound `𝔼 F_k² ≤ b² 𝔼 G_k²` gives `‖F‖_st ≤ b ‖G‖_st`. -/
lemma stNorm_le_mul {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] {P : Measure Ω} {F G : Ω → κ → ℝ}
    (hF : ∀ k, MemLp (fun ω => F ω k) 2 P) (hG : ∀ k, MemLp (fun ω => G ω k) 2 P) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ k, ∫ ω, F ω k ^ 2 ∂P ≤ b ^ 2 * ∫ ω, G ω k ^ 2 ∂P) : stNorm P F ≤ b * stNorm P G := by
  rw [stNorm_eq_sqrt_sum hF, stNorm_eq_sqrt_sum hG]
  refine (Real.sqrt_le_sqrt ((Finset.sum_le_sum fun k _ => h k).trans_eq (Finset.mul_sum _ _ _).symm)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb]

lemma norm_sq_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {u : Lp ℝ 2 P} {f : Ω → ℝ} (h : u =ᵐ[P] f) :
    ‖u‖ ^ 2 = ∫ ω, f ω ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  rw [real_inner_self_eq_norm_sq, hω, Real.norm_eq_abs, sq_abs]

/-- `‖(𝒫 - 𝒫_R) Y‖² ≤ ∑_i 𝔼 (Φ_R(𝓛)(Y_i - 𝔼 Y_i))²` on the edge components. -/
lemma sum_integral_sq_proj_le {P : Measure (Input M)} [IsProbabilityMeasure P]
    (hsh : ∀ z, MeasurePreserving (inputShift z) P P) {R : ℕ} (h0 : (phiRPoly R).eval 0 = 1)
    {Y : Input M → Option (Fin 3) → ℝ}
    (hYe : MemLp (fun ω => WithLp.toLp 2 fun i : Fin 3 => Y ω (some i)) 2 P) :
    ∑ i : Fin 3, ∫ ω, (WithLp.ofLp ((gradProj P (hYe.toLp _) : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) ω) i -
        projR inputShift R Y ω (some i)) ^ 2 ∂P ≤
      ∑ i : Fin 3, ∫ ω, actHom QD.Lib.InputShift.inputShift_zero QD.Lib.InputShift.inputShift_inputShift (kPhi R)
        (fun ω => Y ω (some i) - ∫ ω', Y ω' (some i) ∂P) ω ^ 2 ∂P := by
  set v := hYe.toLp _ with hv
  set c : Fin 3 → ℝ := fun i => ∫ ω', Y ω' (some i) ∂P with hc
  set m : Lp (EuclideanSpace ℝ (Fin 3)) 2 P := (memLp_const (WithLp.toLp 2 c)).toLp _ with hm
  have hvi : ∀ i, coord i v =ᵐ[P] fun ω => Y ω (some i) := by
    intro i
    filter_upwards [coeFn_coord i v, hYe.coeFn_toLp] with ω h1 h2
    rw [h1, hv, h2]
  have hmi : ∀ i, coord i m =ᵐ[P] fun _ => c i := by
    intro i
    filter_upwards [coeFn_coord i m, (memLp_const (μ := P) (p := 2) (WithLp.toLp 2 c)).coeFn_toLp] with ω h1 h2
    rw [h1, hm, h2]
  have happ : ∀ i, coord i (approx hsh R v) =ᵐ[P] fun ω => projR inputShift R Y ω (some i) := by
    intro i
    have hsum : (∑ j, opR hsh (dB j) (coord j v) : Lp ℝ 2 P) =ᵐ[P]
        ∑ j, actHom QD.Lib.InputShift.inputShift_zero QD.Lib.InputShift.inputShift_inputShift (dB j)
          fun ω => Y ω (some j) := by
      have h : ∀ᵐ ω ∂P, ∀ j, opR hsh (dB j) (coord j v) ω =
          actHom QD.Lib.InputShift.inputShift_zero QD.Lib.InputShift.inputShift_inputShift (dB j)
            (fun ω => Y ω (some j)) ω :=
        ae_all_iff.2 fun j => opR_coeFn hsh (dB j) (hvi j)
      filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => opR hsh (dB j) (coord j v)), h] with ω h1 h2
      rw [h1, Finset.sum_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => h2 j
    rw [coord_approx]
    refine (opR_coeFn hsh _ hsum).trans (Eventually.of_forall fun ω => ?_)
    exact (projR_some QD.Lib.InputShift.inputShift_zero QD.Lib.InputShift.inputShift_inputShift R Y ω i).symm
  have hL : ∀ i, ‖coord i (gradProj P v - approx hsh R v)‖ ^ 2 =
      ∫ ω, (WithLp.ofLp ((gradProj P v : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) ω) i -
        projR inputShift R Y ω (some i)) ^ 2 ∂P := by
    intro i
    refine norm_sq_eq_integral ?_
    rw [map_sub (coord i)]
    filter_upwards [Lp.coeFn_sub (coord i (gradProj P v)) (coord i (approx hsh R v)), coeFn_coord i (gradProj P v),
      happ i]
      with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hRs : ∀ i, ‖coord i (opH hsh (kPhi R) (v - m))‖ ^ 2 =
      ∫ ω, actHom QD.Lib.InputShift.inputShift_zero QD.Lib.InputShift.inputShift_inputShift (kPhi R)
        (fun ω => Y ω (some i) - c i) ω ^ 2 ∂P := by
    intro i
    refine norm_sq_eq_integral ?_
    rw [coord_opH]
    refine opR_coeFn hsh _ ?_
    rw [map_sub (coord i)]
    filter_upwards [Lp.coeFn_sub (coord i v) (coord i m), hvi i, hmi i] with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_gradProj_sub_approx_le hsh h0 v hmi) 2
  rw [norm_sq_eq_sum, norm_sq_eq_sum] at h
  simpa only [hL, hRs] using h

theorem proof : QD.M11Inputs.Stmt → QD.ExistPhiRPoly.Stmt → QD.M11Projection.Stmt := by
  intro hin hpoly cstar
  refine ⟨800, fun Rdep => ?_⟩
  have hev : ∀ᶠ M : ℕ in atTop, (Rdep : ℝ) + 2 ≤ (M : ℝ) ^ Numbers.lengthExp :=
    ((tendsto_rpow_atTop (by unfold Numbers.lengthExp; norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 hev
  refine ⟨max M₁ 1, fun μ hμ M hM => ?_⟩
  intro P B Rin j hB hJ R hR bound
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  have hRin : (Rdep : ℝ) + 2 ≤ Rin := by
    have h1 := QD.Lib.BulkInterval.lengthJ_zero_le (M := M) hB.le j
    have h2 : (Rdep : ℝ) + 2 ≤ lengthJ M B j :=
      (hM₁ M ((le_max_left _ _).trans hM)).trans
        ((le_add_of_nonneg_right zero_le_one).trans ((Real.add_one_le_exp _).trans h1))
    have h3 : (1 : ℝ) ≤ lengthJ M B j := le_trans (by linarith [(Nat.cast_nonneg Rdep : (0 : ℝ) ≤ Rdep)]) h2
    exact h2.trans ((Real.self_le_rpow_of_one_le h3 (by norm_num)).trans hJ)
  have : IsProbabilityMeasure μ := hμ.1
  have : IsProbabilityMeasure (inputLaw μ : Measure (Input M)) := by
    unfold inputLaw
    infer_instance
  have : IsProbabilityMeasure P := this
  have hsh : ∀ z, MeasurePreserving (inputShift z) (inputLaw μ : Measure (Input M)) (inputLaw μ) := fun z =>
    ⟨QD.Lib.InputShift.measurable_inputShift z, (hin μ cstar Rdep hμ M hM1).2.1 z⟩
  set b : ℝ := 400 * min 1 ((Rin / R) ^ (3 / 2 : ℝ)) with hb
  have hb0 : 0 ≤ b := by
    have hRin0 : 0 ≤ Rin := le_trans (by positivity) hRin
    positivity
  have hbound : bound = 2 * b := by
    change (800 : ℝ) * _ = _
    rw [hb]
    ring
  have hop := phiROp_eq (sh := inputShift (M := M)) QD.Lib.InputShift.inputShift_zero
    QD.Lib.InputShift.inputShift_inputShift R
  have hcomp : ∀ f : Input M → ℝ, HasInputRadius Rin f → MemLp f 2 P →
      MemLp (phiROp inputShift R fun ω => f ω - ∫ ω', f ω' ∂P) 2 P ∧
        ∫ ω, phiROp inputShift R (fun ω => f ω - ∫ ω', f ω' ∂P) ω ^ 2 ∂P ≤ b ^ 2 * ∫ ω, f ω ^ 2 ∂P := by
    intro f hf hf2
    rw [hop]
    exact ⟨memLp_act _ _ hsh _ (hf2.sub (memLp_const _)),
      integral_sq_kPhi_le hin hpoly hμ hM1 hsh hRin hR hf hf2⟩
  refine ⟨fun Y hY hY2 hYe => ?_, fun Y hY hY2 => ?_⟩
  · intro Yc ΦY PRY PY diff
    have hYc : ∀ c, HasInputRadius Rin (fun ω => Y ω c) := fun c ω ω' h => congrFun (hY ω ω' h) c
    have hΦ : ∀ c, MemLp (fun ω => ΦY ω c) 2 P := fun c => (hcomp _ (hYc c) (hY2 c)).1
    have hPR : ∀ c, MemLp (fun ω => PRY ω c) 2 P := by
      intro c
      cases c with
      | none => exact hY2 none
      | some i =>
        have e : (fun ω => PRY ω (some i)) = actHom QD.Lib.InputShift.inputShift_zero
            QD.Lib.InputShift.inputShift_inputShift (dF i * kUps R) (∑ j, actHom QD.Lib.InputShift.inputShift_zero
              QD.Lib.InputShift.inputShift_inputShift (dB j) fun ω => Y ω (some j)) :=
          funext fun ω => projR_some _ _ R Y ω i
        rw [e]
        exact memLp_act _ _ hsh _ (memLp_finsetSum' _ fun j _ => memLp_act _ _ hsh _ (hY2 (some j)))
    refine ⟨hΦ, hPR, ?_⟩
    have hdiff : ∀ c, MemLp (fun ω => diff ω c) 2 P := by
      intro c
      cases c with
      | none => exact MemLp.zero
      | some i =>
        have h : MemLp (fun ω => WithLp.ofLp (PY ω) i) 2 P :=
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp_memLp'
            (Lp.memLp (gradProj P (hYe.toLp _)))
        exact h.sub (hPR (some i))
    have h1 : stNorm P ΦY ≤ b * stNorm P Y :=
      stNorm_le_mul hΦ hY2 hb0 fun c => (hcomp _ (hYc c) (hY2 c)).2
    have h2 : stNorm P diff ≤ stNorm P ΦY := by
      rw [stNorm_eq_sqrt_sum hdiff, stNorm_eq_sqrt_sum hΦ]
      refine Real.sqrt_le_sqrt ?_
      rw [Fintype.sum_option, Fintype.sum_option]
      have hz : ∫ ω, diff ω none ^ 2 ∂P = 0 := by
        change ∫ _, (0 : ℝ) ^ 2 ∂P = 0
        simp
      rw [hz, zero_add]
      refine le_trans ?_ (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _))
      refine (sum_integral_sq_proj_le hsh (hpoly R hR).2.2 hYe).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      change _ = ∫ ω, phiROp inputShift R (Yc (some i)) ω ^ 2 ∂P
      rw [hop]
    rw [hbound, two_mul, add_mul]
    exact add_le_add h1 (h2.trans h1)
  · intro ΦY
    obtain ⟨hΦ, h⟩ := hcomp Y hY hY2
    refine ⟨hΦ, ?_⟩
    have h1 : stNorm P (fun ω (_ : Unit) => ΦY ω) ≤ b * stNorm P (fun ω (_ : Unit) => Y ω) :=
      stNorm_le_mul (fun _ => hΦ) (fun _ => hY2) hb0 fun _ => h
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    rw [hbound]
    linarith

end QD.M11Projection
