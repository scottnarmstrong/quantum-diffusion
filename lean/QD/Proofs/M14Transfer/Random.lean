module

public import QD.Statements.M7.Propagation
public import QD.Statements.M10.PCut
public import QD.Lib.BlockEvent
public import QD.Lib.BrownianIncrementLaw
public import QD.Lib.M6Path
public import QD.Lib.LongRun
public import QD.Lib.InitialParams
public import QD.Lib.RangeOne

/-!
# Lemma 19.9: the random events

The blocks of the input at time one and of the increment of the path (Proposition 15.1, with the law of the
increment,
proof of Lemma 19.9), and the change of the blocks of the resolvent between `s_J` and time one (Proposition 11.1 ).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator NNReal ENNReal

namespace QD.M14Transfer

variable {M : ℕ}

/-- **The blocks of the input at time one and of its increment after `s`**: both fail with probability at most `n^{-D}`. -/
lemma blocks_events (hPC : QD.PCut.Stmt) : ∃ CD : ℝ → ℝ, ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
    ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) → ∀ M : ℕ, 1 ≤ M →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ D : ℝ, 0 < D → ∀ (n : ℕ) (Λ : Finset Site), 1 ≤ n → IsCubeOfSide Λ n → ∀ s : ℝ≥0, s < 1 →
      P {ω | ¬ ∀ x y : Λ, matOpNorm (block (hermitianBM (walkMatrix cf Λ) W 1 ω) x y) ≤ cutBound (CD D) n M} ≤
          ENNReal.ofReal ((n : ℝ) ^ (-D)) ∧
      P {ω | ¬ ∀ x y : Λ, matOpNorm (block (hermitianBM (walkMatrix cf Λ) W 1 ω -
            hermitianBM (walkMatrix cf Λ) W s ω) x y) ≤ √(1 - (s : ℝ)) * cutBound (CD D) n M} ≤
          ENNReal.ofReal ((n : ℝ) ^ (-D)) := by
  obtain ⟨_, _, _, _, CD, h⟩ := hPC
  refine ⟨CD, fun cstar hc0 hc1 cf hcl hcd M hM Ω mΩ P ℱ W hW D hD n Λ hn hΛ s hs => ?_⟩
  have h1 : P {ω | ¬ ∀ x y : Λ, matOpNorm (block (hermitianBM (walkMatrix cf Λ) W 1 ω) x y) ≤
      cutBound (CD D) n M} ≤ ENNReal.ofReal ((n : ℝ) ^ (-D)) := by
    refine le_trans (measure_mono ?_) ((h cstar hc0 hc1 cf hcl hcd M hM Ω mΩ P ℱ W hW).2.2 D hD n Λ hn hΛ)
    intro ω hω hall
    exact hω hall.2.1
  refine ⟨h1, ?_⟩
  set S := walkMatrix cf Λ with hS
  set τ : ℝ := 1 - (s : ℝ) with hτ
  have hτ0 : 0 < τ := sub_pos.2 (by exact_mod_cast hs)
  have hsq : 0 < √τ := Real.sqrt_pos.2 hτ0
  set F : (LatticeDirection M → ℝ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
    fun v => QD.Lib.M6Path.input S fun ι => v ι.toLattice with hF
  have hFm : Continuous F := (QD.Lib.M6Path.continuous_input S).comp (continuous_pi fun ι => continuous_apply _)
  set T : Set (LatticeDirection M → ℝ) := {v | ¬ ∀ x y : Λ, matOpNorm (block (F v) x y) ≤ cutBound (CD D) n M} with hT
  have hTm : MeasurableSet T :=
    (QD.Lib.BlockEvent.measurableSet_blocks (σ := Λ) (M := M) (cutBound (CD D) n M)).preimage hFm.measurable
  have h1' : HasLaw (fun ω i => W i 1 ω / √((1 : ℝ≥0) : ℝ)) (QD.Lib.BrownianIncrementLaw.stdGauss (LatticeDirection M)) P :=
    QD.Lib.BrownianIncrementLaw.hasLaw_std_val hW one_ne_zero
  have h2' := QD.Lib.BrownianIncrementLaw.hasLaw_std_incr hW hs
  have e1 : {ω | ¬ ∀ x y : Λ, matOpNorm (block (hermitianBM S W 1 ω) x y) ≤ cutBound (CD D) n M} =
      (fun ω i => W i 1 ω / √((1 : ℝ≥0) : ℝ)) ⁻¹' T := by
    ext ω
    have e : F (fun i => W i 1 ω / √((1 : ℝ≥0) : ℝ)) = hermitianBM S W 1 ω := by
      simp only [hF, NNReal.coe_one, Real.sqrt_one, div_one]
      rfl
    simp only [hT, Set.preimage_ofPred_eq, Set.mem_ofPred_eq, e]
  have e2 : {ω | ¬ ∀ x y : Λ, matOpNorm (block (hermitianBM S W 1 ω - hermitianBM S W s ω) x y) ≤
        √τ * cutBound (CD D) n M} =
      (fun ω i => (W i 1 ω - W i s ω) / √(((1 : ℝ≥0) : ℝ) - s)) ⁻¹' T := by
    ext ω
    have e : hermitianBM S W 1 ω - hermitianBM S W s ω =
        ((√τ : ℝ) : ℂ) • F (fun i => (W i 1 ω - W i s ω) / √(((1 : ℝ≥0) : ℝ) - s)) := by
      rw [QD.Lib.M6Path.hermitianBM_eq_input, QD.Lib.M6Path.hermitianBM_eq_input,
        QD.Lib.M6Path.input_sub S (QD.Lib.M6Path.coords W 1 ω) (QD.Lib.M6Path.coords W s ω), add_sub_cancel_left, hF]
      simp only [QD.Lib.M6Path.input, NNReal.coe_one, ← hτ, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun ι _ => ?_
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hsq.ne']
      rfl
    have hb : ∀ x y : Λ, matOpNorm (block (hermitianBM S W 1 ω - hermitianBM S W s ω) x y) =
        √τ * matOpNorm (block (F fun i => (W i 1 ω - W i s ω) / √(((1 : ℝ≥0) : ℝ) - s)) x y) := by
      intro x y
      have eb : block (hermitianBM S W 1 ω - hermitianBM S W s ω) x y =
          ((√τ : ℝ) : ℂ) • block (F fun i => (W i 1 ω - W i s ω) / √(((1 : ℝ≥0) : ℝ) - s)) x y := by
        rw [e]
        rfl
      rw [eb, matOpNorm, matOpNorm, map_smul, norm_smul, Complex.norm_of_nonneg hsq.le]
    simp only [hT, Set.preimage_ofPred_eq, Set.mem_ofPred_eq, hb, mul_le_mul_iff_right₀ hsq]
  rw [e2]
  rw [e1, ← Measure.map_apply_of_aemeasurable h1'.aemeasurable hTm, h1'.map_eq] at h1
  rw [← Measure.map_apply_of_aemeasurable h2'.aemeasurable hTm, h2'.map_eq]
  exact h1

/-- **The change of the blocks of the resolvent between `s_J` and time one** (proof of Lemma 19.9), from the initial
estimate: the
block-change clause of Proposition 11.1, taken with no further family. -/
theorem change_event (hPr : QD.Propagation.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a)
    (hab : a ≤ b) (hb : b < 2) {Cpr : ℝ} (hCpr : 1 ≤ Cpr) {Cemp : ℝ} (hCemp : 0 < Cemp) :
    ∃ qMin : ℕ, ∀ qs : ℕ, qMin ≤ qs → ∀ q : ℕ, (10 : ℝ) ^ (13 : ℕ) * ((qs : ℝ) + 1) < q →
    ∃ μ : ℝ, 0 < μ ∧ ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
    ∃ M₀ J₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ J : ℝ, J₀ ≤ J → ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M →
    ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ J → ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η →
    (n : ℝ) ^ (-2 : ℝ) ≤ η → η ≤ J ^ (-10 : ℝ) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
      P {ω | M6.InitialEstimateUpper (walkMatrix c Λ) Cpr ν₀ Cemp q J μ 𝒢 [⟨E, η⟩]
            (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω) ∧
          ¬ ∀ g : Λ → ℂ, M4.IsStabilityBranch (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω) (walkMatrix c Λ)
              (timeOf J) ⟨E, η⟩ g → ∀ x y : Λ,
            matOpNorm (block ((hermitianBM (walkMatrix c Λ) W 1 ω - (⟨E, η⟩ : ℂ) • 1)⁻¹ -
              shiftedResolvent (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω) (walkMatrix c Λ) (timeOf J)
                ⟨E, η⟩ g) x y) ≤ J ^ (-(1 / 4 : ℝ))} ≤
        ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ)))) := by
  obtain ⟨Cdist, -, qStar₀, h1⟩ := hPr cstar hc0 hc1 a b ha hab hb Cpr hCpr 1 one_pos Cemp hCemp
  refine ⟨max qStar₀ (10 ^ 15), fun qs hqs q hq => ?_⟩
  have hbig : (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qs := by
    have h : ((10 ^ 15 : ℕ) : ℝ) ≤ qs := Nat.cast_le.2 ((le_max_right _ _).trans hqs)
    push_cast at h
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    norm_num
  obtain ⟨Cd₀, h2⟩ := h1 qs ((le_max_left _ _).trans hqs) hbig
  obtain ⟨μ, hμ, -, Cfam₀, h3⟩ := h2 (max Cd₀ 100) (le_max_left _ _) (le_max_right _ _) q hq
  refine ⟨μ, hμ, fun ν₀ hν hν' => ?_⟩
  obtain ⟨C, -, δ, M₁, -, M₀, J₀, h5⟩ := h3 [] (fun F hF => absurd hF List.not_mem_nil) ν₀ hν hν'
  refine ⟨M₀, max J₀ 1, fun M hM J hJ n hn Λ _ hΛ c hcl hcd 𝒢 h𝒢 E η hE hη hηn hηJ Ω mΩ P ℱ W hW => ?_⟩
  have hJ1 : 1 ≤ J := (le_max_right _ _).trans hJ
  have htime : 0 ≤ timeOf J := sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  have htime1 : timeOf J ≤ 1 := sub_le_self _ (Real.rpow_nonneg (zero_le_one.trans hJ1) _)
  obtain ⟨s₀, hs₀⟩ : ∃ s : ℝ≥0, s = (timeOf J).toNNReal := ⟨_, rfl⟩
  have hs₀r : (s₀ : ℝ) = timeOf J := hs₀ ▸ Real.coe_toNNReal _ htime
  have hs₀1 : s₀ ≤ 1 := hs₀ ▸ Real.toNNReal_le_one.2 htime1
  rw [← hs₀, ← hs₀r]
  have hfin : (((1 : ℝ≥0)) : ℝ) = M7.finalTime n η := by
    rw [M7.finalTime, ite_eq_right hη.ne', NNReal.coe_one]
  have hU : (η = 0 ∧ ∃ E' : ℝ, [(⟨E, η⟩ : ℂ)] = [(E' : ℂ)]) ∨
      (0 < η ∧ M6.IsInitialParams J n [⟨E, η⟩] ∧ ∀ z ∈ [(⟨E, η⟩ : ℂ)], z.im = η) :=
    Or.inr ⟨hη, QD.Lib.InitialParams.isInitialParams_singleton hJ1 hη.le hηn hηJ,
      fun z hz => by rw [List.mem_singleton.1 hz]⟩
  have hre : ∀ z ∈ [(⟨E, η⟩ : ℂ)], z.re ∈ Set.Icc a b := fun z hz => by
    rw [List.mem_singleton.1 hz]
    exact hE
  have hmain := h5 M hM J ((le_max_left _ _).trans hJ) n hn Λ hΛ c hcl hcd 𝒢 (by rwa [one_mul]) η [⟨E, η⟩] hU hre μ hμ
    le_rfl Ω mΩ P ℱ W hW s₀ 1 hs₀r hfin (fun u ω => hermitianBM (walkMatrix c Λ) W u ω)
    (QD.Lib.LongRun.isBrownianInterval_hermitianBM hW _ _ _)
    (fun ω => QD.Lib.RangeOne.isRangeOne_sum_direction _ _) s₀ le_rfl hs₀1 Set.univ MeasurableSet.univ
  have : IsProbabilityMeasure P := hW.1
  rw [measure_univ, mul_one, Set.univ_inter] at hmain
  refine le_trans (measure_mono ?_) hmain
  rintro ω ⟨hinit, hnot⟩
  refine ⟨?_, fun hGood => hnot fun g hg x y => ?_⟩
  · dsimp only [Set.mem_ofPred_eq]
    rw [ite_eq_right hη.ne']
    exact hinit
  obtain ⟨hex, -, hblock, -⟩ := hGood
  have hz : (⟨E, η⟩ : ℂ) ∈ [(⟨E, η⟩ : ℂ)] := List.mem_singleton_self _
  obtain ⟨g1, hg1⟩ := hex 1 hs₀1 le_rfl _ hz
  have hfar := (hblock s₀ 1 le_rfl hs₀1 le_rfl (fun _ => g) (fun _ => g1)
    (fun w hw => by rw [List.mem_singleton.1 hw]; exact hg)
    (fun w hw => by rw [List.mem_singleton.1 hw]; exact hg1) _ hz x y).2
  simp only [NNReal.coe_one] at hfar
  have hG : shiftedResolvent (hermitianBM (walkMatrix c Λ) W 1 ω) (walkMatrix c Λ) 1 ⟨E, η⟩ g1 =
      (hermitianBM (walkMatrix c Λ) W 1 ω - (⟨E, η⟩ : ℂ) • 1)⁻¹ := by
    rw [shiftedResolvent, shiftedArg]
    simp
  rwa [hG] at hfar

end QD.M14Transfer
