module

public import QD.Statements.M3.M3RelincrementClaim
public import QD.Statements.M1.M1Recover
public import QD.Statements.M2.M2Cancellation
public import QD.Statements.M3.M3Ward
public import QD.Lib.ContinuationInverses
public import QD.Lib.CoeffContinuity
public import QD.Lib.ContinuationMap
public import QD.Lib.PairIncrement
public import QD.Lib.TransformLine
public import QD.Lib.CellAverage
public import QD.Lib.Direction
public import QD.Lib.BranchRegularity.Margin
public import QD.Lib.ZeroSums
public import QD.Lib.SliceFacts

/-!
# Claim `M3RelincrementClaim`: the increments of the centred matrices have zero row and column sums

§7.1. On the stopped interval the cancellation at each root (Lemma 6.3) applies: the inverses
of the trace fields exist by (7.7) (Lemma 7.2), those of the continuation by Step 1 of the proof of Proposition 7.1. So
each noise coefficient and each root drift of the centred matrix has zero sums. The integral of a continuous drift with zero
sums has zero sums, and a stochastic integral whose row and column sums have zero integrands vanishes in these sums.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix ComplexOrder NNReal ComplexConjugate Topology Matrix.Norms.L2Operator

namespace QD.M3RelincrementClaim

open QD.Lib.ContinuationInverses QD.Lib.CoeffContinuity QD.Lib.ZeroSums QD.Lib.SliceFacts

section Process

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- A continuous process which vanishes at `0` and whose square is a local martingale vanishes. -/
private lemma ae_eq_zero_of_sq [IsFiniteMeasure P] {I : ℝ≥0 → Ω → ℝ} (hc : ∀ᵐ ω ∂P, Continuous fun t => I t ω)
    (h0 : ∀ᵐ ω ∂P, I 0 ω = 0) (h : IsContLocalMartingale P ℱ (fun t ω => I t ω ^ 2)) :
    ∀ᵐ ω ∂P, ∀ t, I t ω = 0 := by
  obtain ⟨-, Y, hY, τ, hτ, hm⟩ := h
  have key : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, I t ω = 0 := by
    intro t
    set Z : ℕ → ℝ≥0 → Ω → ℝ := fun n => stoppedProcess (fun i => {ω | ⊥ < τ n ω}.indicator (Y i)) (τ n) with hZ
    have hzero : ∀ n, ∀ᵐ ω ∂P, Z n t ω = 0 := by
      intro n
      have hmn : Martingale (Z n) ℱ P := hm n
      have hZ0 : ∀ᵐ ω ∂P, Z n 0 ω = 0 := by
        filter_upwards [hY, h0] with ω h1 h2
        have hmin : (min ((0 : ℝ≥0) : WithTop ℝ≥0) (τ n ω)).untopA = 0 := by
          rw [show ((0 : ℝ≥0) : WithTop ℝ≥0) = ⊥ from rfl, min_eq_left bot_le]
          rfl
        simp only [hZ, stoppedProcess, hmin, Set.indicator_apply]
        split_ifs
        · rw [← h1, h2, zero_pow two_ne_zero]
        · rfl
      have hnn : 0 ≤ᵐ[P] Z n t := by
        filter_upwards [hY] with ω h1
        simp only [hZ, stoppedProcess, Set.indicator_apply, Pi.zero_apply]
        split_ifs
        · rw [← h1]
          exact sq_nonneg _
        · exact le_rfl
      have hint : ∫ ω, Z n t ω ∂P = 0 := by
        have h1 := integral_congr_ae (hmn.condExp_ae_eq (show (0 : ℝ≥0) ≤ t from bot_le))
        rw [integral_condExp (ℱ.le 0)] at h1
        rw [h1, integral_congr_ae hZ0, integral_zero]
      exact (integral_eq_zero_iff_of_nonneg_ae hnn (hmn.integrable t)).1 hint
    filter_upwards [ae_all_iff.2 hzero, hτ.tendsto_top, hY] with ω h1 h2 h3
    obtain ⟨n, hn⟩ := (h2.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
    have hbot : ⊥ < τ n ω := lt_of_le_of_lt bot_le hn
    have hval : Z n t ω = Y t ω := by
      simp only [hZ, stoppedProcess, min_eq_left hn.le, Set.indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from hbot)]
      rfl
    have h4 : I t ω ^ 2 = 0 := by rw [h3, ← hval, h1]
    exact eq_zero_of_pow_eq_zero h4
  have hq : ∀ᵐ ω ∂P, ∀ k : ℕ, I (TopologicalSpace.denseSeq ℝ≥0 k) ω = 0 := ae_all_iff.2 fun k => key _
  filter_upwards [hq, hc] with ω h1 h2 t
  exact congrFun (h2.ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0) continuous_const
    (Set.forall_mem_range.2 h1)) t

/-- A real functional which kills the integrand kills the Itô integral. -/
private lemma ae_dual_eq_zero [IsFiniteMeasure P] {E : Type*} [AddCommGroup E] [Module ℝ E] {B : κ → ℝ≥0 → Ω → E}
    {I : ℝ≥0 → Ω → E} (h : IsItoIntegral P ℱ W B I) (ℓ : Module.Dual ℝ E) (hB : ∀ i t ω, ℓ (B i t ω) = 0) :
    ∀ᵐ ω ∂P, ∀ t, ℓ (I t ω) = 0 := by
  obtain ⟨-, -, -, h0, hc, hq, -⟩ := h ℓ
  refine ae_eq_zero_of_sq (ℱ := ℱ) hc.1 h0 ?_
  simpa [hB, timeIntegral] using hq

variable {n : Type*} [Fintype n]

omit [Fintype κ] in
/-- The complex version: a complex-valued real linear map which kills the integrand kills the Itô integral. -/
private lemma ae_linear_eq_zero [Fintype κ] [IsFiniteMeasure P] {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : κ → ℝ≥0 → Ω → E} {I : ℝ≥0 → Ω → E} (h : IsItoIntegral P ℱ W B I) (L : E →ₗ[ℝ] ℂ)
    (hB : ∀ i t ω, L (B i t ω) = 0) : ∀ᵐ ω ∂P, ∀ t, L (I t ω) = 0 := by
  have h1 := ae_dual_eq_zero h (Complex.reLm.comp L) (fun i t ω => by simp [hB])
  have h2 := ae_dual_eq_zero h (Complex.imLm.comp L) (fun i t ω => by simp [hB])
  filter_upwards [h1, h2] with ω h1 h2 t
  exact Complex.ext (h1 t) (h2 t)

private lemma hasZeroSums_iff (Z : Matrix n n ℂ) :
    HasZeroSums Z ↔ (∀ x, ∑ y, Z x y = 0) ∧ ∀ y, ∑ x, Z x y = 0 := by
  simp [HasZeroSums, funext_iff, Matrix.mulVec, Matrix.vecMul, dotProduct]

private lemma HasZeroSums.add' {A B : Matrix n n ℂ} (hA : HasZeroSums A) (hB : HasZeroSums B) :
    HasZeroSums (A + B) := by
  rw [hasZeroSums_iff] at hA hB ⊢
  simp only [Matrix.add_apply, Finset.sum_add_distrib, hA.1, hA.2, hB.1, hB.2, add_zero, implies_true, and_self]

/-- The time integral, up to the stopping time, of a continuous matrix function with zero sums has zero sums. -/
private lemma hasZeroSums_matTimeIntegral (F : ℝ≥0 → Matrix n n ℂ) {sIn t σ : ℝ≥0} (ht : sIn ≤ t)
    (hF : ContinuousOn (fun x : ℝ => F x.toNNReal) (Set.Icc (sIn : ℝ) σ))
    (h0 : ∀ u, sIn ≤ u → u ≤ σ → HasZeroSums (F u)) :
    HasZeroSums (M3.matTimeIntegral (fun u => if u ≤ σ then F u else 0) sIn t) := by
  have ht' : (sIn : ℝ) ≤ t := NNReal.coe_le_coe.2 ht
  have hint : ∀ x y, IntervalIntegrable (fun r : ℝ => (if r.toNNReal ≤ σ then F r.toNNReal else 0) x y)
      volume sIn t := by
    intro x y
    have hc : IntegrableOn (fun r : ℝ => F r.toNNReal x y) (Set.Icc (sIn : ℝ) σ) volume :=
      (continuousOn_entry hF x y).integrableOn_compact isCompact_Icc
    have hi : IntegrableOn (Set.indicator (Set.Iic (σ : ℝ)) fun r : ℝ => F r.toNNReal x y)
        (Set.Ioc (sIn : ℝ) t) volume := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iic]
      exact hc.mono_set fun r hr => ⟨hr.2.1.le, hr.1⟩
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht']
    refine hi.congr_fun (fun r _ => ?_) measurableSet_Ioc
    simp only [Set.indicator_apply, Set.mem_Iic, Real.toNNReal_le_iff_le_coe]
    split_ifs <;> rfl
  have hz : ∀ r ∈ Set.uIcc (sIn : ℝ) t,
      HasZeroSums (if r.toNNReal ≤ σ then F r.toNNReal else 0) := by
    intro r hr
    rw [Set.uIcc_of_le ht'] at hr
    split_ifs with h
    · exact h0 _ (Real.le_toNNReal_iff_coe_le (sIn.2.trans hr.1) |>.2 hr.1) h
    · simp [hasZeroSums_iff]
  rw [hasZeroSums_iff]
  constructor
  · intro x
    simp only [M3.matTimeIntegral, Matrix.of_apply, timeIntegral]
    rw [← intervalIntegral.integral_finsetSum fun y _ => hint x y]
    refine (intervalIntegral.integral_congr fun r hr => ?_).trans intervalIntegral.integral_zero
    exact ((hasZeroSums_iff _).1 (hz r hr)).1 x
  · intro y
    simp only [M3.matTimeIntegral, Matrix.of_apply, timeIntegral]
    rw [← intervalIntegral.integral_finsetSum fun x _ => hint x y]
    refine (intervalIntegral.integral_congr fun r hr => ?_).trans intervalIntegral.integral_zero
    exact ((hasZeroSums_iff _).1 (hz r hr)).2 y

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- An increment over a group of roots has zero sums when its coefficients have them on the stopped interval and the drift is
continuous there. -/
private lemma increment_hasZeroSums [IsFiniteMeasure P] {V : CubeDirection Λ M → ℝ≥0 → Ω → ℝ}
    {𝒮 : Finset (Root Λ)} {sIn : ℝ≥0} {σ : Ω → ℝ≥0} {N : CubeDirection Λ M → ℝ≥0 → Ω → Matrix n n ℂ}
    {D I : ℝ≥0 → Ω → Matrix n n ℂ} (hI : M3.IsGroupIncrement P ℱ V 𝒮 sIn σ N D I)
    (hN : ∀ ι t ω, sIn ≤ t → t ≤ σ ω → HasZeroSums (N ι t ω))
    (hD : ∀ t ω, sIn ≤ t → t ≤ σ ω → HasZeroSums (D t ω))
    (hDc : ∀ᵐ ω ∂P, ContinuousOn (fun x : ℝ => D x.toNNReal ω) (Set.Icc (sIn : ℝ) (σ ω))) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → HasZeroSums (I t ω) := by
  obtain ⟨Mart, hM, hrep⟩ := hI
  have hB : ∀ ι t ω, HasZeroSums (if ι.root ∈ 𝒮 ∧ sIn < t ∧ t ≤ σ ω then N ι t ω else 0) := by
    intro ι t ω
    split_ifs with h
    · exact hN ι t ω h.2.1.le h.2.2
    · simp [hasZeroSums_iff]
  let row : n → Matrix n n ℂ →ₗ[ℝ] ℂ := fun x =>
    { toFun := fun Z => ∑ y, Z x y
      map_add' := fun A B => Finset.sum_add_distrib
      map_smul' := fun c A => by simp only [Matrix.smul_apply, RingHom.id_apply, Finset.smul_sum] }
  let col : n → Matrix n n ℂ →ₗ[ℝ] ℂ := fun y =>
    { toFun := fun Z => ∑ x, Z x y
      map_add' := fun A B => Finset.sum_add_distrib
      map_smul' := fun c A => by simp only [Matrix.smul_apply, RingHom.id_apply, Finset.smul_sum] }
  have hrow : ∀ᵐ ω ∂P, ∀ x t, row x (Mart t ω) = 0 := ae_all_iff.2 fun x =>
    ae_linear_eq_zero hM (row x) fun ι t ω => ((hasZeroSums_iff _).1 (hB ι t ω)).1 x
  have hcol : ∀ᵐ ω ∂P, ∀ y t, col y (Mart t ω) = 0 := ae_all_iff.2 fun y =>
    ae_linear_eq_zero hM (col y) fun ι t ω => ((hasZeroSums_iff _).1 (hB ι t ω)).2 y
  filter_upwards [hrow, hcol, hDc] with ω h1 h2 h3 t ht
  rw [hrep t ω ht]
  refine HasZeroSums.add' ?_ (hasZeroSums_matTimeIntegral (fun u => D u ω) ht h3 fun u hu hu' => hD u ω hu hu')
  exact (hasZeroSums_iff _).2 ⟨fun x => h1 x t, fun y => h2 y t⟩

end Process

/-- The root drifts of the centred matrices are continuous in time along continuous paths of the two resolvents on which the
inverses exist. -/
private lemma continuous_drifts {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ)
    (Δ vStar vR : ℂ) (s' : ℝ) {u : Set ℝ} {G₁ G₂ : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hG₁ : ContinuousOn G₁ u) (hG₂ : ContinuousOn G₂ u)
    (h₁ : ∀ x ∈ u, IsUnit (1 - ((1 - ((x.toNNReal : ℝ≥0) : ℝ) : ℝ) : ℂ) • (twoRes (G₁ x) (G₁ x) * cplx S)))
    (h₂ : ∀ x ∈ u, IsUnit (1 - ((1 - ((x.toNNReal : ℝ≥0) : ℝ) : ℝ) : ℂ) • (twoRes (G₂ x) (G₂ x) * cplx S)))
    (hl : ∀ x ∈ u, IsUnit (1 - ((s' - ((x.toNNReal : ℝ≥0) : ℝ) : ℝ) : ℂ) • (twoRes (G₁ x) (G₂ x) * cplx S)))
    (hr : ∀ x ∈ u, IsUnit (1 - ((s' - ((x.toNNReal : ℝ≥0) : ℝ) : ℝ) : ℂ) • (cplx S * twoRes (G₁ x) (G₂ x))))
    (r : Root Λ) :
    ContinuousOn (fun x : ℝ => M7.centredCircRootDrift S 𝒬 Δ vStar ((x.toNNReal : ℝ≥0) : ℝ) s' (G₁ x) (G₂ x) r) u ∧
      ((∀ x ∈ u, IsUnit (1 + ((1 - s' : ℝ) : ℂ) •
          (continuation S (s' - ((x.toNNReal : ℝ≥0) : ℝ)) (twoRes (G₁ x) (G₂ x)) * (1 - cplx S)))) →
        ContinuousOn (fun x : ℝ => M7.comparisonRootDrift S 𝒬 0 vR ((x.toNNReal : ℝ≥0) : ℝ) s' (G₁ x) (G₂ x) r) u) := by
  have hs : ContinuousOn (fun x : ℝ => ((x.toNNReal : ℝ≥0) : ℝ)) u :=
    (NNReal.continuous_coe.comp continuous_real_toNNReal).continuousOn
  have hp := continuousOn_contPoint hs hG₁ hG₂ hl hr
  have hd := continuousOn_contPointRootDrift hs hG₁ hG₂ h₁ h₂ hl hr r
  have hq := continuousOn_contPointNoise hs hG₁ hG₂ h₁ h₂ hl hr
  refine ⟨?_, fun hR => ?_⟩
  · have h3 := continuousOn_itoRootDrift (Φ := M7.centredCircMap S 𝒬 (1 - s') Δ vStar) (M7.directionSet r)
      (fun x _ => (Lib.TransformLine.contDiff_centredCircMap S 𝒬 _ _ _).contDiffAt) hp hd hq
    exact h3
  · have hΦ : ∀ x ∈ u, ContDiffAt ℝ 2 (M7.comparisonMap S 𝒬 (1 - s') 0 vR)
        (M7.contPoint (M := M) S ((x.toNNReal : ℝ≥0) : ℝ) s' (G₁ x) (G₂ x)) := by
      intro x hx
      have hM : IsUnit (Lib.TransformLine.facM S (1 - s')
          (M7.contPoint (M := M) S ((x.toNNReal : ℝ≥0) : ℝ) s' (G₁ x) (G₂ x))) := hR x hx
      exact Lib.TransformLine.contDiffAt_comparisonMap S 𝒬 (1 - s') 0 vR hM
    have h3 := continuousOn_itoRootDrift (Φ := M7.comparisonMap S 𝒬 (1 - s') 0 vR) (M7.directionSet r) hΦ hp hd hq
    exact h3

/-- The paths of the shifted resolvent are continuous where the shifted argument is invertible. -/
private lemma continuous_resolvent_path {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (S : Matrix Λ Λ ℝ) (z : ℂ) {sIn σ : ℝ≥0}
    {κ : Type*} [Fintype κ] {W : κ → ℝ≥0 → ℝ} (hW : ∀ ι, Continuous (W ι))
    (V : κ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hH : ∀ t, sIn ≤ t → H t = H sIn + ∑ ι, ((W ι t - W ι sIn : ℝ) : ℂ) • V ι)
    {g : ℝ≥0 → Λ → ℂ} (hg : ContinuousOn g (Set.Icc sIn σ))
    (hu : ∀ t, sIn ≤ t → t ≤ σ → IsUnit (shiftedArg (H t) S t z (g t))) :
    ContinuousOn (fun x : ℝ => shiftedResolvent (H x.toNNReal) S ((x.toNNReal : ℝ≥0) : ℝ) z (g x.toNNReal))
      (Set.Icc (sIn : ℝ) σ) := by
  have hmaps : Set.MapsTo Real.toNNReal (Set.Icc (sIn : ℝ) σ) (Set.Icc sIn σ) := fun x hx =>
    ⟨(Real.le_toNNReal_iff_coe_le (sIn.2.trans hx.1)).2 hx.1, Real.toNNReal_le_iff_le_coe.2 hx.2⟩
  have hs : ContinuousOn (fun x : ℝ => ((x.toNNReal : ℝ≥0) : ℝ)) (Set.Icc (sIn : ℝ) σ) :=
    (NNReal.continuous_coe.comp continuous_real_toNNReal).continuousOn
  have hHc : ContinuousOn (fun x : ℝ => H x.toNNReal) (Set.Icc (sIn : ℝ) σ) := by
    have h1 : Continuous fun x : ℝ => H sIn + ∑ ι, ((W ι x.toNNReal - W ι sIn : ℝ) : ℂ) • V ι :=
      continuous_const.add (continuous_finsetSum _ fun ι _ =>
        (Complex.continuous_ofReal.comp (((hW ι).comp continuous_real_toNNReal).sub continuous_const)).smul
          continuous_const)
    exact h1.continuousOn.congr fun x hx => hH _ (hmaps hx).1
  exact continuousOn_shiftedResolvent S z hHc (hg.comp continuous_real_toNNReal.continuousOn hmaps) hs
    fun x hx => hu _ (hmaps hx).1 (hmaps hx).2

/-- The facts at one time, from (7.2) at the two parameters and the distance from the walk. -/
private lemma live_facts (hCanc : QD.M2Cancellation.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {n : ℕ} {Λ : Finset (Fin 3 → ℤ)} (hΛ : IsCubeOfSide Λ n)
    {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {M : ℕ} (hM : 1 ≤ M)
    (𝒢 : Finpartition Λ) {E₁ E₂ η : ℝ} (hE₁ : E₁ ∈ Set.Icc a b) (hE₂ : E₂ ∈ Set.Icc a b) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    {t s' : ℝ} (ht : 0 ≤ t) (hts : t ≤ s') (hs1 : s' ≤ 1) (hs0 : η = 0 → s' < 1) (hpos : 0 < 1 - t + η)
    (hδH : (s' - t) * (1 - t + η)⁻¹ ≤ 3 / 4) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian)
    {g₁ g₂ : Λ → ℂ} {ζ₁ ζ₂ : ℂ} (hζ₁ : ζ₁ = ⟨E₁, η⟩) (hζ₂ : ζ₂ = ⟨E₂, η⟩)
    (hbr₁ : M4.IsStabilityBranch H (walkMatrix c Λ) t ζ₁ g₁) (hbr₂ : M4.IsStabilityBranch H (walkMatrix c Λ) t ζ₂ g₂)
    {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hG₁ : G₁ = shiftedResolvent H (walkMatrix c Λ) t ζ₁ g₁)
    (hG₂ : G₂ = shiftedResolvent H (walkMatrix c Λ) t ζ₂ g₂) {m₁ m₂ : ℂ}
    (hm₁ : m₁ = if 0 < η then scStieltjes ζ₁ else mscBoundary E₁)
    (hm₂ : m₂ = if 0 < η then scStieltjes ζ₂ else mscBoundary E₂) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 256)
    (hJ₁ : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G₁ G₁ * cplx (walkMatrix c Λ))))
    (hJ₂ : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G₂ G₂ * cplx (walkMatrix c Λ))))
    (hJ₂' : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G₂ᴴ G₂ᴴ * cplx (walkMatrix c Λ))))
    (hdist : distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) t ζ₁ (conj ζ₂) m₁ (conj m₂) g₁ (fun x => conj (g₂ x))
      (twoRes G₁ G₂ᴴ) ≤ ENNReal.ofReal ε) :
    IsUnit (shiftedArg H (walkMatrix c Λ) t ζ₁ g₁) ∧ IsUnit (shiftedArg H (walkMatrix c Λ) t ζ₂ g₂) ∧
    IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G₁ G₁ * cplx (walkMatrix c Λ))) ∧
    IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G₂ᴴ G₂ᴴ * cplx (walkMatrix c Λ))) ∧
    IsUnit (1 - ((s' - t : ℝ) : ℂ) • (twoRes G₁ G₂ᴴ * cplx (walkMatrix c Λ))) ∧
    IsUnit (1 - ((s' - t : ℝ) : ℂ) • (cplx (walkMatrix c Λ) * twoRes G₁ G₂ᴴ)) ∧
    (∀ ι, HasZeroSums (M7.centredCircNoise (walkMatrix c Λ) (cellAverage 𝒢) (specGap ζ₁ (conj ζ₂))
      (vStarPair m₁ (conj m₂)) t s' G₁ G₂ᴴ ι)) ∧
    (∀ r, HasZeroSums (M7.centredCircRootDrift (walkMatrix c Λ) (cellAverage 𝒢) (specGap ζ₁ (conj ζ₂))
      (vStarPair m₁ (conj m₂)) t s' G₁ G₂ᴴ r)) ∧
    (η = 0 → E₁ = E₂ →
      IsUnit (1 + ((1 - s' : ℝ) : ℂ) •
        (continuation (walkMatrix c Λ) (s' - t) (twoRes G₁ G₂ᴴ) * (1 - cplx (walkMatrix c Λ)))) ∧
      (∀ ι, HasZeroSums (M7.comparisonNoise (walkMatrix c Λ) (cellAverage 𝒢) 0
        (vStarPair (mscBoundary E₁) (conj (mscBoundary E₁))) t s' G₁ G₂ᴴ ι)) ∧
      ∀ r, HasZeroSums (M7.comparisonRootDrift (walkMatrix c Λ) (cellAverage 𝒢) 0
        (vStarPair (mscBoundary E₁) (conj (mscBoundary E₁))) t s' G₁ G₂ᴴ r)) := by
  have hsh : ∀ (ζ : ℂ) (g : Λ → ℂ), M4.IsStabilityBranch H (walkMatrix c Λ) t ζ g →
      IsUnit (shiftedArg H (walkMatrix c Λ) t ζ g) := by
    intro ζ g hbr
    rcases hbr with hu | ⟨him, hp⟩
    · exact hu.2.1.1
    · have e : ζ = (ζ.re : ℂ) := Complex.ext rfl him
      have h2 := hp.2.1.1
      rwa [← e] at h2
  have h2 : ENNReal.ofReal ((1 - t + ‖specGap ζ₁ (conj ζ₂)‖) *
      matOpNorm (twoRes G₁ G₂ᴴ - walkKernel (walkMatrix c Λ) t m₁ (conj m₂))) ≤ ENNReal.ofReal ε :=
    le_trans (le_trans le_add_self le_self_add) hdist
  rw [ENNReal.ofReal_le_ofReal_iff hε] at h2
  exact ⟨hsh _ _ hbr₁, hsh _ _ hbr₂, hJ₁, hJ₂', slice hCanc hc0 hc1 ha hab hb hΛ hc hdeg hM 𝒢 hE₁ hE₂ hη hη1 ht
    hts hs1 hs0 hpos hδH hH hζ₁ hζ₂ hbr₁ hbr₂ hG₁ hG₂ hJ₁ hJ₂ hm₁ hm₂ hε hε' h2⟩

/-- **Claim `M3RelincrementClaim`**: the increments over a group of roots of the centred matrices have zero sums.
-/
theorem proof : QD.M1Recover.Stmt → QD.M2Cancellation.Stmt → QD.M3Ward.Stmt → QD.M3RelincrementClaim.Stmt := by
  intro _ hCanc hWard cstar hc0 hc1 a b ha hab hb
  obtain ⟨_, LW, εW, -, hLW, hεW, hWard⟩ := hWard cstar hc0 hc1 a b ha hab hb
  refine ⟨LW, min εW (1 / 256), hLW, lt_min hεW (by norm_num), ?_⟩
  intro ν₀ hν hν' L hL ε₂ hε hε' n Λ hΛ c hc hdeg M hM E₁ E₂ η hE₁ hE₂ hη hη1 up₁ up₂ hup 𝒢 sIn s' h₀ hss hs1
    hs0 hheight Ω mΩ P ℱ W hW σ _ hσ0 H' gf υ υstar S Wc R 𝒬 h ζ₁ ζ₂ mζ Gf G₁ G₂ z₁ z₂ m₁ m₂ g₁ g₂ X realPair vR σ'
    live _ hHh hHrep hgf _ _ hdata 𝒮
  have hεW' : ε₂ ≤ εW := hε'.trans (min_le_left _ _)
  have hε256 : ε₂ ≤ 1 / 256 := hε'.trans (min_le_right _ _)
  replace hWard := hWard ν₀ hν hν' L hL ε₂ hε hεW' n Λ hΛ c hc hdeg M hM
  have : IsProbabilityMeasure P := hW.1
  obtain ⟨-, -, htime⟩ := time_facts hss hs1 hη hs0 hheight
  have hσs : ∀ ω, σ' ω ≤ s' := fun ω => min_le_right _ _
  have hσ'0 : ∀ ω, sIn ≤ σ' ω := fun ω => le_min (hσ0 ω) hss
  have hζ₁ : ζ₁ ∈ ({ζ₁, ζ₂} : Set ℂ) := Set.mem_insert _ _
  have hζ₂ : ζ₂ ∈ ({ζ₁, ζ₂} : Set ℂ) := Set.mem_insert_of_mem _ rfl
  have eζ₁ : ζ₁ = ⟨E₁, η⟩ := rfl
  have eζ₂ : ζ₂ = ⟨E₂, η⟩ := rfl
  -- an opposite pair
  have main : up₁ = true → up₂ = false →
      (∀ t ω, live t ω →
        (∀ ι, HasZeroSums (M7.centredCircNoise S 𝒬 (specGap z₁ z₂) (vStarPair m₁ m₂) t s' (G₁ t ω) (G₂ t ω) ι)) ∧
        (∀ r, HasZeroSums
          (M7.centredCircRootDrift S 𝒬 (specGap z₁ z₂) (vStarPair m₁ m₂) t s' (G₁ t ω) (G₂ t ω) r)) ∧
        (realPair →
          (∀ ι, HasZeroSums (M7.comparisonNoise S 𝒬 0 vR t s' (G₁ t ω) (G₂ t ω) ι)) ∧
          ∀ r, HasZeroSums (M7.comparisonRootDrift S 𝒬 0 vR t s' (G₁ t ω) (G₂ t ω) r))) ∧
      (∀ᵐ ω ∂P, ∀ r : Root Λ,
        ContinuousOn (fun x : ℝ => M7.centredCircRootDrift S 𝒬 (specGap z₁ z₂) (vStarPair m₁ m₂) x.toNNReal s'
          (G₁ x.toNNReal ω) (G₂ x.toNNReal ω) r) (Set.Icc (sIn : ℝ) (σ' ω)) ∧
        (realPair → ContinuousOn (fun x : ℝ => M7.comparisonRootDrift S 𝒬 0 vR x.toNNReal s'
          (G₁ x.toNNReal ω) (G₂ x.toNNReal ω) r) (Set.Icc (sIn : ℝ) (σ' ω)))) := by
    intro hu₁ hu₂
    have eG₁ : G₁ = fun t ω => Gf ζ₁ t ω := funext fun t => funext fun ω => ite_eq_left hu₁
    have eG₂ : G₂ = fun t ω => (Gf ζ₂ t ω)ᴴ :=
      funext fun t => funext fun ω => ite_eq_right (by rw [hu₂]; decide)
    have ez₁ : z₁ = ζ₁ := ite_eq_left hu₁
    have ez₂ : z₂ = conj ζ₂ := ite_eq_right (by rw [hu₂]; decide)
    have em₁ : m₁ = mζ ζ₁ := ite_eq_left hu₁
    have em₂ : m₂ = conj (mζ ζ₂) := ite_eq_right (by rw [hu₂]; decide)
    have eg₁ : ∀ t ω, g₁ t ω = gf ζ₁ t ω := fun t ω => funext fun x => ite_eq_left hu₁
    have eg₂ : ∀ t ω, g₂ t ω = fun x => conj (gf ζ₂ t ω x) := fun t ω =>
      funext fun x => ite_eq_right (by rw [hu₂]; decide)
    have hne : up₁ ≠ up₂ := by
      rw [hu₁, hu₂]
      decide
    have point := fun (t : ℝ≥0) (ω : Ω) (hl : live t ω) => by
      have hts : t ≤ s' := hl.2.trans (hσs ω)
      have ht0 : (0 : ℝ) ≤ t := t.2
      have hts' : (t : ℝ) ≤ s' := NNReal.coe_le_coe.2 hts
      have ht1 : (t : ℝ) ≤ 1 := hts'.trans hs1
      have htm := htime t hl.1 hts
      have hH : (H' t ω).IsHermitian := by
        rw [hHrep t ω hl.1]
        refine (hHh ω).add ?_
        refine Finset.sum_induction _ Matrix.IsHermitian (fun _ _ => Matrix.IsHermitian.add)
          Matrix.isHermitian_zero fun ι _ => ?_
        have hr : IsSelfAdjoint ((Wc ι t ω - Wc ι sIn ω : ℝ) : ℂ) := Complex.conj_ofReal _
        exact (Lib.Direction.isHermitian_direction S ι).smul hr
      have hd := (hdata t ω hl).2.2
      have hbr₁ := (hd.1 ζ₁ hζ₁).1
      have hbr₂ := (hd.1 ζ₂ hζ₂).1
      have hW₁ := (hWard (H' t ω) hH t ht0 ht1 E₁ η hE₁ hη hη1 _ hbr₁).2.1 (hd.1 ζ₁ hζ₁).2.2.1
      have hW₂ := (hWard (H' t ω) hH t ht0 ht1 E₂ η hE₂ hη hη1 _ hbr₂).2.1 (hd.1 ζ₂ hζ₂).2.2.1
      have hJ₁ : IsUnit (1 - ((1 - (t : ℝ) : ℝ) : ℂ) • (twoRes (Gf ζ₁ t ω) (Gf ζ₁ t ω) * cplx S)) :=
        (hW₁ _ (Set.mem_insert _ _)).1
      have hJ₂ : IsUnit (1 - ((1 - (t : ℝ) : ℝ) : ℂ) • (twoRes (Gf ζ₂ t ω) (Gf ζ₂ t ω) * cplx S)) :=
        (hW₂ _ (Set.mem_insert _ _)).1
      have hJ₂' : IsUnit (1 - ((1 - (t : ℝ) : ℝ) : ℂ) • (twoRes (Gf ζ₂ t ω)ᴴ (Gf ζ₂ t ω)ᴴ * cplx S)) :=
        (hW₂ _ (Set.mem_insert_of_mem _ rfl)).1
      have h1 := hd.2.2.1 hne
      have eX : X t ω = twoRes (Gf ζ₁ t ω) (Gf ζ₂ t ω)ᴴ := by
        change twoRes (G₁ t ω) (G₂ t ω) = _
        rw [eG₁, eG₂]
      rw [ez₁, ez₂, em₁, em₂, eg₁, eg₂, eX] at h1
      exact live_facts hCanc hc0 hc1 ha hab hb hΛ hc hdeg hM 𝒢 hE₁ hE₂ hη hη1 ht0 hts' hs1 hs0 htm.1 htm.2.1 hH
        eζ₁ eζ₂ hbr₁ hbr₂ (G₁ := Gf ζ₁ t ω) (G₂ := Gf ζ₂ t ω) rfl rfl (m₁ := mζ ζ₁) (m₂ := mζ ζ₂) rfl rfl
        hε.le hε256 hJ₁ hJ₂ hJ₂' h1
    rw [eG₁, eG₂, ez₁, ez₂, em₁, em₂]
    refine ⟨fun t ω hl => ?_, ?_⟩
    · obtain ⟨-, -, -, -, -, -, h1, h2, h3⟩ := point t ω hl
      exact ⟨h1, h2, fun hR => (h3 hR.1 hR.2.1).2⟩
    · have hcont : ∀ᵐ ω ∂P, ∀ ι : CubeDirection Λ M, Continuous fun t => Wc ι t ω :=
        ae_all_iff.2 fun ι => (hW.2.1 ι.toLattice).cont
      filter_upwards [hcont] with ω hω r
      have hlive : ∀ x ∈ Set.Icc (sIn : ℝ) (σ' ω), live x.toNNReal ω := fun x hx =>
        ⟨(Real.le_toNNReal_iff_coe_le (sIn.2.trans hx.1)).2 hx.1, Real.toNNReal_le_iff_le_coe.2 hx.2⟩
      have hG₁ := continuous_resolvent_path S ζ₁ (sIn := sIn) (σ := σ' ω) (W := fun ι t => Wc ι t ω) hω
        (direction S) (H := fun t => H' t ω) (fun t ht => hHrep t ω ht) (g := fun t => gf ζ₁ t ω)
        ((hgf ζ₁ hζ₁).2 ω) (fun t h1 h2 => (point t ω ⟨h1, h2⟩).1)
      have hG₂ := continuous_resolvent_path S ζ₂ (sIn := sIn) (σ := σ' ω) (W := fun ι t => Wc ι t ω) hω
        (direction S) (H := fun t => H' t ω) (fun t ht => hHrep t ω ht) (g := fun t => gf ζ₂ t ω)
        ((hgf ζ₂ hζ₂).2 ω) (fun t h1 h2 => (point t ω ⟨h1, h2⟩).2.1)
      have hc := continuous_drifts S 𝒬 (specGap ζ₁ (conj ζ₂)) (vStarPair (mζ ζ₁) (conj (mζ ζ₂))) vR (s' : ℝ)
        hG₁ (continuousOn_conjTranspose hG₂)
        (fun x hx => (point _ ω (hlive x hx)).2.2.1) (fun x hx => (point _ ω (hlive x hx)).2.2.2.1)
        (fun x hx => (point _ ω (hlive x hx)).2.2.2.2.1) (fun x hx => (point _ ω (hlive x hx)).2.2.2.2.2.1) r
      exact ⟨hc.1, fun hR => hc.2 fun x hx => ((point _ ω (hlive x hx)).2.2.2.2.2.2.2.2 hR.1 hR.2.1).1⟩
  refine ⟨fun hne I hI => ?_, fun hR I hI => ?_⟩
  · have hu : up₁ = true ∧ up₂ = false := by
      revert hne hup
      cases up₁ <;> cases up₂ <;> simp
    obtain ⟨hpt, hct⟩ := main hu.1 hu.2
    refine increment_hasZeroSums hI (fun ι t ω h1 h2 => (hpt t ω ⟨h1, h2⟩).1 ι)
      (fun t ω h1 h2 => hasZeroSums_sum _ _ fun r _ => (hpt t ω ⟨h1, h2⟩).2.1 r) ?_
    filter_upwards [hct] with ω hω
    exact continuousOn_finsetSum _ fun r _ => (hω r).1
  · obtain ⟨hpt, hct⟩ := main hR.2.2.1 hR.2.2.2
    refine increment_hasZeroSums hI (fun ι t ω h1 h2 => ((hpt t ω ⟨h1, h2⟩).2.2 hR).1 ι)
      (fun t ω h1 h2 => hasZeroSums_sum _ _ fun r _ => ((hpt t ω ⟨h1, h2⟩).2.2 hR).2 r) ?_
    filter_upwards [hct] with ω hω
    exact continuousOn_finsetSum _ fun r _ => (hω r).2 hR

end QD.M3RelincrementClaim
