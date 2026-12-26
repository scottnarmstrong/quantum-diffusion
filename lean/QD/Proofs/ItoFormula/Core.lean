module

public import QD.Proofs.ItoFormula.Q1Path
public import QD.Proofs.ItoFormula.L2
public import QD.Proofs.ItoFormula.PathSums
public import QD.Proofs.ItoFormula.Clamp

/-!
# Second moments of the discretized Itô sums

Helpers for `QD.ItoFormula.proof` (`ItoFormula`).

For one localization time `R` (with the stopped martingales `Mᵃ^R` and stopped brackets satisfying
`QD.ItoFormula.DiscreteHyp` with bound `n`), a compactly supported `C²` function `ψ'` and an event `G'` known at `s₀`:

* `QD.ItoFormula.Q1R` (first-order sum `∑ₖ ∑ₐ w1 ΔMᵃ`) has second moment tending to `0` (`QD.ItoFormula.tendsto_Q1R`), when
  almost surely on `G'` the integrand of `J` is `Dψ'(X)σ` up to `R` and `Dψ'(X)` clamped to `[s₀, R]` is continuous;
* `QD.ItoFormula.Q2R` (second-order sum `∑ₖ ∑ g2 (ΔMᵃΔMᵃ' - Δβᵃᵃ')`) has second moment tending to `0`
  (`QD.ItoFormula.tendsto_Q2R`);
* the discrete quadratic variations `QD.ItoFormula.SR` have bounded second moments (`QD.ItoFormula.integral_SR_sq_le`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Finset
open scoped NNReal

namespace QD.ItoFormula

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {κ : Type*} [Fintype κ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]

section Bounds

variable {ψ' : E → ℝ}

lemma exists_bound_fderiv (hψc : ContDiff ℝ 2 ψ') (hψs : HasCompactSupport ψ') :
    ∃ C, ∀ y, ‖fderiv ℝ ψ' y‖ ≤ C := by
  have h1 : Continuous (fderiv ℝ ψ') := hψc.continuous_fderiv (by norm_num)
  have hs1 : HasCompactSupport (fderiv ℝ ψ') := hψs.fderiv (𝕜 := ℝ)
  exact Continuous.bounded_above_of_compact_support (E := E →L[ℝ] ℝ) (α := E) (f := fderiv ℝ ψ') h1 hs1

lemma exists_bound_fderiv2 (hψc : ContDiff ℝ 2 ψ') (hψs : HasCompactSupport ψ') :
    ∃ C, ∀ y, ‖fderiv ℝ (fderiv ℝ ψ') y‖ ≤ C := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ ψ') := hψc.fderiv_right (by norm_num)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ ψ')) := h1.continuous_fderiv (by norm_num)
  have hs2 : HasCompactSupport (fderiv ℝ (fderiv ℝ ψ')) := (hψs.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  exact Continuous.bounded_above_of_compact_support (E := E →L[ℝ] E →L[ℝ] ℝ) (α := E)
    (f := fderiv ℝ (fderiv ℝ ψ')) h2 hs2

lemma stronglyMeasurable_fderiv_apply {X : ℝ≥0 → Ω → E} (hX : IsStronglyProgressive ℱ X) (hψc : ContDiff ℝ 2 ψ')
    (u : ℝ≥0) (v : E) : (@StronglyMeasurable _ _ _ (ℱ u)) fun ω => fderiv ℝ ψ' (X u ω) v := by
  have h1 : Continuous (fderiv ℝ ψ') := hψc.continuous_fderiv (by norm_num)
  exact (h1.clm_apply continuous_const).comp_stronglyMeasurable (hX.stronglyAdapted u)

lemma stronglyMeasurable_fderiv2_apply {X : ℝ≥0 → Ω → E} (hX : IsStronglyProgressive ℱ X) (hψc : ContDiff ℝ 2 ψ')
    (u : ℝ≥0) (v v' : E) : (@StronglyMeasurable _ _ _ (ℱ u)) fun ω => fderiv ℝ (fderiv ℝ ψ') (X u ω) v v' := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ ψ') := hψc.fderiv_right (by norm_num)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ ψ')) := h1.continuous_fderiv (by norm_num)
  exact ((h2.clm_apply continuous_const).clm_apply continuous_const).comp_stronglyMeasurable (hX.stronglyAdapted u)

end Bounds

section Sums

variable (bE : Module.Basis ι ℝ E) (ψ' : E → ℝ) (G' : Set Ω) (X : ℝ≥0 → Ω → E) (s₀ t : ℝ≥0)
  (b : Option ι → κ → ℝ≥0 → Ω → ℝ) (M : Option ι → ℝ≥0 → Ω → ℝ) (R : Ω → WithTop ℝ≥0)

/-- The first-order sum with stopped martingales. -/
noncomputable def Q1R (m : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range (m + 1), ∑ a, w1 bE ψ' G' X s₀ t m k a ω *
    (stoppedProcess (M a) R (grid s₀ t m (k + 1)) ω - stoppedProcess (M a) R (grid s₀ t m k) ω)

/-- The second-order compensated sum with stopped martingales and brackets. -/
noncomputable def Q2R (m : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range (m + 1), ∑ a, ∑ a', g2 bE ψ' G' X s₀ t m k a a' ω *
    ((stoppedProcess (M a) R (grid s₀ t m (k + 1)) ω - stoppedProcess (M a) R (grid s₀ t m k) ω) *
      (stoppedProcess (M a') R (grid s₀ t m (k + 1)) ω - stoppedProcess (M a') R (grid s₀ t m k) ω) -
      (stoppedProcess (brk b a a') R (grid s₀ t m (k + 1)) ω - stoppedProcess (brk b a a') R (grid s₀ t m k) ω))

/-- The discrete quadratic variation of the `j`-th coordinate. -/
noncomputable def SR (j : ι) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range (m + 1), (stoppedProcess (M (some j)) R (grid s₀ t m (k + 1)) ω -
    stoppedProcess (M (some j)) R (grid s₀ t m k) ω) ^ 2

end Sums

variable {bE : Module.Basis ι ℝ E} {ψ' : E → ℝ} {G' : Set Ω} {X : ℝ≥0 → Ω → E} {s₀ t : ℝ≥0}
  {b : Option ι → κ → ℝ≥0 → Ω → ℝ} {M : Option ι → ℝ≥0 → Ω → ℝ} {R : Ω → WithTop ℝ≥0} {n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
lemma stronglyMeasurable_w1 (hX : IsStronglyProgressive ℱ X) (hψc : ContDiff ℝ 2 ψ') (hG' : MeasurableSet[ℱ s₀] G')
    (m k : ℕ) (a : Option ι) : (@StronglyMeasurable _ _ _ (ℱ (grid s₀ t m k))) (w1 bE ψ' G' X s₀ t m k a) := by
  have hG : MeasurableSet[ℱ (grid s₀ t m k)] G' := ℱ.mono (grid_ge m k) _ hG'
  have hind : (@StronglyMeasurable _ _ _ (ℱ (grid s₀ t m k))) (G'.indicator fun _ => (1 : ℝ)) :=
    stronglyMeasurable_const.indicator hG
  refine hind.mul ?_
  cases a with
  | none => exact stronglyMeasurable_const
  | some j => exact stronglyMeasurable_fderiv_apply hX hψc _ (bE j)

omit [Fintype ι] [DecidableEq ι] in
lemma stronglyMeasurable_g2 (hX : IsStronglyProgressive ℱ X) (hψc : ContDiff ℝ 2 ψ') (hG' : MeasurableSet[ℱ s₀] G')
    (m k : ℕ) (a a' : Option ι) : (@StronglyMeasurable _ _ _ (ℱ (grid s₀ t m k))) (g2 bE ψ' G' X s₀ t m k a a') := by
  have hG : MeasurableSet[ℱ (grid s₀ t m k)] G' := ℱ.mono (grid_ge m k) _ hG'
  have hind : (@StronglyMeasurable _ _ _ (ℱ (grid s₀ t m k))) (G'.indicator fun _ => (1 : ℝ)) :=
    stronglyMeasurable_const.indicator hG
  refine hind.mul ?_
  cases a with
  | none => exact stronglyMeasurable_const
  | some j =>
    cases a' with
    | none => exact stronglyMeasurable_const
    | some j' => exact stronglyMeasurable_fderiv2_apply hX hψc _ (bE j) (bE j')

omit [Fintype ι] [DecidableEq ι] in
lemma aesm_w1 {P : Measure Ω} (hX : IsStronglyProgressive ℱ X) (hψc : ContDiff ℝ 2 ψ') (hG' : MeasurableSet[ℱ s₀] G') (m k : ℕ)
    (a : Option ι) :
    (@AEStronglyMeasurable _ _ _ (nullFiltration ℱ P (grid s₀ t m k))) (w1 bE ψ' G' X s₀ t m k a) P :=
  ((stronglyMeasurable_w1 hX hψc hG' m k a).mono (le_nullFiltration _)).aestronglyMeasurable

omit [DecidableEq ι] in
lemma isBdd_w1 {P : Measure Ω} (hψc : ContDiff ℝ 2 ψ') (hψs : HasCompactSupport ψ') (m k : ℕ) (a : Option ι) :
    IsBdd P (w1 bE ψ' G' X s₀ t m k a) := by
  obtain ⟨C1, hC1⟩ := exists_bound_fderiv hψc hψs
  exact ⟨_, ae_of_all _ fun ω => abs_w1_le bE ψ' X s₀ t hC1 m k a ω⟩

section L2

variable (hDH : DiscreteHyp P (nullFiltration ℱ P) (fun a => stoppedProcess (M a) R)
    (fun a a' => stoppedProcess (brk b a a') R) n)
include hDH

lemma isBdd_Q1R (hψc : ContDiff ℝ 2 ψ') (hψs : HasCompactSupport ψ') (m : ℕ) :
    IsBdd P (Q1R bE ψ' G' X s₀ t M R m) :=
  IsBdd.sum _ fun k _ => IsBdd.sum _ fun a _ =>
    (isBdd_w1 (P := P) hψc hψs m k a).mul ((hDH.isBdd a _).sub (hDH.isBdd a _))

lemma aesm_Q1R (hX : IsStronglyProgressive ℱ X) (hψc : ContDiff ℝ 2 ψ') (hG' : MeasurableSet[ℱ s₀] G') (m : ℕ) :
    AEStronglyMeasurable (Q1R bE ψ' G' X s₀ t M R m) P :=
  aesm_finset_sum _ fun k _ => aesm_finset_sum _ fun a _ =>
    ((aesm_w1 (P := P) hX hψc hG' m k a).mono ((nullFiltration ℱ P).le _)).mul ((hDH.aesm a _).sub (hDH.aesm a _))

lemma isBdd_Q2R (hψc : ContDiff ℝ 2 ψ') (hψs : HasCompactSupport ψ') (m : ℕ) :
    IsBdd P (Q2R bE ψ' G' X s₀ t b M R m) := by
  obtain ⟨C2, hC2⟩ := exists_bound_fderiv2 hψc hψs
  exact IsBdd.sum _ fun k _ => IsBdd.sum _ fun a _ => IsBdd.sum _ fun a' _ =>
    IsBdd.mul (f := g2 bE ψ' G' X s₀ t m k a a') ⟨_, ae_of_all _ fun ω => abs_g2_le bE ψ' X s₀ t hC2 m k a a' ω⟩
      (hDH.isBdd_Z a a' _ _)

lemma aesm_Q2R (hX : IsStronglyProgressive ℱ X) (hψc : ContDiff ℝ 2 ψ') (hG' : MeasurableSet[ℱ s₀] G') (m : ℕ) :
    AEStronglyMeasurable (Q2R bE ψ' G' X s₀ t b M R m) P :=
  aesm_finset_sum _ fun k _ => aesm_finset_sum _ fun a _ => aesm_finset_sum _ fun a' _ =>
    ((stronglyMeasurable_g2 hX hψc hG' m k a a').mono (ℱ.le _)).aestronglyMeasurable.mul
      ((((hDH.aesm a _).sub (hDH.aesm a _)).mul ((hDH.aesm a' _).sub (hDH.aesm a' _))).sub
        ((hDH.aesmβ a a' _).sub (hDH.aesmβ a a' _)))

lemma isBdd_SR (j : ι) (m : ℕ) : IsBdd P (SR s₀ t M R j m) :=
  IsBdd.sum _ fun _ _ => ((hDH.isBdd _ _).sub (hDH.isBdd _ _)).sq

lemma aesm_SR (j : ι) (m : ℕ) : AEStronglyMeasurable (SR s₀ t M R j m) P :=
  aesm_finset_sum _ fun _ _ => ((hDH.aesm _ _).sub (hDH.aesm _ _)).pow 2

/-- **Bounded second moments of the discrete quadratic variations.** -/
lemma integral_SR_sq_le [IsProbabilityMeasure P] (hmono : ∀ᵐ ω ∂P, ∀ a, Monotone fun u => stoppedProcess (brk b a a) R u ω) (j : ι) (m : ℕ) :
    ∫ ω, (SR s₀ t M R j m ω) ^ 2 ∂P ≤ 16 * (n : ℝ) ^ 3 + 16 * (n : ℝ) ^ 2 :=
  hDH.integral_sq_sum_sq_le (grid_mono m) (some j) (hmono.mono fun _ h => h _) (Nat.cast_nonneg n) (m + 1)

/-- **The second-order compensated sums tend to `0` in `L²`.** -/
lemma tendsto_Q2R [IsProbabilityMeasure P] (hX : IsStronglyProgressive ℱ X) (hψc : ContDiff ℝ 2 ψ') (hψs : HasCompactSupport ψ')
    (hG' : MeasurableSet[ℱ s₀] G') (hst : s₀ ≤ t)
    (hmono : ∀ᵐ ω ∂P, ∀ a, Monotone fun u => stoppedProcess (brk b a a) R u ω)
    (hcM : ∀ᵐ ω ∂P, ∀ a, ContinuousOn (fun u => stoppedProcess (M a) R u ω) (Icc s₀ t))
    (hcβ : ∀ᵐ ω ∂P, ∀ a a', ContinuousOn (fun u => stoppedProcess (brk b a a') R u ω) (Icc s₀ t)) (C : ℝ)
    (hvar : ∀ᵐ ω ∂P, ∀ a a' (m : ℕ), ∑ k ∈ range (m + 1),
      |stoppedProcess (brk b a a') R (grid s₀ t m (k + 1)) ω - stoppedProcess (brk b a a') R (grid s₀ t m k) ω| ≤ C) :
    Tendsto (fun m => ∫ ω, (Q2R bE ψ' G' X s₀ t b M R m ω) ^ 2 ∂P) atTop (𝓝 0) := by
  obtain ⟨C2, hC2⟩ := exists_bound_fderiv2 hψc hψs
  exact hDH.tendsto_integral_sq_quad hst hmono (Nat.cast_nonneg n) hcM hcβ C hvar
    (fun m k a a' => g2 bE ψ' G' X s₀ t m k a a')
    (fun m k a a' => ((stronglyMeasurable_g2 hX hψc hG' m k a a').mono (le_nullFiltration _)).aestronglyMeasurable)
    _ (ae_of_all _ fun ω m k a a' => abs_g2_le bE ψ' X s₀ t hC2 m k a a' ω)

/-- **The first-order sums tend to `0` in `L²`.** -/
theorem tendsto_Q1R [IsProbabilityMeasure P] {σ : κ → ℝ≥0 → Ω → E} (hX : IsStronglyProgressive ℱ X) (hψc : ContDiff ℝ 2 ψ')
    (hψs : HasCompactSupport ψ') (hG' : MeasurableSet[ℱ s₀] G') (hst : s₀ ≤ t)
    (hb : ∀ j i s ω, b (some j) i s ω = bE.coord j (σ i s ω))
    (hBrk : ∀ᵐ ω ∂P, BrkPath b ω)
    (hkey : ∀ᵐ ω ∂P, ω ∈ G' → ∀ u ∈ Icc s₀ t, (u : WithTop ℝ≥0) ≤ R ω → ∀ i,
      b none i u ω = fderiv ℝ ψ' (X u ω) (σ i u ω))
    (hZc : ∀ᵐ ω ∂P, ω ∈ G' → Continuous fun u => fderiv ℝ ψ' (X (clampTime s₀ u (R ω)) ω)) :
    Tendsto (fun m => ∫ ω, (Q1R bE ψ' G' X s₀ t M R m ω) ^ 2 ∂P) atTop (𝓝 0) := by
  obtain ⟨C1, hC1⟩ := exists_bound_fderiv hψc hψs
  have hC10 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  set CE := ∑ j, ‖bE j‖ ^ 2 with hCE
  have hCE0 : 0 ≤ CE := Finset.sum_nonneg fun j _ => sq_nonneg _
  set K := CE * (Fintype.card ι * (2 * (n : ℝ))) with hK
  have hK0 : 0 ≤ K := mul_nonneg hCE0 (by positivity)
  have hwb := isBdd_w1 (P := P) (G' := G') (X := X) (s₀ := s₀) (t := t) (bE := bE) hψc hψs
  have hwm := aesm_w1 (P := P) (bE := bE) hX hψc hG' (t := t)
  -- the second moment is the integral of the variance
  have hvar : ∀ m, ∫ ω, (Q1R bE ψ' G' X s₀ t M R m ω) ^ 2 ∂P = ∫ ω, Fvar bE ψ' X s₀ t R b G' m ω ∂P := by
    intro m
    have h := hDH.integral_sq_transform (grid_mono m) (fun k a => w1 bE ψ' G' X s₀ t m k a)
      (fun k a => hwm m k a) (fun k a => hwb m k a) (m + 1)
    refine h.trans ?_
    have hint : ∀ k a a', Integrable (fun ω => w1 bE ψ' G' X s₀ t m k a ω * w1 bE ψ' G' X s₀ t m k a' ω *
        (stoppedProcess (brk b a a') R (grid s₀ t m (k + 1)) ω -
          stoppedProcess (brk b a a') R (grid s₀ t m k) ω)) P := fun k a a' =>
      (((hwb m k a).mul (hwb m k a')).mul ((hDH.isBddβ a a' _).sub (hDH.isBddβ a a' _))).integrable
        ((((hwm m k a).mono ((nullFiltration ℱ P).le _)).mul ((hwm m k a').mono ((nullFiltration ℱ P).le _))).mul
          ((hDH.aesmβ a a' _).sub (hDH.aesmβ a a' _)))
    simp only [Fvar]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun a' _ =>
      hint k a a']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun a' _ => hint k a a']
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun a' _ => hint k a a']
  simp_rw [hvar]
  -- pathwise facts
  have hβ : ∀ᵐ ω ∂P, ∀ j u, |brk b (some j) (some j) (clampTime 0 u (R ω)) ω| ≤ n := by
    filter_upwards [hDH.bddβ] with ω hω j u
    have := hω (some j) (some j) u
    rwa [stoppedProcess_eq_clampTime] at this
  have hFm : ∀ m, AEStronglyMeasurable (Fvar bE ψ' X s₀ t R b G' m) P := fun m =>
    aesm_finset_sum _ fun k _ => aesm_finset_sum _ fun a _ => aesm_finset_sum _ fun a' _ =>
      (((hwm m k a).mono ((nullFiltration ℱ P).le _)).mul ((hwm m k a').mono ((nullFiltration ℱ P).le _))).mul
        ((hDH.aesmβ a a' _).sub (hDH.aesmβ a a' _))
  refine tendsto_integral_zero hFm ((2 * C1) ^ 2 * K) (fun m => ?_) ?_
  · filter_upwards [hBrk, hkey, hβ] with ω hω hkω hβω
    rw [abs_of_nonneg (Fvar_nonneg bE ψ' X s₀ t R hω m)]
    by_cases hG : ω ∈ G'
    · have := Fvar_le bE ψ' X s₀ t R hω hG (fun j i s => hb j i s ω) hst (hkω hG) (sq_nonneg (2 * C1)) m
        (fun k u _ _ _ _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          (by linarith [hC1 (X (grid s₀ t m k) ω), hC1 (X u ω)])) 2) hβω
      rw [mul_assoc] at this
      exact this
    · have : Fvar bE ψ' X s₀ t R b G' m ω = 0 := by
        simp [Fvar, w1_of_notMem bE ψ' X s₀ t hG]
      rw [this]
      exact mul_nonneg (sq_nonneg _) hK0
  · filter_upwards [hBrk, hkey, hβ, hZc] with ω hω hkω hβω hZω
    by_cases hG : ω ∈ G'
    · refine tendsto_zero_of_forall_le K fun η hη => ?_
      obtain ⟨δ, hδ, hmod⟩ := exists_modulus (α := E →L[ℝ] ℝ) (hZω hG).continuousOn (Real.sqrt_pos.2 hη)
      filter_upwards [eventually_mesh_le (s₀ := s₀) (t := t) δ hδ] with m hm
      rw [abs_of_nonneg (Fvar_nonneg bE ψ' X s₀ t R hω m)]
      have := Fvar_le bE ψ' X s₀ t R hω hG (fun j i s => hb j i s ω) hst (hkω hG) hη.le m ?_ hβω
      · calc Fvar bE ψ' X s₀ t R b G' m ω ≤ η * CE * (Fintype.card ι * (2 * n)) := this
          _ = K * η := by rw [hK]; ring
      · intro k u huI hku huk1 huR
        have hkR : ((grid s₀ t m k : ℝ≥0) : WithTop ℝ≥0) ≤ R ω := (WithTop.coe_le_coe.2 hku).trans huR
        have h1 := hmod (grid s₀ t m k) (grid_mem hst m k) u huI (by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hku))]
          refine le_trans ?_ ((grid_succ_sub hst m k).trans hm)
          exact sub_le_sub_right (NNReal.coe_le_coe.2 huk1) _)
        rw [clampTime_eq_self (grid_ge m k) hkR, clampTime_eq_self huI.1 huR, dist_eq_norm] at h1
        calc ‖fderiv ℝ ψ' (X (grid s₀ t m k) ω) - fderiv ℝ ψ' (X u ω)‖ ^ 2 ≤ (Real.sqrt η) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = η := Real.sq_sqrt hη.le
    · have : ∀ m, Fvar bE ψ' X s₀ t R b G' m ω = 0 := fun m => by
        simp [Fvar, w1_of_notMem bE ψ' X s₀ t hG]
      simp only [this]
      exact tendsto_const_nhds

end L2

end QD.ItoFormula
