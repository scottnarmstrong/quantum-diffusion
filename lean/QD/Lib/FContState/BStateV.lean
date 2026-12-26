module

public import QD.Lib.ModDirection
public import QD.Lib.FContState.BStateG
public import Mathlib.Topology.Algebra.Module.Star

/-!
# `QD.Lib.FContState` (from Proposition 11.5), Step 1: the trace gap `v` along the path

§11.2. Under `StateHyp`, `v = (g₁ - ḡ₂)/(2i)` (or `(g₁ - g₂)/(2i)` if `l = false`) satisfies, up to
`σ`, `v_t = v_{s_in} + N_t - N_{s_in} + ∫ ∑_b (QD.M7.contPointRootDrift)_1`, with `N` the Itô integral of the cut first component
of `QD.M7.contPointNoise` (`StateHyp.exists_v`), from Lemma 6.1 at both parameters (`ParamHyp.exists_g`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Matrix ComplexConjugate

namespace QD.Lib.FContState

open QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {c : Cond} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {z₁ z₂ : ℂ} {l : Bool}
  {sIn s' : ℝ≥0} {σ : Ω → ℝ≥0} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ}

/-- The conjugation of a site function if `l`, as a real linear map. -/
noncomputable def cjL (l : Bool) : (Λ → ℂ) →L[ℝ] (Λ → ℂ) :=
  if l then (starL' ℝ : (Λ → ℂ) ≃L[ℝ] (Λ → ℂ)).toContinuousLinearMap else ContinuousLinearMap.id ℝ _

/-- Division by `2i`, as a real linear map. -/
noncomputable def gapL : (Λ → ℂ) →L[ℝ] (Λ → ℂ) :=
  (((2 * Complex.I)⁻¹ : ℂ) • ContinuousLinearMap.id ℂ (Λ → ℂ)).restrictScalars ℝ

lemma traceGap_eq (x y : Λ → ℂ) : traceGap x y = gapL x - gapL y := by
  funext p
  simp only [traceGap, gapL, ContinuousLinearMap.coe_restrictScalars', FunLike.coe_smul,
    ContinuousLinearMap.coe_id', Pi.smul_apply, id, Pi.sub_apply, smul_eq_mul]
  ring

/-- On a Hermitian input the second resolvent is the conjugate (if `l`) of the resolvent at `z₂`, and so are its trace
coefficients and root drifts. -/
lemma side_facts {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (S : Matrix Λ Λ ℝ) (s : ℝ) (l : Bool)
    (z : ℂ) (g : Λ → ℂ) :
    (∀ ι : CubeDirection Λ M, traceCoeff S s (sideRes H S s l z g) (direction S ι) =
      cjL l (traceCoeff S s (shiftedResolvent H S s z g) (direction S ι))) ∧
    (∀ b : Root Λ, rootTraceDrift S s (sideRes H S s l z g) b = cjL l (rootTraceDrift S s (shiftedResolvent H S s z g) b)) ∧
    siteTraces (sideRes H S s l z g) = cjL l (siteTraces (shiftedResolvent H S s z g)) := by
  rw [sideRes_eq hH]
  cases l
  · exact ⟨fun _ => rfl, fun _ => rfl, rfl⟩
  · refine ⟨fun ι => ?_, fun b => ?_, ?_⟩
    · simp only [ite_true, cjL, ContinuousLinearEquiv.coe_coe, starL'_apply]
      exact QD.Lib.traceCoeff_conjTranspose S s _ _ (QD.Lib.Direction.isHermitian_direction S ι).eq
    · simp only [ite_true, cjL, ContinuousLinearEquiv.coe_coe, starL'_apply]
      exact QD.Lib.ContinuationMap.rootTraceDrift_conjTranspose S s _ b
    · simp only [ite_true, cjL, ContinuousLinearEquiv.coe_coe, starL'_apply]
      exact QD.Lib.siteTraces_conjTranspose _

/-- A function continuous on `[s_in, T]` is integrable on `[s_in, t]`, `t ≤ T`. -/
lemma intervalIntegrable_of_continuousOn {E : Type*} [NormedAddCommGroup E] {sIn t T : ℝ≥0} {f : ℝ≥0 → E}
    (hf : ContinuousOn f (Icc sIn T)) (h1 : sIn ≤ t) (h2 : t ≤ T) :
    IntervalIntegrable (fun r : ℝ => f r.toNNReal) volume sIn t := by
  have hc : ContinuousOn (fun r : ℝ => f r.toNNReal) (Icc (sIn : ℝ) t) :=
    (hf.mono (Icc_subset_Icc le_rfl h2)).comp continuous_real_toNNReal.continuousOn mapsTo_toNNReal
  exact hc.intervalIntegrable_of_Icc (NNReal.coe_le_coe.2 h1)

lemma timeIntegral_gap {F₁ F₂ : ℝ≥0 → Λ → ℂ} {a b : ℝ≥0}
    (h₁ : IntervalIntegrable (fun r : ℝ => F₁ r.toNNReal) volume a b)
    (h₂ : IntervalIntegrable (fun r : ℝ => F₂ r.toNNReal) volume a b) :
    timeIntegral (fun s => gapL (F₁ s) - gapL (cjL l (F₂ s))) a b =
      gapL (timeIntegral F₁ a b) - gapL (cjL l (timeIntegral F₂ a b)) := by
  have k₁ : IntervalIntegrable (fun r : ℝ => gapL (F₁ r.toNNReal)) volume a b :=
    ⟨gapL.integrable_comp h₁.1, gapL.integrable_comp h₁.2⟩
  have k₂ : IntervalIntegrable (fun r : ℝ => (gapL.comp (cjL l)) (F₂ r.toNNReal)) volume a b :=
    ⟨(gapL.comp (cjL l)).integrable_comp h₂.1, (gapL.comp (cjL l)).integrable_comp h₂.2⟩
  unfold timeIntegral
  change ∫ r in (a : ℝ)..(b : ℝ), (gapL (F₁ r.toNNReal) - (gapL.comp (cjL l)) (F₂ r.toNNReal)) = _
  rw [intervalIntegral.integral_sub k₁ k₂, gapL.intervalIntegral_comp_comm h₁,
    (gapL.comp (cjL l)).intervalIntegral_comp_comm h₂]
  rfl

/-- The `v`-noise: the cut trace coefficients of the two parameters combined. -/
lemma vNoise_eq {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : ∀ t ω, (H t ω).IsHermitian)
    (S : Matrix Λ Λ ℝ) (sIn s' : ℝ≥0) (σ : Ω → ℝ≥0) (z₁ z₂ : ℂ) (g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ) :
    (fun (ι : CubeDirection Λ M) (s : ℝ≥0) (ω : Ω) =>
      (1 : ℝ) • gapL (if sIn < s ∧ s ≤ σ ω then
        traceCoeff S s (shiftedResolvent (H s ω) S s z₁ (g₁ s ω)) (direction S ι) else 0) +
      (-1 : ℝ) • (gapL.comp (cjL l)) (if sIn < s ∧ s ≤ σ ω then
        traceCoeff S s (shiftedResolvent (H s ω) S s z₂ (g₂ s ω)) (direction S ι) else 0)) =
    fun ι s ω => if sIn < s ∧ s ≤ σ ω then
      (M7.contPointNoise S s s' (shiftedResolvent (H s ω) S s z₁ (g₁ s ω)) (sideRes (H s ω) S s l z₂ (g₂ s ω)) ι).1
        else 0 := by
  funext ι s ω
  by_cases hl : sIn < s ∧ s ≤ σ ω
  · rw [ite_eq_left hl, ite_eq_left hl, ite_eq_left hl]
    change _ = traceGap _ (traceCoeff S s (sideRes (H s ω) S s l z₂ (g₂ s ω)) (direction S ι))
    rw [(side_facts (hH s ω) S s l z₂ (g₂ s ω)).1 ι, traceGap_eq, one_smul, neg_one_smul,
      ContinuousLinearMap.comp_apply, sub_eq_add_neg]
  · rw [ite_eq_right hl, ite_eq_right hl, ite_eq_right hl, map_zero, map_zero, smul_zero, smul_zero, add_zero]

/-- The `v`-drift: the root drifts of the two parameters combined. -/
lemma vDrift_eq {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (S : Matrix Λ Λ ℝ) (s s' : ℝ) (z₁ z₂ : ℂ)
    (g₁ g₂ : Λ → ℂ) :
    ∑ r : Root Λ, (M7.contPointRootDrift S s s' (shiftedResolvent H S s z₁ g₁) (sideRes H S s l z₂ g₂) r).1 =
      gapL (∑ r : Root Λ, rootTraceDrift S s (shiftedResolvent H S s z₁ g₁) r) -
        gapL (cjL l (∑ r : Root Λ, rootTraceDrift S s (shiftedResolvent H S s z₂ g₂) r)) := by
  rw [map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  change traceGap _ (rootTraceDrift S s (sideRes H S s l z₂ g₂) r) = _
  rw [(side_facts hH S s l z₂ g₂).2.1 r, traceGap_eq]

variable {ℱ : Filtration ℝ≥0 mΩ} {c : Cond} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {z₁ z₂ : ℂ}
  {sIn s' : ℝ≥0} {σ : Ω → ℝ≥0} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ}

/-- **The trace gap `v` along the path** (Lemma 6.1 at `z₁` and `z₂`). -/
theorem StateHyp.exists_v (hito : QD.M2Ito.Stmt) (hIE : QD.ItoIntegralExists.Stmt) {cstar : ℝ}
    (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M)
    (hz₁ : z₁.re ∈ Icc a b) (hz₂ : z₂.re ∈ Icc a b) (h0 : 0 ≤ z₁.im) (h1 : z₁.im ≤ 1) (him : z₂.im = z₁.im)
    {P : Measure Ω} (hW : IsBrownianFamily P ℱ W) (h : StateHyp ℱ c W z₁ z₂ l sIn s' σ H g₁ g₂) :
    let S := walkMatrix c Λ
    ∃ Nv : ℝ≥0 → Ω → (Λ → ℂ),
      IsItoIntegral P ℱ (fun ι => W ι.toLattice) (fun ι s ω => if sIn < s ∧ s ≤ σ ω then
        (M7.contPointNoise S s s' (shiftedResolvent (H s ω) S s z₁ (g₁ s ω)) (sideRes (H s ω) S s l z₂ (g₂ s ω)) ι).1
          else 0) Nv ∧
      ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ σ ω →
        (M7.contPoint S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) (sideRes (H t ω) S t l z₂ (g₂ t ω))).1 =
          (M7.contPoint S sIn s' (shiftedResolvent (H sIn ω) S sIn z₁ (g₁ sIn ω))
            (sideRes (H sIn ω) S sIn l z₂ (g₂ sIn ω))).1 + (Nv t ω - Nv sIn ω) +
          timeIntegral (fun s => ∑ r : Root Λ, (M7.contPointRootDrift S s s' (shiftedResolvent (H s ω) S s z₁ (g₁ s ω))
            (sideRes (H s ω) S s l z₂ (g₂ s ω)) r).1) sIn t := by
  intro S
  have hz2 : 0 ≤ z₂.im := him ▸ h0
  obtain ⟨N₁, hN₁, hd₁⟩ := h.param₁.exists_g hito hIE hc0 hc1 ha hab hb hΛ hc hdeg hM hz₁ h0 h1 hW
  obtain ⟨N₂, hN₂, hd₂⟩ := h.param₂.exists_g hito hIE hc0 hc1 ha hab hb hΛ hc hdeg hM hz₂ hz2 (him ▸ h1) hW
  have hWc : IsBrownianFamily P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) :=
    QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective
  have hv := (hIE Ω mΩ P ℱ _ _ hWc (Λ → ℂ)).2.2.2.1 _ _ _ _ 1 (-1)
    (QD.Lib.Ito.isItoIntegral_linearMap hN₁ (gapL (Λ := Λ)).toLinearMap)
    (QD.Lib.Ito.isItoIntegral_linearMap hN₂ ((gapL (Λ := Λ)).comp (cjL l)).toLinearMap)
  refine ⟨_, (congrArg (fun B => IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) B _)
    (vNoise_eq h.herm S sIn s' σ z₁ z₂ g₁ g₂)).mp hv, ?_⟩
  filter_upwards [hd₁, hd₂] with ω e₁ e₂ t ht1 ht2
  obtain ⟨i₁, d₁⟩ := e₁ t ht1 ht2
  obtain ⟨i₂, d₂⟩ := e₂ t ht1 ht2
  have L := h.live h0 hz2 ht1 ht2
  have L₀ := h.live h0 hz2 le_rfl (h.le_stop ω)
  have hD : (fun s : ℝ≥0 => ∑ r : Root Λ, (M7.contPointRootDrift S s s' (shiftedResolvent (H s ω) S s z₁ (g₁ s ω))
      (sideRes (H s ω) S s l z₂ (g₂ s ω)) r).1) = fun s : ℝ≥0 =>
        gapL (∑ r : Root Λ, rootTraceDrift S s (shiftedResolvent (H s ω) S s z₁ (g₁ s ω)) r) -
          gapL (cjL l (∑ r : Root Λ, rootTraceDrift S s (shiftedResolvent (H s ω) S s z₂ (g₂ s ω)) r)) :=
    funext fun s => vDrift_eq (h.herm s ω) S s s' z₁ z₂ (g₁ s ω) (g₂ s ω)
  rw [hD, timeIntegral_gap i₁ i₂]
  change traceGap (siteTraces _) (siteTraces (sideRes (H t ω) S t l z₂ (g₂ t ω))) =
    traceGap (siteTraces _) (siteTraces (sideRes (H sIn ω) S sIn l z₂ (g₂ sIn ω))) + _ + _
  rw [(side_facts (h.herm t ω) S t l z₂ (g₂ t ω)).2.2, (side_facts (h.herm sIn ω) S sIn l z₂ (g₂ sIn ω)).2.2,
    L.2.1, L.2.2.2.1, L₀.2.1, L₀.2.2.2.1, traceGap_eq, traceGap_eq, d₁, d₂]
  simp only [map_add, map_sub, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp, Function.comp_apply,
    neg_smul, one_smul]
  abel

end QD.Lib.FContState
