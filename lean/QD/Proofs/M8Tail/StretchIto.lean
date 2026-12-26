module

public import QD.Proofs.M8Tail.StretchSetup
public import QD.Proofs.M8Tail.Stretch
public import QD.Proofs.M8Tail.PairIto
public import QD.Proofs.M8Tail.DualIto
public import QD.Proofs.M8Tail.OpTrans
public import QD.Proofs.M8Tail.ExitFrom
public import QD.Proofs.M8Tail.ItoCongr
public import QD.Statements.Background.BrownianRightCont
public import QD.Lib.UpperUniqueHermitian
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The dual pairing on one continuous stretch (proof of Lemma 13.9)

"Along the continuous stretches, `d((X_s - X̄_s)u_s) = …`. Use the event at `s₁` that the data have reached that time and satisfy
the bounds there, and integrate with the predictable stopped integrands, taking left limits at the corrections."

On a stretch `[c, T]` with input `H_c + Ĥ_u - Ĥ_c` (`H_c` known at `c`, Hermitian) and a closed set `F` of states each with a
branch, `stretch_ito` stops at the exit `σ` of the state from `F` (`exists_exit_from`, an `ℱ₊`-stopping time; `ℱ₊` is Brownian by
`BrownianRightCont`). On the event `A ∈ ℱ_c` that the start is live the stop is `σ`. Off `A` the input is replaced by
the flat input `Re z` (`stretchBranch_flat`) and stopped at once, `τ = c`, since `pair_ito` needs the branch at the start for
every sample. The conclusions are only about samples of `A`, and the integrand of the martingale part is cut to `c < s`
(`isItoIntegral_congr_off`), so none of them depends on the flat input. Then `pair_ito` and `dual_ito` (with a direction `g`
known at `c`) give, almost surely on `A` and up to `τ`: the state stays in `F`, the progressive versions `G₁`, `G₂` are the
resolvent of every upper solution and its adjoint, and `X_tu_t = X_cu_c + N_t + ∫_c^t (D_su_s - X_sg)` with `D` the pair drift
over all roots (integrable) and `X` continuous.

Orientation (proof of Lemma 13.9): everything is stated for `op = opM tr` (`op X = Xᵀ` for `tr = true`): `op X` is the image of
`X`
under the linear map `trLin tr` of the entries, so it is an Itô process with noise `op Xᵢ'` and drift `op D` (`ito_map`), and
`dual_ito` applies to it. The direction `g` only needs to be `ℱ₊`-measurable at `c`, so it may be built from the progressive
`G₁`, `G₂` of an earlier call.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The stopped dual pairing on a continuous stretch.** -/
theorem stretch_ito (hIto : QD.M2Ito.Stmt) (hFormula : QD.ItoFormula.Stmt) (hExists : QD.ItoIntegralExists.Stmt)
    (hRC : QD.BrownianRightCont.Stmt)
    {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    {n : ℕ} (hΛ : IsCubeOfSide Λ n) (cd : Cond) (hcl : ∀ x j, cstar ≤ cd x j) (hcd : ∀ x, cd.degree x ≤ 1 / 2)
    (hM : 1 ≤ M) {z : ℂ} (hz : z.re ∈ Set.Icc a b) (hz0 : 0 < z.im) (hz1 : z.im ≤ 1)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {c T : ℝ≥0} (hcT : c ≤ T) (hT : (T : ℝ) ≤ 1)
    {Hc Hr : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHc : Measurable[ℱ c] Hc) (hHr : Measurable[ℱ c] Hr)
    (hHerm : ∀ ω, (Hc ω).IsHermitian) {F : Set (LiveState Λ M)} (hF : IsClosed F)
    (hbr : ∀ p ∈ F, ∃ g, BranchAt (walkMatrix cd Λ) z p g)
    (f : Λ → ℂ) {gd : Ω → Λ → ℂ} (hgd : Measurable[ℱ.rightCont c] gd) (s' : ℝ) (tr : Bool) :
    let S := walkMatrix cd Λ
    let X := stretchState S W c Hc Hr
    let A := {ω | X c ω ∈ F}
    ∃ (τ : Ω → ℝ≥0) (G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Nd : ℝ≥0 → Ω → Λ → ℂ),
      IsStoppingTime ℱ.rightCont (fun ω => (τ ω : WithTop ℝ≥0)) ∧ (∀ ω, c ≤ τ ω ∧ τ ω ≤ T) ∧
      (∀ ω, ω ∉ A → τ ω = c) ∧ (∀ ω ∈ A, ∀ s, s ≤ T → (∀ r, c ≤ r → r ≤ s → X r ω ∈ F) → s ≤ τ ω) ∧
      IsStronglyProgressive ℱ.rightCont (fun t ω => Matrix.of.symm (opM tr (twoRes (G₁ t ω) (G₂ t ω)))) ∧
      IsItoIntegral P ℱ.rightCont (fun ι : CubeDirection Λ M => W ι.toLattice)
        (fun ι s ω => {ω' | c < s ∧ s ≤ τ ω'}.indicator
          (fun ω' => opM tr (pairNoise S s (G₁ s ω') (G₂ s ω') ι) *ᵥ (f + (s' - s) • gd ω')) ω) Nd ∧
      ∀ᵐ ω ∂P, ω ∈ A →
        ContinuousOn (fun t => Matrix.of.symm (opM tr (twoRes (G₁ t ω) (G₂ t ω)))) (Set.Icc c (τ ω)) ∧
        ∀ t, c ≤ t → t ≤ τ ω → X t ω ∈ F ∧
          (∀ g, IsUpperSolution (X t ω).2.1 S t z g →
            G₁ t ω = shiftedResolvent (X t ω).2.1 S t z g ∧ G₂ t ω = (shiftedResolvent (X t ω).2.1 S t z g)ᴴ) ∧
          IntervalIntegrable (fun r : ℝ => Matrix.of.symm
            (M3.pairDriftOn S r.toNNReal (G₁ r.toNNReal ω) (G₂ r.toNNReal ω) Finset.univ)) volume c t ∧
          opM tr (twoRes (G₁ t ω) (G₂ t ω)) *ᵥ (f + (s' - t) • gd ω) =
            opM tr (twoRes (G₁ c ω) (G₂ c ω)) *ᵥ (f + (s' - c) • gd ω) + Nd t ω +
              timeIntegral (fun s => opM tr (M3.pairDriftOn S s (G₁ s ω) (G₂ s ω) Finset.univ) *ᵥ
                (f + (s' - s) • gd ω) - opM tr (twoRes (G₁ s ω) (G₂ s ω)) *ᵥ gd ω) c t := by
  intro S X A
  classical
  have hM0 : 0 < M := hM
  have hcf : ∀ x j, 0 ≤ cd x j := fun x j => hc0.le.trans (hcl x j)
  have hWr : IsBrownianFamily P ℱ.rightCont W := hRC Ω mΩ P ℱ _ W hW
  have hWa : ∀ ι t, Measurable[ℱ t] (W ι t) := hW.2.2.2.1
  have hXm : ∀ u, c ≤ u → Measurable[ℱ u] (X u) := fun u hu => measurable_stretchState hWa hu hHc hHr
  obtain ⟨σ, hσ, hσb, hσle, hσF⟩ := exists_exit_from ℱ X hcT hXm F hF
  have hA : MeasurableSet[ℱ c] A := hXm c le_rfl hF.measurableSet
  set τ : Ω → ℝ≥0 := fun ω => if ω ∈ A then σ ω else c with hτd
  have hτ : IsStoppingTime ℱ.rightCont (fun ω => (τ ω : WithTop ℝ≥0)) :=
    isStoppingTime_piecewise hσ (fun ω => (hσb ω).1) hA
  have hτA : ∀ ω ∈ A, τ ω = σ ω := fun ω h => by simp only [hτd, h, ↓reduceIte]
  have hτA' : ∀ ω, ω ∉ A → τ ω = c := fun ω h => by simp only [hτd, h, ↓reduceIte]
  have hτb : ∀ ω, c ≤ τ ω ∧ τ ω ≤ T := fun ω => by
    by_cases h : ω ∈ A
    · rw [hτA ω h]; exact hσb ω
    · rw [hτA' ω h]; exact ⟨le_rfl, hcT⟩
  have hτp : ∀ ω, min (τ ω : WithTop ℝ≥0) (T : WithTop ℝ≥0) = τ ω := fun ω =>
    min_eq_left (WithTop.coe_le_coe.2 (hτb ω).2)
  -- the substituted input: the flat input `Re z` off `A`
  set Hb : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => if ω ∈ A then Hc ω else (z.re : ℂ) • 1 with hHbd
  have hflat := flat_upper (Λ := Λ) hM0 hcf hcd hz0 (t := 0) zero_le_one
  have hHbH : ∀ ω, (Hb ω).IsHermitian := fun ω => by
    by_cases h : ω ∈ A
    · simp only [hHbd, h, ↓reduceIte]; exact hHerm ω
    · simp only [hHbd, h, ↓reduceIte]; exact hflat.1
  have hHbm : Measurable[ℱ c] Hb := Measurable.ite hA hHc measurable_const
  set Y := stretchState S W c Hb Hr with hYd
  have hYA : ∀ ω ∈ A, ∀ t, Y t ω = X t ω := fun ω h t => by
    simp only [hYd, X, stretchState, hHbd, h, ↓reduceIte]
  set H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => (Y t ω).2.1 with hHd
  set g : ℝ≥0 → Ω → Λ → ℂ := fun t ω => stretchBranch S z F hbr (Y t ω) with hgd'
  have hcont : ∀ᵐ ω ∂P, ∀ ι : CubeDirection Λ M, Continuous fun t => W ι.toLattice t ω :=
    ae_all_iff.2 fun ι => (hW.2.1 ι.toLattice).cont
  have hlive : ∀ᵐ ω ∂P, ω ∈ A → ∀ t, c ≤ t → t ≤ τ ω → X t ω ∈ F := by
    filter_upwards [hcont] with ω hω hωA t h1 h2
    exact hσF ω (continuous_stretchState hω).continuousOn hωA t h1 (hτA ω hωA ▸ h2)
  have hbranch : ∀ᵐ ω ∂P, ∀ t, c ≤ t → t ≤ T → (t : WithTop ℝ≥0) ≤ (τ ω : WithTop ℝ≥0) →
      BranchAt S z (Y t ω) (g t ω) := by
    filter_upwards [hlive] with ω hω t h1 _ h3
    have h3' : t ≤ τ ω := WithTop.coe_le_coe.1 h3
    change BranchAt S z (Y t ω) (stretchBranch S z F hbr (Y t ω))
    by_cases hωA : ω ∈ A
    · exact stretchBranch_mem hbr (hYA ω hωA t ▸ hω hωA t h1 h3')
    · have htc : t = c := le_antisymm (h3'.trans_eq (hτA' ω hωA)) h1
      rw [htc]
      refine stretchBranch_flat hM0 hcf hcd hz0 hbr ?_ ((NNReal.coe_le_coe.2 hcT).trans hT)
      rw [hYd, stretchState_start]
      simp only [hHbd, hωA, ↓reduceIte]
  have hmeasH : Measurable[ℱ.rightCont c] (H c) :=
    ((measurable_fst.comp (measurable_snd.comp (measurable_stretchState (S := S) hWa le_rfl hHbm hHr)))).mono
      (ℱ.le_rightCont c) le_rfl
  have hherm : ∀ᵐ ω ∂P, ∀ t, c ≤ t → t ≤ T → (H t ω).IsHermitian :=
    ae_of_all _ fun ω t _ _ => isHermitian_stretchState (hHbH ω)
  have hinput : ∀ᵐ ω ∂P, ∀ t, c ≤ t → t ≤ T → H t ω = H c ω +
      ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice c ω : ℝ) : ℂ) • direction S ι := by
    refine ae_of_all _ fun ω t _ _ => ?_
    simp only [hHd, hYd, stretchState, sub_self, add_zero]
    rw [QD.Lib.M8TailShared.hermitianBM_sub]
  obtain ⟨G₁, G₂, NX, hXp, hNX, hae⟩ := pair_ito hIto hFormula hExists hc0 hc1 ha hab hb hΛ cd hcl hcd hM hz hz0 hz1
    hWr hcT hT hτ H g hmeasH hherm hinput hbranch
  simp only [hτp] at hNX hae
  have hWc : IsBrownianFamily P ℱ.rightCont (fun ι : CubeDirection Λ M => W ι.toLattice) :=
    QD.Lib.ItoTools.brownian_subfamily hWr QD.Lib.toLattice_injective
  set DX : ℝ≥0 → Ω → (Λ → Λ → ℂ) := fun s ω => {ω' | c ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'}.indicator
    (fun ω' => Matrix.of.symm (M3.pairDriftOn S s (shiftedResolvent (H s ω') S s z (g s ω'))
      (shiftedResolvent (H s ω') S s z (g s ω'))ᴴ Finset.univ)) ω with hDXd
  obtain ⟨hXp', hNX', hD', hdec'⟩ := ito_map (trLin tr) (DX := DX) hXp hNX
    (by filter_upwards [hae] with ω h using h.1) (by filter_upwards [hae] with ω h t h1 h2 using (h.2 t h1 h2).2.2)
  obtain ⟨Nd, hNd, hform⟩ := dual_ito hFormula hWc hτ hXp' hNX' hD' hdec' f hgd s'
  refine ⟨τ, G₁, G₂, Nd, hτ, hτb, hτA', fun ω hω s hs h => (hτA ω hω).symm ▸ hσle ω s hs h, hXp', ?_, ?_⟩
  · have hB : ∀ (ι : CubeDirection Λ M) (s : ℝ≥0) (ω : Ω),
        {ω' | c < s ∧ s ≤ τ ω'}.indicator
          (fun ω' => opM tr (pairNoise S s (G₁ s ω') (G₂ s ω') ι) *ᵥ (f + (s' - s) • gd ω')) ω =
        if s = c then 0 else {ω' | c ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'}.indicator (fun ω' => Matrix.of
          (trLin tr ({ω'' | c ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω''}.indicator
            (fun ω'' => Matrix.of.symm (pairNoise S s (G₁ s ω'') (G₂ s ω'') ι)) ω')) *ᵥ (f + (s' - s) • gd ω')) ω := by
      intro ι s ω
      by_cases hs : s = c
      · simp [hs]
      rw [ite_eq_right hs]
      by_cases h1 : c ≤ s ∧ s ≤ τ ω
      · have h2 : c < s ∧ s ≤ τ ω := ⟨lt_of_le_of_ne h1.1 (Ne.symm hs), h1.2⟩
        have h1' : c ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω := ⟨h1.1, WithTop.coe_le_coe.2 h1.2⟩
        rw [Set.indicator_of_mem (show ω ∈ {ω' | c < s ∧ s ≤ τ ω'} from h2),
          Set.indicator_of_mem (show ω ∈ {ω' | c ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'} from h1'),
          Set.indicator_of_mem (show ω ∈ {ω' | c ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'} from h1'), trLin_apply]
        simp
      · have h2 : ¬ (c < s ∧ s ≤ τ ω) := fun h => h1 ⟨h.1.le, h.2⟩
        have h1' : ¬ (c ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω) := fun h => h1 ⟨h.1, WithTop.coe_le_coe.1 h.2⟩
        rw [Set.indicator_of_notMem (show ω ∉ {ω' | c < s ∧ s ≤ τ ω'} from h2),
          Set.indicator_of_notMem (show ω ∉ {ω' | c ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'} from h1')]
    refine isItoIntegral_congr_off hNd (fun ℓ ι => ?_) c (fun ι s ω hs => ((hB ι s ω).trans (ite_eq_right hs)).symm)
    convert isStronglyProgressive_off ((hNd ℓ).1 ι) c using 1
    funext t ω
    simp only [hB]
    split_ifs
    · simp
    · rfl
  · filter_upwards [hae, hform, hbranch, hlive, QD.Lib.Ito.ae_continuous_of_isItoIntegral hNX] with
      ω hω hf hbω hlω hNc hωA
    have hlv : ∀ t, c ≤ t → t ≤ τ ω → (t : WithTop ℝ≥0) ≤ (τ ω : WithTop ℝ≥0) := fun t _ h => WithTop.coe_le_coe.2 h
    have hG : ∀ t, c ≤ t → t ≤ τ ω → G₁ t ω = shiftedResolvent (H t ω) S t z (g t ω) ∧
        G₂ t ω = (shiftedResolvent (H t ω) S t z (g t ω))ᴴ := fun t h1 h2 =>
      ⟨(hω.2 t h1 (hlv t h1 h2)).1, (hω.2 t h1 (hlv t h1 h2)).2.1⟩
    refine ⟨?_, fun t h1 h2 => ⟨hlω hωA t h1 h2, fun g' hg' => ?_, ?_, ?_⟩⟩
    · suffices h0 : ContinuousOn (fun t => Matrix.of.symm (twoRes (G₁ t ω) (G₂ t ω))) (Set.Icc c (τ ω)) from
        (LinearMap.toContinuousLinearMap (trLin tr)).continuous.comp_continuousOn h0
      have hprim : ContinuousOn (fun r : ℝ => ∫ x in (c : ℝ)..r, DX x.toNNReal ω) (Set.uIcc (c : ℝ) T) :=
        intervalIntegral.continuousOn_primitive_interval' (hω.1 T) Set.left_mem_uIcc
      have hI : ContinuousOn (fun t : ℝ≥0 => timeIntegral (fun s => DX s ω) c t) (Set.Icc c (τ ω)) := by
        refine hprim.comp NNReal.continuous_coe.continuousOn fun t ht => ?_
        rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 hcT)]
        exact ⟨NNReal.coe_le_coe.2 ht.1, NNReal.coe_le_coe.2 (ht.2.trans (hτb ω).2)⟩
      have hR : ContinuousOn (fun t : ℝ≥0 => Matrix.of.symm (twoRes (G₁ c ω) (G₂ c ω)) + (NX t ω - NX c ω) +
          timeIntegral (fun s => DX s ω) c t) (Set.Icc c (τ ω)) :=
        (continuous_const.add (hNc.sub continuous_const)).continuousOn.add hI
      exact hR.congr fun t ht => (hω.2 t ht.1 (hlv t ht.1 ht.2)).2.2
    · obtain ⟨e1, e2⟩ := hG t h1 h2
      have hup : IsUpperSolution (X t ω).2.1 S t z (g t ω) := by
        have := (hbω t h1 (h2.trans (hτb ω).2) (hlv t h1 h2)).1
        rw [hYA ω hωA t] at this
        exact this
      have hHX : H t ω = (X t ω).2.1 := by
        simp only [hHd]
        rw [hYA ω hωA t]
      have hgg := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM0 (isHermitian_stretchState (hHerm ω)) hcf hcd
        t.2 ((NNReal.coe_le_coe.2 (h2.trans (hτb ω).2)).trans hT) hup hg'
      rw [e1, e2, hHX, hgg]
      exact ⟨rfl, rfl⟩
    · refine (hω.1 t).congr fun r hr => ?_
      obtain ⟨⟨hr1, hr2⟩, -⟩ := live_of_mem_uIcc h1 (hlv t h1 h2) (Set.uIoc_subset_uIcc hr)
      obtain ⟨e1, e2⟩ := hG r.toNNReal hr1 (WithTop.coe_le_coe.1 hr2)
      rw [Set.indicator_of_mem (show ω ∈ {ω' | c ≤ r.toNNReal ∧ (r.toNNReal : WithTop ℝ≥0) ≤ τ ω'} from
        ⟨hr1, hr2⟩), e1, e2]
    · have key := hf t h1 (hlv t h1 h2)
      simp only [trLin_apply, Equiv.apply_symm_apply] at key
      rw [key]
      congr 1
      unfold timeIntegral
      refine intervalIntegral.integral_congr fun r hr => ?_
      obtain ⟨⟨hr1, hr2⟩, -⟩ := live_of_mem_uIcc h1 (hlv t h1 h2) hr
      obtain ⟨e1, e2⟩ := hG r.toNNReal hr1 (WithTop.coe_le_coe.1 hr2)
      beta_reduce
      simp only [hDXd]
      rw [Set.indicator_of_mem (show ω ∈ {ω' | c ≤ r.toNNReal ∧ (r.toNNReal : WithTop ℝ≥0) ≤ τ ω'} from
        ⟨hr1, hr2⟩), e1, e2, trLin_apply, Equiv.apply_symm_apply]

end QD.M8Tail
