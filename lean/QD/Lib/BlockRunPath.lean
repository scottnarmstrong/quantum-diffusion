module

public import QD.Statements.M2.M2Ito
public import QD.Lib.PairIncrement
public import QD.Lib.Lattice
public import QD.Lib.BlockRunDrift
public import QD.Lib.BlockRunGood

/-!
# Library: the block of the resolvent along the stopped path (proof of Lemma 10.9)

The input `H_s = hermitianBM S W s` is followed up to the exit `σ` of `(s, W(s))` from the good inputs `D.good F`
(`QD.Lib.M6Path.Setup.exists_path`, an `ℱ₊`-stopping time). Lemma 6.1 on `ℱ₊` with no input drift and
`QD.Lib.PairIncrement.exists_leg` give a progressive process `Z` which, at the times `t ≤ min(σ, T)`, is the block
`G_{xy}` of the resolvent of the chosen trace field, with the decomposition `Z_t = Z_0 + N_t - N_0 + ∫₀ᵗ D`, where `N` is the
Itô integral of the noise blocks `B_ι` and the drift `D` is cut off after `min(σ, T)` (`block_path`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace QD.Lib.BlockRun

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The resolvent along the path with the trace field `gs`. -/
noncomputable def pathRes (D : Setup Λ M) {Ω : Type} (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (gs : ℝ≥0 → Ω → Λ → ℂ)
    (t : ℝ≥0) (ω : Ω) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  shiftedResolvent (hermitianBM D.S W t ω) D.S t D.z (gs t ω)

lemma sideRes_false (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (g : Λ → ℂ) :
    QD.Lib.PairIncrement.sideRes H S s false z g = shiftedResolvent H S s z g := rfl

/-- The time integral of the zero input drift vanishes. -/
lemma of_timeIntegral_zero {Ω : Type} (ω : Ω) (t : ℝ≥0) :
    Matrix.of (timeIntegral (fun s => Matrix.of.symm
      ((fun (_ : ℝ≥0) (_ : Ω) => (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) s ω)) 0 t) = 0 := by
  have h : timeIntegral (fun _ : ℝ≥0 => (0 : Λ × Fin M → Λ × Fin M → ℂ)) 0 t = 0 := intervalIntegral.integral_zero
  exact congrArg Matrix.of h

/-- A continuous linear image of an interval integrable function is interval integrable. -/
lemma intervalIntegrable_blockL (x y : Λ) {f : ℝ → (Λ × Fin M → Λ × Fin M → ℂ)} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun r => blockL x y (f r)) volume a b := by
  let L := LinearMap.toContinuousLinearMap (blockL (M := M) x y)
  exact ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

/-- **The block along the stopped path.** -/
theorem block_path (hIto : QD.M2Ito.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (ha : -2 < a)
    (hab : a ≤ b') (hb' : b' < 2) {n : ℕ} (hΛ : IsCubeOfSide Λ n) (cd : Cond) (hcd : ∀ x j, cstar ≤ cd x j)
    (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M) (D : Setup Λ M) (hDS : D.S = walkMatrix cd Λ)
    (hzre : D.z.re ∈ Set.Icc a b') (hη0 : 0 ≤ D.z.im) (hη1 : D.z.im ≤ 1) (hT1 : D.T ≤ 1)
    (hT : 0 < 1 - D.T + D.z.im) (hTη : D.z.im = 0 → D.T < 1) (hc : 0 < D.c) (F : Set (Unknowns Λ M))
    (hclosed : IsClosed (D.good F)) (hstart : ((0 : ℝ), (0 : CubeDirection Λ M → ℝ)) ∈ D.good F) (x y : Λ)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (hW' : IsBrownianFamily P ℱ.rightCont W) :
    ∃ (σ : Ω → ℝ≥0) (gs : ℝ≥0 → Ω → Λ → ℂ) (Z NZ DZ : ℝ≥0 → Ω → (Fin M → Fin M → ℂ))
      (BZ : CubeDirection Λ M → ℝ≥0 → Ω → Matrix (Fin M) (Fin M) ℂ),
      IsStoppingTime ℱ.rightCont (fun ω => (σ ω : WithTop ℝ≥0)) ∧
      (∀ ω (s : ℝ≥0), (s : ℝ) ≤ D.T → (∀ u ≤ s, ((u : ℝ), coords W u ω) ∈ D.good F) → s ≤ σ ω) ∧
      (∀ (u : ℝ≥0) (ω : Ω), ((u : ℝ), coords W u ω) ∈ D.good F → ∃ G J,
        D.Base u (hermitianBM D.S W u ω) (gs u ω) G J ∧ ((u : ℝ), coords W u ω, gs u ω, G, J) ∈ F) ∧
      IsStronglyProgressive ℱ.rightCont Z ∧
      IsItoIntegral P ℱ.rightCont (fun ι : CubeDirection Λ M => W ι.toLattice)
        (fun ι t ω => (BZ ι t ω : Fin M → Fin M → ℂ)) NZ ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => DZ s.toNNReal ω) volume ((0 : ℝ≥0) : ℝ) t) ∧
      ∀ᵐ ω ∂P, coords (Λ := Λ) W 0 ω = 0 ∧ (∀ u ≤ σ ω, ((u : ℝ), coords W u ω) ∈ D.good F) ∧
        ∀ t : ℝ≥0, t ≤ σ ω → (t : ℝ) ≤ D.T →
          Z t ω = blockL x y (Matrix.of.symm (pathRes D W gs t ω)) ∧
          Z t ω = Z 0 ω + (NZ t ω - NZ 0 ω) + timeIntegral (fun s => DZ s ω) 0 t ∧
          (∀ ι, BZ ι t ω = noise D.S t (pathRes D W gs t ω) x y ι) ∧
          DZ t ω = ((∑ b : Root Λ, block (rootDrift D.S t (pathRes D W gs t ω) b) x y :
            Matrix (Fin M) (Fin M) ℂ) : Fin M → Fin M → ℂ) := by
  obtain ⟨σ, gs, hσ, hσ1, hgsC, hae⟩ := D.exists_path F hclosed hstart hW
  obtain ⟨S, z, m, T, ε, c, C⟩ := D
  dsimp only at hDS hzre hη0 hη1 hT1 hT hTη hc
  subst hDS
  have hT0 : 0 ≤ T := hstart.1.2
  set sT : ℝ≥0 := T.toNNReal with hsT
  have hsTc : (sT : ℝ) = T := Real.coe_toNNReal _ hT0
  have hsT1 : (sT : ℝ) ≤ 1 := hsTc ▸ hT1
  set H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => hermitianBM (walkMatrix cd Λ) W t ω with hH
  have hHherm : ∀ t ω, (H t ω).IsHermitian := fun t ω => isHermitian_input _ _
  have hHm : Measurable[ℱ.rightCont 0] (H 0) :=
    (continuous_input _).measurable.comp (@Measurable.of_eval _ _ _ (ℱ.rightCont 0) _ _ fun ι =>
      hW'.2.2.2.1 ι.toLattice 0)
  have hinterval : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ t → t ≤ sT → H t ω = H 0 ω +
      ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice 0 ω : ℝ) : ℂ) • direction (walkMatrix cd Λ) ι +
        Matrix.of (timeIntegral (fun s => Matrix.of.symm
          ((fun (_ : ℝ≥0) (_ : Ω) => (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) s ω)) 0 t) :=
    ae_of_all _ fun ω t _ _ => by
      rw [of_timeIntegral_zero ω t, add_zero]
      exact input_sub _ _ _
  -- the live times and the branch there
  have hlive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (0 ≤ t ∧ t ≤ sT ∧ (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0)) →
      (if 0 < z.im then IsUpperSolution (H t ω) (walkMatrix cd Λ) t z (gs t ω)
        else IsPositiveBranch (H t ω) (walkMatrix cd Λ) t z.re (gs t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H t ω) (walkMatrix cd Λ) t z (gs t ω))
        (shiftedResolvent (H t ω) (walkMatrix cd Λ) t z (gs t ω)) * cplx (walkMatrix cd Λ))) := by
    filter_upwards [hae] with ω hω t ht
    have htσ : t ≤ σ ω := WithTop.coe_le_coe.1 ht.2.2
    have htT : (t : ℝ) ≤ T := hsTc ▸ NNReal.coe_le_coe.2 ht.2.1
    obtain ⟨G, J, hB, -⟩ := hgsC t ω (hω.2.2 t htσ)
    exact Setup.branch_of_base _ hT hT1 hTη hη0 hc htT hB
  obtain ⟨H₀, g₀, hH₀, hg₀, hagree, hrest⟩ := hIto cstar hcs hcs' a b' ha hab hb' n Λ hΛ cd hcd hdeg
    M hM z hzre hη0 hη1 Ω mΩ P ℱ.rightCont W hW' 0 sT (fun ω => (σ ω : WithTop ℝ≥0)) zero_le hsT1 hσ H
    (fun _ _ => 0) gs hHm (ae_of_all _ fun ω => hHherm 0 ω) (isStronglyProgressive_const _ _)
    (fun _ _ => Matrix.isHermitian_zero) (ae_of_all _ fun _ _ => intervalIntegrable_const) hinterval hlive
  obtain ⟨NG, Ng, hNG, -, hdec⟩ := hrest
  have hWc' : IsBrownianFamily P ℱ.rightCont (fun ι : CubeDirection Λ M => W ι.toLattice) :=
    QD.Lib.ItoTools.brownian_subfamily hW' QD.Lib.toLattice_injective
  have hgood : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ t ∧ t ≤ sT ∧ (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) →
      H₀ t ω = H t ω ∧ H₀ t ω = H t ω ∧ g₀ t ω = gs t ω ∧ (H t ω).IsHermitian ∧
      ((fun (_ : ℝ≥0) (_ : Ω) => (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) t ω).IsHermitian ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H t ω) (walkMatrix cd Λ) t z (gs t ω))
        (shiftedResolvent (H t ω) (walkMatrix cd Λ) t z (gs t ω)) * cplx (walkMatrix cd Λ))) := by
    filter_upwards [hagree, hlive] with ω h1 h2 t ht
    exact ⟨(h1 t ht).1, (h1 t ht).1, (h1 t ht).2, hHherm t ω, Matrix.isHermitian_zero, (h2 t ht).2⟩
  have hdec' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ t ∧ t ≤ sT ∧ (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) →
      IntervalIntegrable (fun r : ℝ => Matrix.of.symm
        (resolventDrift (walkMatrix cd Λ) r.toNNReal
            (shiftedResolvent (H r.toNNReal ω) (walkMatrix cd Λ) r.toNNReal z (gs r.toNNReal ω)) +
          inputDrift (walkMatrix cd Λ) r.toNNReal
            (shiftedResolvent (H r.toNNReal ω) (walkMatrix cd Λ) r.toNNReal z (gs r.toNNReal ω))
            ((fun (_ : ℝ≥0) (_ : Ω) => (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) r.toNNReal ω))) volume
          ((0 : ℝ≥0) : ℝ) t ∧
      shiftedResolvent (H t ω) (walkMatrix cd Λ) t z (gs t ω) =
        shiftedResolvent (H 0 ω) (walkMatrix cd Λ) ((0 : ℝ≥0) : ℝ) z (gs 0 ω) + (NG t ω - NG 0 ω) +
          Matrix.of (timeIntegral (fun s => Matrix.of.symm
            (resolventDrift (walkMatrix cd Λ) s (shiftedResolvent (H s ω) (walkMatrix cd Λ) s z (gs s ω)) +
              inputDrift (walkMatrix cd Λ) s (shiftedResolvent (H s ω) (walkMatrix cd Λ) s z (gs s ω))
                ((fun (_ : ℝ≥0) (_ : Ω) => (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) s ω))) 0 t) := by
    filter_upwards [hdec] with ω hω t ht
    exact ⟨(hω t ht).1, (hω t ht).2.2.1⟩
  obtain ⟨hprog, -, N, hN, hleg⟩ := QD.Lib.PairIncrement.exists_leg (fun ι : CubeDirection Λ M => W ι.toLattice)
    (walkMatrix cd Λ) 0 sT (fun ω => (σ ω : WithTop ℝ≥0)) hσ H (fun _ _ => 0) H₀ H₀ gs g₀ false z hH₀ hg₀ NG hNG
    hgood hdec'
  -- the processes of the block
  set ρ : Ω → ℝ≥0 := fun ω => min (σ ω) sT with hρ
  set Dr : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun s ω =>
    resolventDrift (walkMatrix cd Λ) s (shiftedResolvent (H s ω) (walkMatrix cd Λ) s z (gs s ω)) +
      inputDrift (walkMatrix cd Λ) s (shiftedResolvent (H s ω) (walkMatrix cd Λ) s z (gs s ω)) 0 with hDr
  refine ⟨σ, gs, fun t ω => blockL x y (Matrix.of.symm
      (QD.Lib.PairIncrement.sideRes (H₀ t ω) (walkMatrix cd Λ) t false z (g₀ t ω))),
    fun t ω => blockL x y (N t ω),
    fun s ω => {u : ℝ≥0 | u ≤ ρ ω}.indicator (fun u => blockL x y (Matrix.of.symm (Dr u ω))) s,
    fun ι t ω => Matrix.of (blockL x y ({ω' | 0 ≤ t ∧ t ≤ sT ∧ (t : WithTop ℝ≥0) ≤ (σ ω' : WithTop ℝ≥0)}.indicator
      (fun ω' => Matrix.of.symm (resolventNoise (walkMatrix cd Λ) t
        (QD.Lib.PairIncrement.sideRes (H₀ t ω') (walkMatrix cd Λ) t false z (g₀ t ω')) ι)) ω)),
    hσ, fun ω s hs h => hσ1 ω s hs h, hgsC,
    fun i => (LinearMap.continuous_of_finiteDimensional (blockL (M := M) x y)).comp_stronglyMeasurable (hprog i),
    QD.Lib.Ito.isItoIntegral_linearMap hN (blockL x y), ?_, ?_⟩
  · filter_upwards [hleg] with ω hω t
    have hρl : 0 ≤ ρ ω ∧ ρ ω ≤ sT ∧ ((ρ ω : ℝ≥0) : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) :=
      ⟨zero_le, min_le_right _ _, WithTop.coe_le_coe.2 (min_le_left _ _)⟩
    have h1 := QD.Lib.PairIncrement.intervalIntegrable_live 0 (ρ ω)
      (fun r : ℝ => blockL x y (Matrix.of.symm (Dr r.toNNReal ω)))
      (fun _ => intervalIntegrable_blockL x y (hω (ρ ω) hρl).2.1) t
    refine h1.congr fun r _ => ?_
    simp only [Set.indicator, Set.mem_ofPred_eq, zero_le, true_and]
  · filter_upwards [hae, hleg] with ω hω hl
    refine ⟨funext hω.2.1, hω.2.2, fun t htσ htT => ?_⟩
    have htl : 0 ≤ t ∧ t ≤ sT ∧ (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) :=
      ⟨zero_le, by rw [← NNReal.coe_le_coe, hsTc]; exact htT, WithTop.coe_le_coe.2 htσ⟩
    have h0l : 0 ≤ (0 : ℝ≥0) ∧ (0 : ℝ≥0) ≤ sT ∧ ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) :=
      ⟨le_rfl, zero_le, WithTop.coe_le_coe.2 zero_le⟩
    obtain ⟨hG₀, hint, hdecG, -⟩ := hl t htl
    obtain ⟨hG₀0, -⟩ := hl 0 h0l
    have htρ : t ≤ ρ ω := le_min htσ htl.2.1
    refine ⟨by rw [hG₀]; rfl, ?_, fun ι => ?_, ?_⟩
    · rw [hG₀, hG₀0]
      have e := congrArg (blockL (M := M) x y) hdecG
      rw [map_add, map_add, map_sub, blockL_timeIntegral x y hint] at e
      refine e.trans ?_
      congr 1
      refine intervalIntegral.integral_congr fun r hr => ?_
      have hr' : r ≤ t := by
        rw [NNReal.coe_zero, Set.uIcc_of_le (NNReal.coe_nonneg t)] at hr
        exact hr.2
      have hrρ : r.toNNReal ≤ ρ ω := (Real.toNNReal_le_iff_le_coe.2 hr').trans htρ
      simp only [Set.indicator, Set.mem_ofPred_eq, hrρ, ite_true, hDr]
      rfl
    · simp only [Set.indicator, Set.mem_ofPred_eq, htl, and_self, ite_true, hG₀, sideRes_false]
      rfl
    · simp only [Set.indicator, Set.mem_ofPred_eq, htρ, ite_true, hDr]
      exact blockL_drift _ _ _ x y

end QD.Lib.BlockRun
