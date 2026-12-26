module

public import QD.Proofs.M8PersistClaim.TestsSetup
public import QD.Lib.M8Stretch.StopPath

/-!
# The setting of Proposition 8.11 for the comparison (§13.5 "apply Proposition 8.11 at `s_in = s₀+`")

The data of Proposition 8.11 at one parameter `z`: the initial input `H₀ = Ĥ_{s₀}` (of a fixed sample `ω'` off `A`,
`initInput`), the input path `inputPath` (TestsPath), and the value before the jump at a correction (`preInput`: the left
limit of the comparison path on `A`, the input itself off `A`). `isOrbitalSetting_of`: Definition 8.1 holds.
`ae_tendsto_preInput`: almost surely the input tends to `preInput` from the left at every correction.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix NNReal

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type}

/-- The initial input of Proposition 8.11: `Ĥ_{s₀}` of the sample on `A`, of the fixed sample `ω'` off
`A`. -/
noncomputable def initInput (A : Set Ω) (s₀ : ℝ) (Hc : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ω' ω : Ω) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ := by
  classical
  exact Hc (if ω ∈ A then ω else ω') s₀

/-- The input before the jump at `t`: the left limit of the comparison path on `A`, the input itself off `A`. -/
noncomputable def preInput (A : Set Ω) (ℓ ℓin s₀ : ℝ) (Hc Y : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ω' : Ω)
    (t : ℝ≥0) (ω : Ω) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := by
  classical
  exact if ω ∈ A then M8.comparisonPathLeft ℓ ℓin (Hc ω) (Y ω) t else inputPath A ℓ ℓin s₀ Hc Y ω' t ω

variable {A : Set Ω} {ℓ ℓin s₀ : ℝ} {Hc Y : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ω' : Ω}

lemma initInput_of_mem {ω : Ω} (h : ω ∈ A) : initInput A s₀ Hc ω' ω = Hc ω s₀ := by
  simp [initInput, h]

lemma initInput_of_not_mem {ω : Ω} (h : ω ∉ A) : initInput A s₀ Hc ω' ω = Hc ω' s₀ := by
  simp [initInput, h]

lemma preInput_of_mem {t : ℝ≥0} {ω : Ω} (h : ω ∈ A) :
    preInput A ℓ ℓin s₀ Hc Y ω' t ω = M8.comparisonPathLeft ℓ ℓin (Hc ω) (Y ω) t := by
  simp [preInput, h]

lemma preInput_of_not_mem {t : ℝ≥0} {ω : Ω} (h : ω ∉ A) :
    preInput A ℓ ℓin s₀ Hc Y ω' t ω = inputPath A ℓ ℓin s₀ Hc Y ω' t ω := by
  simp [preInput, h]

variable {mΩ : MeasurableSpace Ω} {S : Matrix Λ Λ ℝ} {What : LatticeDirection M → ℝ≥0 → Ω → ℝ}

/-- `Ĥ` read at real times is adapted. -/
lemma measurable_hatPath {ℱ : Filtration ℝ≥0 mΩ} (hW : ∀ i t, Measurable[ℱ t] (What i t)) (t : ℝ≥0) :
    Measurable[ℱ t] fun ω => hermitianBM S What ((t : ℝ)).toNNReal ω := by
  simp only [Real.toNNReal_coe]
  exact QD.Lib.M8Stretch.measurable_hermitianBM S fun i => hW i t

/-- The input path is Hermitian. -/
lemma isHermitian_inputPath (hL : 1 ≤ ℓin) {Y : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hYH : ∀ ω s, M8.IsCorrectionTime ℓ ℓin s → (Y ω s).IsHermitian) (t : ℝ≥0) (ω : Ω) :
    (inputPath A ℓ ℓin s₀ (fun ω s => hermitianBM S What s.toNNReal ω) Y ω' t ω).IsHermitian := by
  have hH : ∀ ω u, (hermitianBM S What (u : ℝ).toNNReal ω).IsHermitian := fun ω u =>
    QD.Lib.M8Stretch.isHermitian_hermitianBM S What _ ω
  by_cases h : ω ∈ A
  · rw [inputPath_of_mem h]
    exact QD.Lib.M8Stretch.isHermitian_comparisonPath hL (hH ω) (hYH ω) t
  · rw [inputPath_of_not_mem h]
    exact (QD.Lib.M8Stretch.isHermitian_comparisonPath hL (hH ω') (hYH ω') s₀).add ((hH ω t).sub (hH ω s₀))

/-- **Definition 8.1** for the comparison at the parameter `z`. -/
theorem isOrbitalSetting_of (hstab : QD.Stability.Stmt) {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {c : Cond} {cstar : ℝ}
    (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 0 < M) {n : ℕ} (hcube : IsCubeOfSide Λ n) (hbox : IsBox Λ) (hW : IsBrownianFamily P ℱ What) {I : Set ℝ}
    {z : ℂ} (hre : z.re ∈ I) (hη0 : 0 < z.im) (hη1 : z.im ≤ 1) (hs₀ : 1 / 2 ≤ s₀) {sIn sF : ℝ≥0}
    (hsIn : (sIn : ℝ) = s₀) (hsF : s₀ < sF) (hsF1 : (sF : ℝ) ≤ 1) (hL2 : 2 ≤ ℓin) (hLℓ : ℓin ≤ ℓ)
    (hsFe : (sF : ℝ) = M8.finTime ℓ) {T : Finset ℝ≥0} (hT : ∀ u : ℝ≥0, u ∈ T ↔ M8.IsCorrectionTime ℓ ℓin u ∧ s₀ < u)
    (hA : MeasurableSet[ℱ sIn] A) (hY : ∀ s' : ℝ≥0, Measurable[ℱ s'] fun ω => Y ω (s' : ℝ))
    (hYH : ∀ ω s, M8.IsCorrectionTime ℓ ℓin s → (Y ω s).IsHermitian) :
    M4.IsOrbitalSetting P ℱ c cstar n What I (1 / 10 ^ 16) ℓin z s₀ sIn sF
      (initInput A s₀ (fun ω s => hermitianBM (walkMatrix c Λ) What s.toNNReal ω) ω')
      (fun ω => QD.Lib.BranchSel.branchSel (walkMatrix c Λ) s₀ z
        (initInput A s₀ (fun ω s => hermitianBM (walkMatrix c Λ) What s.toNNReal ω) ω' ω))
      (inputPath A ℓ ℓin s₀ (fun ω s => hermitianBM (walkMatrix c Λ) What s.toNNReal ω) Y ω') T := by
  classical
  have hL : 1 ≤ ℓin := by linarith
  have hs0 : 0 ≤ s₀ := by linarith
  have hs1 : s₀ ≤ 1 := by linarith
  have hcge : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  refine ⟨⟨hc0, hc1, hc, hdeg⟩, hcube, hW, ⟨hre, hη0.le, hη1, hs₀, hsIn.ge, by rw [hsIn]; exact hsF, hsF1,
    fun h => absurd h hη0.ne', hL2, by norm_num, le_rfl⟩, ?_, fun ω => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have e : initInput A s₀ (fun ω s => hermitianBM (walkMatrix c Λ) What s.toNNReal ω) ω' = fun ω =>
        if ω ∈ A then hermitianBM (walkMatrix c Λ) What s₀.toNNReal ω
        else hermitianBM (walkMatrix c Λ) What s₀.toNNReal ω' := by
      funext ω
      by_cases h : ω ∈ A
      · simp [initInput_of_mem h, h]
      · simp [initInput_of_not_mem h, h]
    rw [e]
    refine Measurable.ite hA ?_ measurable_const
    have := measurable_hatPath (S := walkMatrix c Λ) hW.2.2.2.1 sIn
    rwa [hsIn] at this
  · exact QD.Lib.M8Stretch.isHermitian_hermitianBM _ _ _ _
  · exact Or.inl (upper_branchSel hstab hc0 hc1 hbox hc hdeg hM
      (QD.Lib.M8Stretch.isHermitian_hermitianBM _ _ _ _) hs0 hs1 hη0)
  · intro t ht
    obtain ⟨hct, hst⟩ := (hT t).1 ht
    refine ⟨by rw [← NNReal.coe_lt_coe, hsIn]; exact hst, ?_⟩
    rw [← NNReal.coe_le_coe, hsFe]
    exact QD.Lib.M8GoodSet.le_finTime (by linarith) hLℓ hct
  · intro s hs _
    refine ⟨measurable_inputPath hL (fun u hu => (QD.Lib.M8Stretch.startTime_nonneg hL).trans
      (QD.Lib.M8Path.startTime_le_of_isCorrectionTime hL hLℓ hu)) hsIn hA
      (measurable_hatPath hW.2.2.2.1) hY hs, fun ω => isHermitian_inputPath hL hYH s ω⟩
  · intro s t hs hst _ hno ω
    have h := inputPath_sub (A := A) (ℓ := ℓ) (s₀ := s₀) (Hc := fun ω s => hermitianBM (walkMatrix c Λ) What s.toNNReal ω)
      (Y := Y) (ω' := ω') hL hst (fun u hu hsu => ?_) ω
    · simpa only [Real.toNNReal_coe] using h
    · have hu0 : 0 ≤ u := s.2.trans hsu.1.le
      refine hno u.toNNReal ((hT _).2 ⟨by rwa [Real.coe_toNNReal _ hu0], ?_⟩) ⟨?_, ?_⟩
      · rw [Real.coe_toNNReal _ hu0, ← hsIn]
        exact lt_of_le_of_lt (NNReal.coe_le_coe.2 hs) hsu.1
      · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu0]; exact hsu.1
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]; exact hsu.2

/-- Almost surely the input tends to `preInput` from the left at every time. -/
theorem ae_tendsto_preInput {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} (hW : IsBrownianFamily P ℱ What)
    (hL : 1 ≤ ℓin) (T : Finset ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ∈ T, Tendsto (fun u => inputPath A ℓ ℓin s₀ (fun ω s => hermitianBM S What s.toNNReal ω) Y ω' u ω)
      (𝓝[<] t) (𝓝 (preInput A ℓ ℓin s₀ (fun ω s => hermitianBM S What s.toNNReal ω) Y ω' t ω)) := by
  filter_upwards [ae_continuous_hermitianBM hW S] with ω hω t _
  by_cases h : ω ∈ A
  · simp only [inputPath_of_mem h, preInput_of_mem h]
    exact (tendsto_comparisonPath_left hL hω t).comp (tendsto_coe_nhdsLT t)
  · simp only [inputPath_of_not_mem h, preInput_of_not_mem h]
    exact ((continuous_const.add ((hω.comp NNReal.continuous_coe).sub continuous_const)).tendsto t).mono_left
      nhdsWithin_le_nhds

end QD.M8PersistClaim
