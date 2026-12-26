module

public import QD.Defs.M9.Smoothing
public import QD.Statements.M7.Longprofile
public import QD.Lib.RangeOne
public import QD.Lib.M8Stretch.Stop
public import QD.Lib.M8Stretch.StopPath

/-!
# The event of Proposition 11.6 in the form used by Lemma 14.21

Started at `J_-`, the path norm, the block changes, the far blocks, the displacement errors and
the continuation error at the time `s_{J_0}`. The event of Proposition 11.6 contains that of Proposition 11.1.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate ENNReal NNReal

namespace QD.Lib.M9BaseCore

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The conclusions of Proposition 11.6 between the inputs `Hm` at the time `s_{J_-}` and `H` at the time `s_J`, at the real
energy
`E`, for the positive branches. -/
def Moved (S : Matrix Λ Λ ℝ) (Cpr q₁ ν₀ J Jm C E : ℝ) (Disp : ℝ → Prop) (Hm H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Prop :=
  ∀ gm g : Λ → ℂ, IsPositiveBranch Hm S (timeOf Jm) E gm → IsPositiveBranch H S (timeOf J) E g →
    let Gm := shiftedResolvent Hm S (timeOf Jm) (E : ℂ) gm
    let G := shiftedResolvent H S (timeOf J) (E : ℂ) g
    matOpNorm H ≤ (Jm ^ ν₀) ^ 2 ∧
    (∀ y z, matOpNorm (block (G - Gm) y z) ≤ Jm ^ (-(1 / 4 : ℝ)) ∧
      matOpNorm (block G y z) ≤ Jm ^ (25 : ℝ) * profile Cpr q₁ J y.1 z.1) ∧
    (∀ ε, Disp ε → ∀ i : Fin 3, displacementError (tauOf J) 0 i (twoRes G Gᴴ)
      (walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤ ε) ∧
    matOpNorm (transfer S (tauOf J) (twoRes G Gᴴ) - continuedTransfer S Jm J (twoRes Gm Gmᴴ)) ≤ C * Jm ^ (-0.1 : ℝ)

/-- `Moved` for fewer displacement tolerances. -/
lemma Moved.mono {S : Matrix Λ Λ ℝ} {Cpr q₁ ν₀ J Jm C E : ℝ} {Disp Disp' : ℝ → Prop}
    {Hm H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hD : ∀ ε, Disp' ε → Disp ε) (h : Moved S Cpr q₁ ν₀ J Jm C E Disp Hm H) :
    Moved S Cpr q₁ ν₀ J Jm C E Disp' Hm H := by
  intro gm g hgm hg
  obtain ⟨h1, h2, h3, h4⟩ := h gm g hgm hg
  exact ⟨h1, h2, fun ε hε => h3 ε (hD ε hε), h4⟩

/-- Proposition 11.6 started at `J_-`, outside probability `exp(-J_-^{0.00003})`. -/
lemma transport (hLp : QD.Longprofile.Stmt) {cstar A : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) (hA : A < 2)
    (hA0 : 0 ≤ A) {Cpr : ℝ} (hCpr : 1 ≤ Cpr) {Cemp : ℝ} (hC : 0 < Cemp) :
    ∃ qStar₀ : ℕ, ∀ k : ℕ, qStar₀ ≤ k → (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * k →
    ∀ kq : ℕ, (10 : ℝ) ^ (13 : ℕ) * ((k : ℝ) + 1) < kq →
    ∃ μlp : ℝ, 0 < μlp ∧ ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) → ∀ q₁ : ℕ, 1 ≤ q₁ →
    ∃ C : ℝ, 0 < C ∧ ∃ δf M₁ : ℝ → ℝ, (∀ ε, 0 < ε → 0 < δf ε) ∧
    ∃ M₀ J₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ Jm : ℝ, J₀ ≤ Jm → ∀ J : ℝ, 1 ≤ Jm → Jm ≤ J → Jm ^ (40 : ℝ) ≤ J →
    ∀ n : ℕ, M6.IsInitialSetup ν₀ Jm n M → J ≤ n →
    ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ 4 * Jm → ∀ E : ℝ, |E| ≤ A → ∀ μ : ℝ, 0 < μ → μ ≤ μlp →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
      P {ω | M6.InitialEstimateReal (walkMatrix c Λ) Cpr ν₀ Cemp kq Jm μ 𝒢 E
            (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω) ∧
          ¬ Moved (walkMatrix c Λ) Cpr q₁ ν₀ J Jm C E (fun ε => 0 < ε ∧ μ ≤ δf ε ∧ M₁ ε ≤ M)
            (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω)
            (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω)} ≤
        ENNReal.ofReal (Real.exp (-(Jm ^ (0.00003 : ℝ)))) := by
  obtain ⟨Cdist, -, qStar₀, h⟩ :=
    hLp cstar hc0 hc12 (-A) A (by linarith) (by linarith) hA Cpr hCpr 4 (by norm_num) Cemp hC
  refine ⟨qStar₀, fun k hk hk8 kq hkq => ?_⟩
  obtain ⟨Cd₀, h⟩ := h k hk hk8
  obtain ⟨μlp, hμlp, -, Cfam₀, h⟩ := h (max Cd₀ 100) (le_max_left _ _) (le_max_right _ _) kq hkq
  refine ⟨μlp, hμlp, fun ν₀ hν hν' q₁ hq₁ => ?_⟩
  set q := max k (q₁ + 2) with hq
  set Cfam := max (max Cd₀ 100) (Cfam₀ q) with hCfam
  have hfur : ∀ F ∈ [(q, Cfam)], k ≤ F.1 ∧ max Cd₀ 100 ≤ F.2 ∧ Cfam₀ F.1 ≤ F.2 := by
    intro F hF
    rw [List.mem_singleton] at hF
    subst hF
    exact ⟨le_max_left _ _, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C, hC', δf, M₁, hδf, h⟩ := h [(q, Cfam)] hfur ν₀ hν hν'
  have hq2 : q₁ + 2 ≤ 2 * q := by
    have := le_max_right k (q₁ + 2)
    omega
  obtain ⟨M₀, J₀, h⟩ := h q₁ hq₁ q Cfam (List.mem_singleton_self _) hq2
  refine ⟨C, hC', δf, M₁, hδf, M₀, J₀, fun M hM Jm hJm J hJm1 hJmJ hJm40 n hsetup hJn Λ _ hΛ c hc hdeg 𝒢 h𝒢 E hE μ hμ
    hμ' Ω mΩ P ℱ W hW => ?_⟩
  have hJ1 : 1 ≤ J := hJm1.trans hJmJ
  have hJ0 : 0 < J := by linarith
  have hJm0 : 0 < Jm := by linarith
  have hn1 : (1 : ℝ) ≤ n := hJ1.trans hJn
  have htime : ∀ y : ℝ, 1 ≤ y → 0 ≤ timeOf y := fun y hy =>
    sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hy (by norm_num))
  have hsJr : ((timeOf Jm).toNNReal : ℝ) = timeOf Jm := Real.coe_toNNReal _ (htime _ hJm1)
  have hsr : ((timeOf J).toNNReal : ℝ) = timeOf J := Real.coe_toNNReal _ (htime _ hJ1)
  have hsJs : (timeOf Jm).toNNReal ≤ (timeOf J).toNNReal := by
    rw [← NNReal.coe_le_coe, hsJr, hsr, timeOf, timeOf]
    have := Real.rpow_le_rpow_of_nonpos hJm0 hJmJ (show (-2 : ℝ) ≤ 0 by norm_num)
    linarith
  have hsFr : ((M7.finalTime n 0).toNNReal : ℝ) = M7.finalTime n 0 := by
    refine Real.coe_toNNReal _ ?_
    rw [M7.finalTime, ite_eq_left rfl]
    exact sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num))
  have hssF : (timeOf J).toNNReal ≤ (M7.finalTime n 0).toNNReal := by
    rw [← NNReal.coe_le_coe, hsr, hsFr, M7.finalTime, ite_eq_left rfl, timeOf]
    have := Real.rpow_le_rpow_of_nonpos hJ0 hJn (show (-2 : ℝ) ≤ 0 by norm_num)
    linarith
  have hBI : IsBrownianInterval ℱ (walkMatrix c Λ) W (fun u ω => hermitianBM (walkMatrix c Λ) W u ω)
      (timeOf Jm).toNNReal (M7.finalTime n 0).toNNReal := by
    refine ⟨?_, fun ω => QD.Lib.M8Stretch.isHermitian_hermitianBM _ W _ ω, fun u _ _ ω => ?_⟩
    · exact QD.Lib.M8Stretch.measurable_hermitianBM _ fun i => hW.2.2.2.1 i _
    · simp only [hermitianBM, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
      abel
  have hrange : ∀ ω, IsRangeOne (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω) := fun ω =>
    QD.Lib.RangeOne.isRangeOne_sum_direction _ _
  have hmain := h M hM Jm hJm n hsetup Λ hΛ c hc hdeg 𝒢 h𝒢 0 [(E : ℂ)] (Or.inl ⟨rfl, E, rfl⟩) (fun z hz => by
      rw [List.mem_singleton] at hz
      rw [hz, Complex.ofReal_re]
      exact abs_le.1 hE) μ hμ hμ' Ω mΩ P ℱ W hW _ _ hsJr hsFr
    (fun u ω => hermitianBM (walkMatrix c Λ) W u ω) hBI hrange _ le_rfl (hsJs.trans hssF)
  dsimp only at hmain
  have hmain' := hmain Set.univ MeasurableSet.univ
  have : IsProbabilityMeasure P := hW.1
  rw [measure_univ, mul_one, Set.univ_inter] at hmain'
  refine (measure_mono fun ω hω => ?_).trans hmain'
  obtain ⟨hinit, hnot⟩ := hω
  refine ⟨?_, fun hGood => hnot ?_⟩
  · rw [ite_eq_left rfl]
    exact ⟨E, rfl, hinit⟩
  intro gm g hbrm hbr
  dsimp only
  obtain ⟨⟨-, hpath, -, hcl⟩, -, hfar⟩ := hGood
  have hBr : ∀ (u : ℝ≥0) (g' : Λ → ℂ), IsPositiveBranch (hermitianBM (walkMatrix c Λ) W u ω) (walkMatrix c Λ) u E g' →
      ∀ z ∈ [(E : ℂ)], M4.IsStabilityBranch (hermitianBM (walkMatrix c Λ) W u ω) (walkMatrix c Λ) u z
        ((fun _ => g') z) := by
    intro u g' hg z hz
    rw [List.mem_singleton] at hz
    subst hz
    exact Or.inr ⟨Complex.ofReal_im E, by rwa [Complex.ofReal_re]⟩
  have hbr' : IsPositiveBranch (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω) (walkMatrix c Λ)
      (timeOf J).toNNReal E g := by rwa [hsr]
  have hbrm' : IsPositiveBranch (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω) (walkMatrix c Λ)
      (timeOf Jm).toNNReal E gm := by rwa [hsJr]
  have hE1 : (E : ℂ) ∈ [(E : ℂ)] := List.mem_singleton_self _
  have hhgt : ∀ (y : ℝ), 0 < y → heightLength (1 - timeOf y) 0 = y := by
    intro y hy
    rw [heightLength, timeOf, sub_sub_cancel, add_zero, ← Real.rpow_mul hy.le]
    norm_num
  have hpathn := (hpath _ hsJs hssF).1
  have hfar' := hfar _ _ le_rfl hsJs hssF (fun _ => gm) (fun _ => g) (hBr _ gm hbrm') (hBr _ g hbr') E hE1
  have hcl' := hcl _ hsJs hssF (fun _ => gm) (fun _ => g) (fun _ => gm) (hBr _ gm hbrm') (hBr _ g hbr')
    (hBr _ gm hbrm')
  obtain ⟨-, -, -, -, hdisp, -, hcont⟩ := hcl'
  obtain ⟨-, -, -, -, hreal⟩ := hcont hsJs E hE1 E hE1
  obtain ⟨-, -, herr⟩ := hreal rfl
  have hmsc : (if 0 < (E : ℂ).im then scStieltjes E else mscBoundary (E : ℂ).re) = mscBoundary E := by
    rw [Complex.ofReal_im, ite_eq_right (lt_irrefl _), Complex.ofReal_re]
  have hmscl : (if 0 < (E : ℂ).im then scStieltjes (conj (E : ℂ)) else conj (mscBoundary (E : ℂ).re)) =
      conj (mscBoundary E) := by
    rw [Complex.ofReal_im, ite_eq_right (lt_irrefl _), Complex.ofReal_re]
  have hsτ : 1 - timeOf J = tauOf J := sub_sub_cancel 1 _
  have hJ40 : Jm ^ (40 : ℝ) ≤ heightLength (1 - ((timeOf J).toNNReal : ℝ)) 0 := by
    rw [hsr, hhgt J hJ0]
    exact hJm40
  refine ⟨hpathn, fun y z => ?_, fun ε hε i => ?_, ?_⟩
  · have h5 := hfar' y z
    have h6 := h5.2.2 hJ40
    have h7 := h5.2.1
    rw [hsr, hsJr] at h7
    rw [hsr, hhgt J hJ0] at h6
    exact ⟨h7, h6⟩
  · have h5 := hdisp ε hε.1 hε.2.1 hε.2.2 hJ40 E hE1 i
    rw [hmsc, hmscl, hsr, hsτ] at h5
    exact h5
  · have h5 := (le_add_self.trans le_add_self).trans herr
    have hC0 : 0 ≤ C * Jm ^ (-0.1 : ℝ) := mul_nonneg hC'.le (Real.rpow_nonneg hJm0.le _)
    rw [hsJr, hsr, hhgt Jm hJm0, hsτ, ENNReal.ofReal_le_ofReal_iff hC0] at h5
    exact h5

end QD.Lib.M9BaseCore
