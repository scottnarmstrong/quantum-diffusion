module

public import QD.Statements.M7.Longprofile
public import QD.Lib.RangeOne
public import QD.Lib.M8Stretch.Stop
public import QD.Lib.M8Stretch.StopPath

/-!
# Lemma 14.3: the event of Proposition 11.6 started at `s_J`, at one upper parameter

proof of Lemma 14.3: "condition at `s_{J_i}` in Proposition 11.1. The initial error tends to zero, which
gives the improvement of the displacement errors. Proposition 11.6 gives the profile and a change of at most
`J_i^{-1/4}` in each block". The event of Proposition 11.6 contains that of Proposition 11.1, so it gives all of these.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate ENNReal NNReal

namespace QD.M9Earlier

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- What is used of the conclusions of Proposition 11.6 along the path `H` of inputs from the time `s_J` to the time one, at the
upper parameter `z = E + iη`: the solutions exist; and, for the solutions at `s_J` and at `s`, the block change, the two distances,
the displacement errors (under `Disp`) and the profile. -/
def Facts (S : Matrix Λ Λ ℝ) (Cpr q₁ J E η Cd C μ : ℝ) (𝒢 : Finpartition Λ) (Disp : ℝ → Prop)
    (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  let z : ℂ := ⟨E, η⟩
  (∀ s : ℝ≥0, timeOf J ≤ s → s ≤ 1 → ∃ g : Λ → ℂ, IsUpperSolution (H s) S s z g) ∧
  ∀ s : ℝ≥0, timeOf J ≤ s → s ≤ 1 → ∀ gJ g : Λ → ℂ,
    IsUpperSolution (H (timeOf J).toNNReal) S (timeOf J) z gJ → IsUpperSolution (H s) S s z g →
    let GJ := shiftedResolvent (H (timeOf J).toNNReal) S (timeOf J) z gJ
    let G := shiftedResolvent (H s) S s z g
    let h := heightLength (1 - s) η
    (∀ x y, matOpNorm (block (G - GJ) x y) ≤ J ^ (-(1 / 4 : ℝ))) ∧
    distFromWalk S (cellAverage 𝒢) s z (conj z) (scStieltjes z) (scStieltjes (conj z)) g (fun x => conj (g x))
        (twoRes G Gᴴ) ≤ ENNReal.ofReal (Cd * μ + C * J ^ (-0.1 : ℝ)) ∧
    distSame (1 - s) η (twoRes G G) (walkKernel S s (scStieltjes z) (scStieltjes z)) ≤
      Cd * (heightLength (1 - timeOf J) η / h) ^ 2 * μ + C * J ^ (-0.1 : ℝ) ∧
    (J ^ (40 : ℝ) ≤ h → ∀ ε, Disp ε → ∀ k : Fin 3,
      displacementError (1 - s) η k (twoRes G Gᴴ) (walkKernel S s (scStieltjes z) (scStieltjes (conj z))) ≤ ε) ∧
    (J ^ (40 : ℝ) ≤ h → ∀ x y : Λ, matOpNorm (block G x y) ≤ J ^ (25 : ℝ) * profile Cpr q₁ h x.1 y.1)

/-- **Proposition 11.6 at one upper parameter**, started at `s_J` from the path of the lattice Brownian motion: outside
probability
`exp(-J^{0.00003})`, the initial estimate at `s_J` implies `Facts`. -/
lemma event (hLp : QD.Longprofile.Stmt) {cstar A : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) (hA : A < 2)
    (hA0 : 0 ≤ A) {Cpr : ℝ} (hCpr : 1 ≤ Cpr) {Cemp : ℝ} (hC : 0 < Cemp) :
    ∃ Cd : ℝ, 0 < Cd ∧ ∃ qStar₀ : ℕ, ∀ k : ℕ, qStar₀ ≤ k → (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * k →
    ∀ kq : ℕ, (10 : ℝ) ^ (13 : ℕ) * ((k : ℝ) + 1) < kq →
    ∃ μlp : ℝ, 0 < μlp ∧ ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) → ∀ q₁ : ℕ, 1 ≤ q₁ →
    ∃ C : ℝ, 0 < C ∧ ∃ δf M₁ : ℝ → ℝ, (∀ ε, 0 < ε → 0 < δf ε) ∧
    ∃ M₀ J₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ J : ℝ, J₀ ≤ J → ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M →
    ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ 1 * J → ∀ E η : ℝ, |E| ≤ A → 0 < η →
    M6.IsInitialParams J n [⟨E, η⟩] → ∀ μ : ℝ, 0 < μ → μ ≤ μlp →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
      P {ω | M6.InitialEstimateUpper (walkMatrix c Λ) Cpr ν₀ Cemp kq J μ 𝒢 [⟨E, η⟩]
            (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω) ∧
          ¬ Facts (walkMatrix c Λ) Cpr q₁ J E η Cd C μ 𝒢 (fun ε => 0 < ε ∧ μ ≤ δf ε ∧ M₁ ε ≤ M)
            (fun u => hermitianBM (walkMatrix c Λ) W u ω)} ≤
        ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ)))) := by
  obtain ⟨Cd, hCd, qStar₀, h⟩ :=
    hLp cstar hc0 hc12 (-A) A (by linarith) (by linarith) hA Cpr hCpr 1 one_pos Cemp hC
  refine ⟨Cd, hCd, qStar₀, fun k hk hk8 kq hkq => ?_⟩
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
  refine ⟨C, hC', δf, M₁, hδf, M₀, J₀, fun M hM J hJ n hsetup Λ _ hΛ c hc hdeg 𝒢 h𝒢 E η hE hη hpar μ hμ hμ'
    Ω mΩ P ℱ W hW => ?_⟩
  have hJ1 : 1 ≤ J := le_trans one_le_two hsetup.1
  have htime : 0 ≤ timeOf J := sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  have htime1 : timeOf J ≤ 1 := sub_le_self _ (Real.rpow_nonneg (le_trans zero_le_one hJ1) _)
  have hsJr : ((timeOf J).toNNReal : ℝ) = timeOf J := Real.coe_toNNReal _ htime
  have hsFr : (((1 : ℝ≥0)) : ℝ) = M7.finalTime n η := by
    rw [M7.finalTime, ite_eq_right hη.ne', NNReal.coe_one]
  have hsJ1 : (timeOf J).toNNReal ≤ 1 := Real.toNNReal_le_one.2 htime1
  have hBI : IsBrownianInterval ℱ (walkMatrix c Λ) W (fun u ω => hermitianBM (walkMatrix c Λ) W u ω) (timeOf J).toNNReal 1 := by
    have hm : ∀ i, Measurable[ℱ (timeOf J).toNNReal] (W i (timeOf J).toNNReal) := fun i => hW.2.2.2.1 i _
    have hmeas := QD.Lib.M8Stretch.measurable_hermitianBM (Λ := Λ) (walkMatrix c Λ) hm
    refine ⟨hmeas, fun ω => QD.Lib.M8Stretch.isHermitian_hermitianBM (walkMatrix c Λ) W _ ω, fun u _ _ ω => ?_⟩
    simp only [hermitianBM, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib, add_sub_cancel]
  have hrange : ∀ ω, IsRangeOne (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω) := fun ω =>
    QD.Lib.RangeOne.isRangeOne_sum_direction _ _
  have hmain := h M hM J hJ n hsetup Λ hΛ c hc hdeg 𝒢 h𝒢 η [⟨E, η⟩]
    (Or.inr ⟨hη, hpar, fun z hz => by rw [List.mem_singleton.1 hz]⟩) (fun z hz => by
      rw [List.mem_singleton.1 hz]
      exact abs_le.1 hE) μ hμ hμ' Ω mΩ P ℱ W hW _ _ hsJr hsFr (fun u ω => hermitianBM (walkMatrix c Λ) W u ω) hBI hrange
    _ le_rfl hsJ1
  dsimp only at hmain
  have hmain' := hmain Set.univ MeasurableSet.univ
  have : IsProbabilityMeasure P := hW.1
  rw [measure_univ, mul_one, Set.univ_inter] at hmain'
  refine le_trans (measure_mono ?_) hmain'
  intro ω hω
  obtain ⟨hinit, hnot⟩ := hω
  refine ⟨?_, fun hGood => hnot ?_⟩
  · rw [ite_eq_right hη.ne']
    exact hinit
  obtain ⟨⟨hex, -, -, hcl⟩, -, hfar⟩ := hGood
  have hz : (⟨E, η⟩ : ℂ) ∈ [(⟨E, η⟩ : ℂ)] := List.mem_singleton_self _
  have him : 0 < (⟨E, η⟩ : ℂ).im := hη
  have hBr : ∀ (u : ℝ≥0) (g' : Λ → ℂ), IsUpperSolution (hermitianBM (walkMatrix c Λ) W u ω) (walkMatrix c Λ) u ⟨E, η⟩ g' →
      ∀ z ∈ [(⟨E, η⟩ : ℂ)], M4.IsStabilityBranch (hermitianBM (walkMatrix c Λ) W u ω) (walkMatrix c Λ) u z ((fun _ => g') z) := by
    intro u g' hg z hz
    rw [List.mem_singleton.1 hz]
    exact Or.inl hg
  have hmem : ∀ s : ℝ≥0, timeOf J ≤ s → (timeOf J).toNNReal ≤ s := fun s hs => Real.toNNReal_le_iff_le_coe.2 hs
  refine ⟨fun s hs hs1 => ?_, fun s hs hs1 gJ g hgJ hg => ?_⟩
  · obtain ⟨g, hg⟩ := hex s (hmem s hs) hs1 _ hz
    rcases hg with hg | ⟨h0, -⟩
    · exact ⟨g, hg⟩
    · exact absurd h0 hη.ne'
  dsimp only
  have hgJ' : IsUpperSolution (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω) (walkMatrix c Λ) (timeOf J).toNNReal ⟨E, η⟩ gJ := by
    rwa [hsJr]
  have hbrJ := hBr _ gJ hgJ'
  have hbr := hBr s g hg
  have key := hcl s (hmem s hs) hs1 (fun _ => gJ) (fun _ => g) (fun _ => gJ) hbrJ hbr hbrJ
  obtain ⟨hdist, -, -, -, hdisp, -, -⟩ := key
  have hd := hdist _ hz _ hz
  have hfar' := hfar (timeOf J).toNNReal s le_rfl (hmem s hs) hs1 (fun _ => gJ) (fun _ => g) hbrJ hbr _ hz
  simp only [ite_eq_left him, hsJr] at hd hfar'
  refine ⟨fun x y => (hfar' x y).2.1, hd.1, hd.2, fun h40 ε hε k => ?_, fun h40 x y => (hfar' x y).2.2 h40⟩
  have hk := hdisp ε hε.1 hε.2.1 hε.2.2 h40 _ hz k
  simp only [ite_eq_left him] at hk
  exact hk

end QD.M9Earlier
