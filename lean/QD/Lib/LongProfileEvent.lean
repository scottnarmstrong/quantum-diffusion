module

public import QD.Statements.M7.Longprofile
public import QD.Lib.LongRun
public import QD.Lib.InitialParams
public import QD.Lib.RangeOne

/-!
# Library: the profile of the blocks at a long length, at time one, from the initial estimate on any grid

Proposition 11.6 applied to the Brownian path from zero (proof of Lemma 15.5,
proof of Lemma 20.3): at one upper parameter `E + iη` whose length `η^{-1/2}` is at least `J^{40}`, outside an event of
probability
`exp(-J^{0.00003})`, the initial estimate at `s_J` on a grid of cell diameter at most `J` bounds every block of the resolvent
`(H_1^Λ - E - iη)^{-1}` by `J^{25} p_h(x, y)`. Proposition 11.6 is a hypothesis.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator NNReal ENNReal

namespace QD.Lib.LongProfileEvent

/-- **The long-length profile of the resolvent at time one**, on the event of the initial estimate at length `J`. -/
theorem profile_event (hLP : QD.Longprofile.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a)
    (hab : a ≤ b) (hb : b < 2) {Cpr : ℝ} (hCpr : 1 ≤ Cpr) {Cemp : ℝ} (hCemp : 0 < Cemp) :
    ∃ qMin : ℕ, ∀ qs : ℕ, qMin ≤ qs → ∀ q : ℕ, (10 : ℝ) ^ (13 : ℕ) * ((qs : ℝ) + 1) < q →
    ∃ μ : ℝ, 0 < μ ∧ ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
    ∃ M₀ J₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ J : ℝ, J₀ ≤ J → ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M →
    ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ J → ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η →
    (n : ℝ) ^ (-2 : ℝ) ≤ η → η ≤ J ^ (-10 : ℝ) → J ^ (40 : ℝ) ≤ heightLength 0 η →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
      P {ω | M6.InitialEstimateUpper (walkMatrix c Λ) Cpr ν₀ Cemp q J μ 𝒢 [⟨E, η⟩]
            (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω) ∧
          ¬ ∀ x y : Λ, matOpNorm (block (hermitianBM (walkMatrix c Λ) W 1 ω - (⟨E, η⟩ : ℂ) • 1)⁻¹ x y) ≤
              J ^ (25 : ℝ) * profile Cpr q (heightLength 0 η) x.1 y.1} ≤
        ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ)))) := by
  obtain ⟨Cdist, -, qStar₀, h1⟩ := hLP cstar hc0 hc1 a b ha hab hb Cpr hCpr 1 one_pos Cemp hCemp
  refine ⟨max qStar₀ (10 ^ 15), fun qs hqs q hq => ?_⟩
  have hbig : (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qs := by
    have h : ((10 ^ 15 : ℕ) : ℝ) ≤ qs := Nat.cast_le.2 ((le_max_right _ _).trans hqs)
    push_cast at h
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    norm_num
  have hqsq : qs < q := by
    have h : (qs : ℝ) < q := by
      refine lt_trans ?_ hq
      have h0 : (0 : ℝ) ≤ qs := Nat.cast_nonneg _
      linarith only [h0]
    exact_mod_cast h
  have hq2 : 2 ≤ q := by
    have h : 10 ^ 15 ≤ qs := (le_max_right _ _).trans hqs
    omega
  obtain ⟨Cd₀, h2⟩ := h1 qs ((le_max_left _ _).trans hqs) hbig
  obtain ⟨μ, hμ, -, Cfam₀, h3⟩ := h2 (max Cd₀ 100) (le_max_left _ _) (le_max_right _ _) q hq
  refine ⟨μ, hμ, fun ν₀ hν hν' => ?_⟩
  have hfur : ∀ F ∈ [(q, max (max Cd₀ 100) (Cfam₀ q))], qs ≤ F.1 ∧ max Cd₀ 100 ≤ F.2 ∧ Cfam₀ F.1 ≤ F.2 := by
    intro F hF
    rw [List.mem_singleton.1 hF]
    exact ⟨hqsq.le, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C, -, δ, M₁, -, h4⟩ := h3 _ hfur ν₀ hν hν'
  obtain ⟨M₀, J₀, h5⟩ := h4 q (by omega) q _ (List.mem_singleton_self _) (by omega)
  refine ⟨M₀, max J₀ 1, fun M hM J hJ n hn Λ _ hΛ c hcl hcd 𝒢 h𝒢 E η hE hη hηn hηJ h40 Ω mΩ P ℱ W hW => ?_⟩
  have hJ1 : 1 ≤ J := (le_max_right _ _).trans hJ
  have htime : 0 ≤ timeOf J := sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  have htime1 : timeOf J ≤ 1 := sub_le_self _ (Real.rpow_nonneg (zero_le_one.trans hJ1) _)
  obtain ⟨s₀, hs₀⟩ : ∃ s : ℝ≥0, s = (timeOf J).toNNReal := ⟨_, rfl⟩
  rw [← hs₀]
  have hs₀r : (s₀ : ℝ) = timeOf J := hs₀ ▸ Real.coe_toNNReal _ htime
  have hs₀1 : s₀ ≤ 1 := hs₀ ▸ Real.toNNReal_le_one.2 htime1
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
  refine ⟨?_, fun hGood => hnot fun x y => ?_⟩
  · dsimp only [Set.mem_ofPred_eq]
    rw [ite_eq_right hη.ne']
    exact hinit
  obtain ⟨⟨hex, -⟩, -, hblock⟩ := hGood
  have hz : (⟨E, η⟩ : ℂ) ∈ [(⟨E, η⟩ : ℂ)] := List.mem_singleton_self _
  obtain ⟨g₀, hg₀⟩ := hex s₀ le_rfl hs₀1 _ hz
  obtain ⟨g, hg⟩ := hex 1 hs₀1 le_rfl _ hz
  have hfar := (hblock s₀ 1 le_rfl hs₀1 le_rfl (fun _ => g₀) (fun _ => g)
    (fun w hw => by rw [List.mem_singleton.1 hw]; exact hg₀)
    (fun w hw => by rw [List.mem_singleton.1 hw]; exact hg) _ hz x y).2.2
  simp only [NNReal.coe_one, sub_self] at hfar
  have hG : shiftedResolvent (hermitianBM (walkMatrix c Λ) W 1 ω) (walkMatrix c Λ) 1 ⟨E, η⟩ g =
      (hermitianBM (walkMatrix c Λ) W 1 ω - (⟨E, η⟩ : ℂ) • 1)⁻¹ := by
    rw [shiftedResolvent, shiftedArg]
    simp
  rw [hG] at hfar
  exact hfar h40

end QD.Lib.LongProfileEvent
