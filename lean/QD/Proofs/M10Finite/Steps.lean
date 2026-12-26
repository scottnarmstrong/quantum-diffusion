module

public import QD.Statements.M7.Paramchange
public import QD.Statements.M7.Propagation
public import QD.Lib.InitialParams
public import QD.Lib.LongRun
public import QD.Lib.RangeOne

/-!
# Lemma 15.4: the change of the parameter at `s_J` and the continuation to time one

proof of Lemma 15.4: "Proposition 12.1 with `h_* = J`" compares the solutions at `E` and at `z` at the
time `s_J`; "Proposition 11.1 therefore applies on the initial event".
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate ENNReal NNReal

namespace QD.M10Finite

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The comparison at `s_J`** (proof of Lemma 15.4), by Proposition 12.1 with `h_* = J` from the real energy `E` to `z`: once the
crude
bounds and the end-norm bound hold strictly at `E`, the resolvents at `E` and at `z` differ by at most `J^{-7}` in each block. -/
lemma compare_near (hPc : QD.Paramchange.Stmt) : ∃ h₀ : ℝ, ∀ J : ℝ, h₀ ≤ J → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ], IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (M : ℕ), 0 < M → ∀ (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H.IsHermitian →
    ∀ (E : ℝ) (z : ℂ), 0 < z.im → z.im ≤ J ^ (-10 : ℝ) → ‖z - (E : ℂ)‖ ≤ 2 * J ^ (-10 : ℝ) → ∀ g gz : Λ → ℂ,
    IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g →
    IsUpperSolution H (walkMatrix c Λ) (timeOf J) z gz →
    let G := shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g
    IsUnit (1 - ((tauOf J : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix c Λ))) →
    (∀ x y, matOpNorm (block G x y) < J ^ (0.001 : ℝ)) →
    (∀ x, matOpNorm (matImPart (block G x x))⁻¹ < J ^ (0.001 : ℝ)) →
    normInfInf (1 - ((tauOf J : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix c Λ)))⁻¹ < J ^ (0.001 : ℝ) →
    ∀ x y, matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z gz - G) x y) ≤ J ^ (-7 : ℝ) := by
  obtain ⟨h₀, h⟩ := hPc 2 two_pos
  refine ⟨max h₀ 0, ?_⟩
  intro J hJ cstar hc0 hc12 n Λ _ hΛ c hc hdeg M hM H hH E z hz hzJ hzE g gz hg hgz G hU hb hi ht x y
  have hJ0 : 0 ≤ J := (le_max_right _ _).trans hJ
  have hr : 0 ≤ J ^ (-10 : ℝ) := Real.rpow_nonneg hJ0 _
  have hz1 : z.im ≤ 2 * J ^ (-10 : ℝ) := hzJ.trans (le_mul_of_one_le_left hr one_le_two)
  have hE0 : 0 ≤ (E : ℂ).im := (Complex.ofReal_im E).ge
  have hE1 : (E : ℂ).im ≤ 2 * J ^ (-10 : ℝ) := by
    rw [Complex.ofReal_im]
    exact mul_nonneg zero_le_two hr
  have hbr : M4.IsStabilityBranch H (walkMatrix c Λ) (timeOf J) (E : ℂ) g :=
    Or.inr ⟨Complex.ofReal_im E, by rwa [Complex.ofReal_re]⟩
  have hbrz : M4.IsStabilityBranch H (walkMatrix c Λ) (timeOf J) z gz := Or.inl hgz
  have hs : 1 - timeOf J = tauOf J := by rw [timeOf, tauOf, sub_sub_cancel]
  have ht' : normInfInf (traceSolve (walkMatrix c Λ) (timeOf J) G) < J ^ (0.001 : ℝ) := by
    rw [traceSolve, hs]
    exact ht
  have hpos : (E : ℂ).im = 0 := Complex.ofReal_im E
  have key := h J ((le_max_left _ _).trans hJ) cstar hc0 hc12 n Λ hΛ c hc hdeg M hM H hH (E : ℂ) (E : ℂ) z z g g
    hE0 hE1 hE0 hE1 hz.le hz1 hz.le hz1 hzE hzE hbr hbr
    ⟨hU, fun _ => ⟨hb, hi, ht'⟩, fun h0 => absurd hpos h0.ne'⟩
    ⟨hU, fun _ => ⟨hb, hi, ht'⟩, fun h0 => absurd hpos h0.ne'⟩
  exact le_trans (le_add_of_nonneg_left (norm_nonneg _)) ((key.2.2 gz gz hbrz hbrz).1 x x y)

/-- What is used of Proposition 11.1 along the path `H` of inputs from the time `s_J` to the time one, at the upper parameter `z`:
the
upper solutions exist, and each block of the resolvent changes from `s_J` by at most `J^{-1/4}`. -/
def Continues (S : Matrix Λ Λ ℝ) (J : ℝ) (z : ℂ) (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ s : ℝ≥0, (timeOf J).toNNReal ≤ s → s ≤ 1 →
    (∃ g : Λ → ℂ, IsUpperSolution (H s) S s z g) ∧
    ∀ gJ g : Λ → ℂ, IsUpperSolution (H (timeOf J).toNNReal) S (timeOf J) z gJ → IsUpperSolution (H s) S s z g →
      ∀ x y, matOpNorm (block (shiftedResolvent (H s) S s z g -
        shiftedResolvent (H (timeOf J).toNNReal) S (timeOf J) z gJ) x y) ≤ J ^ (-(1 / 4 : ℝ))

/-- **Proposition 11.1 at one upper parameter** (proof of Lemma 15.4), started at `s_J` from the path of the lattice Brownian
motion:
outside probability `exp(-J^{0.00003})`, the initial estimate at `s_J` implies `Continues`. -/
lemma continuation_event (hP : QD.Propagation.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) (ha : -2 < a)
    (hab : a ≤ b) (hb : b < 2) {Cpr : ℝ} (hCpr : 1 ≤ Cpr) {Cemp : ℝ} (hC : 0 < Cemp) :
    ∃ qStar₀ : ℕ, ∀ k : ℕ, qStar₀ ≤ k → (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * k →
    ∀ kq : ℕ, (10 : ℝ) ^ (13 : ℕ) * ((k : ℝ) + 1) < kq →
    ∃ μ : ℝ, 0 < μ ∧ ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
    ∃ M₀ J₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ J : ℝ, J₀ ≤ J → ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M →
    ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ 1 * J → ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η →
    (n : ℝ) ^ (-2 : ℝ) ≤ η → η ≤ J ^ (-10 : ℝ) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
      P {ω | M6.InitialEstimateUpper (walkMatrix c Λ) Cpr ν₀ Cemp kq J μ 𝒢 [⟨E, η⟩]
            (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω) ∧
          ¬ Continues (walkMatrix c Λ) J ⟨E, η⟩ (fun u => hermitianBM (walkMatrix c Λ) W u ω)} ≤
        ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ)))) := by
  obtain ⟨Cdist, -, qStar₀, h⟩ := hP cstar hc0 hc12 a b ha hab hb Cpr hCpr 1 one_pos Cemp hC
  refine ⟨qStar₀, fun k hk hk8 kq hkq => ?_⟩
  obtain ⟨Cd₀, h⟩ := h k hk hk8
  obtain ⟨μ, hμ, -, Cfam₀, h⟩ := h (max Cd₀ 100) (le_max_left _ _) (le_max_right _ _) kq hkq
  refine ⟨μ, hμ, fun ν₀ hν hν' => ?_⟩
  obtain ⟨C, -, δf, M₁, -, M₀, J₀, h⟩ := h [] (fun F hF => absurd hF List.not_mem_nil) ν₀ hν hν'
  refine ⟨M₀, max J₀ 1, fun M hM J hJ n hsetup Λ _ hΛ c hc hdeg 𝒢 h𝒢 E η hE hη hηn hηJ Ω mΩ P ℱ W hW => ?_⟩
  have hJ1 : 1 ≤ J := (le_max_right _ _).trans hJ
  have htime : 0 ≤ timeOf J := sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  have htime1 : timeOf J ≤ 1 := sub_le_self _ (Real.rpow_nonneg (zero_le_one.trans hJ1) _)
  have hsJr : ((timeOf J).toNNReal : ℝ) = timeOf J := Real.coe_toNNReal _ htime
  have hsFr : (((1 : ℝ≥0)) : ℝ) = M7.finalTime n η := by
    rw [M7.finalTime, ite_eq_right hη.ne', NNReal.coe_one]
  have hsJ1 : (timeOf J).toNNReal ≤ 1 := Real.toNNReal_le_one.2 htime1
  have hrange : ∀ ω, IsRangeOne (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω) := fun ω =>
    QD.Lib.RangeOne.isRangeOne_sum_direction _ _
  have hmain := h M hM J ((le_max_left _ _).trans hJ) n hsetup Λ hΛ c hc hdeg 𝒢 h𝒢 η [⟨E, η⟩]
    (Or.inr ⟨hη, QD.Lib.InitialParams.isInitialParams_singleton hJ1 hη.le hηn hηJ,
      fun z hz => by rw [List.mem_singleton.1 hz]⟩)
    (fun z hz => by
      rw [List.mem_singleton.1 hz]
      exact hE) μ hμ le_rfl Ω mΩ P ℱ W hW _ _ hsJr hsFr (fun u ω => hermitianBM (walkMatrix c Λ) W u ω)
    (QD.Lib.LongRun.isBrownianInterval_hermitianBM hW _ _ _) hrange _ le_rfl hsJ1
  dsimp only at hmain
  have hmain' := hmain Set.univ MeasurableSet.univ
  have : IsProbabilityMeasure P := hW.1
  rw [measure_univ, mul_one, Set.univ_inter] at hmain'
  refine le_trans (measure_mono ?_) hmain'
  rintro ω ⟨hinit, hnot⟩
  refine ⟨?_, fun hGood => hnot ?_⟩
  · rw [ite_eq_right hη.ne']
    exact hinit
  obtain ⟨hex, -, hchange, -⟩ := hGood
  have hz : (⟨E, η⟩ : ℂ) ∈ [(⟨E, η⟩ : ℂ)] := List.mem_singleton_self _
  have hBr : ∀ (u : ℝ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ),
      IsUpperSolution A (walkMatrix c Λ) u ⟨E, η⟩ g →
      ∀ w ∈ [(⟨E, η⟩ : ℂ)], M4.IsStabilityBranch A (walkMatrix c Λ) u w ((fun _ => g) w) := by
    intro u A g hg w hw
    rw [List.mem_singleton.1 hw]
    exact Or.inl hg
  intro s hs hs1
  refine ⟨?_, fun gJ g hgJ hg x y => ?_⟩
  · obtain ⟨g, hg⟩ := hex s hs hs1 _ hz
    rcases hg with hg | ⟨h0, -⟩
    · exact ⟨g, hg⟩
    · exact absurd h0 hη.ne'
  have hgJ' : IsUpperSolution (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω) (walkMatrix c Λ)
      (timeOf J).toNNReal ⟨E, η⟩ gJ := by
    rwa [hsJr]
  have key := (hchange (timeOf J).toNNReal s le_rfl hs hs1 (fun _ => gJ) (fun _ => g) (hBr _ _ gJ hgJ')
    (hBr _ _ g hg) _ hz x y).2
  simp only [hsJr] at key
  exact key

end QD.M10Finite
