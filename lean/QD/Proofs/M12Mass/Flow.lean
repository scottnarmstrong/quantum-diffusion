module

public import QD.Proofs.M12Mass.Inputs
public import QD.Lib.RangeOne
public import QD.Lib.M6Path

/-!
# Lemma 17.5: the flow from the time `s_J` to time one

Proposition 11.6 at the upper parameter `E + iη_J` on the interval `[s_J, 1]` changes each
diagonal block of the resolvent by at most `J^{-1/4}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate NNReal ENNReal

namespace QD.M12Mass

variable {M : ℕ}

/-- **The flow to time one** (Proposition 11.6). -/
lemma flow_event (hLP : QD.Longprofile.Stmt) {lo hi cstar Cpr Cemp : ℝ} (hlo : -2 < lo) (hle : lo ≤ hi) (hhi : hi < 2)
    (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) (hCpr : 1 ≤ Cpr) (hCemp : 0 < Cemp) :
    ∃ qs : ℕ, ∀ k : ℕ, qs ≤ k → (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * k →
    ∀ q₀ : ℕ, (10 : ℝ) ^ (13 : ℕ) * ((k : ℝ) + 1) < q₀ → ∃ μ₀ : ℝ, 0 < μ₀ ∧
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) → ∃ M₀ J₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ J : ℝ, J₀ ≤ J →
    ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M → ∀ (Λ : Finset Site) [Nonempty Λ], IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, IsGridOfLevel (ellOf J) Λ 𝒢 → ∀ E ∈ Set.Icc lo hi, ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    let S := walkMatrix c Λ
    ∃ bad : Set Ω, P bad ≤ ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ)))) ∧ ∀ ω ∉ bad,
      let H := hermitianBM S W (timeOf J).toNNReal ω
      M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ 𝒢 [par12 E J] H →
      ∀ g1 : Λ → ℂ, IsUpperSolution H S (timeOf J) (par12 E J) g1 → ∀ (x : Λ) (o : Fin M),
        ‖shiftedResolvent H S (timeOf J) (par12 E J) g1 (x, o) (x, o) -
          (hermitianBM S W 1 ω - par12 E J • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ (x, o) (x, o)‖ ≤
        J ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨_Cdist, -, qs, h1⟩ := hLP cstar hc0 hc12 lo hi hlo hle hhi Cpr hCpr 4 (by norm_num) Cemp hCemp
  refine ⟨qs, fun k hk hk8 q₀ hq₀ => ?_⟩
  obtain ⟨Cd₀, h2⟩ := h1 k hk hk8
  set Cd := max Cd₀ 100 with hCd
  obtain ⟨μ₀, hμ₀, -, Cfam₀, h3⟩ := h2 Cd (le_max_left _ _) (le_max_right _ _) q₀ hq₀
  refine ⟨μ₀, hμ₀, fun ν₀ hν₀ hν16 => ?_⟩
  set Cf := max Cd (Cfam₀ k) with hCf
  obtain ⟨_C, -, _δ, _M₁, -, h4⟩ := h3 [(k, Cf)] (fun F hF => by
    rw [List.mem_singleton.1 hF]
    exact ⟨le_rfl, le_max_left _ _, le_max_right _ _⟩) ν₀ hν₀ hν16
  have hk2 : 1 + 2 ≤ 2 * k := by
    have k1 : (1 : ℝ) < k := by
      have e : (10 : ℝ) ^ (-6 : ℤ) * k = k / 10 ^ 6 := by
        rw [zpow_neg, inv_mul_eq_div]
        norm_num
      rw [e, lt_div_iff₀ (by norm_num)] at hk8
      linarith
    have : 1 < k := by exact_mod_cast k1
    omega
  obtain ⟨M₀, J₀, h5⟩ := h4 1 le_rfl k Cf (List.mem_singleton.2 rfl) hk2
  refine ⟨M₀, max J₀ 3, fun M hM J hJ n hset Λ _ hcube c hc hdeg 𝒢 hgrid E hE μ hμ hμle Ω mΩ P ℱ W hW => ?_⟩
  intro S
  have hJ3 : 3 ≤ J := (le_max_right _ _).trans hJ
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hη0 : 0 < J ^ (-12 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hτ1 : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hs0 : 0 ≤ timeOf J := sub_nonneg.2 hτ1
  have hs1 : timeOf J ≤ 1 := sub_le_self 1 (Real.rpow_nonneg hJ0.le _)
  have hn90 : J ^ (90 : ℝ) ≤ n := hset.2.2.2.1
  have hn0 : (0 : ℝ) < n := (Real.rpow_pos_of_pos hJ0 _).trans_le hn90
  have hdiam : (M3.gridDiameter 𝒢 : ℝ) ≤ 4 * J := by
    have k1 : (M3.gridDiameter 𝒢 : ℝ) ≤ 3 * (ellOf J : ℝ) := by
      exact_mod_cast QD.Lib.GridDiameter.gridDiameter_le hgrid
    have k2 : (ellOf J : ℝ) ≤ J ^ Numbers.cellExp + 1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hJ0.le _)).le
    have k3 : J ^ Numbers.cellExp ≤ J := by
      refine (Real.rpow_le_rpow_of_exponent_le hJ1 ?_).trans_eq (Real.rpow_one J)
      unfold Numbers.cellExp
      norm_num
    linarith
  have hpar : M6.IsInitialParams J n [par12 E J] := by
    have k1 : (n : ℝ) ^ (-2 : ℝ) ≤ J ^ (-12 : ℝ) := by
      have k2 : (n : ℝ) ^ (-2 : ℝ) ≤ (J ^ (90 : ℝ)) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hJ0 _) hn90 (by norm_num)
      rw [← Real.rpow_mul hJ0.le] at k2
      exact k2.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
    have e : par12 E J = ⟨E, J ^ (-12 : ℝ)⟩ := Complex.ext (par12_re E J) (par12_im E J)
    rw [e]
    exact QD.Lib.InitialParams.isInitialParams_singleton hJ1 hη0.le k1
      (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
  set sJ : ℝ≥0 := (timeOf J).toNNReal with hsJd
  have hsJ : (sJ : ℝ) = timeOf J := Real.coe_toNNReal _ hs0
  have hsF : ((1 : ℝ≥0) : ℝ) = M7.finalTime n (J ^ (-12 : ℝ)) := by
    rw [M7.finalTime, ite_eq_right hη0.ne', NNReal.coe_one]
  have hsJF : sJ ≤ 1 := by
    rw [← NNReal.coe_le_coe, hsJ, NNReal.coe_one]
    exact hs1
  have hrange : ∀ ω, IsRangeOne (hermitianBM S W sJ ω) := fun ω => by
    rw [QD.Lib.M6Path.hermitianBM_eq_input]
    exact QD.Lib.RangeOne.isRangeOne_sum_direction _ _
  have key := h5 M hM J ((le_max_left _ _).trans hJ) n hset Λ hcube c hc hdeg 𝒢 hdiam (J ^ (-12 : ℝ)) [par12 E J]
    (Or.inr ⟨hη0, hpar, fun z hz => by rw [List.mem_singleton.1 hz, par12_im]⟩)
    (fun z hz => by
      rw [List.mem_singleton.1 hz, par12_re]
      exact hE) μ hμ hμle Ω mΩ P ℱ W hW sJ 1 hsJ hsF (fun s ω => hermitianBM S W s ω)
    (QD.Lib.LongRun.isBrownianInterval_hermitianBM hW S sJ 1) hrange sJ le_rfl hsJF Set.univ MeasurableSet.univ
  have : IsProbabilityMeasure P := hW.1
  rw [measure_univ, mul_one] at key
  refine ⟨_, key, fun ω hω => ?_⟩
  intro H hinit g1 hg1 x o
  have hgood := not_not.1 fun k => hω ⟨Set.mem_univ ω, by
    rw [Set.mem_ofPred_eq]
    refine ⟨?_, k⟩
    beta_reduce
    rw [ite_eq_right hη0.ne']
    exact hinit⟩
  obtain ⟨hex, -, hchange, -⟩ := hgood.1
  have hmem : par12 E J ∈ [par12 E J] := List.mem_singleton_self _
  obtain ⟨g2, hg2⟩ := hex 1 hsJF le_rfl (par12 E J) hmem
  have hBr1 : M4.IsStabilityBranch (hermitianBM S W sJ ω) S sJ (par12 E J) g1 := by
    refine Or.inl ?_
    rw [hsJ]
    exact hg1
  have k := (hchange sJ 1 le_rfl hsJF le_rfl (fun _ => g1) (fun _ => g2)
    (fun z hz => by
      rw [List.mem_singleton.1 hz]
      exact hBr1)
    (fun z hz => by
      rw [List.mem_singleton.1 hz]
      exact hg2) (par12 E J) hmem x x).2
  have e1 : shiftedResolvent (hermitianBM S W 1 ω) (walkMatrix c Λ) ((1 : ℝ≥0) : ℝ) (par12 E J) g2 =
      (hermitianBM S W 1 ω - par12 E J • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ := by
    unfold shiftedResolvent shiftedArg
    rw [NNReal.coe_one, sub_self, Complex.ofReal_zero, zero_smul, sub_zero]
  beta_reduce at k
  rw [e1, hsJ, QD.Lib.BranchRegularity.matOpNorm_eq_norm] at k
  rw [norm_sub_rev]
  exact (QD.Lib.Walk.norm_entry_le_norm _ o o).trans k

end QD.M12Mass
