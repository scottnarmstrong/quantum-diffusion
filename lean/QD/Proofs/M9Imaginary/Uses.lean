module

public import QD.Statements.M7.Twoheights
public import QD.Statements.M7.Longprofile
public import QD.Defs.M5.Linear
public import QD.Lib.FContinuationShared
public import QD.Lib.ProfileBounds

/-!
# Lemma 14.7: the two continuation results, at one parameter and at two heights

proof of Lemma 14.7: "apply Proposition 11.6 to `H_s - V`" (`lp_blocks`: the blocks at time one are at most
`J_-^{ν₀} + 1`) "and Corollary 12.2" (`th_blocks`: the blocks at the two heights differ by at most `3 h_*^{-1/4}`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.M9Imaginary

/-- At time one the shifted resolvent is the resolvent. -/
lemma shiftedResolvent_one {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ} (H : Matrix (σ × Fin M) (σ × Fin M) ℂ)
    (S : Matrix σ σ ℝ) (z : ℂ) (g : σ → ℂ) : shiftedResolvent H S 1 z g = matResolvent H z := by
  simp [shiftedResolvent, shiftedArg, matResolvent]

/-- The blocks at time one of the continuation of a corrected input, from Proposition 11.6 (proof of
Lemma 14.7). -/
lemma lp_blocks (h : QD.Longprofile.Stmt) {cstar a b Cpr Cemp : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) (hCpr : 1 ≤ Cpr) (hCemp : 0 < Cemp) :
    ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar →
    ∀ q₀ : ℕ, (10 : ℝ) ^ (13 : ℕ) * ((qStar : ℝ) + 1) < q₀ →
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
    ∃ M₀ J₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ J : ℝ, J₀ ≤ J → ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M →
    ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ 6 * J →
    ∀ z : ℂ, M6.IsInitialParams J n [z] → 0 < z.im → z.re ∈ Set.Icc a b → ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ sJ : ℝ≥0, (sJ : ℝ) = timeOf J →
    ∀ H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      IsBrownianInterval ℱ (walkMatrix c Λ) W H' sJ 1 → (∀ ω, IsRangeOne (H' sJ ω)) →
      P {ω | M6.InitialEstimateUpper (walkMatrix c Λ) Cpr ν₀ Cemp q₀ J μ 𝒢 [z] (H' sJ ω) ∧
          ¬ ∀ x y : Λ, matOpNorm (block (matResolvent (H' 1 ω) z) x y) ≤ J ^ ν₀ + 1} ≤
        ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ)))) := by
  obtain ⟨Cdist, -, qStar₀, h1⟩ := h cstar hc0 hc1 a b ha hab hb Cpr hCpr 6 (by norm_num) Cemp hCemp
  refine ⟨qStar₀, fun qStar hq hq8 q₀ hq₀ => ?_⟩
  obtain ⟨Cd₀, h2⟩ := h1 qStar hq hq8
  obtain ⟨μ₀, hμ₀, -, Cfam₀, h3⟩ := h2 (max Cd₀ 100) (le_max_left _ _) (le_max_right _ _) q₀ hq₀
  refine ⟨μ₀, hμ₀, fun ν₀ hν hν16 => ?_⟩
  obtain ⟨C, -, δ, M₁, -, h4⟩ := h3 [(qStar, max (max Cd₀ 100) (Cfam₀ qStar))]
    (fun F hF => by
      rw [List.mem_singleton] at hF
      subst hF
      exact ⟨le_rfl, le_max_left _ _, le_max_right _ _⟩)
    ν₀ hν hν16
  have hqs : 1 + 2 ≤ 2 * qStar := by
    have h8 : (0 : ℝ) < qStar := by
      have := (show (0 : ℝ) < (10 : ℝ) ^ (8 : ℕ) by positivity).trans hq8
      exact pos_of_mul_pos_right this (by positivity)
    have : 0 < qStar := by exact_mod_cast h8
    have h9 : qStar ≠ 1 := by
      rintro rfl
      norm_num at hq8
    omega
  obtain ⟨M₀, J₀, h5⟩ := h4 1 le_rfl qStar _ (List.mem_singleton_self _) hqs
  refine ⟨M₀, J₀, fun M hM J hJ n hsetup Λ hΛ c hc hd 𝒢 h𝒢 z hz hzim hzre μ hμ hμle Ω mΩ P ℱ W hW sJ hsJ H'
    hH' hr => ?_⟩
  have : IsProbabilityMeasure P := hW.1
  have hJ2 : 2 ≤ J := hsetup.1
  have hn : 1 ≤ n := by
    have h1 : (1 : ℝ) ≤ n := (Real.one_le_rpow (by linarith) (by norm_num)).trans hsetup.2.2.2.1
    exact_mod_cast h1
  have : Nonempty Λ := QD.Lib.FContinuationShared.nonempty_of_cube hΛ hn
  have hη : z.im ≠ 0 := hzim.ne'
  have hsF : (((1 : ℝ≥0)) : ℝ) = M7.finalTime n z.im := by simp [M7.finalTime, hη]
  have hsJ1 : sJ ≤ 1 := by
    have h1 : (sJ : ℝ) ≤ 1 := by
      rw [hsJ, timeOf]
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ J) (-2)
      linarith
    exact_mod_cast h1
  have h6 := h5 M hM J hJ n hsetup Λ hΛ c hc hd 𝒢 h𝒢 z.im [z]
    (Or.inr ⟨hzim, hz, fun w hw => by rw [List.mem_singleton.1 hw]⟩)
    (fun w hw => by rwa [List.mem_singleton.1 hw]) μ hμ hμle Ω mΩ P ℱ W hW sJ 1 hsJ hsF H' hH' hr sJ le_rfl hsJ1
    Set.univ MeasurableSet.univ
  rw [measure_univ, mul_one, Set.univ_inter] at h6
  refine (measure_mono fun ω hω => ?_).trans h6
  obtain ⟨hinit, hbad⟩ := hω
  have hinit' := hinit
  obtain ⟨-, -, gU, hsol, hcrude, -⟩ := hinit'
  refine ⟨?_, fun hgood => hbad fun x y => ?_⟩
  · beta_reduce
    rw [ite_eq_right hη]
    exact hinit
  obtain ⟨-, hex, hchange⟩ := hgood
  obtain ⟨g₁, hg₁⟩ := hex 1 hsJ1 le_rfl z (List.mem_singleton_self _)
  have hg₁' : IsUpperSolution (H' 1 ω) (walkMatrix c Λ) 1 z g₁ := by
    rcases hg₁ with h | ⟨h, -⟩
    · exact h
    · exact absurd h hη
  have hbr₀ : ∀ w ∈ [z], M4.IsStabilityBranch (H' sJ ω) (walkMatrix c Λ) sJ w (gU w) := by
    intro w hw
    rw [hsJ]
    exact Or.inl (hsol w hw)
  have hbr₁ : ∀ w ∈ [z], M4.IsStabilityBranch (H' 1 ω) (walkMatrix c Λ) (1 : ℝ≥0) w g₁ := by
    intro w hw
    rw [List.mem_singleton.1 hw, NNReal.coe_one]
    exact Or.inl hg₁'
  have h7 := (hchange sJ 1 le_rfl hsJ1 le_rfl gU (fun _ => g₁) hbr₀ hbr₁ z (List.mem_singleton_self _) x y).2.1
  beta_reduce at h7
  rw [hsJ, NNReal.coe_one, shiftedResolvent_one] at h7
  set G₀ := shiftedResolvent (H' sJ ω) (walkMatrix c Λ) (timeOf J) z (gU z)
  have h8 : ‖block G₀ x y‖ ≤ J ^ ν₀ := by
    refine ((hcrude z (List.mem_singleton_self _)).2.2 x y).trans (mul_le_of_le_one_right ?_ ?_)
    · exact Real.rpow_nonneg (by linarith) _
    · exact QD.Lib.ProfileBounds.profile_le_one (by linarith) (Nat.cast_nonneg _) (by linarith) _ _
  have h9 : J ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h10 : block (matResolvent (H' 1 ω) z) x y = block (matResolvent (H' 1 ω) z - G₀) x y + block G₀ x y := by
    ext i j
    exact (sub_add_cancel _ _).symm
  change ‖block (matResolvent (H' 1 ω) z) x y‖ ≤ _
  change ‖block (matResolvent (H' 1 ω) z - G₀) x y‖ ≤ _ at h7
  rw [h10, add_comm (J ^ ν₀)]
  exact (norm_add_le _ _).trans (add_le_add (h7.trans h9) h8)

/-- The blocks at the two heights differ little at time one, from Corollary 12.2 (proof of Lemma
14.7). -/
lemma th_blocks (h : QD.Twoheights.Stmt) {cstar a b Cpr Cemp : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) (hCpr : 1 ≤ Cpr) (hCemp : 0 < Cemp) :
    ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar →
    ∀ q₀ : ℕ, (10 : ℝ) ^ (13 : ℕ) * ((qStar : ℝ) + 1) < q₀ →
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
    ∃ M₀ J₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ J : ℝ, J₀ ≤ J → ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M →
    ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ hstar : ℝ, 2 * J ^ 2 ≤ hstar → hstar ≤ n →
    ∀ (E η₁ η₂ : ℝ), E ∈ Set.Icc a b →
      (n : ℝ) ^ (-2 : ℝ) ≤ η₁ → η₁ ≤ hstar ^ (-10 : ℝ) → (n : ℝ) ^ (-2 : ℝ) ≤ η₂ → η₂ ≤ hstar ^ (-10 : ℝ) →
      M6.IsInitialParams J n [(⟨E, η₁⟩ : ℂ)] → M6.IsInitialParams J n [(⟨E, η₂⟩ : ℂ)] →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ 6 * J → ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ sJ : ℝ≥0, (sJ : ℝ) = timeOf J →
    ∀ H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      IsBrownianInterval ℱ (walkMatrix c Λ) W H' sJ 1 → (∀ ω, IsRangeOne (H' sJ ω)) →
      P {ω | (M6.InitialEstimateUpper (walkMatrix c Λ) Cpr ν₀ Cemp q₀ J μ 𝒢 [(⟨E, η₁⟩ : ℂ)] (H' sJ ω) ∧
            M6.InitialEstimateUpper (walkMatrix c Λ) Cpr ν₀ Cemp q₀ J μ 𝒢 [(⟨E, η₂⟩ : ℂ)] (H' sJ ω)) ∧
          ¬ ∀ x y : Λ, matOpNorm (block (matResolvent (H' 1 ω) ⟨E, η₂⟩ - matResolvent (H' 1 ω) ⟨E, η₁⟩) x y) ≤
            3 * hstar ^ (-(1 / 4 : ℝ))} ≤
        ENNReal.ofReal (2 * Real.exp (-(J ^ (0.00003 : ℝ)))) := by
  obtain ⟨qStar₀, h1⟩ := h cstar hc0 hc1 a b ha hab hb Cpr hCpr 6 (by norm_num) Cemp hCemp
  refine ⟨qStar₀, fun qStar hq hq8 q₀ hq₀ => ?_⟩
  obtain ⟨Cd₀, h2⟩ := h1 qStar hq hq8
  obtain ⟨μ₀, hμ₀, -, Cfam₀, h3⟩ := h2 (max Cd₀ 100) (le_max_left _ _) (le_max_right _ _) q₀ hq₀
  refine ⟨μ₀, hμ₀, fun ν₀ hν hν16 => ?_⟩
  obtain ⟨M₀, J₀, h4⟩ := h3 [] (fun F hF => absurd hF List.not_mem_nil) ν₀ hν hν16
  refine ⟨M₀, J₀, fun M hM J hJ n hsetup Λ hΛ c hc hd hstar hs1 hs2 E η₁ η₂ hE h11 h12 h21 h22 hp1 hp2 𝒢 h𝒢 μ hμ hμle
    Ω mΩ P ℱ W hW sJ hsJ H' hH' hr => ?_⟩
  have : IsProbabilityMeasure P := hW.1
  have h6 := h4 M hM J hJ n hsetup Λ hΛ c hc hd hstar hs1 hs2 E η₁ η₂ hE h11 h12 h21 h22 hp1 hp2 𝒢 𝒢 h𝒢 h𝒢 μ μ hμ hμle
    hμ hμle Ω mΩ P ℱ W hW sJ hsJ H' hH' hr Set.univ MeasurableSet.univ
  rw [measure_univ, mul_one, Set.univ_inter] at h6
  refine (measure_mono fun ω hω => ?_).trans h6
  obtain ⟨hinit, hbad⟩ := hω
  refine ⟨hinit, fun hgood => hbad fun x y => ?_⟩
  obtain ⟨⟨g₁, g₂, hg₁, hg₂⟩, hdif⟩ := hgood
  have h7 := hdif g₁ g₂ hg₁ hg₂ x y
  rw [shiftedResolvent_one, shiftedResolvent_one] at h7
  have h8 : block (matResolvent (H' 1 ω) ⟨E, η₂⟩ - matResolvent (H' 1 ω) ⟨E, η₁⟩) x y =
      -block (matResolvent (H' 1 ω) ⟨E, η₁⟩ - matResolvent (H' 1 ω) ⟨E, η₂⟩) x y := by
    ext i j
    exact (neg_sub _ _).symm
  unfold matOpNorm at h7 ⊢
  rw [h8, map_neg, norm_neg]
  exact h7

end QD.M9Imaginary
