module

public import QD.Statements.M7.Twoheights
public import QD.Statements.M7.ContinuationCoefficients
public import QD.Statements.M7.Longprofile
public import QD.Statements.M7.Paramchange
public import QD.Statements.M7.Propagation
public import QD.Statements.M1.Stability
public import QD.Proofs.Twoheights.Det
public import QD.Lib.FContinuationShared

/-!
# Proof of Corollary 12.2 (Two imaginary parts)

Proposition 11.6 is applied once for each height; its event contains the event of
Proposition 11.1, with the block changes and (11.13). Proposition 12.1 compares the two solutions at
`s = 1 - h_*^{-2}`. Its conclusion holds for every branch solution at the new parameter, and the block changes hold for every
solution at time one, so uniqueness (Proposition 5.1) is not needed separately.
-/

public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.Twoheights

/-- **Corollary 12.2**. -/
theorem proof : QD.ContinuationCoefficients.Stmt → QD.Longprofile.Stmt → QD.Paramchange.Stmt → QD.Propagation.Stmt →
    QD.Stability.Stmt → QD.Twoheights.Stmt := by
  intro _ hlp hpc _ _ cstar hc0 hc12 a b ha hab hb Cpr hCpr Cgrid hCgrid Cemp hCemp
  obtain ⟨_, _, qStar₀, H1⟩ := hlp cstar hc0 hc12 a b ha hab hb Cpr hCpr Cgrid hCgrid Cemp hCemp
  refine ⟨qStar₀, fun qStar hq hq8 => ?_⟩
  obtain ⟨Cd₀, H2⟩ := H1 qStar hq hq8
  refine ⟨Cd₀, fun Cd hCd hCd100 q₀ hq₀ => ?_⟩
  obtain ⟨μ₀, hμ0, hμ1, Cfam₀, H3⟩ := H2 Cd hCd hCd100 q₀ hq₀
  refine ⟨μ₀, hμ0, hμ1, Cfam₀, fun _ _ ν₀ hν0 hν16 => ?_⟩
  obtain ⟨C, _, _, _, _, H4⟩ := H3 [(qStar, max Cd (Cfam₀ qStar))]
    (fun F hF => by
      obtain rfl := List.mem_singleton.1 hF
      exact ⟨le_rfl, le_max_left _ _, le_max_right _ _⟩) ν₀ hν0 hν16
  have hq3 : 1 + 2 ≤ 2 * qStar := by
    have h1 : (1 : ℝ) < qStar := by
      have h2 : (10 : ℝ) ^ (-6 : ℤ) * qStar ≤ 1 * qStar :=
        mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
      exact lt_of_lt_of_le (by norm_num) (hq8.le.trans (h2.trans (one_mul _).le))
    have : 2 ≤ qStar := by exact_mod_cast h1
    exact (show 1 + 2 ≤ 2 * 2 by norm_num).trans (Nat.mul_le_mul_left 2 this)
  obtain ⟨M₀, J₀, H5⟩ := H4 1 le_rfl qStar (max Cd (Cfam₀ qStar)) (List.mem_singleton_self _) hq3
  obtain ⟨h₀, Hpc⟩ := hpc 1 one_pos
  refine ⟨max M₀ 1, max J₀ (max h₀ ((max C 2) ^ (2000 : ℕ))), ?_⟩
  intro M hM J hJ n hset Λ hcube c hcc hdeg hstar hh1 _ E η₁ η₂ hE hη1a hη1b hη2a hη2b hp1 hp2 𝒢₁ 𝒢₂ h𝒢1 h𝒢2
    μ₁ μ₂ hμ1a hμ1b hμ2a hμ2b Ω mΩ P ℱ W hW sJ hsJ H' hB hrange S z₁ z₂ Init Good A hA
  have hM' : M₀ ≤ M := (le_max_left _ _).trans hM
  have hM0 : 0 < M := by exact_mod_cast lt_of_lt_of_le one_pos ((le_max_right M₀ 1).trans hM)
  have hJ' : J₀ ≤ J := (le_max_left _ _).trans hJ
  have hJh₀ : h₀ ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans hJ)
  have hL : Large ν₀ C J hstar :=
    large_of hν0 hν16 hset.1 ((le_max_right _ _).trans ((le_max_right _ _).trans hJ)) hh1
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hL.one_le_J
  have hn : 1 ≤ n := by
    have h1 : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hJ0 _) hset.2.2.2.1
    exact_mod_cast h1
  have hne : Nonempty Λ := QD.Lib.FContinuationShared.nonempty_of_cube hcube hn
  have hn2 : (0 : ℝ) < (n : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hsJ1 : sJ ≤ 1 := by
    rw [← NNReal.coe_le_coe, hsJ, NNReal.coe_one]
    unfold timeOf
    have := Real.rpow_nonneg hJ0.le (-2 : ℝ)
    linarith
  -- one application of Proposition 11.6 for each height
  have key : ∀ (η : ℝ) (𝒢 : Finpartition Λ) (μ : ℝ), (n : ℝ) ^ (-2 : ℝ) ≤ η →
      M6.IsInitialParams J n [(⟨E, η⟩ : ℂ)] → (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * J → 0 < μ → μ ≤ μ₀ →
      P (A ∩ {ω | M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ 𝒢 [(⟨E, η⟩ : ℂ)] (H' sJ ω) ∧
          ¬ PathFacts S (fun t => H' t ω) sJ ⟨E, η⟩ η J (J ^ ν₀) C}) ≤
        ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ)))) * P A := by
    intro η 𝒢 μ hηn hp h𝒢 hμ hμle
    have hη0 : 0 < η := hn2.trans_le hηn
    have hsF : ((1 : ℝ≥0) : ℝ) = M7.finalTime n η := by simp [M7.finalTime, hη0.ne']
    refine le_trans (measure_mono ?_) (H5 M hM' J hJ' n hset Λ hcube c hcc hdeg 𝒢 h𝒢 η [(⟨E, η⟩ : ℂ)]
      (Or.inr ⟨hη0, hp, by simp⟩) (by simpa using hE) μ hμ hμle Ω mΩ P ℱ W hW sJ 1 hsJ hsF H' hB hrange sJ le_rfl
      hsJ1 A hA)
    rintro ω ⟨hω, hI, hbad⟩
    refine ⟨hω, ?_, fun hG => hbad ?_⟩
    · dsimp only
      rw [ite_eq_right hη0.ne']
      exact hI
    obtain ⟨⟨hex, _, hchg, hall⟩, -⟩ := hG
    have hmem : (⟨E, η⟩ : ℂ) ∈ [(⟨E, η⟩ : ℂ)] := List.mem_singleton_self _
    have hbr : ∀ t : ℝ≥0, ∀ g : Λ → ℂ, IsUpperSolution (H' t ω) S t ⟨E, η⟩ g →
        ∀ z ∈ [(⟨E, η⟩ : ℂ)], M4.IsStabilityBranch (H' t ω) S t z g := by
      intro t g hg z hz
      obtain rfl := List.mem_singleton.1 hz
      exact Or.inl hg
    have hsol : ∀ t : ℝ≥0, sJ ≤ t → t ≤ 1 → ∃ g, IsUpperSolution (H' t ω) S t ⟨E, η⟩ g := by
      intro t ht ht1
      obtain ⟨g, hg | ⟨h0, -⟩⟩ := hex t ht ht1 _ hmem
      · exact ⟨g, hg⟩
      · exact absurd h0 hη0.ne'
    refine ⟨hsol, ?_, ?_⟩
    · intro s₁ s₂ h1 h12 h2 g₁ g₂ hg₁ hg₂ x y
      exact hchg s₁ s₂ h1 h12 h2 (fun _ => g₁) (fun _ => g₂) (hbr s₁ g₁ hg₁) (hbr s₂ g₂ hg₂) _ hmem x y
    · intro t ht ht1 g hg
      obtain ⟨g0, hg0⟩ := hsol sJ le_rfl hsJ1
      exact (hall t ht ht1 (fun _ => g0) (fun _ => g) (fun _ => g0) (hbr sJ g0 hg0) (hbr t g hg)
        (hbr sJ g0 hg0)).2.1 _ hmem
  -- on the intersection of the two events
  have hdet : ∀ ω, Init ω → PathFacts S (fun t => H' t ω) sJ z₁ η₁ J (J ^ ν₀) C →
      PathFacts S (fun t => H' t ω) sJ z₂ η₂ J (J ^ ν₀) C → Good ω := by
    intro ω hI hF₁ hF₂
    have h1h : 1 ≤ hstar := hL.one_le_J.trans hL.J_le
    have htime : 0 ≤ timeOf hstar := by
      unfold timeOf
      have := Real.rpow_le_one_of_one_le_of_nonpos h1h (by norm_num : (-2 : ℝ) ≤ 0)
      linarith
    obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ) = timeOf hstar := ⟨⟨_, htime⟩, rfl⟩
    have hsJs : sJ ≤ s := by
      rw [← NNReal.coe_le_coe, hsJ, hs]
      unfold timeOf
      have := Real.rpow_le_rpow_of_nonpos hJ0 hL.J_le (by norm_num : (-2 : ℝ) ≤ 0)
      linarith
    have hs1 : s ≤ 1 := by
      rw [← NNReal.coe_le_coe, hs, NNReal.coe_one]
      unfold timeOf
      have := Real.rpow_nonneg (zero_le_one.trans h1h) (-2 : ℝ)
      linarith
    have hherm : (H' s ω).IsHermitian := by
      rw [hB.2.2 s hsJs hs1 ω]
      exact isHermitian_path S (fun ι => W ι.toLattice s ω - W ι.toLattice sJ ω) (hB.2.1 ω)
    have h1pos : 0 < η₁ := hn2.trans_le hη1a
    have h2pos : 0 < η₂ := hn2.trans_le hη2a
    have hdist : ‖z₂ - z₁‖ ≤ 1 * hstar ^ (-10 : ℝ) := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have : |η₂ - η₁| ≤ hstar ^ (-10 : ℝ) := abs_le.2 ⟨by linarith, by linarith⟩
      simpa [z₁, z₂] using this
    refine ⟨?_, fun g₁ g₂ hg₁ hg₂ x y => ?_⟩
    · obtain ⟨g₁, hg₁⟩ := hF₁.1 1 hsJ1 le_rfl
      obtain ⟨g₂, hg₂⟩ := hF₂.1 1 hsJ1 le_rfl
      exact ⟨g₁, g₂, by simpa using hg₁, by simpa using hg₂⟩
    refine compare hF₁ hF₂ hL (zero_le_one.trans hCpr) hsJ hs hI.1 h1pos hη1b h2pos hη2b ?_ hg₁ hg₂ x y
    intro a₁ ha₁ hunit hbl him hjac a₂ ha₂ x y
    have hold : IsUnit (1 - (tauOf hstar : ℂ) •
          (twoRes (shiftedResolvent (H' s ω) S (timeOf hstar) z₁ a₁)
            (shiftedResolvent (H' s ω) S (timeOf hstar) z₁ a₁) * cplx S)) ∧
        (z₁.im = 0 →
          (∀ x y, matOpNorm (block (shiftedResolvent (H' s ω) S (timeOf hstar) z₁ a₁) x y) < hstar ^ (0.001 : ℝ)) ∧
          (∀ x, matOpNorm (matImPart (block (shiftedResolvent (H' s ω) S (timeOf hstar) z₁ a₁) x x))⁻¹ <
            hstar ^ (0.001 : ℝ)) ∧
          normInfInf (traceSolve S (timeOf hstar) (shiftedResolvent (H' s ω) S (timeOf hstar) z₁ a₁)) <
            hstar ^ (0.001 : ℝ)) ∧
        (0 < z₁.im →
          (∀ x y, matOpNorm (block (shiftedResolvent (H' s ω) S (timeOf hstar) z₁ a₁) x y) ≤ hstar ^ (0.001 : ℝ)) ∧
          (∀ x, matOpNorm (matImPart (block (shiftedResolvent (H' s ω) S (timeOf hstar) z₁ a₁) x x))⁻¹ ≤
            hstar ^ (0.001 : ℝ)) ∧
          normInfInf (traceSolve S (timeOf hstar) (shiftedResolvent (H' s ω) S (timeOf hstar) z₁ a₁)) ≤
            hstar ^ (0.001 : ℝ)) :=
      ⟨hunit, fun h0 => absurd h0 h1pos.ne', fun _ => ⟨hbl, him, hjac⟩⟩
    have h := Hpc hstar (hJh₀.trans hL.J_le) cstar hc0 hc12 n Λ hcube c hcc hdeg M hM0 (H' s ω) hherm z₁ z₁ z₂ z₂
      a₁ a₁ h1pos.le (by rw [one_mul]; exact hη1b) h1pos.le (by rw [one_mul]; exact hη1b)
      h2pos.le (by rw [one_mul]; exact hη2b) h2pos.le (by rw [one_mul]; exact hη2b) hdist hdist
      (Or.inl ha₁) (Or.inl ha₁) hold hold
    exact le_trans (le_add_of_nonneg_left (norm_nonneg _))
      ((h.2.2 a₂ a₂ (Or.inl ha₂) (Or.inl ha₂)).1 x x y)
  -- the union of the two failures
  have hsub : A ∩ {ω | Init ω ∧ ¬ Good ω} ⊆
      (A ∩ {ω | M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ₁ 𝒢₁ [z₁] (H' sJ ω) ∧
          ¬ PathFacts S (fun t => H' t ω) sJ z₁ η₁ J (J ^ ν₀) C}) ∪
        (A ∩ {ω | M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ₂ 𝒢₂ [z₂] (H' sJ ω) ∧
          ¬ PathFacts S (fun t => H' t ω) sJ z₂ η₂ J (J ^ ν₀) C}) := by
    rintro ω ⟨hω, hI, hbad⟩
    by_cases hF₁ : PathFacts S (fun t => H' t ω) sJ z₁ η₁ J (J ^ ν₀) C
    · exact Or.inr ⟨hω, hI.2, fun hF₂ => hbad (hdet ω hI hF₁ hF₂)⟩
    · exact Or.inl ⟨hω, hI.1, hF₁⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (key η₁ 𝒢₁ μ₁ hη1a hp1 h𝒢1 hμ1a hμ1b) (key η₂ 𝒢₂ μ₂ hη2a hp2 h𝒢2 hμ2a hμ2b)).trans
    (le_of_eq ?_)
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, two_mul, add_mul]

end QD.Twoheights
