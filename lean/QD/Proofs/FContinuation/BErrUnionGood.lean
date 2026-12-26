module

public import QD.Proofs.FContinuation.BErrUnionPt
public import QD.Proofs.FContinuation.AInterval

/-!
# Proposition 11.5, part (b): the error bounds on the good event of one path

In the setting of `partB_err_union`, at a path `ω ∈ B`, a doubling interval
`[s_a, s_b]`, times `s_a ≤ s₁ ≤ s₂ ≤ s_b ∧ σ`, a pair `z₁, z₂ ∈ U` and a point `s' ∈ [s₂, s_b]` with `s' - s₂ ≤ δ`,
`δ = 1/(12000 n K¹³)`, `K = C₁(n² + R² + 1)`, `R = J^{ν₀}`: if the blocks of `G(s₂) - G(s₁)` are at most
`J^{0.00003} h_a^{-1/2}` (outside the failure event of part (a)) and the estimates at `s'` hold with error `h_a^{-0.2}/4`
(outside the failure event of `FeedBound`), then `bErr` holds with the error `h_a^{-0.2}` (`bErr_good`, from `bErr_at` with
`ρ = 1/(4n)`, `dv = J^{0.00003}h_a^{-1/2}`, `R_v = R²`; `mesh_rho`, `dv_le`).
-/

@[expose] public section

open MeasureTheory Set QD.Lib.DoublingScales
open scoped NNReal ENNReal Matrix ComplexConjugate

namespace QD.FContinuation

/-- **The error bounds on the good event of one path.** -/
theorem bErr_good (hinv : QD.M7aInversesClaim.Stmt) (hboxes : QD.M2Boxes.Stmt) (hward : QD.WardPairClaim.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {ν₀ : ℝ} :
    ∃ C₁ ε₂₀ J₀ : ℝ, 1 ≤ C₁ ∧ 0 < ε₂₀ ∧ 1 ≤ J₀ ∧ ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ → ∀ (M : ℕ) (J : ℝ), J₀ ≤ J →
    ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M → ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ (𝒢 : Finpartition Λ) (η : ℝ) (U : List ℂ),
    ((η = 0 ∧ ∃ E : ℝ, U = [(E : ℂ)]) ∨ (0 < η ∧ M6.IsInitialParams J n U ∧ ∀ z ∈ U, z.im = η)) →
    (∀ z ∈ U, z.re ∈ Icc a b) → 0 < M →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ)
      (sJ sF : ℝ≥0), (sJ : ℝ) = timeOf J → (sF : ℝ) = M7.finalTime n η →
    ∀ H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, IsBrownianInterval ℱ (walkMatrix c Λ) W H' sJ sF →
    ∀ (σ : Ω → ℝ≥0) (gP : ℂ → ℝ≥0 → Ω → Λ → ℂ), (∀ ω, sJ ≤ σ ω ∧ σ ω ≤ sF) → ∀ B : Set Ω,
    EventHyp c n J ν₀ ε₂ η U 𝒢 qStar Cd further sJ sF H' σ gP B → ∀ ω ∈ B,
    ∀ (k : ℕ) (sa sb : ℝ≥0), sJ ≤ sa → sb ≤ sF →
    heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - (sJ : ℝ)) η →
    heightLength (1 - (sb : ℝ)) η = min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) →
    ∀ s₁ s₂ s' : ℝ≥0, sa ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ σ ω → s₂ ≤ s' → s' ≤ sb →
    (s' : ℝ) - s₂ ≤ 1 / (12000 * (n : ℝ) * (C₁ * ((n : ℝ) ^ 2 + (J ^ ν₀) ^ 2 + 1)) ^ 13) →
    ∀ z₁ ∈ U, ∀ z₂ ∈ U,
    (∀ z ∈ U, ∀ x y : Λ, matOpNorm (block (shiftedResolvent (H' s₂ ω) (walkMatrix c Λ) s₂ z (gP z s₂ ω) -
      shiftedResolvent (H' s₁ ω) (walkMatrix c Λ) s₁ z (gP z s₁ ω)) x y) ≤
        J ^ (0.00003 : ℝ) * heightLength (1 - (sa : ℝ)) η ^ (-(1 / 2 : ℝ))) →
    meshEst (walkMatrix c Λ) (cellAverage 𝒢) η z₁ z₂
      (fun z t => shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω)) (fun z t => gP z t ω) s₁ s₂ s'
      (heightLength (1 - (sa : ℝ)) η ^ (-0.2 : ℝ) / 4) →
    bErr (walkMatrix c Λ) (cellAverage 𝒢) η z₁ z₂
      (fun z t => shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω)) (fun z t => gP z t ω) s₁ s₂
      (heightLength (1 - (sa : ℝ)) η ^ (-0.2 : ℝ)) := by
  obtain ⟨C₀, C₁, ε₂₀, hC₀, hC₁, hε₂₀, hPt⟩ := bErr_at hinv hboxes hward hc0 hc1 ha hab hb
  obtain ⟨Jd, hJd, hdv⟩ := dv_le C₀
  refine ⟨C₁, ε₂₀, Jd, hC₁, hε₂₀, hJd, ?_⟩
  intro ε₂ hε0 hε M J hJ n hset Λ hΛ c hc hdeg 𝒢 η U hUc hUre hM Ω mΩ ℱ W sJ sF hsJ hsF H' hBI σ gP hσr B hB ω hω
    k sa sb h1 h2 h3 h4 s₁ s₂ s' g1 g2 g4 gs' gs'b hδ z₁ hz₁ z₂ hz₂ hblk hmesh
  obtain ⟨-, -, -, hn1, -, -, hη0, hηJ, hηn, hUim, hU0⟩ := setting_facts hset hUc
  have hJ1 : (1 : ℝ) ≤ J := hJd.trans hJ
  have hη1 : η ≤ 1 := hηJ.trans (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  obtain ⟨hF1, -⟩ := finalTime_le_one hn1 η
  have hs'F : s' ≤ sF := gs'b.trans h2
  have hs'F' : (s' : ℝ) ≤ M7.finalTime n η := hsF ▸ NNReal.coe_le_coe.2 hs'F
  have hsbF : (sb : ℝ) ≤ M7.finalTime n η := hsF ▸ NNReal.coe_le_coe.2 h2
  have hposb : 0 < 1 - (sb : ℝ) + η := pos_of_le_finalTime hn1 hηn hsbF
  have hposF : 0 < 1 - (sF : ℝ) + η := pos_of_le_finalTime hn1 hηn hsF.le
  have hsa' : sa ≤ s' := (g1.trans g2).trans gs'
  have hh := (heightLength_doubling (NNReal.coe_le_coe.2 hsa') (NNReal.coe_le_coe.2 gs'b) hposb h4).2
  -- the height `h_a`
  have hJh : J / 2 ≤ heightLength (1 - (sJ : ℝ)) η := by
    have := half_le_heightLength_sJ hJ1 hη0 hηJ
    rwa [← hsJ] at this
  have hJ0 : 0 < J / 2 := by linarith
  have hha : J / 2 ≤ heightLength (1 - (sa : ℝ)) η := by
    rw [h3]
    exact hJh.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num)))
  have hha0 : 0 < heightLength (1 - (sa : ℝ)) η := hJ0.trans_le hha
  have hhan : heightLength (1 - (sa : ℝ)) η ≤ n := by
    have hsaF : (sa : ℝ) ≤ sF := NNReal.coe_le_coe.2 ((hsa'.trans gs'b).trans h2)
    exact (heightLength_le hsaF hposF).trans (hsF ▸ heightLength_finalTime_le hn1 hηn)
  -- the mesh constants
  have hK1 : 1 ≤ C₁ * ((n : ℝ) ^ 2 + (J ^ ν₀) ^ 2 + 1) := by
    have : 1 ≤ (n : ℝ) ^ 2 + (J ^ ν₀) ^ 2 + 1 := le_add_of_nonneg_left (by positivity)
    exact one_le_mul_of_one_le_of_one_le hC₁ this
  obtain ⟨-, hρd, hρ1, hρh⟩ := mesh_rho hn1 hK1
  have hσF : ∀ t : ℝ≥0, t ≤ σ ω → t ≤ sF := fun t ht => ht.trans (hσr ω).2
  have hP : ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω →
      PtFacts c 𝒢 η ε₂ ((J ^ ν₀) ^ 2) z₁ z₂ (H' t ω) t (gP z₁ t ω) (gP z₂ t ω) := fun t ht1 ht2 =>
    ptFacts_of hB hω ht1 ht2 (isHermitian_input hBI ht1 (hσF t ht2) ω) hz₁ hz₂
  have he0 : 0 ≤ heightLength (1 - (sa : ℝ)) η ^ (-0.2 : ℝ) := Real.rpow_nonneg hha0.le _
  have hdv0 : 0 ≤ J ^ (0.00003 : ℝ) * heightLength (1 - (sa : ℝ)) η ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hha0.le _)
  exact hPt ε₂ hε0 hε n Λ hΛ hn1 c hc hdeg 𝒢 η z₁ z₂ hη0 hη1 (fun hp => hηn.resolve_left hp.ne') (hU0 · z₁ hz₁ z₂ hz₂)
    (hUim z₁ hz₁) (hUim z₂ hz₂) (hUre z₁ hz₁) (hUre z₂ hz₂) M hM (fun t => H' t ω) (fun z t => gP z t ω) sa s₁ s₂ s'
    ((J ^ ν₀) ^ 2) _ _ _ g1 g2 gs' ((NNReal.coe_le_coe.2 hs'F).trans (hsF ▸ hF1)) (low_of_le_finalTime hη0 hηn hs'F') hh
    (hP s₁ (h1.trans g1) (g2.trans g4)) (hP s₂ ((h1.trans g1).trans g2) g4) (sq_nonneg _)
    (fun x => hblk z₁ hz₁ x x) (fun x => hblk z₂ hz₂ x x) hdv0 (hdv J hJ _ hha) he0 (hρd _ hδ) hρ1
    (hρh _ hha0 hhan) hmesh

end QD.FContinuation
