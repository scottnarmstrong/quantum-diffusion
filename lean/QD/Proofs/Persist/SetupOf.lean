module

public import QD.Proofs.Persist.Setup
public import QD.Statements.M4.M4InputsClaim
public import QD.Lib.CubeBox
public import QD.Lib.BranchRegularity.Margin

/-!
# Persistence: the common hypotheses from the statement

Proposition 8.11 and (Step 1: "`ε₂` smaller than the constant of Section 8.3"). `QD.Persist.Setup` from the hypotheses of the
statement, for `n ≥ 1` (then the cube is a box): the margin `δ`
of the real energies of `I` (`exists_margin`, from `norm_lam_sub_half_sq`), `ε₂ ≤ ε₂₀ < δ/2`, and the invertibility `hunit` from
clause 3 of `M4InputsClaim` at a time at which the conditions of the evolution hold.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

open QD.Lib.BranchRegularity QD.Lib.CubeBox

/-- **A uniform margin of the real energies of `I`**: `|λ - 1/2| ≥ 1/2 + δ` for `λ = m_sc(E + i0)⁻²`, `E ∈ [a, b]`. -/
lemma exists_margin {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ E ∈ Icc a b, 1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖ := by
  set e := max (a ^ 2) (b ^ 2) with he
  have ha2 : a ^ 2 < 4 := by nlinarith
  have hb2 : b ^ 2 < 4 := by nlinarith
  have he4 : e < 4 := max_lt ha2 hb2
  have hE : ∀ E ∈ Icc a b, E ^ 2 ≤ e := by
    intro E hE
    rcases le_total 0 E with h | h
    · exact (pow_le_pow_left₀ h hE.2 2).trans (le_max_right _ _)
    · have : E ^ 2 ≤ a ^ 2 := by nlinarith [hE.1]
      exact this.trans (le_max_left _ _)
  refine ⟨Real.sqrt (9 / 4 - e / 2) - 1 / 2, ?_, fun E hEI => ?_⟩
  · have : (1 / 2 : ℝ) < Real.sqrt (9 / 4 - e / 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    linarith
  · have hE2 := hE E hEI
    have hE4 : E ^ 2 ≤ 4 := by linarith
    have h1 := norm_lam_sub_half_sq hE4
    have h2 : ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖ = Real.sqrt (9 / 4 - E ^ 2 / 2) := by
      rw [← h1, Real.sqrt_sq (norm_nonneg _)]
    rw [h2]
    have : Real.sqrt (9 / 4 - e / 2) ≤ Real.sqrt (9 / 4 - E ^ 2 / 2) := Real.sqrt_le_sqrt (by linarith)
    linarith

/-- **The common hypotheses of the pieces from those of the statement** (`n ≥ 1`). -/
theorem exists_setup (hstab : QD.Stability.Stmt) (hM2 : QD.M2Ito.Stmt) (hIto : QD.ItoFormula.Stmt)
    (hMax : QD.M2Maximal.Stmt) (hEx : QD.ItoIntegralExists.Stmt) (hBRC : QD.BrownianRightCont.Stmt)
    (hIn : QD.M4InputsClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a)
    (hab : a ≤ b) (hb : b < 2) :
    ∃ ε₂₀ δ : ℝ, 0 < ε₂₀ ∧ 0 < δ ∧ ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (ν₀ L : ℝ) (n : ℕ) (Λ : Finset (Fin 3 → ℤ)) (c : Cond) (M : ℕ), 1 ≤ M → 1 ≤ n →
    ∀ (E η s₀ : ℝ) (sIn sFin : ℝ≥0) (cont : Bool) (J : ℝ) (T : Finset ℝ≥0) (qmax : ℝ≥0 → ℕ) (qmaxIn qpol qstar : ℕ)
      (Cd : ℝ) (further : List (ℕ × ℝ)),
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : Ω → Λ → ℂ)
      (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ)
      (Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gpre : ℝ≥0 → Ω → Λ → ℂ),
    M4.IsOrbitalSetting P ℱ c cstar n W (Set.Icc a b) ν₀ L ⟨E, η⟩ s₀ sIn sFin H₀ g₀ H' T →
    (cont = true → ∀ ω, M4.ContinuationSystem J L (M3.lengthR L ν₀) sIn T (H' sIn ω) qstar Cd further) →
    (cont = false → M4.JumpSystem (Λ := Λ) (M := M) ν₀ sFin L qpol qstar T qmax qmaxIn) →
    (∀ t ω, (∃ g', M4.IsStabilityBranch (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ g') →
      M4.IsStabilityBranch (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t ω)) →
    (∀ᵐ ω ∂P, ∀ t ∈ T, Tendsto (fun u => H' u ω) (𝓝[<] t) (𝓝 (Hpre t ω))) →
    (∀ t ∈ T, ∀ ω, (∃ g', M4.IsStabilityBranch (Hpre t ω) (walkMatrix c Λ) t ⟨E, η⟩ g') →
      M4.IsStabilityBranch (Hpre t ω) (walkMatrix c Λ) t ⟨E, η⟩ (gpre t ω)) →
    Setup cstar a b n c E η cont L (M3.lengthR L ν₀) ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T qmax P ℱ W H₀ g₀
      H' Hpre g gpre := by
  obtain ⟨C, C₀, ε₀, hC, hC₀, hε₀, hIn⟩ := hIn cstar hc0 hc1 a b ha hab hb
  obtain ⟨δ, hδ, hlam⟩ := exists_margin ha hab hb
  refine ⟨min ε₀ (δ / 4), δ, lt_min hε₀ (by positivity), hδ, fun ε₂ hε hε' ν₀ L n Λ c M hM hn E η s₀ sIn sFin cont J
    T qmax qmaxIn qpol qstar Cd further Ω mΩ P _ ℱ W H₀ g₀ H' g Hpre gpre hset hcs hjs hg hpre hgpre => ?_⟩
  obtain ⟨⟨-, -, hc, hdeg⟩, hcube, hW, hpar, hH₀m, hH₀, hpath⟩ := hset
  obtain ⟨hE, hη, hη1, hs₀, hs₀In, hsIF, hsF1, hsFη, hL, hν, -⟩ := hpar
  have hηr : (⟨E, η⟩ : ℂ).im = η := rfl
  have hEr : (⟨E, η⟩ : ℂ).re = E := rfl
  rw [hηr] at hη hη1 hsFη
  rw [hEr] at hE
  have hsIn : (sIn : ℝ) < sFin := hsIF
  have hsF1' : (sFin : ℝ) ≤ 1 := hsF1
  have hε0 : ε₂ ≤ ε₀ := hε'.trans (min_le_left _ _)
  have hεδ : ε₂ ≤ δ / 4 := hε'.trans (min_le_right _ _)
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  refine
    { hstab := hstab, hM2 := hM2, hIto := hIto, hMax := hMax, hEx := hEx, hBRC := hBRC, hc0 := hc0, hc1 := hc1,
      ha₀ := ha, hab₀ := hab, hb₀ := hb, hcube := hcube, hbox := isBox_of_isCubeOfSide hcube hn, hc := hc,
      hdeg := hdeg, hM := hM, hE := hE, hη := hη, hη1 := hη1, hR := Real.rpow_pos_of_pos (by linarith) _, hδ := hδ,
      hlam := hlam E hE, hε := by linarith, hL := by linarith, hcont := ?_, hjump := ?_,
      hsIn0 := ?_, hsIF := hsIF.le, hsF1 := hsF1, hsFη := hsFη, hs₀ := ⟨by linarith, by linarith⟩, hW := hW,
      hH₀m := hH₀m, hH₀ := fun ω => (hH₀ ω).1, hg₀ := fun ω => (hH₀ ω).2, hpath := hpath, hg := hg, hpre := hpre,
      hgpre := hgpre, hunit := ?_ }
  · intro h
    obtain ⟨-, -, -, -, -, -, hCd, hF⟩ := hcs h ω₀
    exact ⟨by linarith, fun F hF' => by linarith [(hF F hF').2]⟩
  · intro h
    obtain ⟨-, h1, h2, -, -, h3, -⟩ := hjs h
    exact ⟨by linarith, h2, h1, h3⟩
  · have : (0 : ℝ) < sIn := by linarith
    exact_mod_cast this
  · intro t H gg ht1 ht2 hH hbr hcore
    have ht2' : (t : ℝ) ≤ sFin := ht2
    have hpos : 0 < (1 - (t : ℝ)) + η := by
      rcases hη.lt_or_eq with h | h
      · linarith
      · have := hsFη h.symm
        linarith
    exact (hIn n Λ hcube c hc hdeg M hM t t.2 (ht2'.trans hsF1') E η hE hη hη1 hpos).2.2 H gg hH hbr ε₂ hε hε0
      hcore.2.2.1 hcore.2.2.2.1 |>.1

end QD.Persist
