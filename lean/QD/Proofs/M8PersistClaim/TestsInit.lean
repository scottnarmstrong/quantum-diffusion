module

public import QD.Proofs.M8PersistClaim.TestsP3

/-!
# The tests after a small correction (§13.3)

"At `s₀+`, Lemma 13.4 and the same bounds give all four tests with ratios `o(1)`." If the tests with jumps hold with a
factor `θ ≤ 1/16` before a correction, and the four normalized tests jump by at most `ε ≤ 1/1000` (`StepBounds`), then the tests
with factor `1/8` hold after it, for the orders up to `q_max - 3` (`jumpTests_after`). The Schatten ratio is squared, so it
becomes at most `θ² + ε ≤ 1/64`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma le_of_abs_sub {a b ε c : ℝ} (h : |a - b| ≤ ε) (hb : b ≤ c) : a ≤ c + ε := by
  linarith [(abs_le.1 h).2]

lemma norm_normBlock (b : ℝ) (hb : 0 < b) (Gk : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    matOpNorm (M4.normBlock b Gk x y) = b⁻¹ * ‖block Gk x y‖ := by
  rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm, M4.normBlock, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

variable {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L η t θ ε : ℝ}
  {qpol qstar qm : ℕ}

/-- The tests after the correction in one orientation. -/
lemma tests_after_ori (hL : 0 < L) (hh : 0 < heightLength (1 - t) η)
    (hU : ∀ x₀ ψ, M3.IsUnitVec ψ → 0 < M4.testU G₀ x₀ ψ) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 16) (hε : ε ≤ 1 / 1000)
    (hpre : M4.JumpTests θ S g₀ G₀ G L η t qpol qstar qm)
    (hstep : StepBounds S g₀ G₀ L η t qpol qstar (qm - 3) G G' ε) (adj : Bool) :
    let G1 := if adj then G'ᴴ else G'
    (∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ →
      M4.FourthPowerTest (1 / 8) (M4.wJump L (heightLength (1 - t) η)) G1 x₀ ψ ∧
        ∀ p ∈ M4.jumpTested L (heightLength (1 - t) 0) qstar (qm - 3),
          M4.ColumnTest (1 / 8) (heightLength (1 - t) η) S g₀ G₀ (orbDisplaceNorm p.1 p.2 G1) x₀ ψ) ∧
    ∀ p ∈ M4.jumpTested L (heightLength (1 - t) 0) qstar (qm - 3), M4.BlockTest (1 / 8) (M4.bJump L) (orbDisplaceNorm p.1 p.2 G1) ∧
      ∀ Λ' ∈ ({Λ} : Set (Finset (Fin 3 → ℤ))),
        M4.SchattenTest (1 / 8) (M4.fJump L) (heightLength (1 - t) η) qpol (M4.weightedDisplaced S g₀ p.1 p.2 G1) Λ' := by
  dsimp only
  obtain ⟨h1, h2⟩ := hpre _ (QD.M8PersistClaim.ori_mem adj G)
  obtain ⟨hs1, hs2⟩ := hstep adj
  set hh' := heightLength (1 - t) η
  have hw : 0 < M4.wJump L hh' := by unfold M4.wJump; positivity
  have hb : 0 < M4.bJump L := by unfold M4.bJump; positivity
  have hfh : 0 < M4.fJump L * hh' ^ 2 := by unfold M4.fJump; positivity
  have hθε : θ + ε ≤ 1 / 8 := by linarith
  refine ⟨fun x₀ ψ hψ => ⟨?_, fun p hp => ?_⟩, fun p hp => ⟨fun x y => ?_, fun Λ' hΛ' => ?_⟩⟩
  · have hp : M4.normFourth (M4.wJump L hh') (if adj then Gᴴ else G) x₀ ψ ≤ θ := by
      unfold M4.normFourth; rw [div_le_iff₀ hw]; exact (h1 x₀ ψ hψ).1
    have h := le_of_abs_sub (hs1 x₀ ψ hψ).1 hp
    unfold M4.normFourth at h
    rw [div_le_iff₀ hw] at h
    exact h.trans (mul_le_mul_of_nonneg_right hθε hw.le)
  · obtain ⟨γ, k⟩ := p
    obtain ⟨hγ, hk1, hk2⟩ := hp
    simp only at hγ hk1 hk2
    subst hγ
    have hc : 0 < hh' ^ 2 * M4.testU G₀ x₀ ψ := mul_pos (by positivity) (hU x₀ ψ hψ)
    have hp : M4.normColumn hh' S g₀ G₀ (orbDisplaceNorm (M3.jumpDenominators L (heightLength (1 - t) 0) qstar) k
        (if adj then Gᴴ else G)) x₀ ψ ≤ θ := by
      unfold M4.normColumn; rw [div_le_iff₀ hc]
      exact (h1 x₀ ψ hψ).2 (M3.jumpDenominators L (heightLength (1 - t) 0) qstar, k) (mem_jumpTested hk1 hk2)
    have h := le_of_abs_sub ((hs1 x₀ ψ hψ).2 k hk1 hk2) hp
    unfold M4.normColumn at h
    rw [div_le_iff₀ hc] at h
    exact h.trans (mul_le_mul_of_nonneg_right hθε hc.le)
  · obtain ⟨γ, k⟩ := p
    obtain ⟨hγ, hk1, hk2⟩ := hp
    simp only at hγ hk1 hk2
    subst hγ
    have hp := (h2 _ (mem_jumpTested hk1 hk2)).1 x y
    have h := (hs2 k hk1 hk2).2 x y
    set γ := M3.jumpDenominators L (heightLength (1 - t) 0) qstar
    set B := M4.normBlock (M4.bJump L) (orbDisplaceNorm γ k (if adj then Gᴴ else G)) x y
    set B' := M4.normBlock (M4.bJump L) (orbDisplaceNorm γ k (if adj then G'ᴴ else G')) x y
    rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm] at h
    have h' : ‖B'‖ ≤ ‖B‖ + ε := (norm_le_norm_add_norm_sub' B' B).trans (by linarith)
    have eB : ‖B‖ = (M4.bJump L)⁻¹ * ‖block (orbDisplaceNorm γ k (if adj then Gᴴ else G)) x y‖ := by
      rw [← QD.Lib.BranchRegularity.matOpNorm_eq_norm, norm_normBlock _ hb]
    have eB' : ‖B'‖ = (M4.bJump L)⁻¹ * ‖block (orbDisplaceNorm γ k (if adj then G'ᴴ else G')) x y‖ := by
      rw [← QD.Lib.BranchRegularity.matOpNorm_eq_norm, norm_normBlock _ hb]
    rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm] at hp
    have hq : (M4.bJump L)⁻¹ * ‖block (orbDisplaceNorm γ k (if adj then Gᴴ else G)) x y‖ ≤ θ := by
      rw [inv_mul_le_iff₀ hb]; linarith
    have h3 : (M4.bJump L)⁻¹ * ‖block (orbDisplaceNorm γ k (if adj then G'ᴴ else G')) x y‖ ≤ 1 / 8 := by
      rw [← eB']; rw [eB] at h'; linarith
    rw [inv_mul_le_iff₀ hb] at h3
    change matOpNorm (block (orbDisplaceNorm γ k (if adj then G'ᴴ else G')) x y) ≤ 1 / 8 * M4.bJump L
    rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm]
    linarith
  · obtain ⟨γ, k⟩ := p
    obtain ⟨hγ, hk1, hk2⟩ := hp
    simp only at hγ hk1 hk2
    subst hγ
    rw [Set.mem_singleton_iff] at hΛ'
    rw [hΛ']
    have hp := (h2 _ (mem_jumpTested hk1 hk2)).2 Λ rfl
    have h := (hs2 k hk1 hk2).1
    unfold M4.SchattenTest at hp ⊢
    rw [orbProjSet_self, Matrix.one_mul, Matrix.mul_one, max_self] at hp ⊢
    rw [normSchatten_self, normSchatten_self] at h
    set a := schattenNorm (2 * qpol) (M4.weightedDisplaced S g₀ (M3.jumpDenominators L (heightLength (1 - t) 0) qstar) k
      (if adj then Gᴴ else G))
    set a' := schattenNorm (2 * qpol) (M4.weightedDisplaced S g₀ (M3.jumpDenominators L (heightLength (1 - t) 0) qstar) k
      (if adj then G'ᴴ else G'))
    set c := M4.fJump L * hh' ^ 2
    have ha0 : 0 ≤ a := QD.Lib.SchattenNorm.schattenNorm_nonneg _ _
    have ha'0 : 0 ≤ a' := QD.Lib.SchattenNorm.schattenNorm_nonneg _ _
    have hc2 : 0 < c ^ 2 := by positivity
    have hq : a ^ 2 / c ^ 2 ≤ θ ^ 2 := by
      rw [div_le_iff₀ hc2, ← mul_pow]; exact pow_le_pow_left₀ ha0 hp 2
    have h3 : a' ^ 2 / c ^ 2 ≤ θ ^ 2 + ε := le_of_abs_sub h hq
    rw [div_le_iff₀ hc2] at h3
    have h4 : a' ^ 2 ≤ (1 / 8 * c) ^ 2 := by
      rw [mul_pow]
      have : θ ^ 2 ≤ 1 / 256 := by nlinarith
      nlinarith
    exact (pow_le_pow_iff_left₀ ha'0 (by positivity) (by norm_num)).1 h4

/-- **The tests with factor `1/8` after a small correction.** -/
theorem jumpTests_after (hL : 0 < L) (hh : 0 < heightLength (1 - t) η)
    (hU : ∀ x₀ ψ, M3.IsUnitVec ψ → 0 < M4.testU G₀ x₀ ψ) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 16) (hε : ε ≤ 1 / 1000)
    (hpre : M4.JumpTests θ S g₀ G₀ G L η t qpol qstar qm)
    (hstep : StepBounds S g₀ G₀ L η t qpol qstar (qm - 3) G G' ε) :
    M4.JumpTests (1 / 8) S g₀ G₀ G' L η t qpol qstar (qm - 3) := by
  intro G'' hG''
  rcases hG'' with rfl | hG''
  · exact tests_after_ori hL hh hU hθ0 hθ hε hpre hstep false
  · rw [Set.mem_singleton_iff] at hG''
    subst hG''
    exact tests_after_ori hL hh hU hθ0 hθ hε hpre hstep true

end QD.M8PersistClaim
