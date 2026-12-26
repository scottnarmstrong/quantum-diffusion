module

public import QD.Statements.M4.M4DriftClaim
public import QD.Lib.OrbDisplaceZero
public import QD.Lib.ResolventDrift
public import QD.Lib.BranchRegularity.Limit
public import QD.Lib.MultiIndexZero

/-!
# The insertions of `𝒲` ((8.12), proof of Lemma 18.5) from `M4DriftClaim` at order `0`

`M4DriftClaim` with `C_q = 1`, `q_max = 0`, `γ ≡ 1`, `f = 1`: the displaced hypotheses reduce to `‖G'‖ ≤ R⁴h²` and
`‖Pₓ G'‖ + ‖G' Pₓ‖ ≤ R⁴h` for `G' ∈ {G, G^*}` (`displacedHyp_zero`), and the conclusion at `k = 0` is
`‖Pₓ 𝒲(G')‖, ‖𝒲(G') Pₓ‖ ≤ C'R^{200}υh³` (`drift_data`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.RowsEvolution

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The displaced hypotheses at order `0`. -/
lemma displacedHyp_zero {R υ h : ℝ} (hυ : υ ≤ 1) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hn : ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ‖G'‖ ≤ R ^ 4 * h ^ 2)
    (hs : ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ x,
      ‖siteProj M x * G'‖ + ‖G' * siteProj M x‖ ≤ R ^ 4 * h) :
    M3.DisplacedHyp 1 R 1 υ h (fun _ => (1 : ℝ)) 0 G := by
  have hz : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, orbDisplaceNorm (fun _ : ℕ => (1 : ℝ)) 0 Z = Z :=
    fun Z => QD.Lib.OrbDisplaceZero.orbDisplaceNorm_zero (γ := fun _ => (1 : ℝ)) rfl Z
  refine ⟨⟨fun _ => one_pos, rfl⟩, fun h0 => absurd h0 (by norm_num), fun k hk => ?_, le_rfl, by linarith,
    fun G' hG' k hk => ?_⟩
  · have hI : Finset.Iic (0 : Fin 3 → ℕ) = {0} := by
      ext k'
      simp only [Finset.mem_Iic, Finset.mem_singleton]
      constructor
      · intro hk'
        funext i
        exact Nat.le_zero.1 (hk' i)
      · rintro rfl
        exact le_rfl
    have h00 : (0 : Fin 3 → ℕ) - 0 = 0 := by funext i; simp
    rw [QD.Lib.MultiIndexZero.multiIndexAbs_eq_zero hk, hI, Finset.sum_singleton, h00, hI, Finset.sum_singleton, h00]
    simp [splitCoeff, multiIndexFact]
  · rw [QD.Lib.MultiIndexZero.multiIndexAbs_eq_zero hk, hz]
    simp only [QD.Lib.BranchRegularity.matOpNorm_eq_norm, mul_one, one_mul]
    exact ⟨hn G' hG', fun x => hs G' hG' x⟩

/-- **The insertions of `𝒲`** at one parameter, for both orientations. -/
theorem drift_data (hD : QD.M4DriftClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C L₀ ε₂₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧ ∃ C' : ℝ, 0 < C' ∧
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 →
    ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M →
    ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 →
    ∀ s₀ s : ℝ, 1 / 2 ≤ s₀ → s₀ ≤ s → s ≤ 1 →
    ∀ (H₀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ g : Λ → ℂ), H₀.IsHermitian → H'.IsHermitian →
      M4.IsStabilityBranch H₀ (walkMatrix c Λ) s₀ z g₀ → M4.IsStabilityBranch H' (walkMatrix c Λ) s z g →
    ∀ υ : ℝ, 0 < υ → υ ≤ 1 →
      let S := walkMatrix c Λ
      let G₀ := shiftedResolvent H₀ S s₀ z g₀
      let G := shiftedResolvent H' S s z g
      let h : ℝ := heightLength (1 - s) z.im
      let R := M3.lengthR L ν₀
      M4.BasicBounds n L R h G₀ G →
      (∀ x y, matOpNorm (block G x y) ≤ R ^ 2) → (∀ x, (R ^ 2)⁻¹ ≤ (g x).im ∧ (g x).im ≤ R ^ 2) →
      matOpNorm (twoRes G Gᴴ) ≤ 4 * h ^ 2 →
      matOpNorm (twoRes G G - walkKernel S s (scStieltjes z) (scStieltjes z)) ≤ ε₂ * h ^ 2 →
      (∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ‖G'‖ ≤ R ^ 4 * h ^ 2) →
      (∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ x,
        ‖siteProj M x * G'‖ + ‖G' * siteProj M x‖ ≤ R ^ 4 * h) →
      M3.FourthPowerHyp υ h G →
      ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ x,
        ‖siteProj M x * resolventDrift S s G'‖ ≤ C' * R ^ 200 * υ * h ^ 3 ∧
        ‖resolventDrift S s G' * siteProj M x‖ ≤ C' * R ^ 200 * υ * h ^ 3 := by
  obtain ⟨C, L₀, ε₂₀, hC, hL₀, hε, hD'⟩ := hD cstar hc0 hc1 a b ha hab hb
  obtain ⟨C', hC', hD''⟩ := hD' 1 one_pos
  refine ⟨C, L₀, ε₂₀, hC, hL₀, hε, C', hC', ?_⟩
  intro ν₀ hν0 hν1 L hL ε₂ hε0 hε1 n Λ hΛ c hc hdeg M hM z hz hzi hzi1 s₀ s hs₀ hs₀s hs1 H₀ H' g₀ g hH₀ hH'
    hg₀ hg υ hυ0 hυ1 S G₀ G h R hBB hblk hgim hX hXK hn hsite h4 G' hG' x
  have hzeq : (⟨z.re, z.im⟩ : ℂ) = z := Complex.eta z
  have hm : (if 0 < z.im then scStieltjes z else mscBoundary z.re) = scStieltjes z := by simp [hzi]
  have key := hD'' ν₀ hν0 hν1 L hL ε₂ hε0 hε1 n Λ hΛ c hc hdeg M hM z.re z.im hz hzi.le hzi1 s₀ s hs₀ hs₀s hs1
    (fun h0 => absurd h0 hzi.ne') H₀ H' g₀ g hH₀ hH' (by rwa [hzeq]) (by rwa [hzeq]) υ hυ0 hυ1
  simp only [hzeq, hm] at key
  have hdisp := displacedHyp_zero hυ1 hn hsite
  obtain ⟨-, -, hk⟩ := key hBB hblk hgim hX hXK 1 (fun _ => (1 : ℝ)) 0 hdisp h4 G' hG'
  have hz0 : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, orbDisplaceNorm (fun _ : ℕ => (1 : ℝ)) 0 Z = Z :=
    fun Z => QD.Lib.OrbDisplaceZero.orbDisplaceNorm_zero (γ := fun _ => (1 : ℝ)) rfl Z
  have h0 : multiIndexAbs (0 : Fin 3 → ℕ) ≤ 0 := by simp [multiIndexAbs]
  obtain ⟨-, hx, -⟩ := hk 0 h0
  have hx' := hx x
  simp only [hz0, ← QD.Lib.resolventDrift_eq, QD.Lib.BranchRegularity.matOpNorm_eq_norm, mul_one] at hx'
  exact ⟨by linarith [norm_nonneg (resolventDrift S s G' * siteProj M x)],
    by linarith [norm_nonneg (siteProj M x * resolventDrift S s G')]⟩

end QD.RowsEvolution
