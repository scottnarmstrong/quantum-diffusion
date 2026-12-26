module

public import QD.Lib.M9FullCore.Rows
public import QD.Lib.M6Path
public import QD.Lib.RangeOne
public import QD.Statements.M2.M2Agreement

/-!
# Lemma 14.20: Lemma 6.17 for the cube and an inward subcube (Step 1)

proof of Lemma 14.20: "Lemma 6.17 applies with the subcube sites at distance at least two from every
artificial face, since both sets of rows agree there". For the cube `cube a₀ n`, the inward subcube of side `m` at `x`, the
Brownian inputs `H₁, H₂` at the same time with `‖Hᵢ‖ ≤ J`, and upper solutions at `z = E + iJ^{-10}`: the a priori bounds
`‖Gᵢ‖ ≤ J^{10}`, `Im gᵢ ≥ cJ^{-30}` and, at every site `y` of the subcube within `ρ` of `x` where `2J^{52} + ρ + 2 ≤ ⌊(m+1)/2⌋`,
the agreement of `g` and of the row and column of `G₁ - ext G₂` up to `C_N n^{-N}` (`agreement_inward`). The region `𝒜` is
`Rows.agreeSites`, the rows hypothesis `Rows.rows_agree`, the distance hypothesis `Rows.far_from_agree`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

/-- **Lemma 6.17 for the cube and an inward subcube.** -/
theorem agreement_inward (hAgr : QD.M2Agreement.Stmt) {B : ℝ} (hB : 1 ≤ B) :
    ∃ c J₀ : ℝ, 0 < c ∧ 0 < J₀ ∧ ∀ N : ℝ, 0 < N → ∃ CN : ℝ, 0 < CN ∧
    ∀ (J : ℝ) (n : ℕ), J₀ ≤ J → 1 ≤ n → (n : ℝ) ≤ J ^ (B ^ 3) →
    ∀ (a₀ x : Fin 3 → ℤ) (m : ℕ) (hm : m ≤ n),
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
    ∀ c' : Cond, (∀ x j, cstar ≤ c' x j) → (∀ x, c'.degree x ≤ 1 / 2) →
    ∀ (M : ℕ), 1 ≤ M → ∀ {Ω : Type*} (W : LatticeDirection M → NNReal → Ω → ℝ) (t : NNReal) (ω : Ω),
    matOpNorm (hermitianBM (walkMatrix c' (cube a₀ n)) W t ω) ≤ J →
    matOpNorm (hermitianBM (walkMatrix c' (inwardSubcube a₀ n x m)) W t ω) ≤ J →
    ∀ (E : ℝ) (g₁ : cube a₀ n → ℂ) (g₂ : inwardSubcube a₀ n x m → ℂ), |E| ≤ 2 →
    IsUpperSolution (hermitianBM (walkMatrix c' (cube a₀ n)) W t ω) (walkMatrix c' (cube a₀ n)) (1 - J ^ (-2 : ℝ))
      ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) g₁ →
    IsUpperSolution (hermitianBM (walkMatrix c' (inwardSubcube a₀ n x m)) W t ω)
      (walkMatrix c' (inwardSubcube a₀ n x m)) (1 - J ^ (-2 : ℝ))
      ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) g₂ →
    let G₁ := shiftedResolvent (hermitianBM (walkMatrix c' (cube a₀ n)) W t ω) (walkMatrix c' (cube a₀ n))
      (1 - J ^ (-2 : ℝ)) ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) g₁
    let G₂ := shiftedResolvent (hermitianBM (walkMatrix c' (inwardSubcube a₀ n x m)) W t ω)
      (walkMatrix c' (inwardSubcube a₀ n x m)) (1 - J ^ (-2 : ℝ))
      ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) g₂
    (matOpNorm G₁ ≤ J ^ (10 : ℝ) ∧ matOpNorm G₂ ≤ J ^ (10 : ℝ) ∧
      (∀ y, c * J ^ (-30 : ℝ) ≤ (g₁ y).im) ∧ ∀ y, c * J ^ (-30 : ℝ) ≤ (g₂ y).im) ∧
    ∀ ρ : ℝ, 2 * J ^ (52 : ℝ) + ρ + 2 ≤ (((m + 1) / 2 : ℕ) : ℝ) →
    ∀ y : inwardSubcube a₀ n x m, (supDist y.1 x : ℝ) ≤ ρ →
      ‖g₂ y - g₁ ⟨y.1, inwardSubcube_subset x hm y.2⟩‖ +
          matOpNorm (siteProj M (⟨y.1, inwardSubcube_subset x hm y.2⟩ : cube a₀ n) * (G₁ - extendByZero G₂)) +
          matOpNorm ((G₁ - extendByZero G₂) * siteProj M (⟨y.1, inwardSubcube_subset x hm y.2⟩ : cube a₀ n)) ≤
        CN * (n : ℝ) ^ (-N) := by
  obtain ⟨c, J₀, hc, hJ₀, hN⟩ := hAgr B hB
  refine ⟨c, J₀, hc, hJ₀, fun N hN0 => ?_⟩
  obtain ⟨CN, hCN, hmain⟩ := hN N hN0
  refine ⟨CN, hCN, ?_⟩
  intro J n hJ hn hnJ a₀ x m hm cstar hc0 hc1 c' hc' hdeg M hM Ω W t ω hH₁ hH₂ E g₁ g₂ hE hg₁ hg₂
  have h := inwardSubcube_subset (a₀ := a₀) x hm
  have hA := hmain J n hJ hn hnJ (cube a₀ n) (inwardSubcube a₀ n x m) h n m ⟨_, rfl⟩
    (isCubeOfSide_inwardSubcube a₀ n x m) le_rfl hm cstar hc0 hc1 c' c' hc' hdeg hc' hdeg M hM
    (hermitianBM (walkMatrix c' (cube a₀ n)) W t ω) (hermitianBM (walkMatrix c' (inwardSubcube a₀ n x m)) W t ω)
    (QD.Lib.M6Path.isHermitian_input _ _) (QD.Lib.M6Path.isHermitian_input _ _)
    (QD.Lib.RangeOne.isRangeOne_sum_direction _ _) (QD.Lib.RangeOne.isRangeOne_sum_direction _ _) hH₁ hH₂ E g₁ g₂ hE
    hg₁ hg₂ (agreeSites (cube a₀ n) (inwardSubcube a₀ n x m)) (agreeSites_subset _ _)
    (fun y hy w => rows_agree h c' W t ω y hy w)
  obtain ⟨hbd, -, hag⟩ := hA
  refine ⟨hbd, fun ρ hρ y hy => hag y fun w hw hwA => ?_⟩
  exact far_from_agree hy hρ w hw hwA

end QD.Lib.M9FullCore
