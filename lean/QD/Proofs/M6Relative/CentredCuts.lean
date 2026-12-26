module

public import QD.Proofs.M6Relative.CentredLocal
public import QD.Proofs.M6Relative.GenericLoc

/-!
# Lemma 10.7, Step 3 for `C°_{τ'}` at one time: the cut coefficients

"We apply Lemma 7.10 … Here `W = M` or `n + M`, and for each fixed `N₀` we take `N` sufficiently large."

`CircLocHyps … Wt K A q bw 𝒢 z s s' H' g`: the hypotheses of `circ_local` at the scale `Wt` and band width `bw`, other than the
branch and `Δ + τ'v_* ≠ 0`. `CircLoc … p q Cp C`: the conclusion of `circ_local` for one choice of `p` (`circ_loc` gives it).
`circ_cuts`: two localizations, at `Wt₁` (precision `Wt₁^{-p₁}`) and `Wt₂` (precision `Wt₂^{-p₂}`), fed to `cell_cuts`. The two
precisions are chosen separately: the width at `Wt₂ = n + M` carries `(1 + log Wt₂)^{C₂}`, `C₂` depending on `p₂`, so the middle
precision `p₁` must be chosen after `C₂` (one `p` for both scales is circular).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Relative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The hypotheses of `circ_local` at the scale `Wt`, band width `bw` and band exponent `q`, other than the branch and the
nonzero scalar. -/
def CircLocHyps (cd : Cond) (Λ : Finset (Fin 3 → ℤ)) (𝒢 : Finpartition Λ) (Wt K A q bw : ℝ) (z : ℂ) (s s' : ℝ)
    (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Prop :=
  let S := walkMatrix cd Λ
  let G := shiftedResolvent H' S s z g
  matOpNorm G ≤ Wt ^ K ∧ M3.HasBlockSumBandApprox bw (Wt ^ (-q)) G ∧
  (∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
    Lib.Locality.NormInv Wt K A (1 - ((1 - s : ℝ) : ℂ) • (twoRes G' G' * cplx S))) ∧
  Lib.Locality.NormInv Wt K A (1 - ((s' - s : ℝ) : ℂ) • (twoRes G Gᴴ * cplx S)) ∧
  Lib.Locality.NormInv Wt K A (1 - ((s' - s : ℝ) : ℂ) • (cplx S * twoRes G Gᴴ)) ∧
  matOpNorm (transformT (cellAverage 𝒢) (1 - s') (specGap z (conj z)) (pairStar z) (M7.contPoint S s s' G Gᴴ).1) ≤ Wt ^ K

/-- The conclusion of `circ_local` for the precision `p`, with band exponent `q` and width constants `Cp`, `C`. -/
def CircLoc (cstar a b' K A p q Cp C : ℝ) : Prop :=
  ∀ Wt : ℝ, 2 ≤ Wt → ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ Wt ^ K → ∀ (𝒢 : Finpartition Λ) (z : ℂ), z.re ∈ Set.Icc a b' → 0 ≤ z.im → z.im ≤ 1 →
  ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ 1 →
  ∀ (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ), H'.IsHermitian → ∀ bw : ℝ, 1 ≤ bw →
  (if 0 < z.im then IsUpperSolution H' (walkMatrix cd Λ) s z g else IsPositiveBranch H' (walkMatrix cd Λ) s z.re g) →
  specGap z (conj z) + ((1 - s' : ℝ) : ℂ) * pairStar z ≠ 0 →
  CircLocHyps cd Λ 𝒢 Wt K A q bw z s s' H' g →
  ∀ r : Root Λ,
    (∀ ι ∈ M7.directionSet r, LocNear (Cp * (bw + M3.gridDiameter 𝒢) * (1 + Real.log Wt) ^ C)
      (Wt ^ (-p)) r.site.1 (M7.centredCircNoise (walkMatrix cd Λ) (cellAverage 𝒢) (specGap z (conj z))
        (pairStar z) s s' (shiftedResolvent H' (walkMatrix cd Λ) s z g)
        (shiftedResolvent H' (walkMatrix cd Λ) s z g)ᴴ ι)) ∧
    LocNear (Cp * (bw + M3.gridDiameter 𝒢) * (1 + Real.log Wt) ^ C) (Wt ^ (-p)) r.site.1
      (M7.centredCircRootDrift (walkMatrix cd Λ) (cellAverage 𝒢) (specGap z (conj z)) (pairStar z) s s'
        (shiftedResolvent H' (walkMatrix cd Λ) s z g) (shiftedResolvent H' (walkMatrix cd Λ) s z g)ᴴ r)

/-- **Lemma 7.10 for `C°_{τ'}`** in the form `CircLoc`. -/
theorem circ_loc (hLoc : QD.M2Locality.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b' : ℝ}
    (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {K A : ℝ} (hK : 1 ≤ K) (hA : 1 ≤ A) {p : ℝ} (hp : 0 < p) :
    ∃ q : ℝ, 0 < q ∧ ∃ Cp C : ℝ, 0 < Cp ∧ 0 < C ∧ CircLoc cstar a b' K A p q Cp C := by
  obtain ⟨q, hq, Cp, C, hCp, hC, h⟩ := circ_local hLoc hc0 hc1 ha hab hb' hK hA hp
  refine ⟨q, hq, Cp, C, hCp, hC, ?_⟩
  intro Wt hW n Λ hΛ cd hcd hdeg M hM hMW 𝒢 z hz hη0 hη1 s s' hs hss' hs' H' g hH bw hbw hbr hvs hyp
  obtain ⟨hG, hband, hjac, hR, hR', hT⟩ := hyp
  exact h Wt hW n Λ hΛ cd hcd hdeg M hM hMW 𝒢 z hz hη0 hη1 s s' hs hss' hs' H' g hH bw hbw
    (stabilityBranch_of_if hη0 hbr) hG hband hjac hR hR' hvs hT

/-- **Step 3 for `C°_{τ'}` at one time**: two localizations and the cut coefficients of every cell of side `ℓ`, with
`U_j = cellBox ℓ D_j`, `D_j` at least the width at the scale `Wt_j`. -/
theorem circ_cuts {cstar a b' K A p₁ q₁ Cp₁ C₁ p₂ q₂ Cp₂ C₂ : ℝ} (h₁ : CircLoc cstar a b' K A p₁ q₁ Cp₁ C₁)
    (h₂ : CircLoc cstar a b' K A p₂ q₂ Cp₂ C₂) {Wt₁ Wt₂ : ℝ} (hW₁ : 2 ≤ Wt₁) (hW₂ : 2 ≤ Wt₂) {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) (cd : Cond) (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M)
    (hM₁ : (M : ℝ) ≤ Wt₁ ^ K) (hM₂ : (M : ℝ) ≤ Wt₂ ^ K) (𝒢 : Finpartition Λ) (z : ℂ) (hz : z.re ∈ Set.Icc a b')
    (hη0 : 0 ≤ z.im) (hη1 : z.im ≤ 1) {s s' : ℝ} (hs : 0 ≤ s) (hss' : s ≤ s') (hs' : s' ≤ 1)
    (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) (hH : H'.IsHermitian)
    (hbr : if 0 < z.im then IsUpperSolution H' (walkMatrix cd Λ) s z g else IsPositiveBranch H' (walkMatrix cd Λ) s z.re g)
    (hvs : specGap z (conj z) + ((1 - s' : ℝ) : ℂ) * pairStar z ≠ 0) {w₁ w₂ : ℝ} (hw₁ : 1 ≤ w₁) (hw₂ : 1 ≤ w₂)
    (l₁ : CircLocHyps cd Λ 𝒢 Wt₁ K A q₁ w₁ z s s' H' g) (l₂ : CircLocHyps cd Λ 𝒢 Wt₂ K A q₂ w₂ z s s' H' g)
    {ℓ D₁ D₂ : ℕ} (hℓ : 0 < ℓ) (hD : D₁ ≤ D₂)
    (hL₁ : Cp₁ * (w₁ + M3.gridDiameter 𝒢) * (1 + Real.log Wt₁) ^ C₁ ≤ D₁)
    (hL₂ : Cp₂ * (w₂ + M3.gridDiameter 𝒢) * (1 + Real.log Wt₂) ^ C₂ ≤ D₂) (b : Cell Λ ℓ) :
    let N := M7.centredCircNoise (walkMatrix cd Λ) (cellAverage 𝒢) (specGap z (conj z)) (pairStar z) s s'
      (shiftedResolvent H' (walkMatrix cd Λ) s z g) (shiftedResolvent H' (walkMatrix cd Λ) s z g)ᴴ
    let R := M7.centredCircRootDrift (walkMatrix cd Λ) (cellAverage 𝒢) (specGap z (conj z)) (pairStar z) s s'
      (shiftedResolvent H' (walkMatrix cd Λ) s z g) (shiftedResolvent H' (walkMatrix cd Λ) s z g)ᴴ
    familyVariance (fun ι : CubeDirection Λ M => (Matrix.of (midCut (cellBox ℓ D₁ b.1) (cellBox ℓ D₂ b.1)
        (if rootCell ℓ ι.root = b then Matrix.of.symm (N ι) else 0)) : Matrix Λ Λ ℂ)) ≤
      5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * Wt₁ ^ (-p₁)) ^ 2 ∧
    ‖(Matrix.of (midCut (cellBox ℓ D₁ b.1) (cellBox ℓ D₂ b.1)
        (∑ r ∈ Finset.univ.filter (fun r => rootCell ℓ r = b), Matrix.of.symm (R r))) : Matrix Λ Λ ℂ)‖ ≤
      4 * ℓ ^ 3 * (2 * Wt₁ ^ (-p₁)) ∧
    familyVariance (fun ι : CubeDirection Λ M => (Matrix.of (outCut (cellBox ℓ D₂ b.1)
        (if rootCell ℓ ι.root = b then Matrix.of.symm (N ι) else 0)) : Matrix Λ Λ ℂ)) ≤
      5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * Wt₂ ^ (-p₂)) ^ 2 ∧
    ‖(Matrix.of (outCut (cellBox ℓ D₂ b.1)
        (∑ r ∈ Finset.univ.filter (fun r => rootCell ℓ r = b), Matrix.of.symm (R r))) : Matrix Λ Λ ℂ)‖ ≤
      4 * ℓ ^ 3 * (2 * Wt₂ ^ (-p₂)) :=
  cell_cuts hℓ hD _ _ hL₁ hL₂ (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
    (h₁ Wt₁ hW₁ n Λ hΛ cd hcd hdeg M hM hM₁ 𝒢 z hz hη0 hη1 s s' hs hss' hs' H' g hH w₁ hw₁ hbr hvs l₁)
    (h₂ Wt₂ hW₂ n Λ hΛ cd hcd hdeg M hM hM₂ 𝒢 z hz hη0 hη1 s s' hs hss' hs' H' g hH w₂ hw₂ hbr hvs l₂) b

end QD.M6Relative
