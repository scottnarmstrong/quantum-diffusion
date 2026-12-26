module

public import QD.Proofs.M6Relative.RealLocal
public import QD.Proofs.M6Relative.GenericLoc
public import QD.Proofs.M6Relative.GenericHyps

/-!
# Lemma 10.7 at `η = 0`, Step 3 at one time: the cut coefficients of `𝒞_{τ'}` (proof of Lemma 10.7)

"We apply Lemma 7.10 … with `W = M` … and with `W = n + M` … the coefficients from a single group are supported, up to
an error `W^{-N_0}`, within distance `Cr(1 + log W)^C` of its chosen site in both indices."

`LocHyps … Wt K A q bw … s s' H' g`: the hypotheses of `real_local` at the scale `Wt` and band width `bw` (except the branch).
`LocHyps.mono`: the band exponent may be lowered. `RealLoc … p q Cp C`: the conclusion of `real_local` for one precision `p`
(`real_loc` gives it). `real_cuts`: two localizations, at `Wt₁` (`= M`, band `w₁ = h₀M^{0.001}`, precision `Wt₁^{-p₁}`) and `Wt₂`
(`= n + M`, band `w₂ = M^{2b+2}`, precision `Wt₂^{-p₂}`), fed to `cell_cuts`: for the cells of side `ℓ` and `U_j = cellBox ℓ D_j`
with `D_j ≥ C_{p,j}(w_j + diam)(1 + log Wt_j)^{C_j}`, the middle cut of the box noise has variance `≤ 5M²·4ℓ³(2Wt₁^{-p₁})²` and
of the box drift norm `≤ 4ℓ³·2Wt₁^{-p₁}`, the outer cut the same with `Wt₂`, `p₂`: the cut part of the `hco` of `horizon_run`.
The two precisions are separate: `D₂` carries `(1 + log(n + M))^{C₂}` with `C₂` chosen after `p₂`, so the middle precision `p₁`
(which must beat `N₂² = (ℓ + 2D₂)⁶`) is chosen after `C₂` (one `p` for both scales would be circular).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Relative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The hypotheses of `real_local` at the scale `Wt`, band width `bw` and band exponent `q`, other than the branch. -/
def LocHyps (cd : Cond) (Λ : Finset (Fin 3 → ℤ)) (Wt K A q bw E s s' : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g : Λ → ℂ) : Prop :=
  let S := walkMatrix cd Λ
  let G := shiftedResolvent H' S s ⟨E, 0⟩ g
  matOpNorm G ≤ Wt ^ K ∧ M3.HasBlockSumBandApprox bw (Wt ^ (-q)) G ∧
  (∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
    Lib.Locality.NormInv Wt K A (1 - ((1 - s : ℝ) : ℂ) • (twoRes G' G' * cplx S))) ∧
  Lib.Locality.NormInv Wt K A (1 - ((s' - s : ℝ) : ℂ) • (twoRes G Gᴴ * cplx S)) ∧
  Lib.Locality.NormInv Wt K A (1 - ((s' - s : ℝ) : ℂ) • (cplx S * twoRes G Gᴴ)) ∧
  matOpNorm (transformT (cellAverage (M6.singletonGrid Λ)) (1 - s') 0 (pairStar ⟨E, 0⟩)
    (M7.contPoint S s s' G Gᴴ).1) ≤ Wt ^ K ∧
  Lib.Locality.NormInv Wt K A (1 + ((1 - s' : ℝ) : ℂ) • (continuation S (s' - s) (twoRes G Gᴴ) * (1 - cplx S)))

/-- Band errors are monotone: `LocHyps` at band exponent `q'` gives it at `q ≤ q'` (for `1 ≤ Wt`). -/
lemma LocHyps.mono {cd : Cond} {Wt K A q q' bw E s s' : ℝ} {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (h : LocHyps cd Λ Wt K A q' bw E s s' H' g) (hW : 1 ≤ Wt) (hq : q ≤ q') : LocHyps cd Λ Wt K A q bw E s s' H' g := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, band_mono h2 (Real.rpow_le_rpow_of_exponent_le hW (neg_le_neg hq)), h3⟩

/-- The conclusion of `real_local` for the precision `p`, with band exponent `q` and width constants `Cp`, `C`. -/
def RealLoc (cstar a b' K A p q Cp C : ℝ) : Prop :=
  ∀ Wt : ℝ, 2 ≤ Wt → ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ Wt ^ K → ∀ E : ℝ, E ∈ Set.Icc a b' →
  ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ 1 →
  ∀ (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ), H'.IsHermitian → ∀ bw : ℝ, 1 ≤ bw →
  IsPositiveBranch H' (walkMatrix cd Λ) s E g → ((1 - s' : ℝ) : ℂ) * pairStar ⟨E, 0⟩ ≠ 0 →
  LocHyps cd Λ Wt K A q bw E s s' H' g →
  ∀ r : Root Λ,
    (∀ ι ∈ M7.directionSet r, LocNear (Cp * (bw + M3.gridDiameter (M6.singletonGrid Λ)) * (1 + Real.log Wt) ^ C)
      (Wt ^ (-p)) r.site.1 (M7.comparisonNoise (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) 0
        (pairStar ⟨E, 0⟩) s s' (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g)
        (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g)ᴴ ι)) ∧
    LocNear (Cp * (bw + M3.gridDiameter (M6.singletonGrid Λ)) * (1 + Real.log Wt) ^ C) (Wt ^ (-p)) r.site.1
      (M7.comparisonRootDrift (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) 0 (pairStar ⟨E, 0⟩) s s'
        (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g) (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g)ᴴ r)

/-- **Lemma 7.10 for `𝒞_{τ'}`** in the form `RealLoc`. -/
theorem real_loc (hLoc : QD.M2Locality.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b' : ℝ}
    (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {K A : ℝ} (hK : 1 ≤ K) (hA : 1 ≤ A) {p : ℝ} (hp : 0 < p) :
    ∃ q : ℝ, 0 < q ∧ ∃ Cp C : ℝ, 0 < Cp ∧ 0 < C ∧ RealLoc cstar a b' K A p q Cp C := by
  obtain ⟨q, hq, Cp, C, hCp, hC, h⟩ := real_local hLoc hc0 hc1 ha hab hb' hK hA hp
  refine ⟨q, hq, Cp, C, hCp, hC, ?_⟩
  intro Wt hW n Λ hΛ cd hcd hdeg M hM hMW E hE s s' hs hss' hs' H' g hH bw hbw hbr hvs hyp
  obtain ⟨hG, hband, hjac, hR, hR', hT, hU⟩ := hyp
  exact h Wt hW n Λ hΛ cd hcd hdeg M hM hMW E hE s s' hs hss' hs' H' g hH bw hbw hbr hG hband hjac hR hR' hvs hT hU

/-- **Step 3 for `𝒞_{τ'}` at one time**: two localizations, at `Wt₁` (precision `Wt₁^{-p₁}`) and `Wt₂` (precision
`Wt₂^{-p₂}`), and the cut coefficients of every cell of side `ℓ`, with `U_j = cellBox ℓ D_j`, `D_j` at least the width at
the scale `Wt_j`. -/
theorem real_cuts {cstar a b' K A p₁ q₁ Cp₁ C₁ p₂ q₂ Cp₂ C₂ : ℝ} (h₁ : RealLoc cstar a b' K A p₁ q₁ Cp₁ C₁)
    (h₂ : RealLoc cstar a b' K A p₂ q₂ Cp₂ C₂) {Wt₁ Wt₂ : ℝ} (hW₁ : 2 ≤ Wt₁) (hW₂ : 2 ≤ Wt₂) {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) (cd : Cond) (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M)
    (hM₁ : (M : ℝ) ≤ Wt₁ ^ K) (hM₂ : (M : ℝ) ≤ Wt₂ ^ K) {E : ℝ} (hE : E ∈ Set.Icc a b') {s s' : ℝ} (hs : 0 ≤ s)
    (hss' : s ≤ s') (hs' : s' ≤ 1) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) (hH : H'.IsHermitian)
    (hbr : IsPositiveBranch H' (walkMatrix cd Λ) s E g) (hvs : ((1 - s' : ℝ) : ℂ) * pairStar ⟨E, 0⟩ ≠ 0)
    {w₁ w₂ : ℝ} (hw₁ : 1 ≤ w₁) (hw₂ : 1 ≤ w₂)
    (l₁ : LocHyps cd Λ Wt₁ K A q₁ w₁ E s s' H' g) (l₂ : LocHyps cd Λ Wt₂ K A q₂ w₂ E s s' H' g)
    {ℓ D₁ D₂ : ℕ} (hℓ : 0 < ℓ) (hD : D₁ ≤ D₂)
    (hL₁ : Cp₁ * (w₁ + M3.gridDiameter (M6.singletonGrid Λ)) * (1 + Real.log Wt₁) ^ C₁ ≤ D₁)
    (hL₂ : Cp₂ * (w₂ + M3.gridDiameter (M6.singletonGrid Λ)) * (1 + Real.log Wt₂) ^ C₂ ≤ D₂) (b : Cell Λ ℓ) :
    let N := M7.comparisonNoise (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) 0 (pairStar ⟨E, 0⟩) s s'
      (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g) (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g)ᴴ
    let R := M7.comparisonRootDrift (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) 0 (pairStar ⟨E, 0⟩) s s'
      (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g) (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g)ᴴ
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
    (h₁ Wt₁ hW₁ n Λ hΛ cd hcd hdeg M hM hM₁ E hE s s' hs hss' hs' H' g hH w₁ hw₁ hbr hvs l₁)
    (h₂ Wt₂ hW₂ n Λ hΛ cd hcd hdeg M hM hM₂ E hE s s' hs hss' hs' H' g hH w₂ hw₂ hbr hvs l₂) b

end QD.M6Relative
