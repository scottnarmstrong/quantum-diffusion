module

public import QD.Proofs.M9Cells.Local

/-!
# The good pair from Lemma 9.13 on the auxiliary cube, and the locality of the event

proof of Lemma 14.5: Lemma 9.13 on the auxiliary cube gives (14.6) for `H^Λ_1`; "The event depends only on the
entries with both ends in `Ω⁺`".
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace QD.M9Cells

variable {M : ℕ} {Λ Λa : Finset (Fin 3 → ℤ)} (hsub : Λa ⊆ Λ) {Ω : Finset Λ} (hΩa : ∀ x ∈ Ω, x.1 ∈ Λa)
  (hnb : ∀ x ∈ Ω, ∀ y : Λ, (IsNNBond x.1 y.1 ∨ IsNNBond y.1 x.1) → y.1 ∈ Λa)
  {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Ha : Matrix (Λa × Fin M) (Λa × Fin M) ℂ}
  (hag : ∀ p q : Λa × Fin M, siteIncl hsub p.1 ∈ M8.regionPlus Ω → siteIncl hsub q.1 ∈ M8.regionPlus Ω →
    Ha p q = H (incl hsub p) (incl hsub q))

include hsub hΩa in
lemma mem_plus_sdiff_iff (y : Λa) :
    y ∈ (toA Λa (M8.sitesOf Ω) ∪ outerBoundary (nnGraph Λa) (toA Λa (M8.sitesOf Ω))) \ toA Λa (M8.sitesOf Ω) ↔
      (siteIncl hsub y).1 ∈ M8.sitesOf (M8.regionPlus Ω \ Ω) := by
  rw [mem_sitesOf]
  unfold M8.regionPlus
  simp only [Finset.mem_sdiff, Finset.mem_union, mem_toA_sitesOf hsub, mem_outer_iff hsub hΩa]

include hag hΩa hnb in
/-- The block `(H)_{Ω, Ω⁺ ∖ Ω}` of `QD.M8.IsGoodPair` is at most that of Lemma 9.13 for `Ha`. -/
lemma op_H_le :
    matOpNorm (orbProjSet M (M8.sitesOf Ω) * H * orbProjSet M (M8.sitesOf (M8.regionPlus Ω \ Ω)) :
        Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ≤
      ‖rectBlock Ha (orbitalsOf M (toA Λa (M8.sitesOf Ω)))
        (orbitalsOf M ((toA Λa (M8.sitesOf Ω) ∪ outerBoundary (nnGraph Λa) (toA Λa (M8.sitesOf Ω))) \
          toA Λa (M8.sitesOf Ω)))‖ := by
  set Ωa := toA Λa (M8.sitesOf Ω)
  set Ωp := (Ωa ∪ outerBoundary (nnGraph Λa) Ωa) \ Ωa
  have hf : Function.Injective fun u : {u // u ∈ orbitalsOf M Ωa} => incl hsub u.1 :=
    fun _ _ h => Subtype.ext (incl_injective hsub h)
  have hg : Function.Injective fun u : {u // u ∈ orbitalsOf M Ωp} => incl hsub u.1 :=
    fun _ _ h => Subtype.ext (incl_injective hsub h)
  have hZ : (orbProjSet M (M8.sitesOf Ω) * H * orbProjSet M (M8.sitesOf (M8.regionPlus Ω \ Ω)) :
      Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = embedMat (fun u : {u // u ∈ orbitalsOf M Ωa} => incl hsub u.1) *
        rectBlock Ha (orbitalsOf M Ωa) (orbitalsOf M Ωp) *
        (embedMat (fun u : {u // u ∈ orbitalsOf M Ωp} => incl hsub u.1))ᴴ := by
    refine eq_pad _ _ hf hg (fun u v => ?_) fun i j hij => ?_
    · have hu : (incl hsub u.1).1.1 ∈ M8.sitesOf Ω :=
        mem_sitesOf.2 ((mem_toA_sitesOf hsub).1 (QD.Lib.M9CellsTools.mem_orbitalsOf.1 u.2))
      have hv : (incl hsub v.1).1.1 ∈ M8.sitesOf (M8.regionPlus Ω \ Ω) :=
        (mem_plus_sdiff_iff hsub hΩa _).1 (QD.Lib.M9CellsTools.mem_orbitalsOf.1 v.2)
      have hv' : siteIncl hsub v.1.1 ∈ M8.regionPlus Ω := (Finset.mem_sdiff.1 (mem_sitesOf.1 hv)).1
      have hu' : siteIncl hsub u.1.1 ∈ M8.regionPlus Ω := Finset.mem_union_left _ (mem_sitesOf.1 hu)
      simp only [orbProjSet, diagonal_mul, mul_diagonal, hu, hv, ite_true, one_mul, mul_one]
      exact (hag u.1 v.1 hu' hv').symm
    · simp only [orbProjSet, diagonal_mul, mul_diagonal]
      by_cases hi : i.1.1 ∈ M8.sitesOf Ω
      · by_cases hj : j.1.1 ∈ M8.sitesOf (M8.regionPlus Ω \ Ω)
        · exfalso
          have hi' := mem_sitesOf.1 hi
          have hj' := mem_sitesOf.1 hj
          have hjΛ : j.1.1 ∈ Λa := mem_regionPlus_sites hΩa hnb (Finset.mem_sdiff.1 hj').1
          rcases hij with h | h
          · exact h ⟨(⟨i.1.1, hΩa _ hi'⟩, i.2), QD.Lib.M9CellsTools.mem_orbitalsOf.2 ((mem_toA_sitesOf hsub).2 hi')⟩ rfl
          · exact h ⟨(⟨j.1.1, hjΛ⟩, j.2), QD.Lib.M9CellsTools.mem_orbitalsOf.2 ((mem_plus_sdiff_iff hsub hΩa _).2 hj)⟩ rfl
        · simp [hj]
      · simp [hi]
  change ‖_‖ ≤ _
  rw [hZ]
  exact norm_pad_le _ hf hg

include hsub hΩa hnb hag in
/-- `QD.M8.IsGoodPair` for `H` from the conclusions of Lemma 9.13 for `Ha` on `Λa`. -/
theorem goodPair_of_aux {cdens cloc ρ E : ℝ} {k : ℕ} {Q Q' : Finset (Fin 3 → ℤ)} (hΩ : Ω = M8.pairRegion Λ Q Q' k)
    (hρ : ρ ≤ cdens) {z : ℂ} (hz : (E : ℂ) + Complex.I * (((k : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ) = z)
    (C1 : ∀ A'' A' : Finset (Fin 3 → ℤ), A'' ⊆ Q → A' ⊆ Q' → ρ * k ^ 3 ≤ A''.card → ρ * k ^ 3 ≤ A'.card →
      cloc * M * k ^ 5 ≤ hsNorm (rectBlock (matResolvent (compress Ha (orbitalsOf M (toA Λa (M8.sitesOf Ω)))) z)
        (subA Ω (toA Λa A'')) (subA Ω (toA Λa A'))) ^ 2)
    (C2 : ‖rectBlock (matResolvent (compress Ha (orbitalsOf M (toA Λa (M8.sitesOf Ω)))) z)
        (subA Ω (toA Λa (Q ∪ Q'))) (subA Ω (innerBoundary (nnGraph Λa) (toA Λa (M8.sitesOf Ω))))‖ *
      ‖rectBlock Ha (orbitalsOf M (toA Λa (M8.sitesOf Ω)))
        (orbitalsOf M ((toA Λa (M8.sitesOf Ω) ∪ outerBoundary (nnGraph Λa) (toA Λa (M8.sitesOf Ω))) \
          toA Λa (M8.sitesOf Ω)))‖ ≤ (k : ℝ) ^ (-40 : ℝ)) :
    M8.IsGoodPair cdens cloc E k Λ Q Q' H := by
  subst hΩ
  unfold M8.IsGoodPair
  refine ⟨fun Q₁ hQ₁ Q₁' hQ₁' h1 h2 => ?_, ?_⟩
  · have hk3 : (0 : ℝ) ≤ (k : ℝ) ^ 3 := by positivity
    refine (C1 Q₁ Q₁' hQ₁ hQ₁' ((mul_le_mul_of_nonneg_right hρ hk3).trans h1)
      ((mul_le_mul_of_nonneg_right hρ hk3).trans h2)).trans ?_
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 2
    exact hs_le hsub hΩa hag E k hz _ _ _ _ (fun y hy => Finset.mem_subtype.1 hy) (fun y hy => Finset.mem_subtype.1 hy)
  · refine le_trans (mul_le_mul ?_ (op_H_le hsub hΩa hnb hag) (norm_nonneg _) (norm_nonneg _)) C2
    exact op_G_le hsub hΩa hag E k hz _ _ _ _ (fun y => Finset.mem_subtype) fun y =>
      (mem_inner_iff hsub hnb y).trans mem_sitesOf.symm

end QD.M9Cells
