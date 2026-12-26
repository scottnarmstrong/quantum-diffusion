module

public import QD.Proofs.M5Directions.Site

/-!
# (9.5): assembly

proof of Proposition 9.2. The geometry of the star of `x` in its local region, the variances of the law, and the
exceptional events of Steps 3-4 (`site_events`); off them Step 5 (`site_cover`) gives both bounds.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace QD.M5Directions

/-- **Steps 1-5 for (9.5).** -/
theorem site_step' (hD : QD.M5Deletion.Stmt) (hN : QD.M2NetsClaim.Stmt) (hB : QD.M5BallClaim.Stmt)
    (hI : QD.CauchyInterlacing.Stmt) (cg Cg Cz : ℝ) (hcg : 0 < cg) (hcgCg : cg ≤ Cg) :
    ∃ K b₁ : ℝ, ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ μ : Measure (Matrix (Λ × Fin M) (Λ × Fin M) ℂ), M5.IsBlockGaussianLaw (nnGraph Λ) cg Cg M μ →
    ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ Cz → ∀ b : ℝ, b₁ ≤ b → ∀ (x : Λ) (Ωx : Finset (Fin 3 → ℤ)), M5.IsLocalRegion Λ x.1 Ωx →
      (Ωx.card : ℝ) ≤ b →
      μ {H | (∀ A ⊆ Ωx.subtype (· ∈ Λ), A.card = 3 → TripleCount z b H A) ∧
          Real.exp (500 * b) < max (matOpNorm (block (matResolvent H z) x x))
            (matOpNorm (block (matImPart (matResolvent H z)) x x)⁻¹)} ≤
        ENNReal.ofReal (Real.exp (K * M - M * b)) := by
  classical
  have hCg : 0 < Cg := hcg.trans_le hcgCg
  refine ⟨23, 1 + 160 * Cg + |Real.log (2 * Real.exp 1 / cg)| + |Real.log (4 * Real.exp 1 / cg)| +
    |Real.log (16 * (10 + |Cz|) ^ 2)|, 20, fun M hM n Λ hΛ μ hμ z hz hzC b hb x Ωx hΩx hbΩ => ?_⟩
  obtain ⟨v, hsym, hdiag, hadj, hvz, rfl⟩ := hμ
  have ha1 := abs_nonneg (Real.log (2 * Real.exp 1 / cg))
  have ha2 := abs_nonneg (Real.log (4 * Real.exp 1 / cg))
  have ha3 := abs_nonneg (Real.log (16 * (10 + |Cz|) ^ 2))
  have hb1 : 1 ≤ b := by linarith only [hb, ha1, ha2, ha3, hCg]
  have hbC : 160 * Cg ≤ b := by linarith only [hb, ha1, ha2, ha3]
  have hbl2 : Real.log (2 * Real.exp 1 / cg) ≤ 10 * b := by
    have := le_abs_self (Real.log (2 * Real.exp 1 / cg)); linarith only [this, hb, ha1, ha2, ha3, hCg]
  have hbl4 : Real.log (4 * Real.exp 1 / cg) ≤ b := by
    have := le_abs_self (Real.log (4 * Real.exp 1 / cg)); linarith only [this, hb, ha1, ha2, ha3, hCg]
  have hCz : 0 ≤ Cz := (norm_nonneg z).trans hzC
  have hblz : Real.log (16 * (10 + Cz) ^ 2) ≤ 112 * b := by
    have := le_abs_self (Real.log (16 * (10 + |Cz|) ^ 2))
    rw [abs_of_nonneg hCz] at this ha3 hb
    linarith only [this, hb, ha1, ha2, ha3, hCg]
  -- the law
  have hs : ∀ p q : Λ, √(v p q) = √(v q p) := fun p q => by rw [hsym]
  have hn := two_le_side hΛ hΩx
  set Nx := (Finset.univ : Finset Λ).filter fun y => (nnGraph Λ).Adj x y with hNx
  have hmemN : ∀ y, y ∈ Nx ↔ (nnGraph Λ).Adj x y := fun y => by simp [hNx]
  have hxN : x ∉ Nx := fun h => (nnGraph Λ).irrefl ((hmemN x).1 h)
  have hzero : ∀ y, y ≠ x → y ∉ Nx → √(v y x) = 0 := fun y h1 h2 => by
    rw [hvz y x h1 (fun h => h2 ((hmemN y).2 h.symm)), Real.sqrt_zero]
  have hcs : ∀ y ∈ Nx, cg / M ≤ √(v y x) ^ 2 := fun y hy =>
    var_star hcg v hsym hdiag hadj (Or.inr ((hmemN y).1 hy))
  have hsV : ∀ p q, √(v p q) ^ 2 ≤ Cg / M := fun p q => by
    have hc0 : 0 ≤ cg / M := by positivity
    by_cases hpq : p = q
    · subst hpq
      rw [Real.sq_sqrt (hc0.trans (hdiag p).1)]
      exact (hdiag p).2
    · by_cases ha : (nnGraph Λ).Adj p q
      · rw [Real.sq_sqrt (hc0.trans (hadj p q ha).1)]
        exact (hadj p q ha).2
      · rw [hvz p q hpq ha, Real.sqrt_zero]
        have : (0 : ℝ) ≤ Cg / M := by positivity
        simpa using this
  have hNxΩ : Nx ⊆ Ωx.subtype (· ∈ Λ) := fun y hy =>
    mem_region hΩx (by rw [norm1_of_adj ((hmemN y).1 hy)]; norm_num)
  have hNcard : (Nx.card : ℝ) ≤ b := by
    have : Nx.card ≤ Ωx.card := by
      refine (Finset.card_le_card hNxΩ).trans ?_
      rw [Finset.card_subtype]
      exact Finset.card_filter_le _ _
    exact (Nat.cast_le.2 this).trans hbΩ
  -- the triples
  obtain ⟨Txx, hTxxΩ, hTxx3, hTxx⟩ := star_triple_region hΛ hn hΩx (y := x) (by simp [Site.norm1]) (x.1 + 1)
    (ne_add_one _)
  have hTy : ∀ y ∈ Nx, ∃ A : Finset Λ, A ⊆ Ωx.subtype (· ∈ Λ) ∧ A.card = 3 ∧
      ∀ w ∈ A, (w = y ∨ (nnGraph Λ).Adj y w) ∧ w.1 ≠ x.1 := fun y hy =>
    star_triple_region hΛ hn hΩx (y := y) (norm1_of_adj ((hmemN y).1 hy)).le x.1
      (fun h => hxN (by rw [show x = y from Subtype.ext h]; exact hy))
  choose! Ty hTyΩ hTy3 hTyP using hTy
  obtain ⟨T3, hT3c, hT3⟩ := exists_three_nbrs hΛ hn x
  have hT3N : T3 ⊆ Nx := fun w hw => (hmemN w).2 (hT3 w hw)
  have hT3Ω : T3 ⊆ Ωx.subtype (· ∈ Λ) := hT3N.trans hNxΩ
  refine le_trans (measure_mono ?_) (site_events hD hN hB hI hM (fun p q => √(v p q)) hs hcg hCg hsV hz hb1 hbC
    hbl2 hbl4 x Nx Txx Ty hxN hNcard hzero hcs (fun w hw => var_star hcg v hsym hdiag hadj (hTxx w hw).1)
    (fun y hy w hw => ⟨var_star hcg v hsym hdiag hadj (hTyP y hy w hw).1,
      fun h => (hTyP y hy w hw).2 (congrArg Subtype.val h)⟩))
  rintro H ⟨hTC, hmax⟩
  by_contra hbad
  have := site_cover hD hI hz hzC hb1 hblz x Nx Txx T3 Ty hxN hNcard hT3N H (hTC Txx hTxxΩ hTxx3)
    (fun y hy => hTC (Ty y) (hTyΩ y hy) (hTy3 y hy)) (hTC T3 hT3Ω hT3c) hbad
  exact absurd hmax (not_lt.2 this)

end QD.M5Directions
