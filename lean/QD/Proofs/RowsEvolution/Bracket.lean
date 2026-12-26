module

public import QD.Proofs.RowsEvolution.DriftBound
public import QD.Proofs.RowsEvolution.NoiseBound
public import QD.Proofs.RowsEvolution.Gap
public import QD.Statements.M2.M2Bracket
public import QD.Statements.M13.RowsRankClaim
public import QD.Lib.OrbDisplaceZero

/-!
# The bracket bounds (6.18) and the rank bound (18.5) at the gap constant `6`

`M2Bracket` with `γ ≡ 1`, `j = 0` and all directions gives the two operator bounds and the rank-one bound of Step 2
(constants `K_b = C`, `K_r = C/M`); `RowsRankClaim` gives the bound of Step 3 (`K_n = C/M`). Both need the invertibility and the
gap bound `‖𝓘‖ + τ‖X⁺‖ ≤ 6` (`gap_bound`). For `G^*` the invertibility follows from that at `G` (`isUnit_conjTranspose`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.RowsEvolution

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The invertibility of `1 - τX⁺⁺S` passes to `G^*`. -/
lemma isUnit_conjTranspose (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (h : IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx S))) :
    IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes Gᴴ Gᴴ * cplx S)) := by
  rw [QD.Lib.twoRes_conjTranspose, ← QD.Lib.one_sub_map_star]
  have e : ∀ B : Matrix Λ Λ ℂ, B.map star = Bᴴᵀ := fun B => by ext; simp
  rw [e, Matrix.isUnit_transpose, Matrix.isUnit_conjTranspose]
  exact h

/-- The Step 2 bracket data: the two operator bounds with `K_b = C` and the rank-one bound with `K_r = C/M`. -/
theorem bracket_data (hB : QD.M2Bracket.Stmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), 1 ≤ n → IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (M : ℕ), 1 ≤ M → ∀ (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), 0 ≤ s → s ≤ 1 →
      IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix c Λ))) →
      matOpNorm (traceSolve (walkMatrix c Λ) s G) + (1 - s) * matOpNorm (twoRes G Gᴴ) ≤ 6 →
      (∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
        (((C : ℝ) : ℂ) • orbDiag (cplx (walkMatrix c Λ) *ᵥ siteTraces Z) -
          ∑ ι, modDir (walkMatrix c Λ) s G ι * Z * (modDir (walkMatrix c Λ) s G ι)ᴴ).PosSemidef) ∧
      (∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
        (((C : ℝ) : ℂ) • orbDiag (cplx (walkMatrix c Λ) *ᵥ siteTraces Z) -
          ∑ ι, (modDir (walkMatrix c Λ) s G ι)ᴴ * Z * modDir (walkMatrix c Λ) s G ι).PosSemidef) ∧
      (∀ u v : Λ × Fin M → ℂ, ∑ ι, ‖(Matrix.vecMulVec u v * modDir (walkMatrix c Λ) s G ι).trace‖ ^ 2 ≤
        C * (M : ℝ)⁻¹ * ∑ x : Λ, ∑ y : Λ, walkMatrix c Λ x y * hsNorm (block (Matrix.vecMulVec u v) y x) ^ 2) := by
  obtain ⟨C, hC, h⟩ := hB 6 (by norm_num)
  refine ⟨C, hC, fun cstar hc0 hc1 n Λ hn hΛ c hc hdeg M hM s G hs0 hs1 hU hgap => ?_⟩
  have hγ : IsDenominatorSeq (fun _ : ℕ => (1 : ℝ)) := ⟨fun _ => one_pos, rfl⟩
  have h' := h cstar hc0 hc1 n Λ hn hΛ c hc hdeg M hM s G hs0 hs1
  dsimp only at h'
  obtain ⟨hpsd, hrank, -⟩ := (h' hU hgap).1 (fun _ => (1 : ℝ)) hγ 0 Finset.univ
  have hz : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, orbDisplaceNorm (fun _ : ℕ => (1 : ℝ)) 0 Z = Z :=
    fun Z => QD.Lib.OrbDisplaceZero.orbDisplaceNorm_zero (γ := fun _ => (1 : ℝ)) rfl Z
  have h1 : (fun _ : ℕ => (1 : ℝ)) (multiIndexAbs (0 : Fin 3 → ℕ)) = 1 := rfl
  simp only [hz, h1, one_pow, inv_one, mul_one] at hpsd hrank
  exact ⟨fun Z hZ => (hpsd Z hZ).1, fun Z hZ => (hpsd Z hZ).2, hrank⟩

/-- The Step 3 rank data with `K_n = C/M`. -/
theorem rank_data (hR : QD.RowsRankClaim.Stmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), 1 ≤ n → IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (M : ℕ), 1 ≤ M → ∀ (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), 0 ≤ s → s ≤ 1 →
      IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix c Λ))) →
      matOpNorm (traceSolve (walkMatrix c Λ) s G) + (1 - s) * matOpNorm (twoRes G Gᴴ) ≤ 6 →
      ∀ u u' : Λ × Fin M → ℂ, ∀ K K' : ℝ, (∀ x, siteN u' x ≤ K) → (∀ x, siteN u x ≤ K') →
        ∑ ι, ‖star u' ⬝ᵥ (modDir (walkMatrix c Λ) s G ι *ᵥ u)‖ ^ 2 ≤
            C / M * √(∑ x, siteN u x ^ 4) * K * vnorm u' ∧
        ∑ ι, ‖star u' ⬝ᵥ (modDir (walkMatrix c Λ) s G ι *ᵥ u)‖ ^ 2 ≤
            C / M * √(∑ x, siteN u' x ^ 4) * K' * vnorm u := by
  obtain ⟨C, hC, h⟩ := hR 6 (by norm_num)
  refine ⟨C, hC, fun cstar hc0 hc1 n Λ hn hΛ c hc hdeg M hM s G hs0 hs1 hU hgap u u' K K' hK hK' => ?_⟩
  have h' := h cstar hc0 hc1 n Λ hn hΛ c hc hdeg M hM s G hs0 hs1
  dsimp only at h'
  exact h' hU hgap u u' K K' hK hK' _ (Set.mem_insert _ _)

end QD.RowsEvolution
