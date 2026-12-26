module

public import QD.Proofs.Rowslattice.CubeMesh

/-!
# Proposition 18.2, piece (a): the two block chains of Step 2 at one sample

 .
* `dif_bound`: the coefficient block `(2i)⁻¹[Dif]_{xy}` of Lemma 18.7 (`Dif = G_{s_b}(z_+) - G_{s_b}(z_-)^*` in either
  order) against `(2i)⁻¹(B_{xy} - B_{yx}^*)` for lattice blocks `B` at `E + iη₀`, from Lemma 18.3 (`G_{s_b} ≈ G_{s_J}(E)
  ≈ G_1(E + ir⁻²)`), (15.1) for the blocks and (15.2).
* `diag_bounds`: the same chain on the diagonal block, with the lag bounds of `[Im G]_{xx}(E + i0)`, gives the two-sided bounds of
  the form `U` at a site.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

namespace QD.Rowslattice

variable {M : ℕ} {Λ : Finset Site}

/-- The difference of the resolvents at two opposite signed parameters, in the order of Lemma 18.7. -/
def difOf (up₁ up₂ : Bool) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  if up₁ then M13.signedRes up₁ G₁ - M13.signedRes up₂ G₂ else M13.signedRes up₂ G₂ - M13.signedRes up₁ G₁

/-- **Step 2, the coefficient block**: `‖(2i)⁻¹[Dif]_{xy} - (2i)⁻¹(B_{xy} - B_{yx}^*)‖ ≤ 2e + β + δ`. -/
lemma dif_bound {up₁ up₂ : Bool} (hne : up₁ ≠ up₂) {Ga Gb GE G1r : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (x y : Λ)
    {Lxy Lyx Bxy Byx : Matrix (Fin M) (Fin M) ℂ} {e β δ : ℝ}
    (ha : ‖block (Ga - GE) x y‖ ≤ e ∧ ‖block (Ga - GE) y x‖ ≤ e)
    (hb : ‖block (Gb - GE) x y‖ ≤ e ∧ ‖block (Gb - GE) y x‖ ≤ e)
    (hE : ‖block (GE - G1r) x y‖ ≤ e ∧ ‖block (GE - G1r) y x‖ ≤ e)
    (hC : ‖block G1r x y - Lxy‖ ≤ β ∧ ‖block G1r y x - Lyx‖ ≤ β)
    (hB : ‖Lxy - Bxy‖ ≤ δ ∧ ‖Lyx - Byx‖ ≤ δ) :
    ‖(2 * Complex.I)⁻¹ • block (difOf up₁ up₂ Ga Gb) x y - (2 * Complex.I)⁻¹ • (Bxy - Byxᴴ)‖ ≤ 2 * e + β + δ := by
  rw [block_sub] at ha hb hE
  cases up₁ <;> cases up₂
  · exact absurd rfl hne
  · have e1 : block (difOf false true Ga Gb) x y = block Gb x y - (block Ga y x)ᴴ := by
      change block (Gb - Gaᴴ) x y = _
      rw [block_sub, block_conjTranspose]
    rw [e1]
    exact norm_imPair_sub_le hb.1 ha.2 hE.1 hE.2 hC.1 hC.2 hB.1 hB.2
  · have e1 : block (difOf true false Ga Gb) x y = block Ga x y - (block Gb y x)ᴴ := by
      change block (Ga - Gbᴴ) x y = _
      rw [block_sub, block_conjTranspose]
    rw [e1]
    exact norm_imPair_sub_le ha.1 hb.2 hE.1 hE.2 hC.1 hC.2 hB.1 hB.2
  · exact absurd rfl hne

/-- **The form `U` at a site**: from `‖[G_E]_{xx} - [G_1(E + ir⁻²)]_{xx}‖ ≤ e`, (15.1), (15.2) at `η₀` and at `E + i0`,
and the lag bounds `c ≤ [Im B]_{xx} ≤ c'` of the boundary block, the bounds `0 ≤ Re u^*(Im [G_E]_{xx})u ≤ (c' + e₁)‖u‖²`,
`e₁ = e + β + 2δ ≤ c`. -/
lemma diag_bounds {GE G1r : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (x : Λ) {L R Bxx : Matrix (Fin M) (Fin M) ℂ}
    {e β δ c c' : ℝ} (hE : ‖block (GE - G1r) x x‖ ≤ e) (hC : ‖block G1r x x - L‖ ≤ β) (hL : ‖L - R‖ ≤ δ)
    (hR : ‖R - Bxx‖ ≤ δ)
    (hlo : (matImPart Bxx - ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef)
    (hhi : (((c' : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart Bxx).PosSemidef) (hec : e + β + 2 * δ ≤ c)
    (u : Fin M → ℂ) :
    0 ≤ (star u ⬝ᵥ (matImPart (block GE x x) *ᵥ u)).re ∧
      (star u ⬝ᵥ (matImPart (block GE x x) *ᵥ u)).re ≤ (c' + (e + β + 2 * δ)) * (star u ⬝ᵥ u).re := by
  rw [block_sub] at hE
  have hAB : ‖block GE x x - Bxx‖ ≤ e + β + 2 * δ := by
    have : block GE x x - Bxx = (block GE x x - block G1r x x) + (block G1r x x - L) + (L - R) + (R - Bxx) := by abel
    rw [this]
    refine norm_add₄_le.trans ?_
    linarith
  exact re_form_matImPart_bounds hlo hhi hAB hec u

end QD.Rowslattice
