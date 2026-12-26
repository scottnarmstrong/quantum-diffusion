module

public import QD.Proofs.Rowslattice.CubeLattice

/-!
# Proposition 18.2, piece (a): the observation at one mesh datum, at one sample

proof of Proposition 18.2. At a sample of the good event, for one mesh datum:
* `leading_form`: the conclusion of Lemma 18.7 for the `U`-normalized cube vectors at `x` and `y` is a bound on the form of
  the block `X = r⁻² [G₂ diag(f_r) G₁]_{xy} - κ [(2i)⁻¹ Dif]_{xy}` for vectors normalized by `siteForm` (`rowPair_rowVector`,
  `form_cubeVecAt`, `rowForm_cubeVecAt`);
* `meshOk_of_cube`: with the bounds of the form `U` (`matOpNorm_le_of_siteForm`), Step 1 (the cube block against the lattice
  block `[G(z₂) g G(z₁)]_{xy}`) and Step 2 (the coefficient block against `[Im G]_{xy}(E + iη₀)`), the observation `MeshOk`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Rowslattice

variable {M : ℕ} {Λ : Finset Site}

/-- **The conclusion of Lemma 18.7 as a bound on a block form**: for `U`-normalized vectors at one site. -/
lemma leading_form (J r : ℝ) (G₂ G₁ GE Dif : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (fr : Λ → ℂ) (κ : ℂ) (x y : Λ) {ε₀ : ℝ}
    (hL : ∀ ψ₂ ψ₁ : Λ × Fin M → ℂ, (∀ a : Λ × Fin M, a.1 ≠ x → ψ₂ a = 0) → (∀ a : Λ × Fin M, a.1 ≠ y → ψ₁ a = 0) →
      rowForm J GE ψ₁ = 1 → rowForm J GE ψ₂ = 1 →
      ‖((r ^ 2)⁻¹ : ℂ) * M13.rowPair (rowVector G₂ G₁ ψ₂ ψ₁) fr -
        (star ψ₂ ⬝ᵥ (((2 * Complex.I)⁻¹ • Dif) *ᵥ ψ₁)) * κ‖ ≤ ε₀)
    (u v : Fin M → ℂ) (hu : siteForm (matImPart (block GE x x)) (J ^ (-(1 / 10 ^ 10 : ℝ))) u = 1)
    (hv : siteForm (matImPart (block GE y y)) (J ^ (-(1 / 10 ^ 10 : ℝ))) v = 1) :
    ‖star u ⬝ᵥ ((((r ^ 2)⁻¹ : ℂ) • block (G₂ * orbDiag fr * G₁) x y -
      κ • ((2 * Complex.I)⁻¹ • block Dif x y)) *ᵥ v)‖ ≤ ε₀ := by
  have k := hL (cubeVecAt x u) (cubeVecAt y v) (cubeVecAt_support x u) (cubeVecAt_support y v)
    (by rw [rowForm_cubeVecAt, hv]) (by rw [rowForm_cubeVecAt, hu])
  rw [rowPair_rowVector, form_cubeVecAt, form_cubeVecAt, block_smul] at k
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at k
  have e : κ * ((2 * Complex.I)⁻¹ * (star u ⬝ᵥ (block Dif x y *ᵥ v))) =
      (2 * Complex.I)⁻¹ * (star u ⬝ᵥ (block Dif x y *ᵥ v)) * κ := by ring
  rw [e]
  exact k

/-- **The observation at one mesh datum**, from the cube-level form bound, the bounds of `U`, Step 1 and Step 2. -/
lemma meshOk_of_cube {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ) {q : MeshDatum} (hz₂ : q.z₂.im ≠ 0)
    (hz₁ : q.z₁.im ≠ 0) {F : ℝ} (hgF : ∀ w, ‖q.g w‖ ≤ F) (hW : ∀ w ∉ q.W, q.g w = 0) (hx : q.x ∈ Λ) (hy : q.y ∈ Λ)
    (G₂ G₁ Dif Px Py : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {s η₀ j Λu ε₀ βc eD : ℝ} (hj : 0 < j) (hΛu : 0 ≤ Λu)
    (hε₀ : 0 ≤ ε₀)
    (hPx : ∀ u, 0 ≤ (star u ⬝ᵥ (matImPart (block Px ⟨q.x, hx⟩ ⟨q.x, hx⟩) *ᵥ u)).re ∧
      (star u ⬝ᵥ (matImPart (block Px ⟨q.x, hx⟩ ⟨q.x, hx⟩) *ᵥ u)).re ≤ Λu * (star u ⬝ᵥ u).re)
    (hPy : ∀ u, 0 ≤ (star u ⬝ᵥ (matImPart (block Py ⟨q.y, hy⟩ ⟨q.y, hy⟩) *ᵥ u)).re ∧
      (star u ⬝ᵥ (matImPart (block Py ⟨q.y, hy⟩ ⟨q.y, hy⟩) *ᵥ u)).re ≤ Λu * (star u ⬝ᵥ u).re)
    (hX : ∀ u v, siteForm (matImPart (block Px ⟨q.x, hx⟩ ⟨q.x, hx⟩)) j u = 1 →
      siteForm (matImPart (block Py ⟨q.y, hy⟩ ⟨q.y, hy⟩)) j v = 1 →
      ‖star u ⬝ᵥ ((((s : ℂ)) • block (G₂ * orbDiag (fun p : Λ => q.g p.1) * G₁) ⟨q.x, hx⟩ ⟨q.y, hy⟩ -
        q.κ • ((2 * Complex.I)⁻¹ • block Dif ⟨q.x, hx⟩ ⟨q.y, hy⟩)) *ᵥ v)‖ ≤ ε₀)
    (hcut : matOpNorm (siteBlock M (Φ (fun t => ((t : ℂ) - q.z₂)⁻¹) ∘L siteMultiplier M q.g ∘L
        Φ (fun t => ((t : ℂ) - q.z₁)⁻¹)) q.x q.y -
        block (G₂ * orbDiag (fun p : Λ => q.g p.1) * G₁) ⟨q.x, hx⟩ ⟨q.y, hy⟩) ≤ βc)
    (hdif : matOpNorm ((2 * Complex.I)⁻¹ • block Dif ⟨q.x, hx⟩ ⟨q.y, hy⟩ -
        imBlk ((q.E : ℂ) + (η₀ : ℂ) * Complex.I) q.x q.y h) ≤ eD) :
    MeshOk s η₀ (ε₀ * (Λu + j) + |s| * βc + ‖q.κ‖ * eD) q h := by
  set X := ((s : ℂ)) • block (G₂ * orbDiag (fun p : Λ => q.g p.1) * G₁) ⟨q.x, hx⟩ ⟨q.y, hy⟩ -
    q.κ • ((2 * Complex.I)⁻¹ • block Dif ⟨q.x, hx⟩ ⟨q.y, hy⟩)
  have hXn : ‖X‖ ≤ ε₀ * (Λu + j) := by
    rw [← matOpNorm_eq_norm']
    exact matOpNorm_le_of_siteForm X _ _ hj hΛu hε₀ hPx hPy hX
  rw [MeshOk, prodBlk_eq g hΦ hz₂ hz₁ hgF hW, matOpNorm_eq_norm']
  rw [matOpNorm_eq_norm'] at hcut hdif
  set T := siteBlock M (Φ (fun t => ((t : ℂ) - q.z₂)⁻¹) ∘L siteMultiplier M q.g ∘L
    Φ (fun t => ((t : ℂ) - q.z₁)⁻¹)) q.x q.y
  have e : (s : ℂ) • T - q.κ • imBlk ((q.E : ℂ) + (η₀ : ℂ) * Complex.I) q.x q.y h =
      X + (s : ℂ) • (T - block (G₂ * orbDiag (fun p : Λ => q.g p.1) * G₁) ⟨q.x, hx⟩ ⟨q.y, hy⟩) +
        q.κ • ((2 * Complex.I)⁻¹ • block Dif ⟨q.x, hx⟩ ⟨q.y, hy⟩ -
          imBlk ((q.E : ℂ) + (η₀ : ℂ) * Complex.I) q.x q.y h) := by
    simp only [X, smul_sub]
    abel
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have k1 : |s| * ‖T - block (G₂ * orbDiag (fun p : Λ => q.g p.1) * G₁) ⟨q.x, hx⟩ ⟨q.y, hy⟩‖ ≤ |s| * βc :=
    mul_le_mul_of_nonneg_left hcut (abs_nonneg _)
  have k2 : ‖q.κ‖ * ‖(2 * Complex.I)⁻¹ • block Dif ⟨q.x, hx⟩ ⟨q.y, hy⟩ -
      imBlk ((q.E : ℂ) + (η₀ : ℂ) * Complex.I) q.x q.y h‖ ≤ ‖q.κ‖ * eD :=
    mul_le_mul_of_nonneg_left hdif (norm_nonneg _)
  linarith

end QD.Rowslattice
