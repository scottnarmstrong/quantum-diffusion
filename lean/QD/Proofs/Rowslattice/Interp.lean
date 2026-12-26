module

public import QD.Proofs.Rowslattice.Boundary
public import QD.Proofs.Rowslattice.Lipschitz
public import QD.Lib.TailsBasics

/-!
# Proposition 18.2, piece (b): from the nearest mesh datum to an arbitrary point (Step 3)

proof of Proposition 18.2. On a good matrix `h`, the observed quantity at an arbitrary point `(E, z₁, z₂, D)` differs from
the observation at the nearest mesh datum `q` by
* the change of `s [G(z₂) g G(z₁)]_{xy}` in the spectral parameters (`norm_prodBlk_sub_le` with `norm_le_card_mul`);
* the change of the coefficient `Ψ_f(x/r)` (`RowSol`), times the block `[Im G]_{xy}(E_q + iη₀)`;
* the change of `[Im G]_{xy}(E + iη₀)` in `E` (resolvent identity, `‖Δ‖ ≤ M |E - E_q| η₀^{-2}`);
* (15.2): `[Im G]_{xy}(E + iη₀)` against the boundary blocks (`boundaryBlock_sub_le`).
`imBlk_sub_le`, `imBlk_sub_boundary_le`, `matOpNorm_prodBlk_sub_le` give the pieces; `observed_sub_le` adds them.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Rowslattice

open QD.Lib.ResolventLimit

variable {M : ℕ}

lemma matOpNorm_eq_norm' (A : Matrix (Fin M) (Fin M) ℂ) : matOpNorm A = ‖A‖ :=
  (Matrix.cstar_norm_def A).symm

/-- `‖(2i)⁻¹ (A - B^*)‖ ≤ (‖A‖ + ‖B‖)/2`. -/
lemma norm_imCombo_le (A B : Matrix (Fin M) (Fin M) ℂ) :
    ‖(2 * Complex.I)⁻¹ • (A - Bᴴ)‖ ≤ (‖A‖ + ‖B‖) / 2 := by
  rw [norm_smul]
  have h2 : ‖(2 * Complex.I)⁻¹‖ = 1 / 2 := by simp
  rw [h2]
  have hB : ‖Bᴴ‖ = ‖B‖ := by
    rw [← Matrix.star_eq_conjTranspose, norm_star]
  have := norm_sub_le A Bᴴ
  rw [hB] at this
  linarith

/-- `imBlk` minus the combination of two blocks is the combination of the differences. -/
lemma imBlk_sub_eq (z : ℂ) (x y : Site) (h : Mat M) (Bxy Byx : Matrix (Fin M) (Fin M) ℂ) :
    imBlk z x y h - (2 * Complex.I)⁻¹ • (Bxy - Byxᴴ) =
      (2 * Complex.I)⁻¹ • ((resBlk z x y h - Bxy) - (resBlk z y x h - Byx)ᴴ) := by
  rw [imBlk, ← smul_sub, Matrix.conjTranspose_sub]
  congr 1
  abel

/-- **(15.2) for the imaginary block**: `‖[Im G]_{xy}(E + iη₀) - (B_{xy} - B_{yx}^*)/(2i)‖ ≤ δ`. -/
lemma imBlk_sub_boundary_le {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ) {a b η₀ δ : ℝ} {S : Finset Site} (hab : a ≤ b)
    (hη₀ : 0 < η₀) (hB : BoundaryOk a b η₀ δ S h) {x y : Site} (hx : x ∈ S) (hy : y ∈ S) {E : ℝ}
    (hE : E ∈ Set.Icc a b) {Bxy Byx : Matrix (Fin M) (Fin M) ℂ} (hBxy : IsBoundaryBlock Φ E x y Bxy)
    (hByx : IsBoundaryBlock Φ E y x Byx) :
    matOpNorm (imBlk ((E : ℂ) + (η₀ : ℂ) * Complex.I) x y h - (2 * Complex.I)⁻¹ • (Bxy - Byxᴴ)) ≤ δ := by
  have hz : ((E : ℂ) + (η₀ : ℂ) * Complex.I).im ≠ 0 := by simpa using hη₀.ne'
  have k1 := boundaryBlock_sub_le g hΦ hab hη₀ hB hx hy hE hBxy
  have k2 := boundaryBlock_sub_le g hΦ hab hη₀ hB hy hx hE hByx
  rw [← resBlk_eq g hΦ hz, matOpNorm_eq_norm'] at k1 k2
  rw [matOpNorm_eq_norm', imBlk_sub_eq]
  refine (norm_imCombo_le _ _).trans ?_
  rw [norm_sub_rev (resBlk _ x y h), norm_sub_rev (resBlk _ y x h)]
  linarith

/-- **The imaginary block moves little in the energy**: `‖[Im G]_{xy}(E + iη₀) - [Im G]_{xy}(E' + iη₀)‖ ≤ M |E - E'| η₀^{-2}`. -/
lemma imBlk_sub_le {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {η₀ : ℝ} (hη₀ : 0 < η₀) (E E' : ℝ) (x y : Site) :
    matOpNorm (imBlk ((E : ℂ) + (η₀ : ℂ) * Complex.I) x y h - imBlk ((E' : ℂ) + (η₀ : ℂ) * Complex.I) x y h) ≤
      M * (|E - E'| * (η₀⁻¹ * η₀⁻¹)) := by
  set z : ℂ := (E : ℂ) + (η₀ : ℂ) * Complex.I
  set z' : ℂ := (E' : ℂ) + (η₀ : ℂ) * Complex.I
  have hz : z.im ≠ 0 := by simpa [z] using hη₀.ne'
  have hz' : z'.im ≠ 0 := by simpa [z'] using hη₀.ne'
  have him : |z.im|⁻¹ = η₀⁻¹ := by simp [z, abs_of_pos hη₀]
  have him' : |z'.im|⁻¹ = η₀⁻¹ := by simp [z', abs_of_pos hη₀]
  have hd : ‖z - z'‖ = |E - E'| := by
    simp only [z, z', add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hent : ∀ u v : Site, ∀ o o' : Fin M, ‖(resBlk z u v h - resBlk z' u v h) o o'‖ ≤ |E - E'| * (η₀⁻¹ * η₀⁻¹) :=
    fun u v o o' => by
      have k := QD.Lib.ResolventLipschitz.norm_res_sub_le g hz hz' (u, o) (v, o')
      rw [him, him', hd] at k
      simpa [resBlk] using k
  have hnn : 0 ≤ |E - E'| * (η₀⁻¹ * η₀⁻¹) := by positivity
  have n1 := QD.Lib.TailsBasics.norm_le_card_mul hnn (hent x y)
  have n2 := QD.Lib.TailsBasics.norm_le_card_mul hnn (hent y x)
  rw [Fintype.card_fin] at n1 n2
  have e : imBlk z x y h - imBlk z' x y h =
      (2 * Complex.I)⁻¹ • ((resBlk z x y h - resBlk z' x y h) - (resBlk z y x h - resBlk z' y x h)ᴴ) := by
    rw [imBlk, imBlk, ← smul_sub, Matrix.conjTranspose_sub]
    congr 1
    abel
  rw [matOpNorm_eq_norm', e]
  refine (norm_imCombo_le _ _).trans ?_
  linarith

/-- **The observed block moves little in the spectral parameters** (operator norm), at height at least `η`. -/
lemma matOpNorm_prodBlk_sub_le {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {z₂ z₁ z₂' z₁' : ℂ} {η : ℝ}
    (hη : 0 < η) (h₂ : η ≤ |z₂.im|) (h₁ : η ≤ |z₁.im|) (h₂' : η ≤ |z₂'.im|) (h₁' : η ≤ |z₁'.im|) {m : Site → ℂ}
    {Cg : ℝ} (hm : ∀ w, ‖m w‖ ≤ Cg) (W : Finset Site) (x y : Site) :
    matOpNorm (prodBlk z₂ z₁ W m x y h - prodBlk z₂' z₁' W m x y h) ≤
      M * ((W.card * M : ℝ) * (Cg * ((‖z₂ - z₂'‖ + ‖z₁ - z₁'‖) * (η⁻¹ ^ 3)))) := by
  have hCg : 0 ≤ Cg := (norm_nonneg _).trans (hm 0)
  have hnn : 0 ≤ (W.card * M : ℝ) * (Cg * ((‖z₂ - z₂'‖ + ‖z₁ - z₁'‖) * (η⁻¹ ^ 3))) := by positivity
  have k := QD.Lib.TailsBasics.norm_le_card_mul hnn fun o o' => by
    simpa using norm_prodBlk_sub_le g hη h₂ h₁ h₂' h₁' hm W x y o o'
  rw [Fintype.card_fin] at k
  rwa [matOpNorm_eq_norm']

/-- **Step 3, the sum of the errors**: the observed quantity at `(z₂, z₁, E, Ψ)` against the observation `MeshOk` at the mesh datum
`q` (same multiplier, support and sites), given the four changes. -/
lemma observed_sub_le {h : Mat M} {s η₀ ε : ℝ} {q : MeshDatum} (hq : MeshOk s η₀ ε q h) {z₂ z₁ : ℂ} {E : ℝ} {Ψ : ℂ}
    {Bxy Byx : Matrix (Fin M) (Fin M) ℂ} {e₁ e₂ e₃ Bim K δ : ℝ}
    (hprod : matOpNorm (prodBlk z₂ z₁ q.W q.g q.x q.y h - prodBlk q.z₂ q.z₁ q.W q.g q.x q.y h) ≤ e₁)
    (hκ : ‖q.κ - Ψ‖ ≤ e₂) (him : matOpNorm (imBlk ((q.E : ℂ) + (η₀ : ℂ) * Complex.I) q.x q.y h) ≤ Bim)
    (hE : matOpNorm (imBlk ((q.E : ℂ) + (η₀ : ℂ) * Complex.I) q.x q.y h -
      imBlk ((E : ℂ) + (η₀ : ℂ) * Complex.I) q.x q.y h) ≤ e₃)
    (hB : matOpNorm (imBlk ((E : ℂ) + (η₀ : ℂ) * Complex.I) q.x q.y h - (2 * Complex.I)⁻¹ • (Bxy - Byxᴴ)) ≤ δ)
    (hΨ : ‖Ψ‖ ≤ K) (he₂ : 0 ≤ e₂) :
    matOpNorm ((s : ℂ) • prodBlk z₂ z₁ q.W q.g q.x q.y h - Ψ • ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ))) ≤
      ε + |s| * e₁ + e₂ * Bim + K * e₃ + K * δ := by
  set P := prodBlk z₂ z₁ q.W q.g q.x q.y h
  set P' := prodBlk q.z₂ q.z₁ q.W q.g q.x q.y h
  set I' := imBlk ((q.E : ℂ) + (η₀ : ℂ) * Complex.I) q.x q.y h
  set I₀ := imBlk ((E : ℂ) + (η₀ : ℂ) * Complex.I) q.x q.y h
  set Ib := (2 * Complex.I)⁻¹ • (Bxy - Byxᴴ)
  have e : (s : ℂ) • P - Ψ • Ib = ((s : ℂ) • P' - q.κ • I') + (s : ℂ) • (P - P') + (q.κ - Ψ) • I' +
      Ψ • (I' - I₀) + Ψ • (I₀ - Ib) := by
    simp only [smul_sub, sub_smul]
    abel
  unfold MeshOk at hq
  rw [matOpNorm_eq_norm'] at hq hprod him hE hB ⊢
  rw [e]
  have hK : 0 ≤ K := (norm_nonneg _).trans hΨ
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hq ?_)) ?_)) ?_)) ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
  · rw [norm_smul]
    exact mul_le_mul hκ him (norm_nonneg _) he₂
  · rw [norm_smul]
    exact mul_le_mul hΨ hE (norm_nonneg _) hK
  · rw [norm_smul]
    exact mul_le_mul hΨ hB (norm_nonneg _) hK

end QD.Rowslattice
