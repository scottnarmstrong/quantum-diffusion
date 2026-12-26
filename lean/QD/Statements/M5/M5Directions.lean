module

public import QD.Defs.M5.Gaussian
public import QD.Defs.M5.Graphs
public import QD.Defs.M1.Lattice
public import QD.Defs.M1.Matrices

/-!
# Proposition 9.2 (From a count to all directions): the exact statement
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace QD.M5Directions

/-- **Proposition 9.2**.

Setting as in `QD.M5Triples.Stmt`: a cube `Λ ⊆ ℤ³`, `H'` with the Gaussian law of §9 on `QD.nnGraph Λ`, `Im z > 0`, `|z| ≤ C_z`,
`𝒴 = QD.matResolvent H' z`, constants depending on `c_g, C_g, C_z`, `M ≥ M₀`. Blocks `𝒴_{xy} = QD.block 𝒴 x y` (`M × M`), `‖·‖` the
operator norm `QD.matOpNorm`. A local region of `ℤ³` is read on the sites of `Λ` by `Ω.subtype (· ∈ Λ)`.

Clause map (paper clause; Lean form; difference and reason):

* "Let `H'` have the above Gaussian law on the nearest-neighbor graph of `Λ`, and let `Ω_x` be a prescribed local region for `x`":
  `QD.M5.IsBlockGaussianLaw (nnGraph Λ) c_g C_g M μ`; `QD.M5.IsLocalRegion Λ x Ωₓ` (prescribed: before `μ`).
* "For every `b ≥ b₀ ≥ 1`": `1 ≤ b₀ ≤ b`.
* ((9.5)) "`P[𝓔_{Ω_x}(b₀) ∩ {max(‖𝒴_{xx}‖, ‖((Im 𝒴)_{xx})^{-1}‖) > e^{500b}}] ≤ exp(Ck_{Ω_x} - Mb/8)`": outer measure of the set,
  `𝓔 = QD.M5.HasCount`. The inverse `((Im 𝒴)_{xx})⁻¹` is read with Lean's `⁻¹` (junk `0` if singular, which would shrink the event):
  added conclusion (rule 3) that `(Im 𝒴)_{xx}` is invertible `μ`-almost surely, so the event is the paper's.
* ((9.6)) "For two distinct sites `x, y` with prescribed local regions `Ω_x, Ω_y`,
  `P[𝓔_{Ω_x}(b₀) ∩ 𝓔_{Ω_y}(b₀) ∩ {‖𝒴_{xy}‖ > e^{500b}}] ≤ exp(C(k_{Ω_x} + k_{Ω_y}) - Mb/8)`": literally.

Satisfiable and not vacuous: the law exists; local regions exist in cubes of side at least four; for large `b` the bounds are below one.

Uses: Proposition 10.1 (§10.1, with `|Ω_x|`, `b₀` bounded and `b` independent of `M`: "the bound needed at short lengths", §9.1),
Proposition 13.3 (§13), §19. All need exactly these two event bounds.

Words of the paper's proof: Lemma 9.10 in each region; one or two tested directions, Lemma 9.11 gives (9.30);
Schur complement `-Im Ψ⁻¹ = (Im z) + 𝒲°^*(Im 𝒴°)𝒲°`; (9.29); nets ((9.31)); deletion of `x`, (9.32),
least singular value of `P₊𝒲ₓ`; Schur on `x`, `(Im 𝒴)_{xx} ⪰ e^{-392b}`. -/
def Stmt : Prop :=
  ∀ cg Cg Cz : ℝ, 0 < cg → cg ≤ Cg → ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ μ : Measure (Matrix (Λ × Fin M) (Λ × Fin M) ℂ), M5.IsBlockGaussianLaw (nnGraph Λ) cg Cg M μ →
  ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ Cz → ∀ b₀ b : ℝ, 1 ≤ b₀ → b₀ ≤ b →
    (∀ (x : Λ) (Ωx : Finset (Fin 3 → ℤ)), M5.IsLocalRegion Λ x.1 Ωx →
      (∀ᵐ H ∂μ, IsUnit (block (matImPart (matResolvent H z)) x x)) ∧
      μ {H | M5.HasCount (Ωx.subtype (· ∈ Λ)) b₀ (matResolvent H z) ∧
          Real.exp (500 * b) < max (matOpNorm (block (matResolvent H z) x x))
            (matOpNorm (block (matImPart (matResolvent H z)) x x)⁻¹)} ≤
        ENNReal.ofReal (Real.exp (C * (M * Ωx.card) - M * b / 8))) ∧
    ∀ (x y : Λ) (Ωx Ωy : Finset (Fin 3 → ℤ)), x ≠ y → M5.IsLocalRegion Λ x.1 Ωx → M5.IsLocalRegion Λ y.1 Ωy →
      μ {H | M5.HasCount (Ωx.subtype (· ∈ Λ)) b₀ (matResolvent H z) ∧ M5.HasCount (Ωy.subtype (· ∈ Λ)) b₀ (matResolvent H z) ∧
          Real.exp (500 * b) < matOpNorm (block (matResolvent H z) x y)} ≤
        ENNReal.ofReal (Real.exp (C * (M * Ωx.card + M * Ωy.card) - M * b / 8))

end QD.M5Directions
