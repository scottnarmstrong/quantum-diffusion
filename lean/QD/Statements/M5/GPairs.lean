module

public import QD.Defs.M5.Graphs
public import QD.Defs.M1.Walk
public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Matrices
public import QD.Defs.M1.Lattice
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Lemma 9.13 (Local pairs): the exact statement
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.GPairs

/-- **Lemma 9.13**.

Conventions: sets of sites are subsets of `ℤ³` (`Finset (Fin 3 → ℤ)`), read on the sites of `Λ_a` by `A.subtype (· ∈ Λ_a)`; orbital
matrices on `Λ_a` are indexed by `Λ_a × Fin M`; a block of rows `A` and columns `B` is `QD.rectBlock Z (orbitalsOf M A) (orbitalsOf M B)`,
for `G_Ω` with the orbitals of `Ω` as index set (`(orbitalsOf M A).subtype (· ∈ orbitalsOf M Ω)`). `‖·‖` is the operator norm
(`QD.matOpNorm` for square site/orbital matrices, Mathlib's `Matrix.Norms.L2Operator` for rectangular ones); `‖·‖_HS = QD.hsNorm`.

Clause map (paper clause; Lean form; difference and reason):

* "Let `I` be a bulk interval and `ρ ∈ (0,1]`. There are `c > 0` and `k₀`, depending only on `ρ, c_*, I`": `∀ c_* ∈ (0, 1/12]`,
  `I = [a, b]` with `-2 < a ≤ b < 2`, `ρ`; then `∃ c k₀`.
* "Let `k ≥ k₀`, let `Λ_a ⊂ ℤ³` be a cube with walk matrix `S_a`": `QD.IsCubeOfSide Λ_a n`, conductances `c` with (C3)
  (`c_* ≤ c_{x,j}`, degree at most `1/2`), `S_a = QD.walkMatrix c Λ_a`.
* "let `Q, Q' ⊂ Λ_a` be cubes of side `k` sharing a face, and let `Q ∪ Q' ⊂ Ω ⊂ Λ_a`": `Q = QD.cube a₀ k`, `Q' = QD.cube (a₀ ± k eᵢ) k`.
* "`Ω⁺` consists of `Ω` and the sites of `Λ_a` adjacent to it, and `∂Ω` of the sites of `Ω` adjacent to `Λ_a ∖ Ω`": `Ω ∪ QD.outerBoundary`,
  `QD.innerBoundary`, for `QD.nnGraph Λ_a`.
* "For `E ∈ I` let `z = E + ik^{-2}` and `K_a^+ = (|msc(z)|^{-2} Id - S_a)^{-1}`": `QD.walkKernel S_a 1 m m̄` with `m = QD.scStieltjes z`
  (`walkLambda m m̄ = |m|^{-2}`). Added conclusion (rule 3): the matrix inverted is invertible (`|m| < 1`), so `K_a^+` is a genuine inverse.
* "Let `H_a` be Hermitian on `ℓ²(Λ_a; ℂ^M)` with no entry joining `Ω` to `Λ_a ∖ Ω⁺`": `H.IsHermitian`, `block H x y = 0` for `x ∈ Ω`,
  `y ∉ Ω⁺` (the transposed blocks vanish by Hermitian symmetry).
* "`G_a = (H_a - z)^{-1}`, `X_a^+ = (M^{-1}‖(G_a)_{xy}‖²_HS)_{x,y}`, `G_Ω = ((H_a)_{ΩΩ} - z)^{-1}`": `QD.matResolvent`; `X_a^+ =
  QD.twoRes G_a G_aᴴ` (entrywise `M⁻¹ Tr((G_a)_{xy}(G_a)_{xy}^*)`); `G_Ω = QD.matResolvent ((H_a)_{𝓘𝓘}) z`, `𝓘` the orbitals of `Ω`.
* "Suppose that `|Ω⁺| ≤ k^{3.1}`, that `‖X_a^+ - K_a^+‖ ≤ ck²` and `‖(H_a)_{Ω,Ω⁺∖Ω}‖ ≤ k`, and that `‖(G_a)_{xy}‖ ≤ k^{-100}` for
  `x ∈ Q ∪ Q'` and `y ∈ ∂Ω ∪ (Ω⁺ ∖ Ω)`": literally (`1 ≤ M` added: `M` is the number of orbitals).
* "Then for all `A'' ⊂ Q` and `A' ⊂ Q'` with at least `ρk³` sites each, `‖(G_Ω)_{A''A'}‖²_HS ≥ cMk⁵`,
  `‖(G_Ω)_{Q∪Q',∂Ω}‖ ‖(H_a)_{Ω,Ω⁺∖Ω}‖ ≤ k^{-40}`": literally.

Satisfiable and not vacuous: the hypotheses are met by the auxiliary matrix of the proof of Lemma 14.5 with high probability; the lemma is
not used
vacuously.

Uses: Proposition 13.2 and (13.6) (§13.1), Lemma 14.5 / (14.6) (`ρ = ρ_dens`, the auxiliary cube, `H^Λ_1` of range
one, `|Ω⁺| ≤ k^{3.1}`).

Words of the paper's proof: `w = k^{-2}K_a^+𝟙_{A'} = ((Im msc)^{-1} + k²(1 - S_a))^{-1}𝟙_{A'}`, maximum principle; cutoff tested
against `f²/(w + ε)`, the bond identity, box Poincaré; `Σ_{A''} w ≥ c₁k³`; the `X^+` hypothesis on indicators; the resolvent identity
for `G_a - G_Ω` on rows `Q ∪ Q'`, `‖G_Ω‖ ≤ k²`. -/
def Stmt : Prop :=
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
  ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
  ∀ (n : ℕ) (Λa : Finset (Fin 3 → ℤ)), IsCubeOfSide Λa n →
  ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
  ∀ (a₀ : Fin 3 → ℤ) (i : Fin 3) (sg : ℤ), (sg = 1 ∨ sg = -1) →
  ∀ Ω : Finset (Fin 3 → ℤ), cube a₀ k ∪ cube (a₀ + (sg * k) • coordVec i) k ⊆ Ω → Ω ⊆ Λa →
  ∀ E : ℝ, a ≤ E → E ≤ b →
  ∀ (M : ℕ), 1 ≤ M → ∀ H : Matrix (Λa × Fin M) (Λa × Fin M) ℂ, H.IsHermitian →
    let Sa := walkMatrix cd Λa
    let Q := cube a₀ k
    let Q' := cube (a₀ + (sg * k) • coordVec i) k
    let toΛ : Finset (Fin 3 → ℤ) → Finset Λa := fun A => A.subtype (· ∈ Λa)
    let Ωa := toΛ Ω
    let Ωp := Ωa ∪ outerBoundary (nnGraph Λa) Ωa
    let bd := innerBoundary (nnGraph Λa) Ωa
    let z : ℂ := (E : ℂ) + Complex.I * ((k : ℂ) ^ 2)⁻¹
    let m := scStieltjes z
    let Ka := walkKernel Sa 1 m (conj m)
    let Ga := matResolvent H z
    let GΩ := matResolvent (compress H (orbitalsOf M Ωa)) z
    let sub : Finset Λa → Finset (orbitalsOf M Ωa) := fun A => (orbitalsOf M A).subtype (· ∈ orbitalsOf M Ωa)
    (∀ x y : Λa, x ∈ Ωa → y ∉ Ωp → block H x y = 0) →
    (Ωp.card : ℝ) ≤ (k : ℝ) ^ (3.1 : ℝ) →
    matOpNorm (twoRes Ga Gaᴴ - Ka) ≤ c * k ^ 2 →
    ‖rectBlock H (orbitalsOf M Ωa) (orbitalsOf M (Ωp \ Ωa))‖ ≤ k →
    (∀ x y : Λa, x.1 ∈ Q ∪ Q' → y ∈ bd ∪ (Ωp \ Ωa) → matOpNorm (block Ga x y) ≤ (k : ℝ) ^ (-100 : ℝ)) →
    IsUnit (walkLambda m (conj m) • (1 : Matrix Λa Λa ℂ) - ((1 : ℝ) : ℂ) • cplx Sa) ∧
    (∀ A'' A' : Finset (Fin 3 → ℤ), A'' ⊆ Q → A' ⊆ Q' → ρ * k ^ 3 ≤ A''.card → ρ * k ^ 3 ≤ A'.card →
      c * M * k ^ 5 ≤ hsNorm (rectBlock GΩ (sub (toΛ A'')) (sub (toΛ A'))) ^ 2) ∧
    ‖rectBlock GΩ (sub (toΛ (Q ∪ Q'))) (sub bd)‖ * ‖rectBlock H (orbitalsOf M Ωa) (orbitalsOf M (Ωp \ Ωa))‖ ≤
      (k : ℝ) ^ (-40 : ℝ)

end QD.GPairs
