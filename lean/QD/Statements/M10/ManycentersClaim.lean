module

public import QD.Defs.M9.Parameters
public import QD.Defs.M10.Coupling
public import QD.Defs.M10.Strip
public import QD.Defs.Setting.Boundary
public import QD.Defs.Setting.Lengths
public import UnboundedSpectral.Defs.Calculus

/-!
# Claim `ManycentersClaim` (§15.3, many prescribed centers in Proposition 15.2): the exact statement
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped NNReal Matrix ComplexOrder

namespace QD.ManycentersClaim

/-- **Claim `ManycentersClaim`**, §15.3 ("The probability bounds are uniform over prescribed centers, since
all the estimates apply to every translate of `c`. For a list of at most `J^k` centers, taking the exponent in Proposition 15.2
larger than `D+k` gives failure at most `C_DJ^{-D}` for the list. The centers may depend on `c`.").

Clause map (paper clause; Lean form; difference and reason):

* Setting, L1 prefix and constants as in `QD.PBoundary` (the same `C`, `C_cut`, `c_cut` before the confidence).
* "For a list of at most `J^k` centers … failure at most `C_DJ^{-D}` for the list": `∀ k D` (`D > 0`), `∃ M₀ C_D C_b`, `∀ M ≥ M₀`;
  for every level `j` and every finite set `X` of sites with `card X ≤ J^k`, the outer probability that the event of Proposition
  15.2
  fails at some `x ∈ X` is `≤ C_D J^{-D}`. The event at `x` is the conjunction of `QD.PBoundary` (the Proposition 15.1 estimate on
  the cube
  of side `⌈J^{40}⌉` about `x`, (15.2) with the existence of the boundary blocks, (15.3)), written out literally.
* "The centers may depend on `c`": `X` is quantified after the (deterministic) field.
* "uniform over prescribed centers": `M₀, C_D` do not depend on `j`, `X`, the field.

Satisfiable: as for `QD.PBoundary`.

Uses: Lemma 17.5 (the event at the `≤ J^{k}` centers of a cube), Proposition 18.2.

Words of the paper's justification: translation of the field; union bound with exponent `D + k`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a a' b' b : ℝ, -2 < a → a < a' → a' ≤ b' → b' < b → b < 2 →
  -- L1 (Theorem 3.3 prefix)
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  let ν₀ := p.ν₀
  let B := p.B
  ∃ C Ccut ccut : ℝ, 0 < Ccut ∧ 0 < ccut ∧
  ∀ (k D : ℝ), 0 < D → ∃ (M₀ : ℕ) (CD Cb : ℝ), ∀ M : ℕ, M₀ ≤ M →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (j : ℕ) (X : Finset Site),
    let J := lengthJ M B j
    (X.card : ℝ) ≤ J ^ k →
    let H : Ω → Mat M := latticeBM cf W 1
    let blk : Mat M → Site → Site → Matrix (Fin M) (Fin M) ℂ := fun A u v o o' => A (u, o) (v, o')
    let n : ℕ := ⌈J ^ (40 : ℝ)⌉₊
    let bn : ℝ := cutBound Cb n M
    let G : ((ℝ → ℂ) → Hil M →L[ℂ] Hil M) → ℝ → ℝ → Site → Site → Matrix (Fin M) (Fin M) ℂ :=
      fun Φ E η u v => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) u v
    P {ω | ¬ ∀ x ∈ X,
      let Λ : Finset Site := cubeCenteredAt (fun i => (x i : ℝ)) n
      let H1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := hermitianBM (walkMatrix cf Λ) W 1 ω
      (
      -- the estimate of Proposition 15.1 on the cube of side `⌈J^{40}⌉` about `x`
      ((∀ u v : Site, (u ∈ Λ ∨ v ∈ Λ) → matOpNorm (blk (H ω) u v) ≤ bn) ∧
        (∀ u v : Λ, matOpNorm (block H1 u v) ≤ bn)) ∧
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H ω)).closure Φ →
        (∀ (E η R : ℝ), 0 < η → η ≤ 1 → 0 ≤ R →
          ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 ∈ Λ ∧ ∀ y : Site, y ∉ Λ → R ≤ (supDist p.1 y : ℝ)) →
            let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
            let G1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := (H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹
            let bound : ℝ := Ccut * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(ccut * R * η / bn)) * ‖ψ‖
            ‖Φ (fun s => ((s : ℂ) - z)⁻¹) ψ - extendCubeVec (G1 *ᵥ restrictToCube Λ ψ)‖ ≤ bound ∧
            ‖ContinuousLinearMap.adjoint (Φ (fun s => ((s : ℂ) - z)⁻¹)) ψ -
                extendCubeVec (G1ᴴ *ᵥ restrictToCube Λ ψ)‖ ≤ bound) ∧
        -- (15.2): existence of the boundary blocks and the bound, column and row
        (∀ E ∈ Set.Icc a b, ∀ y : Site,
          (∃ Bc, IsBoundaryBlock Φ E y x Bc) ∧ (∃ Br, IsBoundaryBlock Φ E x y Br) ∧
          (∀ η : ℝ, 0 < η → η ≤ etaOf J →
            matOpNorm (G Φ E η y x - G Φ E (etaOf J) y x) ≤ C * J ^ (-(1 / 4 : ℝ)) ∧
            matOpNorm (G Φ E η x y - G Φ E (etaOf J) x y) ≤ C * J ^ (-(1 / 4 : ℝ))) ∧
          (∀ Bc, IsBoundaryBlock Φ E y x Bc → matOpNorm (Bc - G Φ E (etaOf J) y x) ≤ C * J ^ (-(1 / 4 : ℝ))) ∧
          (∀ Br, IsBoundaryBlock Φ E x y Br → matOpNorm (Br - G Φ E (etaOf J) x y) ≤ C * J ^ (-(1 / 4 : ℝ)))) ∧
        -- (15.3)
        (∀ E ∈ Set.Icc a' b',
          (∀ y : Site, J ^ (50 : ℝ) ≤ (supDist x y : ℝ) → ∀ Bxy Byx,
            IsBoundaryBlock Φ E x y Bxy → IsBoundaryBlock Φ E y x Byx →
            matOpNorm ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ)) ≤ C * J ^ (-(1 / 4 : ℝ))) ∧
          ∀ Bxx, IsBoundaryBlock Φ E x x Bxx →
            Matrix.PosSemidef (matImPart Bxx - (((1 / 4 : ℝ) * J ^ (-ν₀) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) ∧
            Matrix.PosSemidef ((((3 : ℝ) * J ^ ν₀ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart Bxx)))} ≤
      ENNReal.ofReal (CD * J ^ (-D))

end QD.ManycentersClaim
