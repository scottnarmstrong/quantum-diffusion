module

public import QD.Defs.M9.Parameters
public import QD.Defs.M10.Coupling
public import QD.Defs.M10.Strip
public import QD.Defs.Setting.Boundary
public import QD.Defs.Setting.Lengths
public import UnboundedSpectral.Defs.Calculus

/-!
# Proposition 15.2 (Boundary values): the exact statement
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped NNReal Matrix ComplexOrder

namespace QD.PBoundary

/-- **Proposition 15.2** (setting §15; proof Proposition 15.2).

Clause map (paper clause; Lean form; difference and reason):

* "Assume (C3) for a deterministic `c`, (H)": as in `QD.PCut` (Brownian realization of the section, `H = latticeBM cf W 1`).
  "a bulk interval `I'` containing `I` in its interior": `I' = [a,b]`, `-2 < a`, `b < 2`, `I = [a',b']` with `a < a' ≤ b' < b`.
* "Fix the structural parameters": the Theorem 3.3 prefix restricted to the L1 block (`p.ν₀`, `p.B`) over the two
  that occur (reading of `QD.M10Finite`). "For each `D > 0`, complete the admissible choices with the confidences required for
  `D`. For `M ≥ M_0(D)`": the order is `∀I⊂int I' [Σ] ∀D>0 ∃M_0(D) ∃C_D ∀M≥M_0 ∀x ∀j`. The `C` of (15.2), (15.3)
  depends only on `c_*`, the intervals and `Σ`: `∃ C` before `D`. The constants `C_cut, c_cut` of (15.1) are those of
  Proposition 15.1 (absolute); `∃` before `D`. The constant `C_b` of `b_n` for the included cube is chosen with `M₀, C_D`
  ("enlarging `C_D`
  if necessary").
* "each source `x` and level `J = J_j`, outside an event of conditional probability at most `C_DJ^{-D}`": `∀ j x`, outer
  probability of the complement `≤ C_D J^{-D}` (`c` is deterministic, so the conditional probability is `P`).
* (15.2) "`sup_{E∈I', y, 0≤η≤J^{-12}} ‖G_yx(E+iη) - G_yx(E+iJ^{-12})‖ ≤ CJ^{-1/4}`, also for the row", and "The
  existence of the limit at `η = 0` is part of the assertion": on the event, for every calculus `Φ`, every `E ∈ I'` and `y`, the
  boundary blocks `G_yx(E+i0)` and `G_xy(E+i0)` exist (`QD.IsBoundaryBlock`); the bound holds for `0 < η ≤ η_J` and for the
  boundary blocks (`η = 0`), in both orientations.
* "Include in this event the estimate of Proposition 15.1 on the cube of side `⌈J^{40}⌉` about `x`": the cube `Λ_x =
  QD.cubeCenteredAt x ⌈J^{40}⌉`; the block bounds `b_n = QD.cutBound C_b n M` for the blocks of `H` and `H^{Λ_x}_1` meeting `Λ_x`,
  and (15.1) with both adjoints, literally as in `QD.PCut`.
* (15.3) "Then for every `E ∈ I`, `‖[Im G]_xy(E+i0)‖ ≤ CJ^{-1/4}` for `|x-y|_∞ ≥ J^{50}`, and `¼J^{-ν₀} Id ⪯ [Im G]_xx(E+i0)
  ⪯ 3J^{ν₀} Id`": with `[Im G]_xy(E+i0) = (G_xy - G_yx^*)(E+i0)/(2i)` (§3.4), for all boundary blocks (they exist by the
  first clause, `E ∈ I ⊆ I'`); the diagonal via `QD.matImPart`; `⪯` as `Matrix.PosSemidef` of the differences.

Satisfiable: as for `QD.PCut`; the boundary blocks exist on the event, so no clause is vacuous on it.

Uses: Proposition 15.3, Lemma 15.6, `BoundaryAsClaim` (the event and its proof), Proposition 3.4 (through
`BoundaryAsClaim`), `ManycentersClaim` (§15.3), Lemma 17.5 (the diagonal bound (15.3) at `x` and Proposition 15.1),
Proposition 19.4, Proposition 22.2, Proposition 21.4, Proposition 22.3, Proposition 18.2, Definition 22.1, Proposition 1.1: (15.2)
and (15.3) as
stated, for prescribed sources.

Words of the paper's proof: events `Ω_j(x)` of Lemma 15.5, measurable with respect to `H` (cubes with dyadic sides,
(15.1)); union bound `∑_{k≥j} J_k^{-D} ≤ C_D J_j^{-D}`; successive endpoints, (15.10); uniform Cauchy criterion;
Borel–Cantelli; the cube of side `⌈J^{40}⌉` and (15.1) at `η_J` for the distant blocks; adjoint of the reversed block. -/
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
  ∀ D : ℝ, 0 < D → ∃ (M₀ : ℕ) (CD Cb : ℝ), ∀ M : ℕ, M₀ ≤ M →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (j : ℕ) (x : Site),
    let J := lengthJ M B j
    let H : Ω → Mat M := latticeBM cf W 1
    let blk : Mat M → Site → Site → Matrix (Fin M) (Fin M) ℂ := fun A u v o o' => A (u, o) (v, o')
    let n : ℕ := ⌈J ^ (40 : ℝ)⌉₊
    let Λ : Finset Site := cubeCenteredAt (fun i => (x i : ℝ)) n
    let bn : ℝ := cutBound Cb n M
    let H1 : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := hermitianBM (walkMatrix cf Λ) W 1
    let G : ((ℝ → ℂ) → Hil M →L[ℂ] Hil M) → ℝ → ℝ → Site → Site → Matrix (Fin M) (Fin M) ℂ :=
      fun Φ E η u v => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) u v
    P {ω | ¬ (
      -- the estimate of Proposition 15.1 on the cube of side `⌈J^{40}⌉` about `x`
      ((∀ u v : Site, (u ∈ Λ ∨ v ∈ Λ) → matOpNorm (blk (H ω) u v) ≤ bn) ∧
        (∀ u v : Λ, matOpNorm (block (H1 ω) u v) ≤ bn)) ∧
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H ω)).closure Φ →
        (∀ (E η R : ℝ), 0 < η → η ≤ 1 → 0 ≤ R →
          ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 ∈ Λ ∧ ∀ y : Site, y ∉ Λ → R ≤ (supDist p.1 y : ℝ)) →
            let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
            let G1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := (H1 ω - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹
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

end QD.PBoundary
