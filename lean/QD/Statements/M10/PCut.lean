module

public import QD.Defs.M10.Coupling
public import UnboundedSpectral.Defs.Calculus

/-!
# Proposition 15.1 (Self-adjointness and cutting a cube): the exact statement
-/

@[expose] public section

open MeasureTheory UnboundedSpectral
open scoped NNReal Matrix

namespace QD.PCut

/-- **Proposition 15.1** (standing setting §15; proof Proposition 15.1).

Clause map (paper clause; Lean form; difference and reason):

* Setting: "the field `c` is deterministic and satisfies (C3) … the law of `H` given by (H). We realize `H` at time
  one by taking independent standard real Brownian motions … On every cube `Λ` we use these same paths for `H^Λ_s`": `0 < c_* ≤
  1/12`, `cf : Cond` with `c_* ≤ cf x j` and degree `≤ 1/2`; a Brownian family `W` on the lattice directions
  (`QD.IsBrownianFamily`, which makes `P` a probability measure); `H = QD.latticeBM cf W 1` and `H^Λ_1 = QD.hermitianBM
  (walkMatrix cf Λ) W 1` (the site variances of the cube are the paper's factor `√(1 + S_xx⁻¹∑_{y∉Λ}S_xy)`, see
  `QD/Defs/M10/Coupling.lean`). `M ≥ 1`.
* Constants (§15 "absolute in Proposition 15.1"): `∃ C c > 0` first, before `c_*`, the field and `M`; the
  `C_D` of `b_n` depends on `D` only: `∃ CD : ℝ → ℝ` (a Skolem function of "∀ D ∃ C_D") before `c_*`. The constants `C, c` of
  (15.1) are the same absolute `C, c` (one pair for the whole statement; the paper's constants "may change from line to line",
  and taking the larger `C` and smaller `c` is harmless).
* "For every block and `u ≥ C`, `P(‖H_xy‖ > u) ≤ C exp(-cMu²)`": for all sites `x, y` (blocks that vanish identically satisfy it
  trivially), `P {‖H_xy‖ > u} ≤ C e^{-cMu²}`, the block read as the `M × M` matrix `(H_{(x,o),(y,o')})_{o,o'}`, norm `matOpNorm`.
* "Almost surely, `H` is essentially self-adjoint on finitely supported vectors and, for some `C_H < ∞`, every block meeting the
  box of radius `R ≥ 1` about `0` has norm at most `C_H√log(2+R)`": `∀ᵐ ω`, `IsEssentiallySelfAdjoint (hamOp (H ω))` and `∃ C_H, ∀
  R ≥ 1, ∀ x y` with `|x|_∞ ≤ R` or `|y|_∞ ≤ R`, `‖H_xy‖ ≤ C_H √log(2+R)` (the section's maximum distance, §15).
* "For a cube `Λ` of side `n` and `D > 0`, with probability at least `1 - n^{-D}` all blocks of `H` and `H^Λ_1` meeting `Λ` have
  norm at most `b_n = C_D(1+√((log n)/M))`. On this event, for `E ∈ ℝ`, `0 < η ≤ 1` and `ψ` supported in `Λ` at distance at least
  `R` from its complement, (15.1) …, extending the cube output by zero. The same estimate holds for the two adjoints": the outer
  probability of the complement of the event is `≤ n^{-D}` (`n ≥ 1`; outer measure, so no measurability is presupposed: this is
  "outside an event of probability at most"). The event: the block bounds (`QD.cutBound`) for the blocks of `H` with an index in
  `Λ` and all blocks of `H^Λ_1`; and for every Borel calculus `Φ` of the closure of `hamOp (H ω)` (on the event the paper's `G^∞ =
  Φ ((· - z)⁻¹)`), every `E`, `0 < η ≤ 1`, `R ≥ 0` and `ψ` supported in `{x ∈ Λ : |x - y|_∞ ≥ R ∀ y ∉ Λ}`: `‖G^∞(z)ψ - ι G_1(z)
  ψ|_Λ‖ ≤ C n⁴ b_n η^{-2} e^{-cRη/b_n} ‖ψ‖` with `G_1(z) = (H^Λ_1 - z)⁻¹` (`H^Λ_1` is Hermitian and `Im z = η > 0`, so the inverse
  is the true one), and the same with `G^∞(z)*` (`ContinuousLinearMap.adjoint`) and `G_1(z)ᴴ`. The event does not assert essential
  self-adjointness; if it fails no `Φ` exists and the clause is empty, but self-adjointness holds almost surely by the second
  clause.

Satisfiable: `IsBrownianFamily` has models (`QD.Background.BrownianFamilyExists`); (C3) holds for the constant field `1/12`.

Uses (lines read): Proposition 3.4 (i) (the a.s. clause), Lemma 15.5 ((15.1) on the cube of
side `⌈J^{100B}⌉`, both adjoints), Proposition 15.2 (cubes about `x`, the event included), Lemma 15.6,
Proposition 15.3 (moments of the blocks from the tail bound), Lemma 16.7, Lemma 17.5, Proposition 17.2,
Proposition 3.6, Lemma 19.7, Lemma 19.9, Lemma 20.3, Proposition 18.2, Proposition 19.4, Proposition 1.1: the
block tail, the `b_n` event on a cube and (15.1) as stated.

Words of the paper's proof: `¼`-net of the sphere, Gaussian tail; Borel–Cantelli over dyadic `R`; deficiency spaces vanish (cutoff
`Φ_R`, commutator bound), Reed–Simon criterion; resolvent identity (15.4); (6.32) with `b₁ = b_n`, `b₂ =
η⁻¹`; Schur test. -/
def Stmt : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ CD : ℝ → ℝ,
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    let H : Ω → Mat M := latticeBM cf W 1
    let blk : Mat M → Site → Site → Matrix (Fin M) (Fin M) ℂ := fun A x y o o' => A (x, o) (y, o')
    -- the Gaussian tail of a block
    (∀ x y : Site, ∀ u : ℝ, C ≤ u →
      P {ω | u < matOpNorm (blk (H ω) x y)} ≤ ENNReal.ofReal (C * Real.exp (-(c * M * u ^ 2)))) ∧
    -- almost surely: essential self-adjointness and the logarithmic growth of the blocks
    (∀ᵐ ω ∂P, IsEssentiallySelfAdjoint (hamOp (H ω)) ∧
      ∃ CH : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ x y : Site, ((supDist x 0 : ℝ) ≤ R ∨ (supDist y 0 : ℝ) ≤ R) →
        matOpNorm (blk (H ω) x y) ≤ CH * √(Real.log (2 + R))) ∧
    -- cutting a cube
    ∀ D : ℝ, 0 < D → ∀ (n : ℕ) (Λ : Finset Site), 1 ≤ n → IsCubeOfSide Λ n →
      let bn : ℝ := cutBound (CD D) n M
      let H1 : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := hermitianBM (walkMatrix cf Λ) W 1
      P {ω | ¬ ((∀ x y : Site, (x ∈ Λ ∨ y ∈ Λ) → matOpNorm (blk (H ω) x y) ≤ bn) ∧
          (∀ x y : Λ, matOpNorm (block (H1 ω) x y) ≤ bn) ∧
          ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H ω)).closure Φ →
          ∀ (E η R : ℝ), 0 < η → η ≤ 1 → 0 ≤ R →
          ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 ∈ Λ ∧ ∀ y : Site, y ∉ Λ → R ≤ (supDist p.1 y : ℝ)) →
            let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
            let G1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := (H1 ω - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹
            let bound : ℝ := C * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(c * R * η / bn)) * ‖ψ‖
            ‖Φ (fun s => ((s : ℂ) - z)⁻¹) ψ - extendCubeVec (G1 *ᵥ restrictToCube Λ ψ)‖ ≤ bound ∧
            ‖ContinuousLinearMap.adjoint (Φ (fun s => ((s : ℂ) - z)⁻¹)) ψ -
                extendCubeVec (G1ᴴ *ᵥ restrictToCube Λ ψ)‖ ≤ bound)} ≤
        ENNReal.ofReal ((n : ℝ) ^ (-D))

end QD.PCut
