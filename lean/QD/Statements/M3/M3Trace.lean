module

public import QD.Defs.M3.Data
public import QD.Defs.M2.Ito
public import QD.Defs.M4.Setting

/-!
# Lemma 7.3: the exact statement

  .
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M3Trace

/-- **Lemma 7.3** (standing assumptions §7.1, notation §7.2;
proof Lemma 7.3).

Standing assumptions of §7 written out as in `QD.M3Ward.Stmt` (`c_*`, (C3), `I = [a, b]`, cube, `M ≥ 1`, Hermitian input `H'`,
`s ∈ [0, 1]`, `z = E + iη` with `E ∈ I`, `0 ≤ η ≤ 1`, branch of Proposition 5.1; `∃ C L₀ ε₂₀` depending on `I, c_*`, before
`0 < ν₀ ≤ 10⁻¹⁶`, `L ≥ L₀`, `0 < ε₂ ≤ ε₂₀`; `R = L^{ν₀}`). The fourth-power parameter is `0 < υ ≤ 1`.

Clause map (paper clause; Lean form; difference and reason):
* hypotheses "(7.1) and (7.2)": `QD.M3.FourthPowerHyp υ h G` and `QD.M3.DataBounds … G g`.
* "For every `𝒮` and `𝗋 ∈ 𝒮`": `∀ 𝒮 : Finset (Root Λ), ∀ 𝗋 ∈ 𝒮`; "in sums over `ι` we include just their directions"
  (§7.2): `∑_{r' ∈ 𝒮} ∑_{ι.root = r'}`; "`ι ∈ 𝗋`": `ι.root = r`.
* `g'_ι = -𝓘⟨G V_ι G⟩` ((7.9)): `QD.traceCoeff S s G (direction S ι)`; `G'_ι = -G V'_ι G`: `QD.resolventNoise S s G ι`.
* first bound of (7.10), `sup_x (∑_ι |g'_ι(x)|²)^{1/2} + (∑_x ∑_{ι∈𝗋} |g'_ι(x)|²)^{1/2} ≤ CR³⁰υh`: written for every `x`
  (equivalent to the supremum).
* "The trace estimates hold also for `S g'_ι`": the same bound with `cplx S *ᵥ g'_ι`.
* second bound `∑_ι |u^*(G'_ι)_{xy}u'|² ≤ CM⁻¹υ²h²` for unit vectors `u, u' ∈ ℂ^M` at `x, y`: `star u ⬝ᵥ (block G'_ι x y *ᵥ u')`.
* `IsUnit (1 - τX⁺⁺S)` (otherwise `𝓘 = 0` by Lean's junk inverse and the trace bounds hold trivially).
* both orientations. "For a lower parameter the inverse and the trace coefficients are conjugated and the matrix
  coefficients are adjointed" (§7.2); the lemma is used at lower parameters of pairs (Lemma 7.7, Lemma 7.8), so the
  conclusions are stated for `G' ∈ {G, G^*}` (with `G^* = G_s(z̄)` for `g(z̄) = conj g`), each with its own `𝓘`.

Uses: Lemma 7.5 (Step 3 : `sup_x ∑_ι |(S g'_ι)_x|² ≤ CR⁶⁰υ²h²`), Lemma 7.7, Lemma 7.8,
Lemma 7.13, Proposition 7.1 (block change (7.5) via the second bound), Lemma 11.4.

Not vacuous: as for `QD.M3Ward.Stmt` (`H' = 0`, `G = msc(z) Id`, `υ = 1`).

Words of the paper's proof: covariance (6.2); (7.11); the `ℓ^∞` and Euclidean bounds of (7.7); seven shifts,
Cauchy–Schwarz and the last assertion of Lemma 7.2; the rank-one bracket of Lemma 6.5; `‖S‖ ≤ 1`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ C L₀ ε₂₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 →
  ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
  ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian →
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
  ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
  ∀ g : Λ → ℂ, M4.IsStabilityBranch H' (walkMatrix c Λ) s ⟨E, η⟩ g →
  ∀ υ : ℝ, 0 < υ → υ ≤ 1 →
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let G := shiftedResolvent H' S s z g
    let h : ℝ := heightLength (1 - s) η
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let R := M3.lengthR L ν₀
    M3.FourthPowerHyp υ h G → M3.DataBounds S s η m n L R ε₂ G g →
    ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G' G' * cplx S)) ∧
      ∀ 𝒮 : Finset (Root Λ), ∀ r ∈ 𝒮,
        let D : Root Λ → Finset (CubeDirection Λ M) := fun r' => Finset.univ.filter (fun ι => ι.root = r')
        let g' : CubeDirection Λ M → Λ → ℂ := fun ι => traceCoeff S s G' (direction S ι)
        (∀ x : Λ, √(∑ r' ∈ 𝒮, ∑ ι ∈ D r', ‖g' ι x‖ ^ 2) + √(∑ x' : Λ, ∑ ι ∈ D r, ‖g' ι x'‖ ^ 2) ≤ C * R ^ 30 * υ * h) ∧
        (∀ x : Λ, √(∑ r' ∈ 𝒮, ∑ ι ∈ D r', ‖(cplx S *ᵥ g' ι) x‖ ^ 2) + √(∑ x' : Λ, ∑ ι ∈ D r, ‖(cplx S *ᵥ g' ι) x'‖ ^ 2) ≤
          C * R ^ 30 * υ * h) ∧
        ∀ (x y : Λ) (u u' : Fin M → ℂ), M3.IsUnitVec u → M3.IsUnitVec u' →
          ∑ r' ∈ 𝒮, ∑ ι ∈ D r', ‖star u ⬝ᵥ (block (resolventNoise S s G' ι) x y *ᵥ u')‖ ^ 2 ≤ C * (M : ℝ)⁻¹ * υ ^ 2 * h ^ 2

end QD.M3Trace
