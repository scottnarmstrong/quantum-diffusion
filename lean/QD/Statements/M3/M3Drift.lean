module

public import QD.Defs.M3.Data
public import QD.Defs.M3.Drift
public import QD.Defs.M4.Setting

/-!
# Lemma 7.5: the exact statement

  .
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M3Drift

/-- **Lemma 7.5** (standing assumptions §7.1, displacement hypotheses
§7.2; proof Lemma 7.5).

Standing assumptions of §7 written out as in `QD.M3Ward.Stmt`. Constants:
`C, L₀, ε₂₀` depend on `I, c_*` only; the hypothesis constant `C_q` of (7.14) and of the split sums is
given (`∀ Cq`), and the conclusion constant `Cq'` depends on `I, c_*, Cq` only ("`C_q` may depend also on a fixed base order `q`
and the fixed bounds of the family. It is independent of `q_max`" ), so `∃ Cq'` comes after `∀ Cq` and before
`ν₀, L, ε₂, n, M, q_max, γ`.

Clause map (paper clause; Lean form; difference and reason):
* hypotheses (7.1) (`0 < υ ≤ 1`), (7.2), and (7.14) with its preamble (denominators with
  `γ₀ = 1`, `γ₁ ≥ h` if `q_max ≥ 1`, split sums `≤ C_q`, `𝖿 ≥ 1`, both orientations): `QD.M3.FourthPowerHyp`,
  `QD.M3.DataBounds`, `QD.M3.DisplacedHyp Cq R f υ h γ qmax G`.
* "For every set `𝒮` of roots, both orientations, all retained `k` and all `x, y`": `∀ 𝒮`, `∀ G' ∈ {G, G^*}`,
  `∀ k, |k| ≤ q_max`, `∀ x y`.
* `‖Υ^{(k)}‖ ≤ C_q R^{150} υ`: `orbDisplaceNorm γ k (upsilonOn S s G' 𝒮)`; `‖g_d‖_∞ ≤ CR^{140}υh²`: every entry of
  `traceDriftOn S s G' 𝒮`; `‖𝒲^{(k)}‖ ≤ C_q R^{200} υ 𝖿² h⁴`, `‖Pₓ𝒲^{(k)}‖ + ‖𝒲^{(k)}Pₓ‖ ≤ C_q R^{200} υ 𝖿 h³`,
  `‖𝒲^{(k)}_{xy}‖ ≤ C_q R^{200} υ h²` with `𝒲 = resolventDriftOn S s G' 𝒮` (`= GΥG`).
* "At order zero these bounds hold with `C` in place of `C_q` and `𝖿 = 1` without hypotheses on the positive orders": a separate
  clause under (7.1) and (7.2) only, for the undisplaced matrices (order zero, `γ₀ = 1`).
* `IsUnit (1 - τX⁺⁺S)` in both orientations (`g_d` and `Υ` read `𝓘`, junk on a singular matrix).

Uses: Lemma 7.7, Lemma 7.8 (order zero), Lemma 7.9, Proposition 7.1 (drift of `G` and of `X`),
`M4DriftClaim` ((8.12), §8.3, the same bounds under the basic bounds), Lemma 11.4,
§18.1 ("hence the hypotheses of (8.12)"). They need the order-zero clause with `C` and the displaced clause with `Cq'`
independent of `q_max`.

Not vacuous: at `q_max = 0`, `𝖿 = 1`, `γ = (h^j)_j`, `DisplacedHyp` follows from (7.6) ("For `q_max = 0` we take `𝖿 = 1` and
(7.14) follows from (7.6)", proof of Lemma 18.5); the data hold at `H' = 0`, `G = msc(z) Id` as in `QD.M3Ward.Stmt`.

Words of the paper's proof: mixed products at each displacement of a bond (7.18); `Ψ_{xy} = ∑ (S𝓘)_{yy'} G_{xy'}G_{y'x'}`;
(7.19) with `‖S𝓘‖ ≤ 2` and the Euclidean bounds of Lemma 7.2; split `x - y = (x - x') + (x' - y)`;
`jγ₁γ_{j-1}/γ_j ≤ C_q`; Cauchy–Schwarz; `τh² ≤ 1`; the last term of (7.12) by (7.10); `‖g_d‖_∞ ≤ CR^{78}υh²`; the
product rule for `GΥG`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ C L₀ ε₂₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
  ∀ Cq : ℝ, 0 < Cq → ∃ Cq' : ℝ, 0 < Cq' ∧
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
    -- invertibility, and the order-zero bounds with `C`, `𝖿 = 1`
    (∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G' G' * cplx S)) ∧
      ∀ 𝒮 : Finset (Root Λ),
        matOpNorm (M3.upsilonOn S s G' 𝒮) ≤ C * R ^ 150 * υ ∧
        (∀ x, ‖M3.traceDriftOn S s G' 𝒮 x‖ ≤ C * R ^ 140 * υ * h ^ 2) ∧
        matOpNorm (M3.resolventDriftOn S s G' 𝒮) ≤ C * R ^ 200 * υ * h ^ 4 ∧
        (∀ x, matOpNorm (siteProj M x * M3.resolventDriftOn S s G' 𝒮) +
          matOpNorm (M3.resolventDriftOn S s G' 𝒮 * siteProj M x) ≤ C * R ^ 200 * υ * h ^ 3) ∧
        ∀ x y, matOpNorm (block (M3.resolventDriftOn S s G' 𝒮) x y) ≤ C * R ^ 200 * υ * h ^ 2) ∧
    -- (7.17) at the retained orders under (7.14)
    ∀ (f : ℝ) (γ : ℕ → ℝ) (qmax : ℕ), M3.DisplacedHyp Cq R f υ h γ qmax G →
      ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ 𝒮 : Finset (Root Λ),
      ∀ k : Fin 3 → ℕ, multiIndexAbs k ≤ qmax →
        let 𝒲k := orbDisplaceNorm γ k (M3.resolventDriftOn S s G' 𝒮)
        matOpNorm (orbDisplaceNorm γ k (M3.upsilonOn S s G' 𝒮)) ≤ Cq' * R ^ 150 * υ ∧
        (∀ x, ‖M3.traceDriftOn S s G' 𝒮 x‖ ≤ C * R ^ 140 * υ * h ^ 2) ∧
        matOpNorm 𝒲k ≤ Cq' * R ^ 200 * υ * f ^ 2 * h ^ 4 ∧
        (∀ x, matOpNorm (siteProj M x * 𝒲k) + matOpNorm (𝒲k * siteProj M x) ≤ Cq' * R ^ 200 * υ * f * h ^ 3) ∧
        ∀ x y, matOpNorm (block 𝒲k x y) ≤ Cq' * R ^ 200 * υ * h ^ 2

end QD.M3Drift
