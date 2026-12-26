module

public import QD.Defs.M14.Shells
public import QD.Defs.Observables.Position

/-!
# Proposition 19.3 (Shell identity and retained mass): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix InnerProductSpace

namespace QD.Shells

/-- **Proposition 19.3** (Definition 19.1, Definition 19.2 §19.1; proof Proposition 19.3).
Deterministic (§18).

The statement is the conjunction of (a) and (b). In (b) the constant `c` "depends only on `χ` and `l`": `∀ l χ, ∃ c > 0` before
everything else. **Reading:** one could write "∀ψ unit on ball ∀χ ∃c(χ,l)"; the paper's dependence is only on `χ, l`,
and the users need `c` uniform in `H, x₀, E, δ, K, ψ` (Corollary 19.5 takes `K` a power of `L` and absorbs `c`).

Clause map (paper clause; Lean form; difference and reason):

* "In the setting of Definition 19.1": `IsShellSetting H` (Hermitian, `H_xy = 0` for `|x - y|₁ > 1`, essentially self-adjoint
  on the finitely supported vectors), `Φ` a Borel calculus of the closure, `x₀ : Site`, `l : ℕ`.
* "let `E ∈ ℝ`, `0 < δ ≤ 1` and `K ≥ 1`, and assume that `H` satisfies the shell bounds with constant `K` on a closed interval
  `𝒥 ⊂ [-3,3]` containing `[E-δ, E+δ]`": `𝒥 = [j₁, j₂]`, `-3 ≤ j₁ ≤ E - δ`, `E + δ ≤ j₂ ≤ 3`, and
  `ShellBoundsWith H Φ x₀ l K 𝒥 Y` for a map `Y` (every such `Y`; (a) uses it, and `Y` is a.e. unique).
* "Let `ψ` be a unit vector on `𝖢`, with shell coefficients `w_k` and shell polynomial `p` at `E, δ`": `IsLocalPreparation M l x₀
  ψ` (unit, supported in `{|x - x₀|₁ ≤ l}`); `w_k = shellCoeff H x₀ l E δ ψ k`, `p = shellPoly H x₀ l E δ ψ` (`A(E)` is
  invertible by (i), since `E ∈ 𝒥`).
* (a) "`ψ = ∑_{k=0}^{l+1} ((H - E)/δ)^k w_k`": the powers of `H` act on finitely supported vectors; since `H` has range one and
  `w_k` lives on `𝖢⁺` (radius `l + 1`), `((H-E)/δ)^k w_k` for `k ≤ l + 1` is computed exactly by the compression of `H` to
  `S = shellBall x₀ (2l + 2)`. Lean form: `ψ = extendCubeVec (∑_k (δ⁻¹(H_SS - E))^k w_k)` with `w_k` moved from `𝖢⁺` to `S` by
  extension by zero.
* (a) "For bounded Borel functions `f, g` with `E + δ supp f ⊂ 𝒥`, `⟨f((H-E)/δ)ψ, g(H) f((H-E)/δ)ψ⟩ = (δ/π) ∫ |f(θ)|² g(E+δθ)
  ⟨p(θ), Y(E+δθ)p(θ)⟩ dθ`": `f, g : ℝ → ℂ` measurable and bounded, `f θ ≠ 0 → E + δθ ∈ 𝒥` (support of a Borel function: where it
  is nonzero); `f((H-E)/δ) = Φ (s ↦ f((s-E)/δ))`, `g(H) = Φ g`. **Added conclusion:** the integrand is integrable.
* (b) "For every real `χ ∈ C_c((-1,1))`, not identically zero, the mass `Z_H = ‖χ((H-E)/δ)ψ‖²` satisfies `Z_H ≥ cK^{-3(l+2)³}
  max{δ^{2l+1}, δ ∑_{k=0}^{l+1} ‖w_k‖²}`, where `c > 0` depends only on `χ` and `l`": `χ` continuous, `tsupport χ ⊆ (-1,1)`,
  `χ ≠ 0`; `Z_H = filterMass Φ χ E δ ψ`; `‖w_k‖ = vecNorm2 w_k`; the maximum as `max`.

Not vacuous: `M = 1`, `l = 0`, `H = 0` (then `P_{∂𝖢} = P_{x₀}`, `A(λ) = -λ - i`, `ℛu = (iu, 0)`); the shell bounds hold for the
free Laplacian with a suitable `K` on intervals inside its band; the hypotheses on `f, g, χ` are satisfiable.

Uses: Corollary 19.5 ((b) with `K = L^{1/50}`), Proposition 22.2/Proposition 22.3 (proof of Proposition 22.2 : (a) to expand `φ_t`
and the
measure identity), Lemma 22.4 (through Definition 22.1).

Words of the paper's proof: (19.1) at `λ = E` and the polynomial identity in `λ - E`; the shell bounds (ii) give the
density; outward paths and the least singular values of (i) bound `max_k ‖P A^{-(k+1)}ψ‖ ≥ c_l K^{-(l+1)²}`; the Gram matrix
of `θ^i` for `χ²` and (iii); for wide `δ` a narrower window `g₀` at `(E', δ'')`. -/
def Stmt : Prop :=
  -- (a)
  (∀ (M : ℕ) (H : Mat M) (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M), IsShellSetting H →
    UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ →
  ∀ (x₀ : Site) (l : ℕ) (E δ K j₁ j₂ : ℝ), 0 < δ → δ ≤ 1 → 1 ≤ K → -3 ≤ j₁ → j₁ ≤ E - δ → E + δ ≤ j₂ → j₂ ≤ 3 →
  ∀ Y : ℝ → Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ,
    ShellBoundsWith H Φ x₀ l K (Set.Icc j₁ j₂) Y →
  ∀ ψ : Hil M, IsLocalPreparation M l x₀ ψ →
    let S := shellBall x₀ (2 * l + 2)
    (ψ = extendCubeVec (∑ k ∈ Finset.range (l + 2),
        ((δ⁻¹ : ℂ) • (matCompress H S S - (E : ℂ) • 1)) ^ k *ᵥ
          restrictToCube S (extendCubeVec (shellCoeff H x₀ l E δ ψ k)))) ∧
    ∀ f g : ℝ → ℂ, Measurable f → Measurable g → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) → (∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) →
      (∀ θ, f θ ≠ 0 → E + δ * θ ∈ Set.Icc j₁ j₂) →
      let fH : Hil M →L[ℂ] Hil M := Φ fun s => f ((s - E) / δ)
      let h : ℝ → ℂ := fun θ => ((‖f θ‖ ^ 2 : ℝ) : ℂ) * g (E + δ * θ) *
        (star (shellPoly H x₀ l E δ ψ θ) ⬝ᵥ (Y (E + δ * θ) *ᵥ shellPoly H x₀ l E δ ψ θ))
      Integrable h ∧ ⟪fH ψ, Φ g (fH ψ)⟫_ℂ = ((δ / Real.pi : ℝ) : ℂ) * ∫ θ, h θ) ∧
  -- (b)
  ∀ (l : ℕ) (χ : ℝ → ℝ), Continuous χ → tsupport χ ⊆ Set.Ioo (-1) 1 → χ ≠ 0 →
  ∃ c : ℝ, 0 < c ∧
  ∀ (M : ℕ) (H : Mat M) (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M), IsShellSetting H →
    UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ →
  ∀ (x₀ : Site) (E δ K j₁ j₂ : ℝ), 0 < δ → δ ≤ 1 → 1 ≤ K → -3 ≤ j₁ → j₁ ≤ E - δ → E + δ ≤ j₂ → j₂ ≤ 3 →
    ShellBounds H Φ x₀ l K (Set.Icc j₁ j₂) →
  ∀ ψ : Hil M, IsLocalPreparation M l x₀ ψ →
    c * K ^ (-(3 * ((l : ℝ) + 2) ^ 3)) *
        max (δ ^ (2 * l + 1)) (δ * ∑ k ∈ Finset.range (l + 2), vecNorm2 (shellCoeff H x₀ l E δ ψ k) ^ 2) ≤
      filterMass Φ χ E δ ψ

end QD.Shells
