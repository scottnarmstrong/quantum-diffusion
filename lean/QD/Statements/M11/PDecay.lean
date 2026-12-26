module

public import QD.Defs.M11.Response
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Proposition 16.2 (Decay of the continuum response): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.PDecay

/-- **Proposition 16.2** (equation (16.5) §16.1; proof §16.8).

Clause map (paper clause; Lean form; difference and reason):

* "For every constant symmetric `a_J ≻ 0` and `ρ_J > 0`": `a` symmetric positive definite, `ρ > 0`; the test `f` is a smooth
  function with support radius about `0` and `C^{12}` norm at most `K` (`QD.IsTestFunctionWithin K f` ).
* Existence and uniqueness of the decaying solution is added: for
  `Re ζ > 0` there is exactly one `u` with `QD.IsDecayingSolution a ρ ζ f u`.
* "the solution `ū` of (16.5) is holomorphic in `ζ` on `Re ζ > 0`": for every family `U a' ζ` of decaying solutions (over all
  symmetric positive definite `a'`, so that the derivative in `a` makes sense; unique, so `U` is the solution map), `ζ ↦ U a ζ x`
  is complex differentiable on `Re ζ > 0` for every `x`.
* "For every integer `k ≥ 0`, the function `∂_ζ^k ū`, its first derivative in `a_J` and their spatial derivatives through order
  four are bounded by `P_k(1+|x|)^{-10}`. Here `P_k` is a polynomial depending only on `k` in the support radius of `f`, its
  `C^{12}` norm, `1+|ζ|+(Re ζ)^{-1}`, `ρ+ρ^{-1}` and `‖a‖+‖a^{-1}‖`": `∀ k, ∃ C_k N_k` before `a, ρ, f`: for `m ≤ 4`, `‖D^m_x
  ∂_ζ^k U a ζ x‖ ≤ C_k Λ^{N_k} (1+|x|)^{-10}` and, for every symmetric direction `b`, `‖D^m_x (d/dt)|_{t=0} ∂_ζ^k U (a+tb) ζ x‖ ≤
  C_k Λ^{N_k} ‖b‖ (1+|x|)^{-10}`, with `Λ = 1 + K + (1+|ζ|+(Re ζ)^{-1}) + (ρ+ρ^{-1}) + (‖a‖+‖a^{-1}‖)`. A polynomial with
  nonnegative arguments is bounded by such a monotone power and conversely, and `K` bounds both the support radius and the
  `C^{12}` norm, so this is the paper's bound. The derivative in `a` is taken along symmetric directions `b` (matrices carry no
  norm instance; `‖b‖ = matOpNorm b`).
* Regularity (added; the bounds presuppose the derivatives): `y ↦ ∂_ζ^k U a ζ y` is `C⁴`; for every
  symmetric `b`, `t ↦ ∂_ζ^k U (a+tb) ζ y` is differentiable at `0` for every `y`, and its derivative is `C⁴` in `y`. Users:
  Proposition 16.3 (Taylor expansions of `ū` and its first four derivatives), Lemma 18.7 (§18.4,
  `‖∂_DΨ_f‖_∞` along segments of matrices: the derivative at `t = 0` at every `a` gives differentiability along the segment).

Satisfiable: for `f = 0` the solution is `0`.

Uses: Proposition 16.3 (comparison of responses, two-scale expansion with the derivatives through order four),
Proposition 17.1, Lemma 18.7, Proposition 18.2 (dependence on `ζ` and `a`).

Words of the paper's proof: Fourier transform with `f̂(ξ) = ∫ e^{-iξ·x} f`; symbol `ρ/(ξᵗaξ + ζρ)`; integration by parts in `ξ`
(ten times); derivatives in `ζ` and `a` of the symbol. -/
def Stmt : Prop :=
  ∀ k : ℕ, ∃ (Ck : ℝ) (Nk : ℕ),
  ∀ (a : Matrix (Fin 3) (Fin 3) ℝ) (ρ K : ℝ), a.IsSymm → a.PosDef → 0 < ρ →
  ∀ f : EuclideanSpace ℝ (Fin 3) → ℂ, IsTestFunctionWithin K f →
    (∀ ζ : ℂ, 0 < ζ.re → ∃! u, IsDecayingSolution a ρ ζ f u) ∧
    ∀ U : Matrix (Fin 3) (Fin 3) ℝ → ℂ → EuclideanSpace ℝ (Fin 3) → ℂ,
      (∀ (a' : Matrix (Fin 3) (Fin 3) ℝ) (ζ : ℂ), a'.IsSymm → a'.PosDef → 0 < ζ.re →
        IsDecayingSolution a' ρ ζ f (U a' ζ)) →
      (∀ x, DifferentiableOn ℂ (fun ζ => U a ζ x) {ζ | 0 < ζ.re}) ∧
      ∀ ζ : ℂ, 0 < ζ.re →
        let Λ : ℝ := 1 + K + (1 + ‖ζ‖ + ζ.re⁻¹) + (ρ + ρ⁻¹) + (matOpNorm a + matOpNorm a⁻¹)
        -- regularity (added)
        ContDiff ℝ 4 (fun y => iteratedDeriv k (fun ζ' => U a ζ' y) ζ) ∧
        (∀ b : Matrix (Fin 3) (Fin 3) ℝ, b.IsSymm →
          (∀ y, DifferentiableAt ℝ (fun t : ℝ => iteratedDeriv k (fun ζ' => U (a + t • b) ζ' y) ζ) 0) ∧
          ContDiff ℝ 4 (fun y => deriv (fun t : ℝ => iteratedDeriv k (fun ζ' => U (a + t • b) ζ' y) ζ) 0)) ∧
        ∀ m : ℕ, m ≤ 4 → ∀ x : EuclideanSpace ℝ (Fin 3),
          ‖iteratedFDeriv ℝ m (fun y => iteratedDeriv k (fun ζ' => U a ζ' y) ζ) x‖ ≤
            Ck * Λ ^ Nk * (1 + ‖x‖) ^ (-10 : ℤ) ∧
          ∀ b : Matrix (Fin 3) (Fin 3) ℝ, b.IsSymm →
            ‖iteratedFDeriv ℝ m (fun y => deriv (fun t : ℝ => iteratedDeriv k (fun ζ' => U (a + t • b) ζ' y) ζ) 0) x‖ ≤
              Ck * Λ ^ Nk * matOpNorm b * (1 + ‖x‖) ^ (-10 : ℤ)

end QD.PDecay
