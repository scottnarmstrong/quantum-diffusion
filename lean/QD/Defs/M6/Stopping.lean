module

public import QD.Defs.M6.Profiles

/-!
# The bounds defining the stopping time of §10

Paper: §10.2 ((10.10)): "We run the path up to the end of the range of Proposition 10.1
or the first equality in one of the following bounds, whichever comes first. We require `‖H^Λ_s‖` to be at most a sufficiently
large fixed constant. We bound the distance in (10.2) and, when `η = 0`, also the relative error (5.36), by `M^{-0.49}`.
At all sites we require [(10.10)]."

`M6.StoppingBounds` is the conjunction of these bounds (non-strict) at one time `s`, for the input `H'` (the path `H^Λ_s` at that
time) and a trace field `g` (the upper solution at `z = E + iη`, `η > 0`, or the positive branch at `z = E`, `η = 0`; statements
assert which). The stopping time is the first time at which one of the bounds becomes an equality; since all bounds are strict at
`s = 0` (§10.2) and continuous in `s`, "up to the stopping time" means "at every time `s` such that `M6.StoppingBounds` holds
at all times in `[0, s]`", the form in which statements use it. The stopping time itself is not defined as a separate object.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal

namespace QD.M6

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The bounds of (10.10) (§10.2) at the time `s` (`τ = 1 - s`, length `h = (τ + η)^{-1/2}`), for the input `H'`,
the trace field `g` at the upper parameter `z = E + iη` (with `z = E` when `η = 0`), the semicircle value `m` at `z` (`msc(z)`, or
`msc(E+i0)` when `η = 0`), the working order `q` and the constants `C_H` (the fixed bound on `‖H^Λ_s‖`), `C_pos`, `C_mom`, `C_op`.
With `G = G_s(z)`, `X⁺ = 𝒳(G, G^*)`, `X⁺⁺ = 𝒳(G, G)`, `K⁺ = K_s(z, z̄)`, `K⁺⁺ = K_s(z, z)` and `f = f_h` of order `q`:
* `‖H'‖ ≤ C_H`;
* the distance `dist((Im g, X⁺), (Im msc 𝟙, K⁺))` of (10.2) on the singleton grid is at most `M^{-0.49}`;
* when `η = 0`: the transfer is defined (`1 + τX⁺(1 - S)` invertible, as the paper shows at §10.2) and the relative error
  (5.36) on the singleton grid is at most `M^{-0.49}`;
* at all sites: `|gₓ - msc| ≤ M^{-0.49}`, `|(X⁺⁺ - K⁺⁺)_{xy}| ≤ M^{-0.49} f(x,y)`, `(X⁺)_{xy} ≤ C_pos f(x,y)`,
  `Y_{xy} ≤ C_mom f(x,y)` and `λ_{xy} ≤ C_op` (for the level `λ_{xy}` of (10.9), characterized by `M6.IsPoleLevel`).
The paper's choice of the constants is made by the statements. -/
def StoppingBounds (S : Matrix Λ Λ ℝ) (Cpr q CH Cpos Cmom Cop : ℝ) (s η : ℝ) (z m : ℂ)
    (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Prop :=
  matOpNorm H' ≤ CH ∧
  distFromWalk S (cellAverage (singletonGrid Λ)) s z (conj z) m (conj m) g (fun x => conj (g x))
      (twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g)ᴴ) ≤
    ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ)) ∧
  (η = 0 →
    IsUnit (1 + ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g)ᴴ * (1 - cplx S))) ∧
    relError S (1 - s) (pairT (cellAverage (singletonGrid Λ)) s z (conj z) m (conj m) g (fun x => conj (g x)))
        (twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g)ᴴ) ≤
      ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ))) ∧
  (∀ x, ‖g x - m‖ ≤ (M : ℝ) ^ (-0.49 : ℝ)) ∧
  (∀ x y, ‖(twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g) - walkKernel S s m m) x y‖ ≤
    (M : ℝ) ^ (-0.49 : ℝ) * sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1) ∧
  (∀ x y, (twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g)ᴴ x y).re ≤
    Cpos * sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1) ∧
  (∀ x y, blockMoment (shiftedResolvent H' S s z g) x y ≤ Cmom * sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1) ∧
  ∀ x y, ∀ lam : ℝ,
    IsPoleLevel Cop (scaledDilation Cpr q (heightLength (1 - s) η) (shiftedResolvent H' S s z g) x y) lam → lam ≤ Cop

end QD.M6
