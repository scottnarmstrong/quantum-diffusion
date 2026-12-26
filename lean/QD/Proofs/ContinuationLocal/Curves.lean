module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Lemma 11.3, Step 1: cancellations from identities along curves

"These identities hold locally in the input and `u`. Their first derivatives in the Brownian
directions and the sum of the time derivative and half the second derivatives give the asserted cancellations." A linear
functional `L` of `Φ` that vanishes along a curve through `p` kills `DΦ(p)` on the velocity, and `D²Φ(p)[q, q] + DΦ(p)[a]` for a
curve with velocity `q` and acceleration `a`.
-/

@[expose] public section

open scoped Topology
open Filter

namespace QD.ContinuationLocal

variable {E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- A function eventually zero at `t₀` has derivative zero there. -/
lemma hasDerivAt_eventually_zero {f : ℝ → K} {f' : K} {t₀ : ℝ} (hf : HasDerivAt f f' t₀) (h0 : ∀ᶠ t in 𝓝 t₀, f t = 0) :
    f' = 0 := by
  have h1 : HasDerivAt f 0 t₀ := (hasDerivAt_const t₀ (0 : K)).congr_of_eventuallyEq h0
  exact hf.unique h1

/-- The first-order cancellation: if `L(Φ(γ t)) = 0` near `0`, then `L(DΦ(γ 0)[γ'(0)]) = 0`. -/
lemma clm_fderiv_eq_zero (Φ : E → F) (L : F →L[ℝ] K) {γ : ℝ → E} {q : E} (hγ : HasDerivAt γ q 0)
    (hΦ : DifferentiableAt ℝ Φ (γ 0)) (h0 : ∀ᶠ t in 𝓝 0, L (Φ (γ t)) = 0) : L (fderiv ℝ Φ (γ 0) q) = 0 := by
  have h := (L.hasFDerivAt.comp (γ 0) hΦ.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ
  exact hasDerivAt_eventually_zero h h0

/-- The second-order cancellation: for a curve with `γ 0 = p`, velocity `γ'` near `0` with `γ' 0 = q`, and acceleration `a` at
`0`, if `L(Φ(γ t)) = 0` near `0` and `Φ` is `C²` at `p`, then `L(D²Φ(p)[q, q] + DΦ(p)[a]) = 0`. -/
lemma clm_second_eq_zero (Φ : E → F) (L : F →L[ℝ] K) {γ γ' : ℝ → E} {p q a : E} (hp : γ 0 = p) (hq : γ' 0 = q)
    (hγ : ∀ᶠ t in 𝓝 0, HasDerivAt γ (γ' t) t) (hγ' : HasDerivAt γ' a 0) (hΦ : ContDiffAt ℝ 2 Φ p)
    (h0 : ∀ᶠ t in 𝓝 0, L (Φ (γ t)) = 0) : L (fderiv ℝ (fderiv ℝ Φ) p q q + fderiv ℝ Φ p a) = 0 := by
  have hγc : ContinuousAt γ 0 := (hγ.self_of_nhds).continuousAt
  have hΦd : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ Φ x :=
    (hΦ.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have hΦd' : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ Φ (γ t) := by
    rw [← hp] at hΦd
    exact hγc.eventually hΦd
  -- the first derivative vanishes near `0`
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), L (fderiv ℝ Φ (γ t) (γ' t)) = 0 := by
    filter_upwards [hγ, hΦd', h0.eventually_nhds] with t ht hd hz
    exact hasDerivAt_eventually_zero ((L.hasFDerivAt.comp (γ t) hd.hasFDerivAt).comp_hasDerivAt t ht) hz
  -- the derivative of the first derivative
  have hD : DifferentiableAt ℝ (fderiv ℝ Φ) p := (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [← hp] at hD
  have h2 : HasDerivAt (fun t => fderiv ℝ Φ (γ t)) (fderiv ℝ (fderiv ℝ Φ) (γ 0) q) 0 :=
    hD.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hq ▸ hγ.self_of_nhds)
  have h3 : HasDerivAt (fun t => fderiv ℝ Φ (γ t) (γ' t))
      (fderiv ℝ (fderiv ℝ Φ) (γ 0) q (γ' 0) + fderiv ℝ Φ (γ 0) a) 0 := h2.clm_apply hγ'
  have h4 := (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3)
  rw [hq, hp] at h4
  exact hasDerivAt_eventually_zero h4 h1

end QD.ContinuationLocal
