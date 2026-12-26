module

public import QD.Lib.LineCurve
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Lemma 10.10, Step 2: the level along the path and its derivatives in `(t, Z)` (proof of Lemma 10.10)

The path of a block is an array `Z : Fin M → Fin M → ℂ` (sup norm), and the level function `F` acts on matrices with the
operator norm. `Matrix.of` is a real-linear map between finite-dimensional spaces, hence continuous (`ofL`), and the level
along the path is `λ(t, Z) = F(c(t) • Z)` (`lev`). For a `C²` function `g` of the level, `g ∘ λ` is `C²` where `c` is
(`contDiffOn_comp_lev`); its first derivative in the direction `(a, V)` is `g'(λ) DF(cZ)(a c' Z + c V)` (`fderiv_comp_lev`),
and its second derivative in the direction `(0, V)` twice is `g''(λ)(DF(cZ)(cV))² + g'(λ) D²F(cZ)[cV, cV]`
(`fderiv_fderiv_comp_lev`, through the second derivative along a line, `QD.Lib.LineCurve`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Pole

variable {M : ℕ}

/-- `Matrix.of` as a continuous real-linear map from arrays (sup norm) to matrices (operator norm). -/
noncomputable def ofL : (Fin M → Fin M → ℂ) →L[ℝ] Matrix (Fin M) (Fin M) ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap

lemma ofL_apply (Z : Fin M → Fin M → ℂ) : ofL Z = Matrix.of Z := rfl

/-- The level along the path: `λ(t, Z) = F(c(t) • Z)`. -/
noncomputable def lev (F : Matrix (Fin M) (Fin M) ℂ → ℝ) (c : ℝ → ℝ) (p : ℝ × (Fin M → Fin M → ℂ)) : ℝ :=
  F (c p.1 • Matrix.of p.2)

variable {F : Matrix (Fin M) (Fin M) ℂ → ℝ} {g c : ℝ → ℝ}

lemma contDiffAt_comp_lev (hg : ContDiff ℝ 2 g) (hF : ContDiff ℝ 2 F) {t : ℝ} (hc : ContDiffAt ℝ 2 c t)
    (Z : Fin M → Fin M → ℂ) : ContDiffAt ℝ 2 (g ∘ lev F c) (t, Z) := by
  have h1 : ContDiffAt ℝ 2 (fun p : ℝ × (Fin M → Fin M → ℂ) => c p.1 • ofL p.2) (t, Z) :=
    (hc.comp (t, Z) contDiffAt_fst).smul (ofL.contDiff.contDiffAt.comp (t, Z) contDiffAt_snd)
  exact hg.contDiffAt.comp _ (hF.contDiffAt.comp _ h1)

/-- `g ∘ λ` is `C²` on `{t < e}` if `c` is `C²` before `e`. -/
lemma contDiffOn_comp_lev (hg : ContDiff ℝ 2 g) (hF : ContDiff ℝ 2 F) {e : ℝ}
    (hc : ∀ t, t < e → ContDiffAt ℝ 2 c t) :
    ContDiffOn ℝ 2 (g ∘ lev F c) {p : ℝ × (Fin M → Fin M → ℂ) | p.1 < e} :=
  fun p hp => (contDiffAt_comp_lev hg hF (hc p.1 hp) p.2).contDiffWithinAt

lemma hasFDerivAt_scaled {c' t : ℝ} (hc : HasDerivAt c c' t) (Z : Fin M → Fin M → ℂ) :
    HasFDerivAt (fun p : ℝ × (Fin M → Fin M → ℂ) => c p.1 • ofL p.2)
      (c t • ofL.comp (ContinuousLinearMap.snd ℝ ℝ (Fin M → Fin M → ℂ)) +
        (c' • ContinuousLinearMap.fst ℝ ℝ (Fin M → Fin M → ℂ)).smulRight (ofL Z)) (t, Z) := by
  have h1 : HasFDerivAt (fun p : ℝ × (Fin M → Fin M → ℂ) => c p.1)
      (c' • ContinuousLinearMap.fst ℝ ℝ (Fin M → Fin M → ℂ)) (t, Z) :=
    hc.comp_hasFDerivAt (t, Z) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × (Fin M → Fin M → ℂ) => ofL p.2)
      (ofL.comp (ContinuousLinearMap.snd ℝ ℝ (Fin M → Fin M → ℂ))) (t, Z) :=
    ofL.hasFDerivAt.comp (t, Z) hasFDerivAt_snd
  exact h1.smul h2

/-- The first derivative of `g ∘ λ` in the direction `(a, V)`. -/
lemma fderiv_comp_lev (hg : Differentiable ℝ g) (hF : Differentiable ℝ F) {c' t : ℝ} (hc : HasDerivAt c c' t)
    (Z : Fin M → Fin M → ℂ) (a : ℝ) (V : Fin M → Fin M → ℂ) :
    fderiv ℝ (g ∘ lev F c) (t, Z) (a, V) =
      deriv g (lev F c (t, Z)) * fderiv ℝ F (c t • Matrix.of Z) ((a * c') • Matrix.of Z + c t • Matrix.of V) := by
  have h := (hg (lev F c (t, Z))).hasDerivAt.comp_hasFDerivAt (t, Z)
    ((hF (c t • ofL Z)).hasFDerivAt.comp (t, Z) (hasFDerivAt_scaled hc Z))
  rw [h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    ofL_apply]
  rw [add_comm (c t • Matrix.of V), mul_comm c' a]

/-- The second derivative of `g ∘ λ` in the direction `(0, V)` twice. -/
lemma fderiv_fderiv_comp_lev (hg : ContDiff ℝ 2 g) (hF : ContDiff ℝ 2 F) {e t : ℝ}
    (hc : ∀ s, s < e → ContDiffAt ℝ 2 c s) (ht : t < e) (Z V : Fin M → Fin M → ℂ) :
    fderiv ℝ (fderiv ℝ (g ∘ lev F c)) (t, Z) (0, V) (0, V) =
      deriv (deriv g) (lev F c (t, Z)) * fderiv ℝ F (c t • Matrix.of Z) (c t • Matrix.of V) ^ 2 +
        deriv g (lev F c (t, Z)) * fderiv ℝ (fderiv ℝ F) (c t • Matrix.of Z) (c t • Matrix.of V) (c t • Matrix.of V) := by
  have hU : IsOpen {p : ℝ × (Fin M → Fin M → ℂ) | p.1 < e} := isOpen_lt continuous_fst continuous_const
  have h1 := QD.Lib.LineCurve.hasDerivAt_fderiv_line hU (contDiffOn_comp_lev hg hF hc)
    (show (t, Z) ∈ {p : ℝ × (Fin M → Fin M → ℂ) | p.1 < e} from ht) (0, V)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hct : HasDerivAt c (deriv c t) t := ((hc t ht).differentiableAt (by norm_num)).hasDerivAt
  set Q : Matrix (Fin M) (Fin M) ℂ := c t • Matrix.of Z with hQ
  set W : Matrix (Fin M) (Fin M) ℂ := c t • Matrix.of V with hW
  have e1 : (fun r : ℝ => fderiv ℝ (g ∘ lev F c) ((t, Z) + r • ((0 : ℝ), V)) ((0 : ℝ), V)) =
      fun r : ℝ => deriv g (F (Q + r • W)) * fderiv ℝ F (Q + r • W) W := by
    funext r
    have ep : (t, Z) + r • ((0 : ℝ), V) = (t, Z + r • V) := by
      refine Prod.ext ?_ ?_ <;> simp
    have eQ : c t • Matrix.of (Z + r • V) = Q + r • W := by
      rw [hQ, hW, smul_comm r (c t), ← smul_add]
      rfl
    rw [ep, fderiv_comp_lev hg1 hF1 hct, zero_mul, zero_smul, zero_add, lev, eQ]
  rw [e1] at h1
  have hl : ∀ r : ℝ, HasDerivAt (fun r : ℝ => Q + r • W) W r := fun r => by
    have h := ((hasDerivAt_id r).smul_const W).const_add Q
    rwa [one_smul] at h
  have h2 : HasDerivAt (fun r : ℝ => F (Q + r • W)) (fderiv ℝ F Q W) 0 := by
    have h := (hF1 (Q + (0 : ℝ) • W)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hl 0)
    rwa [zero_smul, add_zero] at h
  have hg2 : Differentiable ℝ (deriv g) := by
    have h := ContDiff.iterate_deriv' (f := g) 1 1 hg
    rw [Function.iterate_one] at h
    exact h.differentiable (by norm_num)
  have h3 : HasDerivAt (fun r : ℝ => deriv g (F (Q + r • W))) (deriv (deriv g) (F Q) * fderiv ℝ F Q W) 0 := by
    have h := (hg2 (F (Q + (0 : ℝ) • W))).hasDerivAt.comp (0 : ℝ) h2
    rwa [zero_smul, add_zero] at h
  have h4 : HasDerivAt (fun r : ℝ => fderiv ℝ F (Q + r • W) W) (fderiv ℝ (fderiv ℝ F) Q W W) 0 :=
    QD.Lib.LineCurve.hasDerivAt_fderiv_line isOpen_univ hF.contDiffOn (Set.mem_univ Q) W
  have h5 := h3.mul h4
  simp only [zero_smul, add_zero] at h5
  rw [h1.unique h5]
  simp only [lev]
  ring

end QD.M6Pole
