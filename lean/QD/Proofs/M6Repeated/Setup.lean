module

public import QD.Defs.M6.Profiles
public import QD.Defs.M2.Ito
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.OrderClosed
public import QD.Lib.BranchRegularity.ClosedBounds
public import QD.Lib.ContinuationMap
public import QD.Lib.InputchangeShared

/-!
# Lemma 10.6: deterministic facts for the stopped path (§10.2)

* `sqProfile_mono`: the squared profile `f_h(x,y)` is monotone in `h` ("monotonicity of `f_h` in `h`" ).
* `QD.Lib.InputchangeShared.res_conjTranspose` (moved there): `G(z)^* = G(z̄)` for the conjugate trace field and a Hermitian input, so the second
  resolvent `G^*` of `X⁺` is the resolvent of `l = true` in `QD.Lib.M6Path.pair_ito`.
* `continuousAt_noise`: the martingale coefficients `N_ι` of `𝒳(G, G)` and `𝒳(G, G^*)` are continuous in `(s, G)` where the
  Jacobian `1 - τX⁺⁺S` is invertible. The bound (10.20) on the noise then passes from the solutions with the stopping
  bounds to the closure of their set (`ContinuousWithinAt.closure_le`), which is the closed set of the stopped path.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M6Repeated

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **Monotonicity of the profile in `h`.** -/
lemma sqProfile_mono {Cpr q h h' : ℝ} (hCq : 0 < Cpr * q) (hq : 0 ≤ q) (hh : 0 < h) (hhh : h ≤ h')
    (x y : Fin 3 → ℤ) : M6.sqProfile Cpr q h x y ≤ M6.sqProfile Cpr q h' x y := by
  unfold M6.sqProfile
  have hd : (0 : ℝ) ≤ supDist x y := Nat.cast_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by linarith))
  have h1 : 0 < Cpr * q * h := mul_pos hCq hh
  have h2 : (supDist x y : ℝ) / (Cpr * q * h') ≤ (supDist x y : ℝ) / (Cpr * q * h) :=
    div_le_div_of_nonneg_left hd h1 (mul_le_mul_of_nonneg_left hhh hCq.le)
  have h3 : 0 < 1 + (supDist x y : ℝ) / (Cpr * q * h') :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg hd (mul_pos hCq (hh.trans_le hhh)).le)
  exact Real.rpow_le_rpow_of_nonpos h3 (by linarith) (neg_nonpos.2 hq)

lemma continuous_siteTraces' : Continuous fun Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => siteTraces Z := by
  unfold siteTraces siteTrace
  fun_prop

lemma continuous_orbDiag : Continuous fun f : Λ → ℂ => (orbDiag f : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
  unfold orbDiag
  exact continuous_id.comp' (Continuous.matrix_diagonal (by fun_prop))

/-- The inverse Jacobian `𝓘` is continuous in `(s, G)` where the Jacobian is invertible. -/
lemma continuousAt_traceSolve (S : Matrix Λ Λ ℝ) {t : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hU : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S))) :
    ContinuousAt (fun p : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ => traceSolve S p.1 p.2) (t, G) := by
  have hA : Continuous fun p : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ =>
      1 - ((1 - p.1 : ℝ) : ℂ) • (twoRes p.2 p.2 * cplx S) := by
    have h1 := QD.Lib.BranchRegularity.continuous_twoRes₂.comp (continuous_snd.prodMk continuous_snd :
      Continuous fun p : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ => (p.2, p.2))
    exact continuous_const.sub ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).smul
      (h1.matrix_mul continuous_const))
  have hdet : (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 hU).ne_zero
  have hinv := continuousAt_matrix_inv (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S))
    (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)
  unfold traceSolve
  exact hinv.comp (f := fun p : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ =>
    1 - ((1 - p.1 : ℝ) : ℂ) • (twoRes p.2 p.2 * cplx S)) hA.continuousAt

/-- The martingale coefficient of the resolvent is continuous where the inverse Jacobian is. -/
lemma continuousAt_resolventNoise (S : Matrix Λ Λ ℝ) {Γ : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ →
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hΓ : Continuous Γ) {p₀ : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hT : ContinuousAt (fun p => traceSolve S p.1 (Γ p)) p₀) (ι : CubeDirection Λ M) :
    ContinuousAt (fun p => resolventNoise S p.1 (Γ p) ι) p₀ := by
  have hc : ContinuousAt (fun p => traceCoeff S p.1 (Γ p) (direction S ι)) p₀ := by
    unfold traceCoeff
    have h1 : Continuous fun p => siteTraces (Γ p * direction S ι * Γ p) :=
      continuous_siteTraces'.comp ((hΓ.matrix_mul continuous_const).matrix_mul hΓ)
    have h2 : Continuous fun q : Matrix Λ Λ ℂ × (Λ → ℂ) => q.1 *ᵥ q.2 :=
      continuous_fst.matrix_mulVec continuous_snd
    exact (h2.continuousAt.comp (f := fun p => (traceSolve S p.1 (Γ p), siteTraces (Γ p * direction S ι * Γ p)))
      (hT.prodMk h1.continuousAt)).neg
  have ho := continuous_orbDiag (Λ := Λ) (M := M)
  unfold resolventNoise modDirection
  fun_prop

/-- The second resolvent: `G` for `X⁺⁺` (`l = false`), `G^*` for `X⁺` (`l = true`). -/
def secondRes (l : Bool) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  if l then Gᴴ else G

lemma continuous_secondRes (l : Bool) :
    Continuous fun G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => secondRes l G := by
  cases l
  · exact continuous_id
  · exact continuous_id.matrix_conjTranspose

/-- **The noise is continuous** in `(s, G)` where the Jacobian of `G` is invertible, for both second resolvents. -/
lemma continuousAt_noise (S : Matrix Λ Λ ℝ) (l : Bool) {t : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hU : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S))) (x y : Λ) :
    ContinuousAt (fun p : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ =>
      √(∑ ι : CubeDirection Λ M, ‖pairNoise S p.1 p.2 (secondRes l p.2) ι x y‖ ^ 2)) (t, G) := by
  have hΓ₂ : Continuous fun p : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ => secondRes l p.2 :=
    (continuous_secondRes l).comp continuous_snd
  have hT₁ : ContinuousAt (fun p : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ => traceSolve S p.1 p.2) (t, G) :=
    continuousAt_traceSolve S hU
  have hT₂ : ContinuousAt (fun p : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ => traceSolve S p.1 (secondRes l p.2)) (t, G) := by
    cases l
    · exact hT₁
    · have h1 := continuousAt_traceSolve S (QD.Lib.ContinuationMap.isUnit_one_sub_conjTranspose S G hU)
      exact h1.comp_of_eq (f := fun p : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ => (p.1, p.2ᴴ))
        (continuous_fst.prodMk continuous_snd.matrix_conjTranspose).continuousAt rfl
  refine ContinuousAt.sqrt (tendsto_finsetSum _ fun ι _ => ?_)
  have hN₁ := continuousAt_resolventNoise S continuous_snd hT₁ ι
  have hN₂ := continuousAt_resolventNoise S hΓ₂ hT₂ ι
  have hP : ContinuousAt (fun p : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ =>
      pairNoise S p.1 p.2 (secondRes l p.2) ι) (t, G) := by
    unfold pairNoise
    exact (QD.Lib.BranchRegularity.continuous_twoRes₂.continuousAt.comp (f := fun p : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ =>
      (resolventNoise S p.1 p.2 ι, secondRes l p.2)) (hN₁.prodMk hΓ₂.continuousAt)).add
      (QD.Lib.BranchRegularity.continuous_twoRes₂.continuousAt.comp (f := fun p : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ =>
        (p.2, resolventNoise S p.1 (secondRes l p.2) ι)) (continuous_snd.continuousAt.prodMk hN₂))
  have he : Continuous fun Z : Matrix Λ Λ ℂ => ‖Z x y‖ ^ 2 := by fun_prop
  exact he.continuousAt.comp (f := fun p : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ =>
    pairNoise S p.1 p.2 (secondRes l p.2) ι) hP

end QD.M6Repeated
