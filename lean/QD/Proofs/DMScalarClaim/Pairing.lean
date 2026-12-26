module

public import QD.Statements.P1.DMScalarClaim
public import QD.Lib.SignedInvolRes
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# `DMScalarClaim`: the rescaled pairing is a function of the matrix, and a signed involution preserves its law

§4.1: "`x ↦ Qx` … preserves the law of `H`, so the random variable in the second assertion of
Proposition 3.6 has the same law for the pair `(f_1, f_2)` as for `(f_1∘Q⁻¹, f_2∘Q⁻¹)`."

On good matrices the resolvent read through any Borel calculus is the matrix function `QD.Lib.ResolventLimit.res`, so the pairing
`QD.hsKernelPairing` is almost surely a measurable function `pairM` of `H`. Reindexing the sum by `Q` gives
`pairM (Q·h) (f₁, f₂) = pairM h (f₁∘Q, f₂∘Q)`, and `Q·H` has the law of `H` (Wegner's law). Hence the probabilities in the
convergence in probability agree for the two pairs.
-/

@[expose] public section

open MeasureTheory Filter UnboundedSpectral QD.Lib.ResolventLimit QD.Lib.SignedInvol

namespace QD.DMScalarClaim

variable {M : ℕ}

/-- The block `G_{xy}(z)` of the resolvent, as a function of the matrix. -/
noncomputable def resMat (z : ℂ) (x y : Site) (h : Mat M) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun o o' => res z (x, o) (y, o') h

/-- The rescaled pairing `r^{-5} ∑_{x,y} f₂(x/r) ‖G_{xy}(z)‖²_HS / M f₁(y/r)`, as a function of the matrix. -/
noncomputable def pairM (z : ℂ) (r : ℝ) (f₁ f₂ : R3 → ℂ) (h : Mat M) : ℂ :=
  ((r ^ 5 : ℝ) : ℂ)⁻¹ * ∑' p : Site × Site,
    sampleScaled r f₂ p.1 * ((hsNorm (resMat z p.1 p.2 h) ^ 2 / M : ℝ) : ℂ) * sampleScaled r f₁ p.2

lemma measurable_hsNorm_resMat {z : ℂ} (hz : z.im ≠ 0) (x y : Site) :
    Measurable fun h : Mat M => hsNorm (resMat z x y h) := by
  unfold hsNorm resMat
  have hm : ∀ o o' : Fin M, Measurable fun h : Mat M => res z (x, o) (y, o') h :=
    fun o o' => measurable_res hz (x, o) (y, o')
  refine Measurable.sqrt (Finset.measurable_sum _ fun o _ => Finset.measurable_sum _ fun o' _ => ?_)
  exact ((hm o o').norm).pow_const 2

lemma measurable_pairM {z : ℂ} (hz : z.im ≠ 0) (r : ℝ) (f₁ f₂ : R3 → ℂ) : Measurable (pairM (M := M) z r f₁ f₂) := by
  unfold pairM
  refine measurable_const.mul (Measurable.tsum fun p => ?_)
  refine (measurable_const.mul (Complex.measurable_ofReal.comp ?_)).mul measurable_const
  exact ((measurable_hsNorm_resMat hz _ _).pow_const 2).div_const _

lemma resMat_matAct (g : Invol) (z : ℂ) (x y : Site) (h : Mat M) :
    resMat z x y (g.matAct h) = resMat z (g.site x) (g.site y) h := by
  ext o o'
  exact g.res_matAct z (x, o) (y, o') h

lemma sampleScaled_site (g : Invol) (r : ℝ) (f : R3 → ℂ) (x : Site) :
    sampleScaled r f (g.site x) = sampleScaled r (f ∘ g.lin) x := by
  simp only [sampleScaled, g.toE_site, Function.comp_apply, LinearIsometryEquiv.map_smul]

/-- Reindexing the sum by `Q`: `pairM (Q·h) (f₁, f₂) = pairM h (f₁∘Q, f₂∘Q)`. -/
lemma pairM_matAct (g : Invol) (z : ℂ) (r : ℝ) (f₁ f₂ : R3 → ℂ) (h : Mat M) :
    pairM z r f₁ f₂ (g.matAct h) = pairM z r (f₁ ∘ g.lin) (f₂ ∘ g.lin) h := by
  unfold pairM
  congr 1
  rw [← (g.siteEquiv.prodCongr g.siteEquiv).tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Invol.siteEquiv, Equiv.coe_fn_mk, resMat_matAct,
    g.site_site, sampleScaled_site]

/-- On a good matrix, the pairing read through a Borel calculus is `pairM`. -/
lemma hsKernelPairing_eq {h : Mat M} (hg : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) {z : ℂ} (hz : z.im ≠ 0) (r : ℝ) (f₁ f₂ : R3 → ℂ) :
    hsKernelPairing Φ z r f₁ f₂ = pairM z r f₁ f₂ h := by
  unfold hsKernelPairing pairM
  congr 1
  refine tsum_congr fun p => ?_
  have e : latticeResolventBlock Φ z p.1 p.2 = resMat z p.1 p.2 h := by
    ext o o'
    exact (res_eq hg hΦ hz (p.1, o) (p.2, o')).symm
  rw [e]

/-- The point `E + i r^{-2}` of Proposition 3.6. -/
noncomputable def zr (E r : ℝ) : ℂ :=
  (E : ℂ) + ((r ^ 2 : ℝ) : ℂ)⁻¹ * Complex.I

lemma zr_im_ne {E r : ℝ} (hr : r ≠ 0) : (zr E r).im ≠ 0 := by
  have h : (zr E r).im = (r ^ 2)⁻¹ := by
    rw [zr, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, ← Complex.ofReal_inv, Complex.ofReal_re, zero_add]
  rw [h]
  positivity

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Mat M} {Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

/-- **The symmetry of the law**: the convergence in probability of the pairing for `(f₁∘Q, f₂∘Q)` gives that for
`(f₁, f₂)`, with the same limit. -/
lemma tendstoInMeasure_of_symm {κ : ℝ} (hH : Measurable H) (hlaw : P.map H = hamLaw M (constCond κ))
    (hgood : ∀ᵐ w ∂P, QD.Lib.ResolventLimit.Good (H w) ∧ IsBorelCalculus (hamOp (H w)).closure (Φ w)) (g : Invol) (E : ℝ)
    (f₁ f₂ : R3 → ℂ) (c : ℂ)
    (h : TendstoInMeasure P (fun (r : ℝ) (w : Ω) =>
      hsKernelPairing (Φ w) (zr E r) r (f₁ ∘ g.lin) (f₂ ∘ g.lin)) atTop fun _ => c) :
    TendstoInMeasure P (fun (r : ℝ) (w : Ω) => hsKernelPairing (Φ w) (zr E r) r f₁ f₂) atTop fun _ => c := by
  intro ε hε
  refine (h ε hε).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with r hr
  have hz := zr_im_ne (E := E) hr
  set S : Set (Mat M) := {m | ε ≤ edist (pairM (zr E r) r f₁ f₂ m) c} with hSdef
  have hS : MeasurableSet S := measurableSet_le measurable_const ((measurable_pairM hz _ _ _).edist measurable_const)
  have e1 : P {w | ε ≤ edist (hsKernelPairing (Φ w) (zr E r) r (f₁ ∘ g.lin) (f₂ ∘ g.lin)) c} =
      P (H ⁻¹' (g.matAct ⁻¹' S)) := by
    refine measure_congr ?_
    filter_upwards [hgood] with w hw
    change (ε ≤ edist (hsKernelPairing (Φ w) (zr E r) r (f₁ ∘ g.lin) (f₂ ∘ g.lin)) c) =
      (ε ≤ edist (pairM (zr E r) r f₁ f₂ (g.matAct (H w))) c)
    rw [hsKernelPairing_eq hw.1 hw.2 hz, pairM_matAct]
  have e2 : P {w | ε ≤ edist (hsKernelPairing (Φ w) (zr E r) r f₁ f₂) c} = P (H ⁻¹' S) := by
    refine measure_congr ?_
    filter_upwards [hgood] with w hw
    change (ε ≤ edist (hsKernelPairing (Φ w) (zr E r) r f₁ f₂) c) = (ε ≤ edist (pairM (zr E r) r f₁ f₂ (H w)) c)
    rw [hsKernelPairing_eq hw.1 hw.2 hz]
  have e3 : P (H ⁻¹' (g.matAct ⁻¹' S)) = P (H ⁻¹' S) := by
    rw [← Measure.map_apply hH (g.measurable_matAct hS), ← Measure.map_apply hH hS, hlaw,
      ← Measure.map_apply g.measurable_matAct hS, g.map_matAct_hamLaw]
  rw [e1, e2, e3]

end QD.DMScalarClaim
