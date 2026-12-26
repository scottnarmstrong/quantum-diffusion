module

public import QD.Proofs.DMScalarClaim.Pairing
public import QD.Lib.HessianProbe
public import QD.Lib.DecayingSolution
public import QD.Lib.RandomLocalCore
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# `DMScalarClaim`: the coefficient matrix commutes with the symmetry

§4.1: "The two limits are deterministic and therefore agree. After a change of variables,
this says that `(a_M, ρ_M)` and `(Qᵗa_MQ, ρ_M)` define the same form … Hence the form determines … the symmetric matrix `a_M`."

We read the form through test functions. For a smooth compactly supported `ψ` put `G = (-∑ a_{ij}∂_i∂_jψ + ζρψ)/ρ`, so that `ψ`
is the decaying solution with source `G`. The limit for the pair `(G, f₂∘Q)` is `ρ ∫ (f₂∘Q) ψ`; by the symmetry of the law it is
also the limit for `(G∘Q, f₂)`, which is `ρ ∫ f₂ v` with `v` the decaying solution with source `G∘Q`. Hence `v = ψ∘Q`, and the
equation of `v` at `0` gives `∑ a_{ij} ∂_i∂_j(ψ∘Q)(0) = ∑ a_{ij} ∂_i∂_jψ(0)`.
-/

@[expose] public section

open MeasureTheory Filter UnboundedSpectral QD.Lib.SignedInvol QD.Lib.HessianProbe QD.Lib.DecayingSolution
open scoped ContDiff FourierTransform

namespace QD.DMScalarClaim

variable {M : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → Mat M}
  {Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

/-- The second partials of a function vanish off its topological support. -/
lemma secondPartial_eq_zero {ψ : EuclideanSpace ℝ (Fin 3) → ℂ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ tsupport ψ)
    (i j : Fin 3) : secondPartial ψ i j x = 0 := by
  have h : ψ =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [secondPartial_congr h]
  simp [secondPartial]

/-- **The coefficient matrix is invariant**: `∑ a_{ij} ∂_i∂_j(ψ∘Q)(0) = ∑ a_{ij} ∂_i∂_jψ(0)` for every test `ψ`. -/
lemma sum_secondPartial_comp {κ : ℝ} (hH : Measurable H) (hlaw : P.map H = hamLaw M (constCond κ))
    (hgood : ∀ᵐ w ∂P, QD.Lib.ResolventLimit.Good (H w) ∧ IsBorelCalculus (hamOp (H w)).closure (Φ w)) (g : Invol)
    {E : ℝ} (hv : 0 < vStarReal E) {a : Matrix (Fin 3) (Fin 3) ℝ} {ρ : ℝ} (hc : AreLimitCoefficients P Φ E a ρ)
    {ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ) :
    ∑ i, ∑ j, (a i j : ℂ) * secondPartial (ψ ∘ g.lin) i j 0 = ∑ i, ∑ j, (a i j : ℂ) * secondPartial ψ i j 0 := by
  set ζ : ℂ := ((vStarReal E : ℂ))⁻¹ with hζ
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.2.1.ne'
  set L : EuclideanSpace ℝ (Fin 3) → ℂ := fun x => ∑ i, ∑ j, (a i j : ℂ) * secondPartial ψ i j x with hL
  set G : EuclideanSpace ℝ (Fin 3) → ℂ := fun x => (-L x + ζ * ρ * ψ x) / ρ with hG
  have hLc : ContDiff ℝ ∞ L :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ => contDiff_const.mul (contDiff_secondPartial hψ i j)
  have hGc : ContDiff ℝ ∞ G := ((hLc.neg).add (contDiff_const.mul hψ)).div_const _
  have hGs : HasCompactSupport G := by
    refine HasCompactSupport.intro hψs.isCompact fun x hx => ?_
    simp only [hG, hL, secondPartial_eq_zero hx, mul_zero, Finset.sum_const_zero, neg_zero,
      image_eq_zero_of_notMem_tsupport hx, zero_add, zero_div]
  have hψd : IsDecayingSolution a ρ ζ G ψ := by
    refine ⟨hψ.of_le (by simp), fun x => ?_, hψs.is_zero_at_infty⟩
    simp only [hG, hL]
    field_simp
  set q := g.lin
  have hGq : ContDiff ℝ ∞ (G ∘ q) := hGc.comp q.contDiff
  have hGqs : HasCompactSupport (G ∘ q) := hGs.comp_homeomorph q.toHomeomorph
  have hquad : ∀ w, 0 ≤ quadForm a w := fun w => by
    simpa [quadForm] using hc.1.posSemidef.dotProduct_mulVec_nonneg w.ofLp
  have hre : 0 < (ζ * ρ).re := by
    rw [hζ, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos (inv_pos.2 hv) hc.2.1
  set v : EuclideanSpace ℝ (Fin 3) → ℂ := fun y => 𝓕 (symb a (ζ * ρ) ρ (G ∘ q)) (-y) with hvdef
  have hvd : IsDecayingSolution a ρ ζ (G ∘ q) v := isDecayingSolution_fourier hquad hre hGq hGqs
  -- the two limits agree
  have key : ∀ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ ∞ f₂ → HasCompactSupport f₂ →
      ∫ x, f₂ x * v x = ∫ x, f₂ x * (ψ ∘ q) x := by
    intro f₂ hf₂ hf₂s
    have hA := hc.2.2 G (f₂ ∘ q) hGc hGs (hf₂.comp q.contDiff) (hf₂s.comp_homeomorph q.toHomeomorph) ψ hψd
    have hGqq : G = (G ∘ q) ∘ q := funext fun x => by simp [q, g.lin_lin]
    rw [hGqq] at hA
    have hA' := tendstoInMeasure_of_symm hH hlaw hgood g E (G ∘ q) f₂ _ hA
    have hB := hc.2.2 (G ∘ q) f₂ hGq hGqs hf₂ hf₂s v hvd
    have e : (ρ : ℂ) * ∫ x, f₂ x * v x = (ρ : ℂ) * ∫ x, (f₂ ∘ q) x * ψ x :=
      (tendstoInMeasure_ae_unique hB hA').exists.choose_spec
    have hcv : ∫ x, (f₂ ∘ q) x * ψ x = ∫ x, f₂ x * (ψ ∘ q) x := by
      have := (LinearIsometryEquiv.measurePreserving q).integral_comp q.toHomeomorph.measurableEmbedding
        (fun y => f₂ y * ψ (q y))
      simpa [q, g.lin_lin] using this
    rw [← hcv]
    exact mul_left_cancel₀ hρ0 e
  -- hence `v = ψ ∘ Q`
  have hvc : Continuous v := hvd.1.continuous
  have hψq : Continuous (ψ ∘ q) := hψ.continuous.comp q.continuous
  have hae := ae_eq_of_integral_contDiff_smul_eq (μ := volume) hvc.locallyIntegrable hψq.locallyIntegrable
    fun φ hφ hφs => by
      have hΦc : ContDiff ℝ ∞ fun x => (φ x : ℂ) := Complex.ofRealCLM.contDiff.comp hφ
      have hΦs : HasCompactSupport fun x => (φ x : ℂ) := hφs.comp_left Complex.ofReal_zero
      simp only [Complex.real_smul]
      exact key _ hΦc hΦs
  have hveq : v = ψ ∘ q := (hvc.ae_eq_iff_eq volume hψq).1 hae
  -- the equation of `v` at `0`
  have h0 := hvd.2.1 0
  rw [hveq] at h0
  simp only [Function.comp_apply, map_zero, hG, hL] at h0
  field_simp at h0
  linear_combination -h0

end QD.DMScalarClaim
