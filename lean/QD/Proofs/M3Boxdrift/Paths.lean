module

public import QD.Proofs.M3Boxdrift.Point
public import QD.Lib.CoeffContinuity
public import QD.Lib.Direction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# The drift of `𝖰_f` along a path: continuity and integrability

The drift `𝒜_f` of (7.35) (proof of Lemma 7.9) as a function of the time and of the resolvent
(`driftQ`). Along the stopped interval the input, the trace field and hence the resolvent are continuous, the inverses
`(1 - τ X⁺⁺ S)⁻¹` exist for `G` and `G^*`, so the drift is continuous and integrable in time.
-/

public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.M3Boxdrift

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The drift of `𝖰_f = (cc - s) B_f(X⁺, X⁺)` at the time `s` and the resolvent `G`: with `X = 𝒳(G, G^*)`,
`D = X S X + X_res` and the noise coefficients `N_ι`, `(cc - s)(B(X, D) + B(D, X)) - B(X, X) + (cc - s) ∑_ι B(N_ι, N_ι)`. -/
@[expose] noncomputable def driftQ (S : Matrix Λ Λ ℝ) (f : Λ → ℂ) (cc s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : ℝ :=
  (cc - s) * (boxForm f (Matrix.of.symm (twoRes G Gᴴ))
      (Matrix.of.symm (twoRes G Gᴴ * cplx S * twoRes G Gᴴ + M3.residualDrift S s G Gᴴ Finset.univ)) +
    boxForm f (Matrix.of.symm (twoRes G Gᴴ * cplx S * twoRes G Gᴴ + M3.residualDrift S s G Gᴴ Finset.univ))
      (Matrix.of.symm (twoRes G Gᴴ))) - boxForm f (Matrix.of.symm (twoRes G Gᴴ)) (Matrix.of.symm (twoRes G Gᴴ)) +
  (cc - s) * ∑ ι : CubeDirection Λ M,
    boxForm f (Matrix.of.symm (pairNoise S s G Gᴴ ι)) (Matrix.of.symm (pairNoise S s G Gᴴ ι))

/-- The input `H'_{s_in} + ∑_ι (W_ι(t) - W_ι(s_in)) V_ι` is Hermitian. -/
lemma isHermitian_input (S : Matrix Λ Λ ℝ) {H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H₀.IsHermitian)
    (w : CubeDirection Λ M → ℝ) : (H₀ + ∑ ι, ((w ι : ℝ) : ℂ) • direction S ι).IsHermitian := by
  refine hH.add ?_
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  have h := QD.Lib.Direction.isHermitian_direction S ι
  unfold Matrix.IsHermitian at h
  rw [Matrix.conjTranspose_smul, h]
  simp

variable {X : Type*} [TopologicalSpace X] {u : Set X}

lemma continuousOn_boxForm (f : Λ → ℂ) {A A' : X → Matrix Λ Λ ℂ} (hA : ContinuousOn A u) (hA' : ContinuousOn A' u) :
    ContinuousOn (fun x => boxForm f (Matrix.of.symm (A x)) (Matrix.of.symm (A' x))) u :=
  (boxForm f).continuous₂.comp_continuousOn (hA.prodMk hA')

/-- The drift is continuous where the resolvent is, given the two inverses. -/
lemma continuousOn_driftQ (c : Cond) (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (f : Λ → ℂ) (cc : ℝ)
    {s : X → ℝ} {G : X → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hs : ContinuousOn s u) (hG : ContinuousOn G u)
    (h₁ : ∀ x ∈ u, IsUnit (1 - ((1 - s x : ℝ) : ℂ) • (twoRes (G x) (G x) * cplx (walkMatrix c Λ))))
    (h₂ : ∀ x ∈ u, IsUnit (1 - ((1 - s x : ℝ) : ℂ) • (twoRes (G x)ᴴ (G x)ᴴ * cplx (walkMatrix c Λ)))) :
    ContinuousOn (fun x => driftQ (walkMatrix c Λ) f cc (s x) (G x)) u := by
  have hGh : ContinuousOn (fun x => (G x)ᴴ) u := QD.Lib.CoeffContinuity.continuousOn_conjTranspose hG
  have hX : ContinuousOn (fun x => twoRes (G x) (G x)ᴴ) u := QD.Lib.CoeffContinuity.continuousOn_twoRes hG hGh
  have hres : ContinuousOn (fun x => M3.residualDrift (walkMatrix c Λ) (s x) (G x) (G x)ᴴ Finset.univ) u := by
    have e : (fun x => M3.residualDrift (walkMatrix c Λ) (s x) (G x) (G x)ᴴ Finset.univ) =
        fun x => ∑ b : Root Λ, pairRootDrift (walkMatrix c Λ) (s x) (G x) (G x)ᴴ b := by
      funext x
      exact (QD.Lib.ResidualAlgebra.sum_pairRootDrift _ (QD.Lib.Walk.walkMatrix_nonneg hc hdeg)
        QD.Lib.Walk.walkMatrix_symm _ _ _ _).symm
    rw [e]
    exact continuousOn_finsetSum _ fun b _ => QD.Lib.CoeffContinuity.continuousOn_pairRootDrift hs hG hGh h₁ h₂ b
  have hD : ContinuousOn (fun x => twoRes (G x) (G x)ᴴ * cplx (walkMatrix c Λ) * twoRes (G x) (G x)ᴴ +
      M3.residualDrift (walkMatrix c Λ) (s x) (G x) (G x)ᴴ Finset.univ) u :=
    ((hX.mul continuousOn_const).mul hX).add hres
  have hN : ∀ ι, ContinuousOn (fun x => pairNoise (walkMatrix c Λ) (s x) (G x) (G x)ᴴ ι) u :=
    fun ι => QD.Lib.CoeffContinuity.continuousOn_pairNoise hs hG hGh h₁ h₂ ι
  have hcs : ContinuousOn (fun x => cc - s x) u := continuousOn_const.sub hs
  exact ((hcs.mul ((continuousOn_boxForm f hX hD).add (continuousOn_boxForm f hD hX))).sub
    (continuousOn_boxForm f hX hX)).add
    (hcs.mul (continuousOn_finsetSum _ fun ι _ => continuousOn_boxForm f (hN ι) (hN ι)))

/-- A function continuous on `[a, T]` in `ℝ≥0` is integrable on `[a, t]`, `t ≤ T`, as a function of real times. -/
lemma intervalIntegrable_of_continuousOn {F : ℝ≥0 → ℝ} {a T t : ℝ≥0} (hF : ContinuousOn F (Set.Icc a T))
    (hat : a ≤ t) (htT : t ≤ T) : IntervalIntegrable (fun r : ℝ => F r.toNNReal) volume a t := by
  refine ContinuousOn.intervalIntegrable ?_
  refine hF.comp continuous_real_toNNReal.continuousOn fun r hr => ?_
  rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 hat)] at hr
  have hr0 : 0 ≤ r := a.coe_nonneg.trans hr.1
  refine ⟨?_, ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hr.1
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hr.2.trans (NNReal.coe_le_coe.2 htT)

end QD.M3Boxdrift
