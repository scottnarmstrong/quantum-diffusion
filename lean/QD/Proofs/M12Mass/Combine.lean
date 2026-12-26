module

public import QD.Proofs.M12Mass.Events
public import QD.Proofs.M12Mass.Field
public import QD.Proofs.M12Mass.Inputs
public import QD.Lib.GoodInitial
public import QD.Lib.BrownianCubeInput

/-!
# Lemma 17.5: the estimate at one sample from the events of the inputs

The initial estimate at time `s_J` from the regular estimates, and the collection of the
events at one Brownian sample.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory UnboundedSpectral
open scoped Matrix NNReal

namespace QD.M12Mass

open QD.Lib.ResolventLimit QD.Lib.LatticeNoise

variable {M : ℕ}

/-- The mass at the origin, computed on the set of sites `Λ`. -/
noncomputable def massOn (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (Λ : Finset Site) : ℝ :=
  clipTo (1 - massClipRadius M) (1 + massClipRadius M)
    (siteValue (transposeSum (slidingTransform (slidingAverage Λ (ellOf J))
      (massRatio (sol ω.1 Λ (cubeInputOf ω.1 ω.2 Λ (timeOf J))) (vStarReal E)))) 0).re

lemma auxMass_eq (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) :
    auxMass sol E J ω 0 = massOn sol E J ω (auxCube J fun i => (((0 : Site) i : ℤ) : ℝ)) :=
  rfl

/-- The lower corner of the auxiliary cube centred at the origin, and the boxes which it contains. -/
lemma exists_corner (J : ℝ) : ∃ a : Site, auxCube J (fun i => (((0 : Site) i : ℤ) : ℝ)) = cube a ⌈J ^ (100 : ℝ)⌉₊ ∧
    ∀ (k : ℕ) (y : Site), 2 * k + 3 ≤ ⌈J ^ (100 : ℝ)⌉₊ → supDist y 0 ≤ k → y ∈ cube a ⌈J ^ (100 : ℝ)⌉₊ :=
  ⟨_, rfl, fun _ _ h1 h2 => mem_cube_centred h1 h2⟩

/-- The initial estimate at time `s_J` from the regular estimates at `E + iη_J`. -/
lemma init_of_good {Λ : Finset Site} {S : Matrix Λ Λ ℝ} {Cpr ν₀ Cemp q₀ γ₃ CG J E aerr eerr μ : ℝ} {𝒢 : Finpartition Λ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hG : QD.Good S Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 [par12 E J] aerr eerr H)
    (hJ : 1 ≤ J) (hν : 0 ≤ ν₀) (hCpr : 0 ≤ Cpr) (hq₀ : 0 ≤ q₀) (hform : CG * (M : ℝ) ^ (-Numbers.formBoundExp) ≤ μ)
    (hsame : CG * (M : ℝ) ^ (-Numbers.sameSignExp) ≤ μ) :
    M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ 𝒢 [par12 E J] H := by
  obtain ⟨hH, hR1, g, -, -, gZ, hup, hgc⟩ := hG
  exact QD.Lib.GoodInitial.initialEstimateUpper_of_goodClauses hH hR1 hup hgc hJ hν hCpr hq₀ hform hsame

/-- **The estimate at one Brownian sample**, from the facts which hold outside the exceptional events. -/
lemma sample_bound (hM : 0 < M) {c : Cond} {cstar : ℝ} (hc0 : 0 < cstar)
    (hcf : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {n : ℕ} {E J Cpr ν₀ Cemp q₀ γ₃ CG aerr eerr v0 Cm μ : ℝ} (hJ : 3 ≤ J) (hCpr : 1 ≤ Cpr) (hν0 : 0 < ν₀)
    (hν : ν₀ ≤ 0.001) (hq₀ : 0 ≤ q₀) (hℓ : ellOf J + 1 ≤ n)
    {a : Site} (hΛa : auxCube J (fun i => (((0 : Site) i : ℤ) : ℝ)) = cube a n)
    (hin : ∀ y : Site, supDist y 0 ≤ 2 * ellOf J → y ∈ cube a n)
    [Nonempty (cube a n)] (hv0 : 0 < v0) (hv : v0 ≤ vStarReal E)
    (haerr : aerr ≤ (M : ℝ) ^ (-(0.45 : ℝ))) (h7 : J ^ (-7 : ℝ) ≤ (M : ℝ) ^ (-(0.45 : ℝ)))
    (hρ : 2 * (M : ℝ) ^ (-(0.45 : ℝ)) / v0 ≤ massClipRadius M)
    (hform : CG * (M : ℝ) ^ (-Numbers.formBoundExp) ≤ μ) (hsame : CG * (M : ℝ) ^ (-Numbers.sameSignExp) ≤ μ)
    {𝒢 : Finpartition (cube a n)} {H H1 : Matrix (cube a n × Fin M) (cube a n × Fin M) ℂ}
    {wJ w1 : LatticeDirection M → ℝ} (hinput : cubeInputOf c wJ (cube a n) (timeOf J) = H)
    {sol : UpperSolMap M} (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol)
    (hG : QD.Good (walkMatrix c (cube a n)) Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 [par12 E J] aerr eerr H)
    (hend : ∀ (g : cube a n → ℂ) (gZ : ℂ → cube a n → ℂ),
      IsPositiveBranch H (walkMatrix c (cube a n)) (timeOf J) E g →
      RegularClauses (walkMatrix c (cube a n)) Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 aerr eerr H g →
      (∀ z ∈ [par12 E J], IsUpperSolution H (walkMatrix c (cube a n)) (timeOf J) z (gZ z)) →
      GoodClauses (walkMatrix c (cube a n)) Cpr ν₀ Cemp q₀ CG J E 𝒢 [par12 E J] H g gZ →
      normInfInf (traceSolve (walkMatrix c (cube a n)) (timeOf J)
        (shiftedResolvent H (walkMatrix c (cube a n)) (timeOf J) (E : ℂ) g)) < J ^ (0.001 : ℝ))
    (hpar : ∀ (g : cube a n → ℂ), IsPositiveBranch H (walkMatrix c (cube a n)) (timeOf J) E g →
      (∀ x y, matOpNorm (block (shiftedResolvent H (walkMatrix c (cube a n)) (timeOf J) (E : ℂ) g) x y) <
        J ^ (0.001 : ℝ)) →
      (∀ x, matOpNorm (matImPart (block (shiftedResolvent H (walkMatrix c (cube a n)) (timeOf J) (E : ℂ) g) x x))⁻¹ <
        J ^ (0.001 : ℝ)) →
      normInfInf (traceSolve (walkMatrix c (cube a n)) (timeOf J)
        (shiftedResolvent H (walkMatrix c (cube a n)) (timeOf J) (E : ℂ) g)) < J ^ (0.001 : ℝ) →
      ∀ Z : List ℂ, (∀ z ∈ Z, 0 < z.im ∧ z.im ≤ 2 * J ^ (-10 : ℝ) ∧ ‖z - E‖ ≤ 2 * J ^ (-10 : ℝ)) →
      ∃ gZ : ℂ → cube a n → ℂ, (∀ z ∈ Z, IsUpperSolution H (walkMatrix c (cube a n)) (timeOf J) z (gZ z)) ∧
        ∀ z ∈ Z, ∀ x, ‖gZ z x - g x‖ ≤ J ^ (-7 : ℝ))
    (hflow : M6.InitialEstimateUpper (walkMatrix c (cube a n)) Cpr ν₀ Cemp q₀ J μ 𝒢 [par12 E J] H →
      ∀ g1 : cube a n → ℂ, IsUpperSolution H (walkMatrix c (cube a n)) (timeOf J) (par12 E J) g1 →
      ∀ (x : cube a n) (o : Fin M),
        ‖shiftedResolvent H (walkMatrix c (cube a n)) (timeOf J) (par12 E J) g1 (x, o) (x, o) -
          (H1 - par12 E J • (1 : Matrix (cube a n × Fin M) (cube a n × Fin M) ℂ))⁻¹ (x, o) (x, o)‖ ≤ J ^ (-(1 / 4 : ℝ)))
    (hgood : QD.Lib.ResolventLimit.Good (noiseMatrix c w1))
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus (hamOp (noiseMatrix c w1)).closure Φ)
    (hcut : ∀ y ∈ centre (cube a n) (ellOf J), ∀ o,
      ‖latticeResolventBlock Φ (par12 E J) y.1 y.1 o o -
        (H1 - par12 E J • (1 : Matrix (cube a n × Fin M) (cube a n × Fin M) ℂ))⁻¹ (y, o) (y, o)‖ ≤ J ^ (-(1 / 4 : ℝ)))
    (hmany : ∀ y ∈ centre (cube a n) (ellOf J), ∀ B : Matrix (Fin M) (Fin M) ℂ,
      IsBoundaryBlock Φ E y.1 y.1 B →
      matOpNorm (B - latticeResolventBlock Φ (par12 E J) y.1 y.1) ≤ Cm * J ^ (-(1 / 4 : ℝ)))
    (hbd : ∀ x : Site, ∃ B, IsBoundaryBlock Φ E x x B) :
    |auxMass sol E J (c, wJ) 0 - avgField (centre (cube a n) (ellOf J)) E (c, w1)| ≤ (4 + Cm) / v0 * J ^ (-(1 / 4 : ℝ)) := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  choose B hB using hbd
  have hinit : M6.InitialEstimateUpper (walkMatrix c (cube a n)) Cpr ν₀ Cemp q₀ J μ 𝒢 [par12 E J] H :=
    init_of_good hG hJ1 hν0.le (zero_le_one.trans hCpr) hq₀ hform hsame
  have key := sample_estimate (M := M) (a := a) (n := n)
    (G1 := (H1 - par12 E J • (1 : Matrix (cube a n × Fin M) (cube a n × Fin M) ℂ))⁻¹) hM hc0 ⟨hcf, hdeg⟩ (by linarith)
    hCpr hν0 hν hq₀ hℓ hin hv0 hv haerr h7 hρ hG hend hpar hsol (hflow hinit)
    (fun y => latticeResolventBlock Φ (par12 E J) y.1 y.1) (fun y => B y.1) hcut
    (fun y hy => hmany y hy (B y.1) (hB y.1))
  have eA : avgField (centre (cube a n) (ellOf J)) E (c, w1) =
      meanIm (centre (cube a n) (ellOf J)) (fun y => B y.1) (vStarReal E) := by
    unfold avgField meanIm
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [noise_inputShift]
    exact congrArg (· / vStarReal E) (bT_shift hgood (good_shiftMat hgood y.1) hΦ (hB y.1))
  rw [eA, auxMass_eq, hΛa]
  unfold massOn
  rw [hinput]
  exact key

end QD.M12Mass
