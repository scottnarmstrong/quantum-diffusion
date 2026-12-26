module

public import QD.Proofs.M8Distances.CircDeriv
public import QD.Proofs.M8Distances.LocEntries
public import QD.Lib.TransformLine
public import QD.Lib.ContinuationMap
public import QD.Lib.TraceCalculus

/-!
# Lemma 13.8: the group derivatives of `C°` in the form of `M3LocderivClaim` (proof of Lemma 13.8)

"Choose their precision so the errors per entry are below `ℓ_in^{-10⁶C_vol}` outside the enlargement of the group".
`M3LocderivClaim` localizes `DΦ(p₀)[dp]` for `Φ = C°_{τ'}` as a map of `(v, 𝒴)` (`M7.centredCircMap`), at the state
`p₀ = M7.contPoint S s s' G₁ G₂` and the direction `dp = (dv, 𝓡 dX 𝓡')` of an input `Y''`. At the conjugate pair `G₁ = G`,
`G₂ = G^*` and `s = s' = t` (no continuation, `𝓡 = 𝓡' = 1`) this is the group derivative `circDeriv G (inputDrift S t G Y'')`:
* `siteTraces_inputDrift`: `⟨dG⟩ = f_dr` (the trace equation, when the Jacobian `1 - τ𝒳(G, G)S` is invertible);
* `itoNoise_circ_eq`: the identification `DC°(p₀)[dp] = circDeriv G (inputDrift S t G Y'')`, from
  `QD.Lib.TransformLine.fderiv_centredCircMap`, `inputDrift_conjTranspose` and `inputTraceDrift_conjTranspose`;
* `farSum_circDeriv_le`: a localization `locS D r` of it gives far entry sums `≤ |Λ|²δ` outside any `U` containing the ball of
  radius `D` around the root's site (`farSum_le_of_loc`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

open QD.Lib.TraceCalculus in
/-- **The trace equation**: the site traces of `inputDrift S s G Y` are `inputTraceDrift S s G Y` when the Jacobian
`1 - τ𝒳(G, G)S` is invertible. -/
lemma siteTraces_inputDrift {S : Matrix Λ Λ ℝ} {s : ℝ} {G Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hJ : IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx S))) :
    siteTraces (inputDrift S s G Y) = inputTraceDrift S s G Y := by
  set f := inputTraceDrift S s G Y with hf
  have hJf : f - ((1 - s : ℝ) : ℂ) • (twoRes G G *ᵥ (cplx S *ᵥ f)) = -siteTraces (G * Y * G) := by
    have h : (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx S)) *ᵥ f = -siteTraces (G * Y * G) := by
      rw [hf, inputTraceDrift, traceSolve, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hJ), Matrix.one_mulVec]
    rw [← h, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  have e1 : inputDrift S s G Y = -(G * Y * G) + (1 - s) • (G * orbDiag (cplx S *ᵥ f) * G) := by
    rw [inputDrift, ← Complex.coe_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    abel
  have e2 : siteTraces (inputDrift S s G Y) =
      -siteTraces (G * Y * G) + ((1 - s : ℝ) : ℂ) • (twoRes G G *ᵥ (cplx S *ᵥ f)) := by
    rw [e1, ← siteTraces_orbDiag_sandwich, Complex.coe_smul]
    change traceL _ = -traceL _ + (1 - s) • traceL _
    rw [map_add, map_neg, map_smul]
  rw [e2, ← hJf]
  abel

/-- **The group derivative of `C°` is the noise coefficient of `M3LocderivClaim`** at the conjugate pair, `s = s' = t`.
-/
theorem itoNoise_circ_eq {S : Matrix Λ Λ ℝ} (𝒬 : Matrix Λ Λ ℂ) {t : ℝ} (Δ vs : ℂ)
    {G Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hY : Y.IsHermitian)
    (hJ : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S))) :
    Matrix.of (M7.itoNoise (M7.centredCircMap S 𝒬 (1 - t) Δ vs) (M7.contPoint S t t G Gᴴ)
      (traceGap (inputTraceDrift S t G Y) (inputTraceDrift S t Gᴴ Y),
        Matrix.of.symm (contFactorLeft S (t - t) (twoRes G Gᴴ) *
          (twoRes (inputDrift S t G Y) Gᴴ + twoRes G (inputDrift S t Gᴴ Y)) *
          contFactorRight S (t - t) (twoRes G Gᴴ)))) =
      circDeriv S 𝒬 (1 - t) Δ vs G (inputDrift S t G Y) := by
  have hY' : Yᴴ = Y := hY
  have hR : contFactorLeft S (t - t) (twoRes G Gᴴ) = 1 := by
    rw [contFactorLeft, sub_self, Complex.ofReal_zero, zero_smul, sub_zero, inv_one]
  have hR' : contFactorRight S (t - t) (twoRes G Gᴴ) = 1 := by
    rw [contFactorRight, sub_self, Complex.ofReal_zero, zero_smul, sub_zero, inv_one]
  have hC : continuation S (t - t) (twoRes G Gᴴ) = twoRes G Gᴴ := by
    rw [continuation, sub_self, Complex.ofReal_zero, zero_smul, sub_zero, inv_one, Matrix.one_mul]
  have hD : inputDrift S t Gᴴ Y = (inputDrift S t G Y)ᴴ := QD.Lib.ContinuationMap.inputDrift_conjTranspose S t G Y hY'
  have hv : traceGap (inputTraceDrift S t G Y) (inputTraceDrift S t Gᴴ Y) = pairGap (inputDrift S t G Y) := by
    rw [pairGap, QD.Lib.siteTraces_conjTranspose, siteTraces_inputDrift hJ,
      QD.Lib.ContinuationMap.inputTraceDrift_conjTranspose S t G Y hY']
  rw [hR, hR', Matrix.one_mul, Matrix.mul_one, hv, hD, M7.itoNoise,
    (QD.Lib.TransformLine.fderiv_centredCircMap S 𝒬 (1 - t) Δ vs _ _).1]
  simp only [M7.contPoint, hC, Equiv.apply_symm_apply, circDeriv,
    QD.Lib.TransformLine.circ1, QD.Lib.TransformLine.facU, QD.Lib.TransformLine.facB, QD.Lib.TransformLine.tOne,
    QD.Lib.TransformLine.kappa, transformS, pairGap]

/-- **Far sums of a localized group derivative.** If `M3LocderivClaim` localizes the noise coefficient within `D` of the site
`o` with error `δ`, the far entries of `circDeriv G (inputDrift S t G Y)` off `U × U` sum to `≤ |Λ|²δ` for any `U` containing
the ball of radius `D` around `o`. -/
lemma farSum_circDeriv_le {S : Matrix Λ Λ ℝ} (𝒬 : Matrix Λ Λ ℂ) {t : ℝ} (Δ vs : ℂ)
    {G Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hY : Y.IsHermitian)
    (hJ : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S))) {o : Fin 3 → ℤ} {D δ : ℝ}
    {U : Finset (Fin 3 → ℤ)}
    (hloc : ∃ Z' : Matrix Λ Λ ℂ, (∀ x y, Z' x y ≠ 0 → (supDist x.1 o : ℝ) ≤ D ∧ (supDist y.1 o : ℝ) ≤ D) ∧
      matOpNorm (Matrix.of (M7.itoNoise (M7.centredCircMap S 𝒬 (1 - t) Δ vs) (M7.contPoint S t t G Gᴴ)
        (traceGap (inputTraceDrift S t G Y) (inputTraceDrift S t Gᴴ Y),
          Matrix.of.symm (contFactorLeft S (t - t) (twoRes G Gᴴ) *
            (twoRes (inputDrift S t G Y) Gᴴ + twoRes G (inputDrift S t Gᴴ Y)) *
            contFactorRight S (t - t) (twoRes G Gᴴ)))) - Z') ≤ δ)
    (hU : ∀ x : Λ, (supDist x.1 o : ℝ) ≤ D → x.1 ∈ U) :
    ∑ p : Λ × Λ with ¬(p.1.1 ∈ U ∧ p.2.1 ∈ U), ‖circDeriv S 𝒬 (1 - t) Δ vs G (inputDrift S t G Y) p.1 p.2‖ ≤
      (Fintype.card Λ : ℝ) ^ 2 * δ := by
  rw [← itoNoise_circ_eq 𝒬 Δ vs hY hJ]
  exact farSum_le_of_loc hloc hU

end QD.M8Distances
