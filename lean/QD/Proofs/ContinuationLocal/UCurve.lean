module

public import QD.Proofs.ContinuationLocal.Noise
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Lemma 11.3, Step 1: the root variation `u`

Replacing `τS` by `τS - uS_r` in the shifted equation and `(s' - s)S` by `(s' - s)S - uS_r`
in the continuation keeps the difference `τ'S`, so the zero sums hold along `u`; the velocity of `𝒴` in `u` at `u = 0` is
`𝓡(Ẋ - X S_r X)𝓡'` ("The change in the continuation cancels `X_s S_r X_s`").
-/

@[expose] public section

open Filter
open scoped Topology Matrix ComplexConjugate Matrix.Norms.Operator
open QD.Lib.TraceCalculus

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The derivative of `t ↦ A(t)⁻¹ X(t)`. -/
lemma hasDerivAt_inv_mul {A X : ℝ → Matrix Λ Λ ℂ} {A' X' : Matrix Λ Λ ℂ} (hA : HasDerivAt A A' 0)
    (hX : HasDerivAt X X' 0) (hu : IsUnit (A 0)) :
    HasDerivAt (fun t => (A t)⁻¹ * X t) (-((A 0)⁻¹ * A' * (A 0)⁻¹) * X 0 + (A 0)⁻¹ * X') 0 := by
  obtain ⟨u, hu⟩ := hu
  have hI : HasDerivAt (fun t => Ring.inverse (A t)) (-((A 0)⁻¹ * A' * (A 0)⁻¹)) 0 := by
    have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq (0 : ℝ) hA hu
    refine h.congr_deriv ?_
    rw [neg_apply, ContinuousLinearMap.mulLeftRight_apply, ← hu, Matrix.nonsing_inv_eq_ringInverse,
      Ring.inverse_unit]
  have h := hI.mul hX
  simp only [← Matrix.nonsing_inv_eq_ringInverse] at h
  refine h.congr_deriv ?_
  rw [add_comm]

/-- The state `(v, 𝒴)` with the continuation `(s' - s)S - x.1 P`. -/
noncomputable def pairStateU (S P : Matrix Λ Λ ℝ) (s s' : ℝ) (φ₁ φ₂ : State Λ M → Λ → ℂ)
    (Ψ₁ Ψ₂ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ) (x : State Λ M) : (Λ → ℂ) × (Λ → Λ → ℂ) :=
  (traceGap (φ₁ x) (star (φ₂ x)),
    siteToPiL ((1 - siteOfL (pairConjL (Ψ₁ x) (Ψ₂ x)) * cplx ((s' - s) • S - x.1 • P))⁻¹ *
      siteOfL (pairConjL (Ψ₁ x) (Ψ₂ x))))

lemma siteOfL_apply (K : Λ → Λ → ℂ) : siteOfL K = Matrix.of K := rfl

/-- The Ward identities at a state of two branches with the root variation `x.1` ((5.22)): shift
`S - sS - x.1 P`, continuation `(s' - s)S - x.1 P`, whose difference is `(1 - s')S`. -/
theorem wardPair_alongU (hRes : QD.ResidualClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) (c : Cond) (hcl : ∀ x j, cstar ≤ c x j) (hcd : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) (s s' : ℝ)
    (z₁ z₂ : ℂ) (P : Matrix Λ Λ ℝ) (hP : P.IsSymm)
    (φ₁ φ₂ : State Λ M → Λ → ℂ) (Ψ₁ Ψ₂ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ) (x : State Λ M)
    (hH : (Matrix.of x.2).IsHermitian)
    (hsol₁ : (x, φ₁ x) ∈ shiftGood (walkMatrix c Λ - s • walkMatrix c Λ) P z₁)
    (hsol₂ : (x, φ₂ x) ∈ shiftGood (walkMatrix c Λ - s • walkMatrix c Λ) P z₂)
    (hF₁ : ShiftFormulas (walkMatrix c Λ - s • walkMatrix c Λ) P z₁ φ₁ Ψ₁ x)
    (hF₂ : ShiftFormulas (walkMatrix c Λ - s • walkMatrix c Λ) P z₂ φ₂ Ψ₂ x)
    (hC : IsUnit (1 - siteOfL (pairConjL (Ψ₁ x) (Ψ₂ x)) * cplx ((s' - s) • walkMatrix c Λ - x.1 • P))) :
    WardPair (walkMatrix c Λ) (1 - s') (specGap z₁ (conj z₂))
      (pairStateU (walkMatrix c Λ) P s s' φ₁ φ₂ Ψ₁ Ψ₂ x).1
      (Matrix.of (pairStateU (walkMatrix c Λ) P s s' φ₁ φ₂ Ψ₁ Ψ₂ x).2) := by
  set S := walkMatrix c Λ with hSdef
  have hsymm : S.IsSymm := Matrix.IsSymm.ext fun i j => (QD.Lib.Walk.walkMatrix_symm j i)
  set Φ₀ := S - s • S - x.1 • P with hΦ₀
  set Φ₁ := (s' - s) • S - x.1 • P with hΦ₁
  have eA : ∀ z g, shiftArg (S - s • S) P z x g = argOf (Matrix.of x.2) Φ₀ z g := fun z g => rfl
  have hsolve : ∀ {z : ℂ} {φ : State Λ M → Λ → ℂ} {Ψ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ},
      (x, φ x) ∈ shiftGood (S - s • S) P z → ShiftFormulas (S - s • S) P z φ Ψ x →
      (IsUnit (argOf (Matrix.of x.2) Φ₀ z (φ x)) ∧
        ∀ y, φ x y = siteTrace (argOf (Matrix.of x.2) Φ₀ z (φ x))⁻¹ y) ∧
        Matrix.of (Ψ x) = (argOf (Matrix.of x.2) Φ₀ z (φ x))⁻¹ := by
    intro z φ Ψ hs hF
    obtain ⟨h1, h2, -⟩ := hF
    refine ⟨⟨by rw [← eA]; exact hs.1, fun y => ?_⟩, ?_⟩
    · refine (congrFun h2 y).trans ?_
      rw [shiftRes, eA]
      rfl
    · rw [h1, shiftRes, eA]
      rfl
  obtain ⟨hs₁, hΨ₁⟩ := hsolve hsol₁ hF₁
  obtain ⟨hs₂, hΨ₂⟩ := hsolve hsol₂ hF₂
  have hΦ : Φ₀ - Φ₁ = (1 - s') • S := by
    rw [hΦ₀, hΦ₁, sub_smul, sub_smul, one_smul]
    abel
  have hX : IsUnit (1 - twoRes (argOf (Matrix.of x.2) Φ₀ z₁ (φ₁ x))⁻¹ ((argOf (Matrix.of x.2) Φ₀ z₂ (φ₂ x))⁻¹)ᴴ *
      cplx Φ₁) := by
    rw [siteOfL_apply, of_pairConjL, hΨ₁, hΨ₂] at hC
    exact hC
  have h := wardPair_cont hRes hc0 hc1 hbox c hcl hcd hM (Matrix.of x.2) hH Φ₀ Φ₁
    ((hsymm.sub (hsymm.smul s)).sub (hP.smul _)) ((hsymm.smul _).sub (hP.smul _)) s' hΦ z₁ z₂ (φ₁ x) (φ₂ x) hs₁ hs₂ hX
  have e : Matrix.of (pairStateU S P s s' φ₁ φ₂ Ψ₁ Ψ₂ x).2 = (1 - twoRes (argOf (Matrix.of x.2) Φ₀ z₁ (φ₁ x))⁻¹
      ((argOf (Matrix.of x.2) Φ₀ z₂ (φ₂ x))⁻¹)ᴴ * cplx Φ₁)⁻¹ *
        twoRes (argOf (Matrix.of x.2) Φ₀ z₁ (φ₁ x))⁻¹ ((argOf (Matrix.of x.2) Φ₀ z₂ (φ₂ x))⁻¹)ᴴ := by
    change (1 - siteOfL (pairConjL (Ψ₁ x) (Ψ₂ x)) * cplx Φ₁)⁻¹ * siteOfL (pairConjL (Ψ₁ x) (Ψ₂ x)) = _
    rw [siteOfL_apply, of_pairConjL, hΨ₁, hΨ₂]
  rw [e]
  exact h

/-- The continuation algebra: `𝓡(Ẋ C - X P)𝓡X + 𝓡Ẋ = 𝓡(Ẋ - X P X)𝓡'` for `C = (s' - s)S`. -/
lemma cont_velocity_algebra (R R' X X' C P : Matrix Λ Λ ℂ) (hB : (1 - C * X) * R' = 1) (hsw : R * X = X * R') :
    R * (X' * C + X * -P) * R * X + R * X' = R * (X' - X * P * X) * R' := by
  have e : R * (X' - X * P * X) * R' = R * (X' * C + X * -P) * R * X + R * X' + R * X' * ((1 - C * X) * R' - 1) +
      R * (X' * C + X * -P) * (X * R' - R * X) := by noncomm_ring
  rw [e, hB, ← hsw, sub_self, sub_self, mul_zero, mul_zero, add_zero, add_zero]

/-- The velocity of the state in the root variation, at `u = 0`. -/
theorem hasDerivAt_pairStateU (S P : Matrix Λ Λ ℝ) (s s' : ℝ) {U₁ U₂ : Set (State Λ M)} (hU₁ : IsOpen U₁)
    (hU₂ : IsOpen U₂) {φ₁ φ₂ : State Λ M → Λ → ℂ} {Ψ₁ Ψ₂ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ}
    (hφ₁ : ContDiffOn ℝ 2 φ₁ U₁) (hφ₂ : ContDiffOn ℝ 2 φ₂ U₂) (hΨ₁ : ContDiffOn ℝ 2 Ψ₁ U₁)
    (hΨ₂ : ContDiffOn ℝ 2 Ψ₂ U₂) (x₀ : State Λ M) (hx0 : x₀.1 = 0) (hx₁ : x₀ ∈ U₁) (hx₂ : x₀ ∈ U₂)
    (hX : IsUnit (1 - ((s' - s : ℝ) : ℂ) • (Matrix.of (pairConjL (Ψ₁ x₀) (Ψ₂ x₀)) * cplx S))) :
    let wu : State Λ M := (1, 0)
    let X := Matrix.of (pairConjL (Ψ₁ x₀) (Ψ₂ x₀))
    let X' := Matrix.of (pairConjL (Ψ₁ x₀) (fderiv ℝ Ψ₂ x₀ wu) + pairConjL (fderiv ℝ Ψ₁ x₀ wu) (Ψ₂ x₀))
    HasDerivAt (fun t : ℝ => pairStateU S P s s' φ₁ φ₂ Ψ₁ Ψ₂ (x₀ + t • wu))
      ((2 * Complex.I)⁻¹ • (fderiv ℝ φ₁ x₀ wu - star (fderiv ℝ φ₂ x₀ wu)),
        Matrix.of.symm (contFactorLeft S (s' - s) X * (X' - X * cplx P * X) * contFactorRight S (s' - s) X)) 0 := by
  intro wu X X'
  have h0 : x₀ + (0 : ℝ) • wu = x₀ := by rw [zero_smul, add_zero]
  have hl := hasDerivAt_line x₀ wu 0
  have d₁ : HasDerivAt (fun t : ℝ => φ₁ (x₀ + t • wu)) (fderiv ℝ φ₁ x₀ wu) 0 :=
    ((hφ₁.contDiffAt (hU₁.mem_nhds hx₁)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
  have d₂ : HasDerivAt (fun t : ℝ => φ₂ (x₀ + t • wu)) (fderiv ℝ φ₂ x₀ wu) 0 :=
    ((hφ₂.contDiffAt (hU₂.mem_nhds hx₂)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
  have e₁ : HasDerivAt (fun t : ℝ => Ψ₁ (x₀ + t • wu)) (fderiv ℝ Ψ₁ x₀ wu) 0 :=
    ((hΨ₁.contDiffAt (hU₁.mem_nhds hx₁)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
  have e₂ : HasDerivAt (fun t : ℝ => Ψ₂ (x₀ + t • wu)) (fderiv ℝ Ψ₂ x₀ wu) 0 :=
    ((hΨ₂.contDiffAt (hU₂.mem_nhds hx₂)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
  have hv := (d₁.sub d₂.star).const_smul (2 * Complex.I)⁻¹
  have hfun : (fun t : ℝ => traceGap (φ₁ (x₀ + t • wu)) (star (φ₂ (x₀ + t • wu)))) =
      (2 * Complex.I)⁻¹ • ((fun t : ℝ => φ₁ (x₀ + t • wu)) - fun t => star (φ₂ (x₀ + t • wu))) :=
    funext fun t => by rw [traceGap_eq_smul]; rfl
  rw [← hfun] at hv
  have hb := ContinuousLinearMap.hasDerivAt_of_bilinear (B := pairConjL) (fun _ => e₁) (fun _ => e₂)
  have hXm : HasDerivAt (fun t : ℝ => siteOfL (pairConjL (Ψ₁ (x₀ + t • wu)) (Ψ₂ (x₀ + t • wu)))) (siteOfL
      (pairConjL (Ψ₁ x₀) (fderiv ℝ Ψ₂ x₀ wu) + pairConjL (fderiv ℝ Ψ₁ x₀ wu) (Ψ₂ x₀))) 0 := by
    have := siteOfL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hb
    simp only [h0] at this
    exact this
  have ht : ∀ t : ℝ, (x₀ + t • wu).1 = t := fun t => by
    simp only [Prod.fst_add, Prod.smul_fst, hx0, wu, smul_eq_mul, mul_one, zero_add]
  have hCf : (fun t : ℝ => cplx ((s' - s) • S - (x₀ + t • wu).1 • P)) =
      fun t : ℝ => cplx ((s' - s) • S) - t • cplx P := funext fun t => by
    rw [ht, QD.Lib.Cplx.cplx_sub, QD.Lib.Cplx.cplx_smul t (A := P), Complex.coe_smul]
  have hCd : HasDerivAt (fun t : ℝ => cplx ((s' - s) • S - (x₀ + t • wu).1 • P)) (-cplx P) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (cplx P : Matrix Λ Λ ℂ)).const_sub (cplx ((s' - s) • S))
    simp only [one_smul, id] at this
    rw [hCf]
    exact this
  have hA := (hXm.mul hCd).const_sub (1 : Matrix Λ Λ ℂ)
  have hC0 : cplx ((s' - s) • S - (x₀ + (0 : ℝ) • wu).1 • P) = cplx ((s' - s) • S) := by
    rw [ht, zero_smul, sub_zero]
  have hA0 : (1 : Matrix Λ Λ ℂ) - siteOfL (pairConjL (Ψ₁ (x₀ + (0 : ℝ) • wu)) (Ψ₂ (x₀ + (0 : ℝ) • wu))) *
      cplx ((s' - s) • S - (x₀ + (0 : ℝ) • wu).1 • P) = 1 - ((s' - s : ℝ) : ℂ) • (X * cplx S) := by
    rw [hC0, h0, QD.Lib.Cplx.cplx_smul, Matrix.mul_smul]
    rfl
  have hY := hasDerivAt_inv_mul hA hXm (by simp only [Pi.mul_apply]; rw [hA0]; exact hX)
  have hY' := siteToPiL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hY
  refine (hv.prodMk hY').congr_deriv ?_
  refine Prod.ext rfl ?_
  change siteToPiL _ = siteToPiL _
  congr 1
  simp only [Pi.mul_apply]
  rw [hA0, h0]
  change _ = contFactorLeft S (s' - s) X * (X' - X * cplx P * X) * contFactorRight S (s' - s) X
  rw [hx0, zero_smul, sub_zero]
  obtain ⟨hu', hsw⟩ := QD.Lib.ContinuationMap.continuation_swap S (s' - s) X hX
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hu'
  have hB : (1 - cplx ((s' - s) • S) * X) * contFactorRight S (s' - s) X = 1 := by
    rw [QD.Lib.Cplx.cplx_smul, Matrix.smul_mul]
    exact Matrix.mul_nonsing_inv _ hdet
  have hsw' : contFactorLeft S (s' - s) X * X = X * contFactorRight S (s' - s) X := hsw
  have e := cont_velocity_algebra (contFactorLeft S (s' - s) X) (contFactorRight S (s' - s) X) X X'
    (cplx ((s' - s) • S)) (cplx P) hB hsw'
  rw [← e]
  change -(contFactorLeft S (s' - s) X * -(X' * cplx ((s' - s) • S) + X * -cplx P) * contFactorLeft S (s' - s) X) *
    X + contFactorLeft S (s' - s) X * X' = _
  noncomm_ring

lemma pairStateU_eq (S P : Matrix Λ Λ ℝ) (s s' : ℝ) (φ₁ φ₂ : State Λ M → Λ → ℂ)
    (Ψ₁ Ψ₂ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ) (x : State Λ M) (hx : x.1 = 0) :
    pairStateU S P s s' φ₁ φ₂ Ψ₁ Ψ₂ x = pairState S s s' φ₁ φ₂ Ψ₁ Ψ₂ x := by
  refine Prod.ext rfl ?_
  change siteToPiL ((1 - siteOfL (pairConjL (Ψ₁ x) (Ψ₂ x)) * cplx ((s' - s) • S - x.1 • P))⁻¹ *
    siteOfL (pairConjL (Ψ₁ x) (Ψ₂ x))) = Matrix.of.symm (continuation S (s' - s) (Matrix.of (pairConjL (Ψ₁ x) (Ψ₂ x))))
  rw [hx, zero_smul, sub_zero, QD.Lib.Cplx.cplx_smul, Matrix.mul_smul]
  rfl

end QD.ContinuationLocal
