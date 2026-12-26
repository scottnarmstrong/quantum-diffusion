module

public import QD.Proofs.ContinuationLocal.Branch
public import QD.Proofs.ContinuationLocal.Line
public import QD.Proofs.ContinuationLocal.Ward
public import QD.Proofs.ContinuationLocal.CircSmooth
public import QD.Proofs.ContinuationLocal.Curves
public import QD.Lib.Walk
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Lemma 11.3, Step 1: the noise coefficients of `C°_{τ'}` have zero sums

The zero sums of `C°_{τ'}` hold along the line `H + tV_ι` of inputs, whose velocity at
`t = 0` is the noise coefficient of `(v, 𝒴)` in the direction `ι`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix ComplexConjugate
open QD.Lib.TraceCalculus

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The state `(v, 𝒴)` of two branches at the state `x`. -/
noncomputable def pairState (S : Matrix Λ Λ ℝ) (s s' : ℝ) (φ₁ φ₂ : State Λ M → Λ → ℂ)
    (Ψ₁ Ψ₂ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ) (x : State Λ M) : (Λ → ℂ) × (Λ → Λ → ℂ) :=
  (traceGap (φ₁ x) (star (φ₂ x)), QD.Lib.ContinuationMap.contMap S s' (s, pairConjL (Ψ₁ x) (Ψ₂ x)))

lemma traceGap_eq_smul (a b : Λ → ℂ) : traceGap a b = (2 * Complex.I)⁻¹ • (a - b) := by
  funext x
  simp only [traceGap, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [div_eq_inv_mul]

lemma of_pairConjL (A B : Λ × Fin M → Λ × Fin M → ℂ) :
    Matrix.of (pairConjL A B) = twoRes (Matrix.of A) (Matrix.of B)ᴴ := by
  rw [pairConjL_apply]
  rfl

lemma isHermitian_add_smul {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (hV : V.IsHermitian) (t : ℝ) :
    (H + t • V).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial, hH.eq, hV.eq]

/-- The velocity of the state along the line `H + tV`, `V` Hermitian. -/
theorem hasDerivAt_pairState (S : Matrix Λ Λ ℝ) (s s' : ℝ) (z₁ z₂ : ℂ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g₁ g₂ : Λ → ℂ) (P : Matrix Λ Λ ℝ) {U₁ U₂ : Set (State Λ M)} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {φ₁ φ₂ : State Λ M → Λ → ℂ} {Ψ₁ Ψ₂ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ} (hx₁ : baseState H ∈ U₁)
    (hx₂ : baseState H ∈ U₂) (hφ₁ : ContDiffOn ℝ 2 φ₁ U₁) (hφ₂ : ContDiffOn ℝ 2 φ₂ U₂) (hΨ₁ : ContDiffOn ℝ 2 Ψ₁ U₁)
    (hΨ₂ : ContDiffOn ℝ 2 Ψ₂ U₂) (h0₁ : φ₁ (baseState H) = g₁) (h0₂ : φ₂ (baseState H) = g₂)
    (hF₁ : ShiftFormulas (S - s • S) P z₁ φ₁ Ψ₁ (baseState H)) (hF₂ : ShiftFormulas (S - s • S) P z₂ φ₂ Ψ₂ (baseState H))
    (hX : IsUnit (1 - ((s' - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)ᴴ *
      cplx S))) (ι : CubeDirection Λ M) :
    let G₁ := shiftedResolvent H S s z₁ g₁
    let G₂ := (shiftedResolvent H S s z₂ g₂)ᴴ
    let w : State Λ M := (0, Matrix.of.symm (direction S ι))
    pairState S s s' φ₁ φ₂ Ψ₁ Ψ₂ (baseState H) = M7.contPoint S s s' G₁ G₂ ∧
      HasDerivAt (fun t : ℝ => pairState S s s' φ₁ φ₂ Ψ₁ Ψ₂ (baseState H + t • w))
        (M7.contPointNoise S s s' G₁ G₂ ι) 0 := by
  intro G₁ G₂ w
  set x₀ := baseState H
  set V := direction S ι
  have hV : Vᴴ = V := (QD.Lib.Direction.isHermitian_direction S ι).eq
  obtain ⟨e₁, t₁, -, -, f₁⟩ := formulas_base hF₁ h0₁
  obtain ⟨e₂, t₂, -, -, f₂⟩ := formulas_base hF₂ h0₂
  obtain ⟨d₁, D₁, -, -⟩ := f₁ V
  obtain ⟨d₂, D₂, -, -⟩ := f₂ V
  set Ĝ₂ := shiftedResolvent H S s z₂ g₂
  have h0 : x₀ + (0 : ℝ) • w = x₀ := by rw [zero_smul, add_zero]
  have hline : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : State Λ M → F} {U : Set (State Λ M)},
      IsOpen U → x₀ ∈ U → ContDiffOn ℝ 2 f U → HasDerivAt (fun t : ℝ => f (x₀ + t • w)) (fderiv ℝ f x₀ w) 0 :=
    fun hU hx hf => ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hasDerivAt_line x₀ w 0) h0.symm
  have hp₁ := hline hU₁ hx₁ hφ₁
  have hp₂ := hline hU₂ hx₂ hφ₂
  have hq₁ := hline hU₁ hx₁ hΨ₁
  have hq₂ := hline hU₂ hx₂ hΨ₂
  rw [d₁] at hp₁
  rw [d₂] at hp₂
  rw [D₁] at hq₁
  rw [D₂] at hq₂
  have hpc : pairConjL (Ψ₁ x₀) (Ψ₂ x₀) = Matrix.of.symm (twoRes G₁ G₂) := by
    rw [pairConjL_apply, e₁, e₂]
    rfl
  have hst : siteTraces G₂ = star g₂ := by rw [QD.Lib.siteTraces_conjTranspose, ← t₂]
  refine ⟨?_, ?_⟩
  · simp only [pairState, h0₁, h0₂, hpc, M7.contPoint, hst]
    exact Prod.ext (congrArg (fun a => traceGap a (star g₂)) t₁) rfl
  · have hmem : (s, pairConjL (Ψ₁ x₀) (Ψ₂ x₀)) ∈ QD.Lib.ContinuationMap.contSet S s' := by
      simp only [QD.Lib.ContinuationMap.contSet, Set.mem_ofPred_eq, hpc]
      exact hX
    have hC := ((QD.Lib.ContinuationMap.contDiffOn_contMap S s').contDiffAt
      ((QD.Lib.ContinuationMap.isOpen_contSet S s').mem_nhds hmem)).differentiableAt two_ne_zero
    have hb := ContinuousLinearMap.hasDerivAt_of_bilinear (B := pairConjL) (fun _ => hq₁) (fun _ => hq₂)
    have hP := (hasDerivAt_const (0 : ℝ) s).prodMk hb
    rw [h0] at hP
    have hY := hC.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hP (by simp only [h0])
    have hv := ((hp₁.sub hp₂.star).const_smul (2 * Complex.I)⁻¹)
    have hfun : (fun t : ℝ => traceGap (φ₁ (x₀ + t • w)) (star (φ₂ (x₀ + t • w)))) =
        (2 * Complex.I)⁻¹ • ((fun t : ℝ => φ₁ (x₀ + t • w)) - fun t => star (φ₂ (x₀ + t • w))) :=
      funext fun t => by rw [traceGap_eq_smul]; rfl
    rw [← hfun] at hv
    have hval : ((2 * Complex.I)⁻¹ • (traceCoeff S s G₁ V - star (traceCoeff S s Ĝ₂ V)),
        fderiv ℝ (QD.Lib.ContinuationMap.contMap S s') (s, pairConjL (Ψ₁ x₀) (Ψ₂ x₀))
          (0, pairConjL (Ψ₁ x₀) (Matrix.of.symm (-(Ĝ₂ * modDirection S s Ĝ₂ V * Ĝ₂))) +
            pairConjL (Matrix.of.symm (-(G₁ * modDirection S s G₁ V * G₁))) (Ψ₂ x₀))) =
        M7.contPointNoise S s s' G₁ G₂ ι := by
      rw [QD.Lib.ContinuationMap.fderiv_contMap S s' (fun δ X h => QD.Lib.ContinuationMap.continuation_swap S δ X h) _
        hmem]
      refine Prod.ext ?_ ?_
      · change (2 * Complex.I)⁻¹ • (traceCoeff S s G₁ V - star (traceCoeff S s Ĝ₂ V)) =
          traceGap (traceCoeff S s G₁ V) (traceCoeff S s G₂ V)
        rw [traceGap_eq_smul, QD.Lib.traceCoeff_conjTranspose S s Ĝ₂ V hV]
      · change Matrix.of.symm _ = Matrix.of.symm (M7.contNoise S s s' G₁ G₂ ι)
        congr 1
        have e₁' : Ψ₁ x₀ = Matrix.of.symm G₁ := e₁
        have e₂' : Ψ₂ x₀ = Matrix.of.symm Ĝ₂ := e₂
        simp only [e₁', e₂', ← Matrix.of_add_of, of_pairConjL, Equiv.apply_symm_apply, Complex.ofReal_zero, zero_smul,
          sub_zero, M7.contNoise, pairNoise]
        rw [show G₂ = Ĝ₂ᴴ from rfl, QD.Lib.ContinuationMap.resolventNoise_conjTranspose, add_comm]
        rfl
    exact (hv.prodMk hY).congr_deriv hval

lemma rowSumL_eq_zero {Z : Matrix Λ Λ ℂ} (h : HasZeroSums Z) (x : Λ) : rowSumL x (Matrix.of.symm Z) = 0 := by
  have := congrFun h.1 x
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at this
  exact this

lemma colSumL_eq_zero {Z : Matrix Λ Λ ℂ} (h : HasZeroSums Z) (y : Λ) : colSumL y (Matrix.of.symm Z) = 0 := by
  have := congrFun h.2 y
  simp only [Matrix.vecMul, dotProduct, one_mul, Pi.zero_apply] at this
  exact this

end QD.ContinuationLocal
