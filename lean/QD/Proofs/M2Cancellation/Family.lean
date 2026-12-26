module

public import QD.Statements.M1.ResidualClaim
public import QD.Lib.TraceCalculus
public import QD.Lib.ContinuationMap
public import QD.Lib.ContinuationDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import QD.Proofs.M2Cancellation.Curve

/-!
# The family of resolvents and continuations of Step 2 of lemma 6.3

proof of Lemma 6.3: `𝒮₀ = τS - rP` in the equation of the resolvent and `𝒮₁ = (s'-s)S - rP` in the continuation,
with the input as a second variable. The resolvents exist and are `C²` near `r = 0` and the given input by the implicit function
theorem (`QD.Lib.TraceCalculus`). This file gives the derivatives at the given data of one resolvent and of the continuation.
-/

public section

open Filter
open scoped Topology Matrix Matrix.Norms.Operator

namespace QD.M2Cancellation

open QD.Lib.TraceCalculus

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma orbDiag_smul_cplx (S : Matrix Λ Λ ℝ) (a : ℝ) (f : Λ → ℂ) :
    (orbDiag (cplx (a • S) *ᵥ f) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = (a : ℂ) • orbDiag (cplx S *ᵥ f) := by
  rw [QD.Lib.Cplx.cplx_smul, Matrix.smul_mulVec, orbDiag, orbDiag, ← Matrix.diagonal_smul]
  rfl

lemma cplx_shift_zero (S P : Matrix Λ Λ ℝ) (a : ℝ) : cplx (a • S - (0 : ℝ) • P) = (a : ℂ) • cplx S := by
  rw [zero_smul, sub_zero, QD.Lib.Cplx.cplx_smul]

/-- The state at which the parameter is `0` and the input is `H`. -/
@[expose] noncomputable def baseState (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : State Λ M := (0, Matrix.of.symm H)

variable (S P : Matrix Λ Λ ℝ) (t : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z : ℂ) (g : Λ → ℂ)

/-- A branch of solutions of the trace equation with the shift `(1 - t) S - r P`, near `r = 0` and the input `H`, and its first
and second derivatives at that state. -/
structure Branch (φ : State Λ M → Λ → ℂ) (Ψ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ) (U : Set (State Λ M)) : Prop where
  isOpen : IsOpen U
  mem : baseState H ∈ U
  smoothφ : ContDiffOn ℝ 2 φ U
  smoothΨ : ContDiffOn ℝ 2 Ψ U
  value : φ (baseState H) = g
  valueΨ : Matrix.of (Ψ (baseState H)) = shiftedResolvent H S t z g
  solves : ∀ x ∈ U, IsUnit (shiftArg ((1 - t) • S) P z x (φ x)) ∧
    Matrix.of (Ψ x) = (shiftArg ((1 - t) • S) P z x (φ x))⁻¹ ∧ φ x = siteTraces (Matrix.of (Ψ x))
  dr :
    let G := shiftedResolvent H S t z g
    let d := -(traceSolve S t G *ᵥ siteTraces (G * orbDiag (cplx P *ᵥ g) * G))
    fderiv ℝ φ (baseState H) (1, 0) = d ∧
      Matrix.of (fderiv ℝ Ψ (baseState H) (1, 0)) =
        -(G * (orbDiag (cplx P *ᵥ g) - ((1 - t : ℝ) : ℂ) • orbDiag (cplx S *ᵥ d)) * G)
  dV : ∀ V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
    let G := shiftedResolvent H S t z g
    let V' := modDirection S t G V
    let w : State Λ M := (0, Matrix.of.symm V)
    fderiv ℝ φ (baseState H) w = traceCoeff S t G V ∧
      Matrix.of (fderiv ℝ Ψ (baseState H) w) = -(G * V' * G) ∧
      fderiv ℝ (fderiv ℝ φ) (baseState H) w w = traceSolve S t G *ᵥ ((2 : ℝ) • siteTraces (G * V' * G * V' * G)) ∧
      Matrix.of (fderiv ℝ (fderiv ℝ Ψ) (baseState H) w w) = (2 : ℝ) • (G * V' * G * V' * G) +
        ((1 - t : ℝ) : ℂ) • (G * orbDiag (cplx S *ᵥ fderiv ℝ (fderiv ℝ φ) (baseState H) w w) * G)

lemma shiftArg_base : shiftArg ((1 - t) • S) P z (baseState H) g = shiftedArg H S t z g := by
  change H - z • 1 - orbDiag (cplx ((1 - t) • S - (0 : ℝ) • P) *ᵥ g) = _
  rw [zero_smul, sub_zero, orbDiag_smul_cplx]
  rfl

/-- The branch through a solution `g` at which the linearized trace equation is invertible. -/
lemma exists_branch (hA : IsUnit (shiftedArg H S t z g)) (hfix : g = siteTraces (shiftedResolvent H S t z g))
    (hJ : IsUnit (1 - ((1 - t : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H S t z g) (shiftedResolvent H S t z g) * cplx S))) :
    ∃ φ Ψ U, Branch S P t H z g φ Ψ U := by
  have hres : shiftRes ((1 - t) • S) P z (baseState H) g = shiftedResolvent H S t z g := by
    rw [shiftRes, shiftArg_base]
    rfl
  have hΦ : cplx ((1 - t) • S - (baseState H : State Λ M).1 • P) = ((1 - t : ℝ) : ℂ) • cplx S :=
    cplx_shift_zero S P (1 - t)
  have hgood : (baseState H, g) ∈ shiftGood ((1 - t) • S) P z (M := M) := by
    refine ⟨?_, ?_⟩
    · change IsUnit (shiftArg ((1 - t) • S) P z (baseState H) g)
      rwa [shiftArg_base]
    · change IsUnit (1 - twoRes (shiftRes ((1 - t) • S) P z (baseState H) g)
        (shiftRes ((1 - t) • S) P z (baseState H) g) * cplx ((1 - t) • S - (baseState H : State Λ M).1 • P))
      rw [hres, hΦ, Matrix.mul_smul]
      exact hJ
  obtain ⟨U, φ, Ψ, hU, hKU, hφ, hΨ, hK, hsol, hF⟩ := exists_shiftSolution ((1 - t) • S) P z {baseState H}
    (fun _ => g)
    (fun x hx => by
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨hgood, by rw [hres]; exact hfix⟩)
    (fun p hp ψ _ h0 _ => by
      refine Eventually.of_forall fun y hy => ?_
      rw [Set.mem_singleton_iff] at hy hp
      rw [hy, ← hp]
      exact h0)
  have hx₀ : baseState H ∈ U := hKU rfl
  have hφ₀ : φ (baseState H) = g := hK _ rfl
  obtain ⟨h1, -, -, h4, h5⟩ := hF _ hx₀
  rw [hφ₀] at h1 h4 h5
  rw [hres] at h1 h4 h5
  have hsolve : shiftSolve ((1 - t) • S - (baseState H : State Λ M).1 • P) (shiftedResolvent H S t z g) =
      traceSolve S t (shiftedResolvent H S t z g) := by
    rw [shiftSolve, hΦ, Matrix.mul_smul, traceSolve]
  have horb : ∀ f : Λ → ℂ, (orbDiag (cplx ((1 - t) • S - (baseState H : State Λ M).1 • P) *ᵥ f) :
      Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = ((1 - t : ℝ) : ℂ) • orbDiag (cplx S *ᵥ f) := fun f => by
    rw [hΦ, Matrix.smul_mulVec, orbDiag, orbDiag, ← Matrix.diagonal_smul]
    rfl
  refine ⟨φ, Ψ, U, hU, hx₀, hφ, hΨ, hφ₀, ?_, fun x hx => ?_, ?_, fun V => ?_⟩
  · rw [h1, Equiv.apply_symm_apply]
  · obtain ⟨e1, e2, -, -, -⟩ := hF x hx
    refine ⟨(hsol x hx).1, ?_, ?_⟩
    · rw [e1, Equiv.apply_symm_apply]
      rfl
    · rw [e1, Equiv.apply_symm_apply]
      exact e2
  · intro G d
    obtain ⟨d1, d2⟩ := h4 0
    have e0 : ((1, Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) : State Λ M) = (1, 0) := rfl
    rw [e0, zero_add, hsolve] at d1
    rw [e0, zero_add, horb] at d2
    refine ⟨d1, ?_⟩
    rw [d2, Equiv.apply_symm_apply, d1]
  · intro G V' w
    obtain ⟨g1, g2, g3, g4⟩ := h5 V
    rw [hsolve] at g1 g2 g3 g4
    rw [horb] at g2 g3 g4
    rw [horb] at g4
    have hf : -(traceSolve S t G *ᵥ siteTraces (G * V * G)) = traceCoeff S t G V := rfl
    have hV : V - ((1 - t : ℝ) : ℂ) • orbDiag (cplx S *ᵥ traceCoeff S t G V) = V' := rfl
    rw [hf] at g1 g2 g3 g4
    rw [hV] at g2 g3 g4
    refine ⟨g1, ?_, g3, ?_⟩
    · rw [g2, Equiv.apply_symm_apply]
    · rw [g4, Equiv.apply_symm_apply, Matrix.mul_smul, Matrix.smul_mul]

/-! ### `𝒳` along curves -/

/-- An entry of a matrix, as a continuous real linear map. -/
@[expose] noncomputable def entryL {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (i : m) (j : n) :
    Matrix m n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)

/-- A site matrix from its entries, as a continuous real linear map. -/
@[expose] noncomputable def ofPiL : (Λ → Λ → ℂ) →L[ℝ] Matrix Λ Λ ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap

/-- The entries of a site matrix, as a continuous real linear map. -/
@[expose] noncomputable def toEntriesL : Matrix Λ Λ ℂ →L[ℝ] (Λ → Λ → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).symm.toLinearMap

lemma hasDerivAt_twoRes {A B : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {A' B' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {x : ℝ} (hA : HasDerivAt A A' x) (hB : HasDerivAt B B' x) :
    HasDerivAt (fun y => twoRes (A y) (B y)) (twoRes A' (B x) + twoRes (A x) B') x := by
  have hAe : ∀ i j, HasDerivAt (fun y => A y i j) (A' i j) x := fun i j =>
    (entryL i j).hasFDerivAt.comp_hasDerivAt x hA
  have hBe : ∀ i j, HasDerivAt (fun y => B y i j) (B' i j) x := fun i j =>
    (entryL i j).hasFDerivAt.comp_hasDerivAt x hB
  have h : HasDerivAt (fun y => fun u v : Λ => twoRes (A y) (B y) u v)
      (fun u v => (twoRes A' (B x) + twoRes (A x) B') u v) x := by
    refine hasDerivAt_pi.2 fun u => hasDerivAt_pi.2 fun v => ?_
    have h1 : HasDerivAt (fun y => (M : ℂ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, A y (u, a) (v, b) * B y (v, b) (u, a))
        ((M : ℂ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M,
          (A' (u, a) (v, b) * B x (v, b) (u, a) + A x (u, a) (v, b) * B' (v, b) (u, a))) x :=
      (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => (hAe _ _).mul (hBe _ _)).const_mul _
    refine h1.congr_deriv ?_
    simp only [Matrix.add_apply, twoRes, Finset.sum_add_distrib, mul_add]
  exact (ofPiL (Λ := Λ)).hasFDerivAt.comp_hasDerivAt x h

/-! ### The continuation along curves -/

end QD.M2Cancellation
