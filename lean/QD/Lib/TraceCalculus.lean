module

public import QD.Defs.M2.Ito
public import QD.Defs.M1.Shifted
public import QD.Lib.Cplx
public import QD.Lib.Implicit
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Library: the trace equation with a general shift, as a function of a parameter and the input

The matrix `H - z - diag(Φ g)` with the shift `Φ = Φ₀ - t P` affine in a real parameter `t` (for the shifted resolvent of time `s`,
`Φ₀ = P = S` and `t = s`; for the variation of one root, `Φ₀ = τ S` and `P = S_r`, proof of Lemma 11.3). Its inverse is smooth
where
it is invertible; the trace equation `g = ⟨(H - z - diag(Φ g))⁻¹⟩` has an invertible partial derivative in `g` where
`1 - 𝒳(G, G) Φ` is invertible. A branch of solutions, locally unique, extends to a `C²` function of the state `(t, H)` on an open
set, with formulas for the derivatives in the direction `(1, H_dr)` and the first two derivatives in an input direction `(0, V)`.
(Moved from the proof of Lemma 6.1, generalized to the shift `Φ₀ - t P`.)
-/

@[expose] public section

open Filter
open scoped Topology Matrix Matrix.Norms.Operator

namespace QD.Lib.TraceCalculus

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A parameter and an input (read in the Pi type). -/
abbrev State (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) : Type := ℝ × (Λ × Fin M → Λ × Fin M → ℂ)

/-- `g ↦ diag(Φ g)` as a continuous real linear map. -/
noncomputable def diagL (S : Matrix Λ Λ ℝ) : (Λ → ℂ) →L[ℝ] Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g => orbDiag (cplx S *ᵥ g)
      map_add' := fun a b => by
        simp only [orbDiag, Matrix.mulVec_add, Pi.add_apply, Matrix.diagonal_add]
      map_smul' := fun c a => by
        simp only [orbDiag, Matrix.mulVec_smul, Pi.smul_apply, RingHom.id_apply, ← Matrix.diagonal_smul]
        rfl }

/-- Reading a Pi-type matrix, as a continuous real linear map. -/
noncomputable def ofL : (Λ × Fin M → Λ × Fin M → ℂ) →L[ℝ] Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap

/-- Reading a matrix in the Pi type, as a continuous real linear map. -/
noncomputable def toPiL : Matrix (Λ × Fin M) (Λ × Fin M) ℂ →L[ℝ] (Λ × Fin M → Λ × Fin M → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).symm.toLinearMap

/-- The site traces as a continuous real linear map. -/
noncomputable def traceL : Matrix (Λ × Fin M) (Λ × Fin M) ℂ →L[ℝ] (Λ → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := siteTraces
      map_add' := fun a b => by
        funext x
        simp only [siteTraces, siteTrace, Matrix.add_apply, Finset.sum_add_distrib, mul_add, Pi.add_apply]
      map_smul' := fun c a => by
        funext x
        simp only [siteTraces, siteTrace, Matrix.smul_apply, RingHom.id_apply, Pi.smul_apply, ← Finset.smul_sum,
          mul_smul_comm] }

lemma diagL_sub_smul (Φ₀ P : Matrix Λ Λ ℝ) (t : ℝ) (g : Λ → ℂ) :
    (diagL (M := M) (Φ₀ - t • P)) g = diagL Φ₀ g - t • diagL P g := by
  change orbDiag (cplx (Φ₀ - t • P) *ᵥ g) = orbDiag (cplx Φ₀ *ᵥ g) - t • orbDiag (cplx P *ᵥ g)
  ext p q
  simp only [orbDiag, cplx, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.smul_apply]
  split_ifs
  · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc, Complex.real_smul]
  · simp

/-- The inverse `(1 - 𝒳(G, G) Φ)⁻¹` of the linearized trace equation for the shift `Φ`. -/
noncomputable def shiftSolve (Φ : Matrix Λ Λ ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix Λ Λ ℂ :=
  (1 - twoRes G G * cplx Φ)⁻¹

section General

variable (Φ₀ P : Matrix Λ Λ ℝ) (z : ℂ)

/-- The matrix `H - z - diag((Φ₀ - t P) g)` at the state `(t, H)` and the trace field `g`. -/
def shiftArg (x : State Λ M) (g : Λ → ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  Matrix.of x.2 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) - orbDiag (cplx (Φ₀ - x.1 • P) *ᵥ g)

/-- Its inverse. -/
noncomputable def shiftRes (x : State Λ M) (g : Λ → ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  (shiftArg Φ₀ P z x g)⁻¹

/-- The open set on which both the matrix and the Jacobian are invertible. -/
def shiftGood : Set (State Λ M × (Λ → ℂ)) :=
  {p | IsUnit (shiftArg Φ₀ P z p.1 p.2) ∧
    IsUnit (1 - twoRes (shiftRes Φ₀ P z p.1 p.2) (shiftRes Φ₀ P z p.1 p.2) * cplx (Φ₀ - p.1.1 • P))}

/-- The trace equation. -/
noncomputable def shiftEqn (p : State Λ M × (Λ → ℂ)) : Λ → ℂ :=
  p.2 - siteTraces (shiftRes Φ₀ P z p.1 p.2)

lemma shiftArg_eq (x : State Λ M) (g : Λ → ℂ) :
    shiftArg Φ₀ P z x g = ofL x.2 - z • 1 - (diagL Φ₀ g - x.1 • diagL P g) := by
  rw [← diagL_sub_smul]
  rfl

lemma shiftRes_eq (x : State Λ M) (g : Λ → ℂ) : shiftRes Φ₀ P z x g = Ring.inverse (shiftArg Φ₀ P z x g) := by
  rw [shiftRes, Matrix.nonsing_inv_eq_ringInverse]

lemma contDiff_shiftArg : ContDiff ℝ 2 (fun p : State Λ M × (Λ → ℂ) => shiftArg Φ₀ P z p.1 p.2) := by
  simp only [shiftArg_eq]
  exact ((ofL.contDiff.comp (contDiff_snd.comp contDiff_fst)).sub contDiff_const).sub
    (((diagL Φ₀).contDiff.comp contDiff_snd).sub
      ((contDiff_fst.comp contDiff_fst).smul ((diagL P).contDiff.comp contDiff_snd)))

lemma contDiffAt_shiftRes (p : State Λ M × (Λ → ℂ)) (hp : IsUnit (shiftArg Φ₀ P z p.1 p.2)) :
    ContDiffAt ℝ 2 (fun p : State Λ M × (Λ → ℂ) => shiftRes Φ₀ P z p.1 p.2) p := by
  simp only [shiftRes_eq]
  obtain ⟨u, hu⟩ := hp
  have h := contDiffAt_ringInverse ℝ (n := 2) u
  rw [hu] at h
  exact h.comp p (contDiff_shiftArg Φ₀ P z).contDiffAt

lemma isOpen_shiftGood : IsOpen (shiftGood Φ₀ P z (M := M)) := by
  have h1 : IsOpen {p : State Λ M × (Λ → ℂ) | IsUnit (shiftArg Φ₀ P z p.1 p.2)} :=
    Units.isOpen.preimage (contDiff_shiftArg Φ₀ P z).continuous
  have hc : ContinuousOn (fun p : State Λ M × (Λ → ℂ) =>
      (1 - twoRes (shiftRes Φ₀ P z p.1 p.2) (shiftRes Φ₀ P z p.1 p.2) * cplx (Φ₀ - p.1.1 • P)).det)
      {p | IsUnit (shiftArg Φ₀ P z p.1 p.2)} := by
    have hr : ∀ i j, ContinuousOn (fun p : State Λ M × (Λ → ℂ) => shiftRes Φ₀ P z p.1 p.2 i j)
        {p | IsUnit (shiftArg Φ₀ P z p.1 p.2)} := fun i j p hp =>
      ((continuous_id.matrix_elem i j).continuousAt.comp
        (f := fun p : State Λ M × (Λ → ℂ) => shiftRes Φ₀ P z p.1 p.2)
        (contDiffAt_shiftRes Φ₀ P z p hp).continuousAt).continuousWithinAt
    have ht : ContinuousOn (fun p : State Λ M × (Λ → ℂ) => twoRes (shiftRes Φ₀ P z p.1 p.2) (shiftRes Φ₀ P z p.1 p.2))
        {p | IsUnit (shiftArg Φ₀ P z p.1 p.2)} := by
      refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
      exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        (hr _ _).mul (hr _ _))
    have hs : Continuous (fun p : State Λ M × (Λ → ℂ) => cplx (Φ₀ - p.1.1 • P)) := by
      have e : (fun p : State Λ M × (Λ → ℂ) => cplx (Φ₀ - p.1.1 • P)) =
          fun p => cplx Φ₀ - (p.1.1 : ℂ) • cplx P := by
        funext p
        rw [QD.Lib.Cplx.cplx_sub, QD.Lib.Cplx.cplx_smul]
      rw [e]
      exact continuous_const.sub ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).smul
        continuous_const)
    exact (Continuous.matrix_det continuous_id).comp_continuousOn
      (continuousOn_const.sub (ht.mul hs.continuousOn))
  have h2 := hc.isOpen_inter_preimage h1 (isOpen_ne (x := (0 : ℂ)))
  have : shiftGood Φ₀ P z (M := M) = {p : State Λ M × (Λ → ℂ) | IsUnit (shiftArg Φ₀ P z p.1 p.2)} ∩
      (fun p : State Λ M × (Λ → ℂ) =>
        (1 - twoRes (shiftRes Φ₀ P z p.1 p.2) (shiftRes Φ₀ P z p.1 p.2) * cplx (Φ₀ - p.1.1 • P)).det) ⁻¹'
        {y | y ≠ 0} := by
    ext p
    simp only [shiftGood, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Matrix.isUnit_iff_isUnit_det
      (1 - twoRes (shiftRes Φ₀ P z p.1 p.2) (shiftRes Φ₀ P z p.1 p.2) * cplx (Φ₀ - p.1.1 • P)), isUnit_iff_ne_zero]
  rw [this]
  exact h2

lemma contDiffAt_shiftEqn (p : State Λ M × (Λ → ℂ)) (hp : IsUnit (shiftArg Φ₀ P z p.1 p.2)) :
    ContDiffAt ℝ 2 (shiftEqn Φ₀ P z (M := M)) p :=
  contDiffAt_snd.sub (traceL.contDiff.contDiffAt.comp p (contDiffAt_shiftRes Φ₀ P z p hp))

/-- The derivative of the inverse along a curve of states and trace fields. -/
lemma hasDerivAt_shiftRes {x : ℝ → State Λ M} {g : ℝ → Λ → ℂ} {x' : State Λ M} {g' : Λ → ℂ}
    (hx : HasDerivAt x x' 0) (hg : HasDerivAt g g' 0) (hu : IsUnit (shiftArg Φ₀ P z (x 0) (g 0))) :
    HasDerivAt (fun t => shiftRes Φ₀ P z (x t) (g t))
      (-(shiftRes Φ₀ P z (x 0) (g 0) *
        (Matrix.of x'.2 + (x'.1 : ℂ) • orbDiag (cplx P *ᵥ g 0) - orbDiag (cplx (Φ₀ - (x 0).1 • P) *ᵥ g')) *
          shiftRes Φ₀ P z (x 0) (g 0))) 0 := by
  have h1 : HasDerivAt (fun t => ofL (x t).2) (ofL x'.2) 0 := ofL.hasFDerivAt.comp_hasDerivAt 0 hx.snd
  have h2 : ∀ Φ : Matrix Λ Λ ℝ, HasDerivAt (fun t => diagL Φ (M := M) (g t)) (diagL Φ g') 0 :=
    fun Φ => (diagL Φ).hasFDerivAt.comp_hasDerivAt 0 hg
  have h3 : HasDerivAt (fun t => (x t).1) x'.1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ (Λ × Fin M → Λ × Fin M → ℂ)).hasFDerivAt.comp_hasDerivAt 0 hx
  have hA : HasDerivAt (fun t => shiftArg Φ₀ P z (x t) (g t))
      (ofL x'.2 - (diagL Φ₀ g' - ((x 0).1 • diagL P g' + x'.1 • diagL P (g 0)))) 0 := by
    simp only [shiftArg_eq]
    exact (h1.sub_const (z • 1)).sub ((h2 Φ₀).sub (h3.smul (h2 P)))
  obtain ⟨u, hu'⟩ := hu
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu'] at hi
  have h := hi.comp_hasDerivAt 0 hA
  have hinv : (↑u⁻¹ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = shiftRes Φ₀ P z (x 0) (g 0) := by
    rw [shiftRes_eq, ← hu', Ring.inverse_unit]
  rw [hinv] at h
  simp only [shiftRes_eq]
  simp only [shiftRes_eq] at h
  refine h.congr_deriv ?_
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply]
  congr 3
  rw [Complex.coe_smul]
  change _ = Matrix.of x'.2 + x'.1 • diagL P (g 0) - diagL (Φ₀ - (x 0).1 • P) g'
  rw [diagL_sub_smul]
  change Matrix.of x'.2 - _ = _
  abel

lemma siteTraces_orbDiag_sandwich (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (f : Λ → ℂ) :
    siteTraces (G * orbDiag f * G) = twoRes G G *ᵥ f := by
  funext x
  simp only [siteTraces, siteTrace, Matrix.mulVec, dotProduct, twoRes, orbDiag]
  simp only [Matrix.mul_apply (N := G), Matrix.mul_diagonal, Fintype.sum_prod_type (α₁ := Λ) (α₂ := Fin M)]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

omit Φ₀ P z in
/-- Solving the linearized trace equation. -/
lemma eq_shiftSolve {Φ : Matrix Λ Λ ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hu : IsUnit (1 - twoRes G G * cplx Φ)) {d c : Λ → ℂ}
    (h : d = c + twoRes G G *ᵥ (cplx Φ *ᵥ d)) : d = shiftSolve Φ G *ᵥ c := by
  have h' : (1 - twoRes G G * cplx Φ) *ᵥ d = c := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, sub_eq_iff_eq_add]
    exact h
  rw [← h', shiftSolve, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu),
    Matrix.one_mulVec]

lemma isInvertible_shiftEqn (p : State Λ M × (Λ → ℂ)) (hp : p ∈ shiftGood Φ₀ P z) :
    (fderiv ℝ (shiftEqn Φ₀ P z (M := M)) p ∘L .inr ℝ (State Λ M) (Λ → ℂ)).IsInvertible := by
  obtain ⟨x, g⟩ := p
  obtain ⟨hA, hJ⟩ := hp
  dsimp only at hA hJ
  set J := 1 - twoRes (shiftRes Φ₀ P z x g) (shiftRes Φ₀ P z x g) * cplx (Φ₀ - x.1 • P) with hJdef
  have hf := ((contDiffAt_shiftEqn Φ₀ P z (x, g) hA).differentiableAt two_ne_zero).hasFDerivAt
  have happ : ∀ h, (fderiv ℝ (shiftEqn Φ₀ P z) (x, g) ∘L .inr ℝ (State Λ M) (Λ → ℂ)) h = J *ᵥ h := by
    intro h
    have hg : HasDerivAt (fun t : ℝ => g + t • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add g
    have hcurve : HasDerivAt (fun t : ℝ => (x, g + t • h)) (0, h) 0 := (hasDerivAt_const 0 x).prodMk hg
    have h0 : (x, g + (0 : ℝ) • h) = (x, g) := by rw [zero_smul, add_zero]
    have h1 := hf.comp_hasDerivAt_of_eq 0 hcurve h0.symm
    have hr := hasDerivAt_shiftRes Φ₀ P z (hasDerivAt_const 0 x) hg (by simpa using hA)
    have h2 := hg.sub (traceL.hasFDerivAt.comp_hasDerivAt 0 hr)
    have h3 := h1.unique h2
    refine h3.trans ?_
    simp only [zero_smul, add_zero, Prod.snd_zero, Prod.fst_zero, Complex.ofReal_zero]
    have e : (Matrix.of (0 : Λ × Fin M → Λ × Fin M → ℂ)) = 0 := rfl
    refine (congrArg (fun A => h - traceL (-(shiftRes Φ₀ P z x g * A * shiftRes Φ₀ P z x g))) (zero_sub _)).trans ?_
    simp only [mul_neg, neg_mul, neg_neg]
    change h - siteTraces (_ * orbDiag (cplx (Φ₀ - x.1 • P) *ᵥ h) * _) = _
    rw [siteTraces_orbDiag_sandwich, hJdef, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hJ
  let e : (Λ → ℂ) ≃ₗ[ℝ] (Λ → ℂ) :=
    { toFun := fun h => J *ᵥ h
      map_add' := fun a b => Matrix.mulVec_add _ _ _
      map_smul' := fun c a => Matrix.mulVec_smul _ _ _
      invFun := fun h => J⁻¹ *ᵥ h
      left_inv := fun h => by
        change J⁻¹ *ᵥ (J *ᵥ h) = h
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      right_inv := fun h => by
        change J *ᵥ (J⁻¹ *ᵥ h) = h
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] }
  exact ⟨e.toContinuousLinearEquiv, ContinuousLinearMap.ext fun h => (happ h).symm⟩

/-! ### The `C²` solution and the derivative formulas -/

open QD.Lib.Implicit

/-- The formulas for the derivatives of the solution `φ` and of the resolvent `Ψ` at the state `x`, for the shift
`Φ = Φ₀ - x.1 P`. -/
def ShiftFormulas (φ : State Λ M → Λ → ℂ) (Ψ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ) (x : State Λ M) : Prop :=
  let G := shiftRes Φ₀ P z x (φ x)
  let Φ := Φ₀ - x.1 • P
  Ψ x = Matrix.of.symm G ∧ φ x = siteTraces G ∧ IsUnit (1 - twoRes G G * cplx Φ) ∧
    (∀ Hdr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      fderiv ℝ φ x (1, Matrix.of.symm Hdr) =
          -(shiftSolve Φ G *ᵥ siteTraces (G * (Hdr + orbDiag (cplx P *ᵥ φ x)) * G)) ∧
        fderiv ℝ Ψ x (1, Matrix.of.symm Hdr) = Matrix.of.symm (-(G * (Hdr + orbDiag (cplx P *ᵥ φ x) -
          orbDiag (cplx Φ *ᵥ fderiv ℝ φ x (1, Matrix.of.symm Hdr))) * G))) ∧
    ∀ V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      let w : State Λ M := (0, Matrix.of.symm V)
      let f := -(shiftSolve Φ G *ᵥ siteTraces (G * V * G))
      let V' := V - orbDiag (cplx Φ *ᵥ f)
      fderiv ℝ φ x w = f ∧
        fderiv ℝ Ψ x w = Matrix.of.symm (-(G * V' * G)) ∧
        fderiv ℝ (fderiv ℝ φ) x w w = shiftSolve Φ G *ᵥ ((2 : ℝ) • siteTraces (G * V' * G * V' * G)) ∧
        fderiv ℝ (fderiv ℝ Ψ) x w w = Matrix.of.symm ((2 : ℝ) • (G * V' * G * V' * G) +
          G * orbDiag (cplx Φ *ᵥ fderiv ℝ (fderiv ℝ φ) x w w) * G)

lemma shift_first_derivative (U : Set (State Λ M)) (hU : IsOpen U) (φ : State Λ M → Λ → ℂ) (hφ : ContDiffOn ℝ 2 φ U)
    (Ψ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ) (hΨdef : Ψ = fun x => toPiL (shiftRes Φ₀ P z x (φ x)))
    (hΨ : ContDiffOn ℝ 2 Ψ U) (hsol : ∀ x ∈ U, (x, φ x) ∈ shiftGood Φ₀ P z)
    (hfix : ∀ x ∈ U, φ x = siteTraces (shiftRes Φ₀ P z x (φ x)))
    (x : State Λ M) (hx : x ∈ U) (v : State Λ M) :
    let G := shiftRes Φ₀ P z x (φ x)
    let D := -(G * (Matrix.of v.2 + (v.1 : ℂ) • orbDiag (cplx P *ᵥ φ x) -
        orbDiag (cplx (Φ₀ - x.1 • P) *ᵥ fderiv ℝ φ x v)) * G)
    fderiv ℝ Ψ x v = toPiL D ∧ fderiv ℝ φ x v = traceL D ∧ fderiv ℝ φ x v =
      shiftSolve (Φ₀ - x.1 • P) G *ᵥ (-siteTraces (G * (Matrix.of v.2 + (v.1 : ℂ) • orbDiag (cplx P *ᵥ φ x)) * G)) := by
  intro G D
  have hcurve : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h0 : x + (0 : ℝ) • v = x := by rw [zero_smul, add_zero]
  have hφd : HasDerivAt (fun t : ℝ => φ (x + t • v)) (fderiv ℝ φ x v) 0 :=
    ((hφ.contDiffAt (hU.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve h0.symm
  have hr := hasDerivAt_shiftRes Φ₀ P z hcurve hφd (by rw [h0]; exact (hsol x hx).1)
  rw [h0] at hr
  have hΨd : HasDerivAt (fun t : ℝ => Ψ (x + t • v)) (fderiv ℝ Ψ x v) 0 :=
    ((hΨ.contDiffAt (hU.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve h0.symm
  refine ⟨hΨd.unique (by subst hΨdef; exact toPiL.hasFDerivAt.comp_hasDerivAt 0 hr), ?_⟩
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ U :=
    hcurve.continuousAt.preimage_mem_nhds (by rw [h0]; exact hU.mem_nhds hx)
  have hT := traceL.hasFDerivAt.comp_hasDerivAt 0 hr
  have h3 : fderiv ℝ φ x v = traceL D :=
    hφd.unique (hT.congr_of_eventuallyEq (hmem.mono fun t ht => hfix _ ht))
  refine ⟨h3, ?_⟩
  refine eq_shiftSolve (hsol x hx).2 ?_
  refine h3.trans ?_
  change siteTraces D = _
  have e : D = -(G * (Matrix.of v.2 + (v.1 : ℂ) • orbDiag (cplx P *ᵥ φ x)) * G) +
      G * orbDiag (cplx (Φ₀ - x.1 • P) *ᵥ fderiv ℝ φ x v) * G := by
    simp only [D, mul_sub, sub_mul]
    abel
  rw [e]
  change traceL (_ + _) = _
  rw [map_add, map_neg]
  change -siteTraces _ + siteTraces (G * orbDiag (cplx (Φ₀ - x.1 • P) *ᵥ fderiv ℝ φ x v) * G) = _
  rw [siteTraces_orbDiag_sandwich]

/-- The derivative of `-r (V - τ D f) r` when `r' = -r V' r`. -/
lemma hasDerivAt_sandwich {n E : Type*} [Fintype n] [DecidableEq n] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E →L[ℝ] Matrix n n ℂ) (V : Matrix n n ℂ) (τ : ℝ) {r : ℝ → Matrix n n ℂ} {f : ℝ → E} {G V' : Matrix n n ℂ}
    {f' : E} (hr0 : r 0 = G) (hV : V - τ • D (f 0) = V') (hr : HasDerivAt r (-(G * V' * G)) 0)
    (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun t => -(r t * (V - τ • D (f t)) * r t))
      ((2 : ℝ) • (G * V' * G * V' * G) + τ • (G * D f' * G)) 0 := by
  have hmid : HasDerivAt (fun t => V - τ • D (f t)) (-(τ • D f')) 0 :=
    ((D.hasFDerivAt.comp_hasDerivAt 0 hf).const_smul τ).const_sub V
  have h := ((hr.mul hmid).mul hr).neg
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, hr0, hV]
  rw [two_smul]
  simp only [neg_mul, mul_neg, add_mul, neg_add, neg_neg, mul_smul_comm, smul_mul_assoc, mul_assoc]
  abel

lemma shiftFormulas_of (U : Set (State Λ M)) (hU : IsOpen U) (φ : State Λ M → Λ → ℂ) (hφ : ContDiffOn ℝ 2 φ U)
    (Ψ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ) (hΨdef : Ψ = fun x => toPiL (shiftRes Φ₀ P z x (φ x)))
    (hΨ : ContDiffOn ℝ 2 Ψ U) (hsol : ∀ x ∈ U, (x, φ x) ∈ shiftGood Φ₀ P z)
    (hfix : ∀ x ∈ U, φ x = siteTraces (shiftRes Φ₀ P z x (φ x)))
    (x : State Λ M) (hx : x ∈ U) : ShiftFormulas Φ₀ P z φ Ψ x := by
  refine ⟨congrFun hΨdef x, hfix x hx, (hsol x hx).2, fun Hdr => ?_, fun V => ?_⟩
  · obtain ⟨h1, -, h2⟩ := shift_first_derivative Φ₀ P z U hU φ hφ Ψ hΨdef hΨ hsol hfix x hx (1, Matrix.of.symm Hdr)
    simp only [Equiv.apply_symm_apply, Complex.ofReal_one, one_smul] at h1 h2
    rw [Matrix.mulVec_neg] at h2
    exact ⟨h2, h1⟩
  intro w f V'
  set G := shiftRes Φ₀ P z x (φ x) with hG
  set Φ := Φ₀ - x.1 • P with hΦ
  have first0 : ∀ y ∈ U, y.1 = x.1 → fderiv ℝ Ψ y w = toPiL (-(shiftRes Φ₀ P z y (φ y) * (V -
        (1 : ℝ) • diagL Φ (fderiv ℝ φ y w)) * shiftRes Φ₀ P z y (φ y))) ∧
      fderiv ℝ φ y w = traceL (-(shiftRes Φ₀ P z y (φ y) * (V -
        (1 : ℝ) • diagL Φ (fderiv ℝ φ y w)) * shiftRes Φ₀ P z y (φ y))) ∧
      fderiv ℝ φ y w = shiftSolve Φ (shiftRes Φ₀ P z y (φ y)) *ᵥ
        (-siteTraces (shiftRes Φ₀ P z y (φ y) * V * shiftRes Φ₀ P z y (φ y))) := by
    intro y hy hyx
    obtain ⟨h1, h2, h3⟩ := shift_first_derivative Φ₀ P z U hU φ hφ Ψ hΨdef hΨ hsol hfix y hy w
    simp only [w, Equiv.apply_symm_apply, Complex.ofReal_zero, zero_smul, add_zero, hyx] at h1 h2 h3
    rw [one_smul]
    exact ⟨h1, h2, h3⟩
  have hf0 : fderiv ℝ φ x w = f := by
    rw [(first0 x hx rfl).2.2, Matrix.mulVec_neg]
  have hV : V - (1 : ℝ) • diagL Φ (fderiv ℝ φ x w) = V' := by
    rw [hf0, one_smul]
    rfl
  have hcurve : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have h0 : x + (0 : ℝ) • w = x := by rw [zero_smul, add_zero]
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, x + t • w ∈ U :=
    hcurve.continuousAt.preimage_mem_nhds (by rw [h0]; exact hU.mem_nhds hx)
  have htime : ∀ t : ℝ, (x + t • w).1 = x.1 := fun t => by
    simp only [w, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
  have second : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : State Λ M → F), ContDiffOn ℝ 2 f U →
      HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • w) w) (fderiv ℝ (fderiv ℝ f) x w w) 0 := by
    intro F _ _ f hf
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := (hf.contDiffAt (hU.mem_nhds hx)).fderiv_right (by norm_num)
    have h2 := (h1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve h0.symm
    exact (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp_hasDerivAt 0 h2
  have hfd := second φ hφ
  set f' := fderiv ℝ (fderiv ℝ φ) x w w with hf'
  have hφd : HasDerivAt (fun t : ℝ => φ (x + t • w)) (fderiv ℝ φ x w) 0 :=
    ((hφ.contDiffAt (hU.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve h0.symm
  have hr := hasDerivAt_shiftRes Φ₀ P z hcurve hφd (by rw [h0]; exact (hsol x hx).1)
  rw [h0, ← hG] at hr
  have e1 : Matrix.of w.2 + (w.1 : ℂ) • orbDiag (cplx P *ᵥ φ x) -
      orbDiag (cplx (Φ₀ - x.1 • P) *ᵥ fderiv ℝ φ x w) = V' := by
    rw [← hV, one_smul]
    simp only [w, Equiv.apply_symm_apply, Complex.ofReal_zero, zero_smul, add_zero]
    rfl
  rw [e1] at hr
  have hD := hasDerivAt_sandwich (diagL Φ) V 1 (r := fun t => shiftRes Φ₀ P z (x + t • w) (φ (x + t • w)))
    (f := fun t => fderiv ℝ φ (x + t • w) w) (G := G) (V' := V') (f' := f') (by simp only [h0, hG])
    (by simpa only [h0] using hV) hr hfd
  simp only [one_smul] at hD
  have hΨ2 : fderiv ℝ (fderiv ℝ Ψ) x w w =
      toPiL ((2 : ℝ) • (G * V' * G * V' * G) + G * diagL Φ f' * G) := by
    refine (second Ψ hΨ).unique ((toPiL.hasFDerivAt.comp_hasDerivAt 0 hD).congr_of_eventuallyEq
      (hmem.mono fun t ht => ?_))
    refine ((first0 _ ht (htime t)).1.trans ?_)
    rw [one_smul]
    rfl
  have hφ2 : f' = traceL ((2 : ℝ) • (G * V' * G * V' * G) + G * diagL Φ f' * G) := by
    refine hfd.unique ((traceL.hasFDerivAt.comp_hasDerivAt 0 hD).congr_of_eventuallyEq (hmem.mono fun t ht => ?_))
    refine ((first0 _ ht (htime t)).2.1.trans ?_)
    rw [one_smul]
    rfl
  refine ⟨hf0, ?_, ?_, ?_⟩
  · rw [(first0 x hx rfl).1, ← hG, one_smul, hf0]
    rfl
  · refine eq_shiftSolve (hsol x hx).2 ?_
    refine hφ2.trans ?_
    rw [map_add, map_smul]
    change _ + siteTraces (G * orbDiag (cplx Φ *ᵥ f') * G) = _
    rw [siteTraces_orbDiag_sandwich]
    rfl
  · rw [hΨ2]
    rfl

/-- A branch `b` of solutions on `K`, locally unique, extends to a `C²` solution on an open set, with the derivative
formulas. -/
theorem exists_shiftSolution (K : Set (State Λ M)) (b : State Λ M → Λ → ℂ)
    (hb : ∀ x ∈ K, (x, b x) ∈ shiftGood Φ₀ P z ∧ b x = siteTraces (shiftRes Φ₀ P z x (b x)))
    (huniq : ∀ p ∈ K, ∀ ψ : State Λ M → Λ → ℂ, ContinuousAt ψ p → ψ p = b p →
      (∀ᶠ y in 𝓝 p, (y, ψ y) ∈ shiftGood Φ₀ P z ∧ ψ y = siteTraces (shiftRes Φ₀ P z y (ψ y))) →
        ∀ᶠ y in 𝓝 p, y ∈ K → ψ y = b y) :
    ∃ (U : Set (State Λ M)) (φ : State Λ M → Λ → ℂ) (Ψ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ),
      IsOpen U ∧ K ⊆ U ∧ ContDiffOn ℝ 2 φ U ∧ ContDiffOn ℝ 2 Ψ U ∧ (∀ x ∈ K, φ x = b x) ∧
        (∀ x ∈ U, (x, φ x) ∈ shiftGood Φ₀ P z) ∧ ∀ x ∈ U, ShiftFormulas Φ₀ P z φ Ψ x := by
  obtain ⟨U, φ, hU, hKU, hφ, hsol, hK⟩ := exists_implicit_extension (isOpen_shiftGood Φ₀ P z (M := M))
    (shiftEqn Φ₀ P z) (fun p hp => contDiffAt_shiftEqn Φ₀ P z p hp.1) (fun p hp => isInvertible_shiftEqn Φ₀ P z p hp)
    K b (fun x hx => ⟨(hb x hx).1, by unfold shiftEqn; exact sub_eq_zero.2 (hb x hx).2⟩)
    (fun p hp ψ hc h0 h => huniq p hp ψ hc h0
      (h.mono fun y hy => ⟨hy.1, by have h2 := hy.2; unfold shiftEqn at h2; exact sub_eq_zero.1 h2⟩))
  set Ψ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ := fun x => toPiL (shiftRes Φ₀ P z x (φ x)) with hΨdef
  have hΨ : ContDiffOn ℝ 2 Ψ U := fun x hx => by
    have h1 : ContDiffAt ℝ 2 φ x := hφ.contDiffAt (hU.mem_nhds hx)
    have h2 := (contDiffAt_shiftRes Φ₀ P z (x, φ x) (hsol x hx).1.1).comp x (contDiffAt_id.prodMk h1)
    exact (toPiL.contDiff.contDiffAt.comp x h2).contDiffWithinAt
  have hfix : ∀ x ∈ U, φ x = siteTraces (shiftRes Φ₀ P z x (φ x)) := fun x hx => by
    have h2 := (hsol x hx).2
    unfold shiftEqn at h2
    exact sub_eq_zero.1 h2
  exact ⟨U, φ, Ψ, hU, hKU, hφ, hΨ, hK, fun x hx => (hsol x hx).1, fun x hx =>
    shiftFormulas_of Φ₀ P z U hU φ hφ Ψ hΨdef hΨ (fun y hy => (hsol y hy).1) hfix x hx⟩

end General

/-! ### The shifted resolvent of time `s`: the shift `(1 - s) S` -/

section Time

variable (S : Matrix Λ Λ ℝ) (z : ℂ)

/-- The shifted argument at a state (time, input) and a trace field. -/
def argAt (x : State Λ M) (g : Λ → ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  shiftedArg (Matrix.of x.2) S x.1 z g

/-- The resolvent at a state and a trace field. -/
noncomputable def resAt (x : State Λ M) (g : Λ → ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  shiftedResolvent (Matrix.of x.2) S x.1 z g

/-- The open set on which both the resolvent and the Jacobian are invertible. -/
def goodSet : Set (State Λ M × (Λ → ℂ)) :=
  {p | IsUnit (argAt S z p.1 p.2) ∧
    IsUnit (1 - ((1 - p.1.1 : ℝ) : ℂ) • (twoRes (resAt S z p.1 p.2) (resAt S z p.1 p.2) * cplx S))}

lemma orbDiag_cplx_sub_smul (t : ℝ) (f : Λ → ℂ) :
    (orbDiag (cplx (S - t • S) *ᵥ f) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = ((1 - t : ℝ) : ℂ) • orbDiag (cplx S *ᵥ f) := by
  change diagL (S - t • S) f = _
  rw [diagL_sub_smul, Complex.coe_smul, sub_smul, one_smul]
  rfl

lemma twoRes_mul_cplx_sub_smul (t : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    twoRes G G * cplx (S - t • S) = ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S) := by
  rw [QD.Lib.Cplx.cplx_sub, QD.Lib.Cplx.cplx_smul, Matrix.mul_sub, Matrix.mul_smul, Complex.ofReal_sub,
    Complex.ofReal_one, sub_smul, one_smul]

lemma shiftSolve_sub_smul (t : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    shiftSolve (S - t • S) G = traceSolve S t G := by
  rw [shiftSolve, twoRes_mul_cplx_sub_smul, traceSolve]

lemma argAt_eq_shiftArg (x : State Λ M) (g : Λ → ℂ) : argAt S z x g = shiftArg S S z x g := by
  rw [argAt, shiftArg, shiftedArg, orbDiag_cplx_sub_smul]

lemma resAt_eq_shiftRes (x : State Λ M) (g : Λ → ℂ) : resAt S z x g = shiftRes S S z x g := by
  rw [resAt, shiftedResolvent, ← argAt, argAt_eq_shiftArg, shiftRes]

lemma goodSet_eq_shiftGood : goodSet S z (M := M) = shiftGood S S z := by
  ext p
  simp only [goodSet, shiftGood, Set.mem_ofPred_eq, argAt_eq_shiftArg, resAt_eq_shiftRes, twoRes_mul_cplx_sub_smul]

/-- The formulas for the derivatives of the solution `φ` and of the resolvent `Ψ` at the state `x`. -/
def Formulas (φ : State Λ M → Λ → ℂ) (Ψ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ) (x : State Λ M) : Prop :=
  let G := resAt S z x (φ x)
  Ψ x = Matrix.of.symm G ∧ φ x = siteTraces G ∧
    IsUnit (1 - ((1 - x.1 : ℝ) : ℂ) • (twoRes G G * cplx S)) ∧
    (∀ Hdr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      fderiv ℝ φ x (1, Matrix.of.symm Hdr) =
          -(traceSolve S x.1 G *ᵥ siteTraces (G * (Hdr + orbDiag (cplx S *ᵥ φ x)) * G)) ∧
        fderiv ℝ Ψ x (1, Matrix.of.symm Hdr) = Matrix.of.symm (-(G * (Hdr + orbDiag (cplx S *ᵥ φ x) -
          ((1 - x.1 : ℝ) : ℂ) • orbDiag (cplx S *ᵥ fderiv ℝ φ x (1, Matrix.of.symm Hdr))) * G))) ∧
    ∀ V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      let w : State Λ M := (0, Matrix.of.symm V)
      let V' := modDirection S x.1 G V
      fderiv ℝ φ x w = traceCoeff S x.1 G V ∧
        fderiv ℝ Ψ x w = Matrix.of.symm (-(G * V' * G)) ∧
        fderiv ℝ (fderiv ℝ φ) x w w = traceSolve S x.1 G *ᵥ ((2 : ℝ) • siteTraces (G * V' * G * V' * G)) ∧
        fderiv ℝ (fderiv ℝ Ψ) x w w = Matrix.of.symm ((2 : ℝ) • (G * V' * G * V' * G) +
          ((1 - x.1 : ℝ) : ℂ) • (G * orbDiag (cplx S *ᵥ fderiv ℝ (fderiv ℝ φ) x w w) * G))

lemma formulas_of_shiftFormulas {φ : State Λ M → Λ → ℂ} {Ψ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ} {x : State Λ M}
    (h : ShiftFormulas S S z φ Ψ x) : Formulas S z φ Ψ x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [← resAt_eq_shiftRes, shiftSolve_sub_smul, twoRes_mul_cplx_sub_smul, orbDiag_cplx_sub_smul] at h1 h2 h3 h4 h5
  refine ⟨h1, h2, h3, h4, fun V => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := h5 V
  have hf : -(traceSolve S x.1 (resAt S z x (φ x)) *ᵥ siteTraces (resAt S z x (φ x) * V * resAt S z x (φ x))) =
      traceCoeff S x.1 (resAt S z x (φ x)) V := rfl
  have hV : V - ((1 - x.1 : ℝ) : ℂ) • orbDiag (cplx S *ᵥ traceCoeff S x.1 (resAt S z x (φ x)) V) =
      modDirection S x.1 (resAt S z x (φ x)) V := rfl
  simp only [hf] at g1 g2 g3 g4
  simp only [hV] at g2 g3 g4
  intro w V'
  refine ⟨g1, g2, g3, ?_⟩
  rw [g4, Matrix.mul_smul, Matrix.smul_mul]

/-- A branch `b` of solutions on `K`, locally unique, extends to a `C²` solution on an open set, with the derivative
formulas. -/
theorem exists_solution (K : Set (State Λ M)) (b : State Λ M → Λ → ℂ)
    (hb : ∀ x ∈ K, (x, b x) ∈ goodSet S z ∧ b x = siteTraces (resAt S z x (b x)))
    (huniq : ∀ p ∈ K, ∀ ψ : State Λ M → Λ → ℂ, ContinuousAt ψ p → ψ p = b p →
      (∀ᶠ y in 𝓝 p, (y, ψ y) ∈ goodSet S z ∧ ψ y = siteTraces (resAt S z y (ψ y))) → ∀ᶠ y in 𝓝 p, y ∈ K → ψ y = b y) :
    ∃ (U : Set (State Λ M)) (φ : State Λ M → Λ → ℂ) (Ψ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ),
      IsOpen U ∧ K ⊆ U ∧ ContDiffOn ℝ 2 φ U ∧ ContDiffOn ℝ 2 Ψ U ∧ (∀ x ∈ K, φ x = b x) ∧
        ∀ x ∈ U, Formulas S z φ Ψ x := by
  simp only [goodSet_eq_shiftGood, resAt_eq_shiftRes] at hb huniq
  obtain ⟨U, φ, Ψ, hU, hKU, hφ, hΨ, hK, -, hF⟩ := exists_shiftSolution S S z K b hb huniq
  exact ⟨U, φ, Ψ, hU, hKU, hφ, hΨ, hK, fun x hx => formulas_of_shiftFormulas S z (hF x hx)⟩

end Time

end QD.Lib.TraceCalculus
