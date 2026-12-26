module

public import QD.Statements.Background.ItoFormula
public import QD.Lib.TraceCalculus
public import QD.Lib.ItoTools
public import QD.Lib.Ito
public import QD.Lib.Lattice
public import QD.Lib.Direction
public import QD.Lib.DirectionContraction
public import QD.Lib.Walk
public import QD.Lib.UpperUniqueHermitian
public import QD.Lib.ShiftedImPos
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Library: Itô's formula for functions of the time and of the cube input (Lemma 6.1, general form)

A general form of the Itô part of the proof of Lemma 6.1 (`QD.Proofs.M2Ito`, whose copy stays there): for an input
`H_t = H_{s_in} + ∑_ι V_ι (W_ι(t) - W_ι(s_in)) + ∫ H_dr`, a progressive version `H₀` of `H` at the live times, and for every
`C²` function `φ` of the state `(t, H)` on an open set containing the states at the live times, the Itô decomposition of
`φ(t, H_t)` (`ito_state`). With `φ` the trace field or the resolvent (`QD.Lib.TraceCalculus.Formulas`), the drift is
identified by `drifts_eq` from the covariance identity `∑_ι V_ι Z V_ι = diag(S⟨Z⟩)` (`sum_direction_mul_mul_walk`).
The function `φ` and the range of the spectral parameter are arbitrary: no branch of Proposition 5.1 is used.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix NNReal ComplexConjugate Topology
open QD.Lib.ItoTools QD.Lib.Direction QD.Lib.TraceCalculus

namespace QD.Lib.TraceIto

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (S : Matrix Λ Λ ℝ) (z : ℂ)

/-! ### The drifts -/

lemma drifts_eq {φ : State Λ M → Λ → ℂ} {Ψ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ} {x : State Λ M}
    (h : Formulas S z φ Ψ x)
    (hcov : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      ∑ b : Root Λ, ∑ ι : CubeDirection Λ M with ι.root = b, direction S ι * Z * direction S ι =
        orbDiag (cplx S *ᵥ siteTraces Z))
    (Hdr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    fderiv ℝ φ x (1, Matrix.of.symm Hdr) + (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M,
        fderiv ℝ (fderiv ℝ φ) x (0, Matrix.of.symm (direction S ι)) (0, Matrix.of.symm (direction S ι)) =
      ∑ r : Root Λ, rootTraceDrift S x.1 (resAt S z x (φ x)) r + inputTraceDrift S x.1 (resAt S z x (φ x)) Hdr ∧
    fderiv ℝ Ψ x (1, Matrix.of.symm Hdr) + (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M,
        fderiv ℝ (fderiv ℝ Ψ) x (0, Matrix.of.symm (direction S ι)) (0, Matrix.of.symm (direction S ι)) =
      Matrix.of.symm (resolventDrift S x.1 (resAt S z x (φ x)) + inputDrift S x.1 (resAt S z x (φ x)) Hdr) := by
  obtain ⟨-, hfix, -, hD, hV⟩ := h
  set G := resAt S z x (φ x) with hG
  set V : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ι => direction S ι with hVdef
  set V' : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ι => modDirection S x.1 G (V ι) with hV'
  set Q := ∑ ι, G * V' ι * G * V' ι * G with hQ
  -- the root sum
  have hroot : ∑ r : Root Λ, upsilonZero S x.1 G r = ∑ ι, V' ι * G * V' ι - orbDiag (cplx S *ᵥ φ x) := by
    simp only [upsilonZero, Finset.sum_sub_distrib]
    rw [hcov, ← hfix, Finset.sum_fiberwise]
  have hsum : ∑ r : Root Λ, rootTraceDrift S x.1 G r =
      traceSolve S x.1 G *ᵥ siteTraces (G * (∑ r : Root Λ, upsilonZero S x.1 G r) * G) := by
    have e : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, siteTraces Z = traceL Z := fun _ => rfl
    simp only [rootTraceDrift, Finset.mul_sum, Finset.sum_mul, e, map_sum, Matrix.mulVec_sum]
  have hQsum : G * (∑ ι, V' ι * G * V' ι) * G = Q := by
    simp only [hQ, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
  have htr : ∑ r : Root Λ, rootTraceDrift S x.1 G r + inputTraceDrift S x.1 G Hdr =
      traceSolve S x.1 G *ᵥ (siteTraces Q - siteTraces (G * (Hdr + orbDiag (cplx S *ᵥ φ x)) * G)) := by
    rw [hsum, hroot, inputTraceDrift, ← sub_eq_add_neg, ← Matrix.mulVec_sub]
    congr 1
    have e : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, siteTraces Z = traceL Z := fun _ => rfl
    simp only [e]
    rw [← map_sub, ← map_sub, ← hQsum]
    refine congrArg traceL ?_
    noncomm_ring
  have hA : fderiv ℝ φ x (1, Matrix.of.symm Hdr) + (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M,
        fderiv ℝ (fderiv ℝ φ) x (0, Matrix.of.symm (V ι)) (0, Matrix.of.symm (V ι)) =
      ∑ r : Root Λ, rootTraceDrift S x.1 G r + inputTraceDrift S x.1 G Hdr := by
    have h2 : (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M,
        fderiv ℝ (fderiv ℝ φ) x (0, Matrix.of.symm (V ι)) (0, Matrix.of.symm (V ι)) =
          traceSolve S x.1 G *ᵥ siteTraces Q := by
      have e : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, siteTraces Z = traceL Z := fun _ => rfl
      rw [Finset.sum_congr rfl fun ι _ => (hV (V ι)).2.2.1]
      simp only [Matrix.mulVec_smul, ← Finset.smul_sum, ← Matrix.mulVec_sum, smul_smul, e, ← map_sum]
      rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    rw [h2, (hD Hdr).1, htr, Matrix.mulVec_sub]
    abel
  refine ⟨hA, ?_⟩
  have h2 : (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M,
      fderiv ℝ (fderiv ℝ Ψ) x (0, Matrix.of.symm (V ι)) (0, Matrix.of.symm (V ι)) =
        Matrix.of.symm (Q + ((1 - x.1 : ℝ) : ℂ) • (G * orbDiag (cplx S *ᵥ ((1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M,
          fderiv ℝ (fderiv ℝ φ) x (0, Matrix.of.symm (V ι)) (0, Matrix.of.symm (V ι)))) * G)) := by
    have e : ∀ f : Λ → ℂ, orbDiag (cplx S *ᵥ f) = diagL (M := M) S f := fun _ => rfl
    rw [Finset.sum_congr rfl fun ι _ => (hV (V ι)).2.2.2]
    change _ = toPiL (M := M) _
    have e' : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Matrix.of.symm Z = toPiL Z := fun _ => rfl
    simp only [e', e, ← map_sum, ← map_smul]
    refine congrArg toPiL ?_
    simp only [Complex.coe_smul, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, map_smul, map_sum,
      mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, hQ, hV']
    congr 1
    · rw [smul_smul]
      norm_num
    · rw [smul_comm]
  rw [h2, (hD Hdr).2]
  have hadd : ∀ A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      Matrix.of.symm A + Matrix.of.symm B = Matrix.of.symm (A + B) := fun _ _ => rfl
  rw [hadd]
  refine congrArg Matrix.of.symm ?_
  have hd : fderiv ℝ φ x (1, Matrix.of.symm Hdr) = ∑ r : Root Λ, rootTraceDrift S x.1 G r +
      inputTraceDrift S x.1 G Hdr - (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M,
        fderiv ℝ (fderiv ℝ φ) x (0, Matrix.of.symm (V ι)) (0, Matrix.of.symm (V ι)) := eq_sub_of_add_eq hA
  set d2 := (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M,
        fderiv ℝ (fderiv ℝ φ) x (0, Matrix.of.symm (V ι)) (0, Matrix.of.symm (V ι)) with hd2
  rw [hd, resolventDrift, inputDrift]
  simp only [upsilon, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [hroot]
  have e : ∀ f : Λ → ℂ, orbDiag (cplx S *ᵥ f) = diagL (M := M) S f := fun _ => rfl
  simp only [e, ← map_sum, map_sub, map_add]
  rw [← hQsum]
  simp only [Complex.coe_smul]
  generalize 1 - x.1 = τ
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add]
  abel

/-! ### The covariance identity on the walk -/

/-- `∑_ι V_ι Z V_ι = diag(S ⟨Z⟩)` for the walk matrix ((18.10), (6.2)), summed over the roots. -/
lemma sum_direction_mul_mul_walk {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2)
    (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ∑ b : Root Λ, ∑ ι : CubeDirection Λ M with ι.root = b,
        direction (walkMatrix cf Λ) ι * Z * direction (walkMatrix cf Λ) ι =
      orbDiag (cplx (walkMatrix cf Λ) *ᵥ siteTraces Z) := by
  set S := walkMatrix cf Λ with hSdef
  have hS : ∀ x y : Λ, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg hcf hdeg
  have hsymm : ∀ x y : Λ, S x y = S y x := QD.Lib.Walk.walkMatrix_symm
  have hroots : ∑ b : Root Λ, rootMatrix S b = S := sum_rootMatrix cf S fun x y hxy => ite_eq_right hxy
  simp only [QD.Lib.DirectionContraction.sum_direction_mul_mul S hS hsymm]
  ext p q
  rw [Matrix.sum_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [orbDiag, Matrix.diagonal_apply_eq]
    rw [← Finset.sum_apply, ← Matrix.sum_mulVec]
    congr 2
    ext x y
    rw [Matrix.sum_apply]
    simp only [cplx, Matrix.map_apply]
    rw [← Complex.ofReal_sum, ← Matrix.sum_apply, hroots]
  · simp only [orbDiag, Matrix.diagonal_apply_ne _ hpq, Finset.sum_const_zero]


/-! ### The `C²` solution through the upper solutions -/

/-- For every `Im z > 0`, the upper solutions (with the invertible Jacobian) lie on one `C²` solution of the trace equation on
an open set of states, with the derivative formulas (the uniqueness of `QD.Lib.UpperUniqueHermitian` makes the branch locally
unique, and `Im g > 0` keeps nearby solutions upper). -/
theorem exists_upper_solution (hM : 0 < M) {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2)
    (hz : 0 < z.im) :
    ∃ (U : Set (State Λ M)) (φ : State Λ M → Λ → ℂ) (Ψ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ),
      IsOpen U ∧ ContDiffOn ℝ 2 φ U ∧ ContDiffOn ℝ 2 Ψ U ∧ (∀ x ∈ U, Formulas (walkMatrix cf Λ) z φ Ψ x) ∧
        ∀ x : State Λ M, 0 ≤ x.1 → x.1 ≤ 1 → (Matrix.of x.2).IsHermitian →
          ∀ g, IsUpperSolution (Matrix.of x.2) (walkMatrix cf Λ) x.1 z g →
            IsUnit (1 - ((1 - x.1 : ℝ) : ℂ) • (twoRes (shiftedResolvent (Matrix.of x.2) (walkMatrix cf Λ) x.1 z g)
              (shiftedResolvent (Matrix.of x.2) (walkMatrix cf Λ) x.1 z g) * cplx (walkMatrix cf Λ))) →
            x ∈ U ∧ φ x = g := by
  classical
  set S := walkMatrix cf Λ with hSdef
  have hS : ∀ x y : Λ, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg hcf hdeg
  let Br : State Λ M → (Λ → ℂ) → Prop := fun x g => IsUpperSolution (Matrix.of x.2) S x.1 z g ∧
    IsUnit (1 - ((1 - x.1 : ℝ) : ℂ) • (twoRes (resAt S z x g) (resAt S z x g) * cplx S))
  let K : Set (State Λ M) := {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ (Matrix.of x.2).IsHermitian ∧ ∃ g, Br x g}
  let b : State Λ M → Λ → ℂ := fun x => if h : ∃ g, Br x g then h.choose else 0
  have hbspec : ∀ x ∈ K, Br x (b x) := by
    intro x hx
    simp only [b, dite_eq_left hx.2.2.2]
    exact hx.2.2.2.choose_spec
  have huq : ∀ x ∈ K, ∀ g, IsUpperSolution (Matrix.of x.2) S x.1 z g → g = b x := fun x hx g hg =>
    QD.Lib.UpperUniqueHermitian.upperSolution_unique hM hx.2.2.1 hcf hdeg hx.1 hx.2.1 hg (hbspec x hx).1
  have hb : ∀ x ∈ K, (x, b x) ∈ goodSet S z ∧ b x = siteTraces (resAt S z x (b x)) := by
    intro x hx
    obtain ⟨⟨-, hsol, -⟩, hu⟩ := hbspec x hx
    exact ⟨⟨hsol.1, hu⟩, funext hsol.2⟩
  have hpos : ∀ x ∈ K, ∀ y, 0 < (b x y).im := fun x hx =>
    QD.Lib.ShiftedImPos.im_pos_of_solvesShifted hx.2.2.1 hM (hbspec x hx).1.2.1
      (QD.Lib.UpperUnique.height_pos hS hx.2.1 hz (hbspec x hx).1.2.2)
  have huniq : ∀ p ∈ K, ∀ ψ : State Λ M → Λ → ℂ, ContinuousAt ψ p → ψ p = b p →
      (∀ᶠ y in 𝓝 p, (y, ψ y) ∈ goodSet S z ∧ ψ y = siteTraces (resAt S z y (ψ y))) →
      ∀ᶠ y in 𝓝 p, y ∈ K → ψ y = b y := by
    intro p hp ψ hcont h0 hev
    have hposψ : ∀ᶠ y in 𝓝 p, ∀ x, 0 < (ψ y x).im := by
      refine eventually_all.2 fun x => ?_
      have h : ContinuousAt (fun y => (ψ y x).im) p :=
        Complex.continuous_im.continuousAt.comp ((continuous_apply x).continuousAt.comp hcont)
      refine h.eventually (lt_mem_nhds ?_)
      change 0 < (ψ p x).im
      rw [h0]
      exact hpos p hp x
    filter_upwards [hev, hposψ] with y h1 h2 hy
    exact huq y hy _ ⟨hz, ⟨h1.1.1, fun x => congrFun h1.2 x⟩, fun x => (h2 x).le⟩
  obtain ⟨U, φ, Ψ, hU, hKU, hφ, hΨ, hK, hF⟩ := exists_solution S z K b hb huniq
  refine ⟨U, φ, Ψ, hU, hφ, hΨ, hF, fun x h0 h1 hH g hg hu => ?_⟩
  have hx : x ∈ K := ⟨h0, h1, hH, g, hg, hu⟩
  exact ⟨hKU hx, (hK x hx).trans (huq x hx g hg).symm⟩

/-! ### Itô's formula for a function of the state -/

/-- The drift of `φ(t, H_t)` by Itô's formula: `Dφ (1, H_dr) + ½ ∑_ι D²φ ((0, V_ι), (0, V_ι))` at the state `(s, H')`. -/
noncomputable def stateDrift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : State Λ M → F)
    (H' Hdr' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (s : ℝ≥0) : F :=
  fderiv ℝ φ (((s : ℝ), Matrix.of.symm H') : State Λ M) (1, Matrix.of.symm Hdr') + (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M,
    fderiv ℝ (fderiv ℝ φ) (((s : ℝ), Matrix.of.symm H') : State Λ M) (0, Matrix.of.symm (direction S ι))
      (0, Matrix.of.symm (direction S ι))

/-- **Itô's formula for a `C²` function of the time and of the cube input.** For an input with
`H_t = H_{s_in} + ∑_ι V_ι (W_ι(t) - W_ι(s_in)) + ∫_{s_in}^t H_dr` on `[s_in, s_fin]`, there is a progressive version `H₀` of `H`
at the live times `s_in ≤ t ≤ s_fin`, `t ≤ σ`; for every `C²` function `φ` on an open set containing the states `(t, H_t)` at
the live times, `φ(t, H_t)` is, at the live times, `φ(s_in, H_{s_in})` plus an Itô integral of the live-time indicator times
`Dφ (0, V_ι)` at `(s, H₀(s))`, plus the integral of `stateDrift`; the path of states is continuous on `[s_in, t]`. -/
theorem ito_state (hIto : QD.ItoFormula.Stmt) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {sIn sFin : ℝ≥0} {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ)
    {H Hdr : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hmeas : Measurable[ℱ sIn] (H sIn))
    (hprog : IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (Hdr t ω)))
    (hint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => Matrix.of.symm (Hdr s.toNNReal ω)) volume sIn t)
    (hrel : ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ sFin →
      H t ω = H sIn ω + ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice sIn ω : ℝ) : ℂ) • direction S ι +
        Matrix.of (timeIntegral (fun s => Matrix.of.symm (Hdr s ω)) sIn t))
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set (State Λ M)} {φ : State Λ M → F} (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U)
    (hmem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → t ≤ sFin → (t : WithTop ℝ≥0) ≤ σ ω →
      (((t : ℝ), Matrix.of.symm (H t ω)) : State Λ M) ∈ U) :
    ∃ H₀ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (H₀ t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → t ≤ sFin → (t : WithTop ℝ≥0) ≤ σ ω → H₀ t ω = H t ω) ∧
      ∃ N : ℝ≥0 → Ω → F,
        IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice)
          (fun ι s ω => {ω' | sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω'}.indicator
            (fun ω' => fderiv ℝ φ (((s : ℝ), Matrix.of.symm (H₀ s ω')) : State Λ M)
              (0, Matrix.of.symm (direction S ι))) ω) N ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → t ≤ sFin → (t : WithTop ℝ≥0) ≤ σ ω →
          ContinuousOn (fun r : ℝ => (((r.toNNReal : ℝ), Matrix.of.symm (H r.toNNReal ω)) : State Λ M))
            (Set.uIcc (sIn : ℝ) t) ∧
          IntervalIntegrable (fun r : ℝ => stateDrift S φ (H r.toNNReal ω) (Hdr r.toNNReal ω) r.toNNReal) volume sIn t ∧
          φ ((t : ℝ), Matrix.of.symm (H t ω)) = φ ((sIn : ℝ), Matrix.of.symm (H sIn ω)) + (N t ω - N sIn ω) +
            timeIntegral (fun s => stateDrift S φ (H s ω) (Hdr s ω) s) sIn t := by
  classical
  set live : ℝ≥0 → Ω → Prop := fun t ω => sIn ≤ t ∧ t ≤ sFin ∧ (t : WithTop ℝ≥0) ≤ σ ω with hlivedef
  set Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ := fun ι => W ι.toLattice with hWcdef
  have hWc : IsBrownianFamily P ℱ Wc := brownian_subfamily hW QD.Lib.toLattice_injective
  obtain ⟨V, hV⟩ := exists_version hWc
  set v : CubeDirection Λ M → Λ × Fin M → Λ × Fin M → ℂ := fun ι => Matrix.of.symm (direction S ι) with hv
  set Hp : ℝ≥0 → Ω → Λ × Fin M → Λ × Fin M → ℂ := fun t ω => Matrix.of.symm (Hdr t ω) with hHp
  -- the integral of the input drift
  set J : ℝ≥0 → Ω → Λ × Fin M → Λ × Fin M → ℂ := fun t ω =>
    ∫ s in (sIn : ℝ)..(max sIn t : ℝ≥0), Hp s.toNNReal ω with hJ
  have hJad : StronglyAdapted ℱ J := by
    intro t
    rcases le_total t sIn with h | h
    · have : J t = fun _ => 0 := by
        funext ω
        simp only [hJ, max_eq_left h, intervalIntegral.integral_same]
      rw [this]
      exact stronglyMeasurable_const
    have : J t = fun ω => ∫ s in Set.Ioc (sIn : ℝ) t, Hp (min s.toNNReal t) ω := by
      funext ω
      simp only [hJ, max_eq_right h]
      rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 h)]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      have : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
      simp only [min_eq_left this]
    rw [this]
    let : MeasurableSpace Ω := ℱ t
    have hm : Measurable fun p : ℝ × Ω => ((⟨min p.1.toNNReal t, min_le_right _ _⟩ : Set.Iic t), p.2) :=
      ((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk.prodMk measurable_snd
    have h2 : StronglyMeasurable fun p : ℝ × Ω => Hp (min p.1.toNNReal t) p.2 := (hprog t).comp_measurable hm
    exact h2.integral_prod_left' (μ := volume.restrict (Set.Ioc (sIn : ℝ) t))
  obtain ⟨J', hJ'prog, hJ'eq⟩ := QD.Lib.Ito.exists_progressive_version hJad
  have hJint : ∀ ω, (∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => Hp s.toNNReal ω) volume sIn t) →
      (Continuous fun t => J t ω) := by
    intro ω h
    have hbase : ∀ r : ℝ, IntervalIntegrable (fun s : ℝ => Hp s.toNNReal ω) volume sIn r := by
      intro r
      rcases le_total 0 r with hr | hr
      · have := h r.toNNReal
        rwa [Real.coe_toNNReal r hr] at this
      · refine (h 0).trans ?_
        refine (intervalIntegrable_const (c := Hp 0 ω)).congr fun s hs => ?_
        rw [NNReal.coe_zero, Set.uIoc_of_ge hr] at hs
        simp only [Real.toNNReal_of_nonpos hs.2]
    have hc := intervalIntegral.continuous_primitive (fun a b => (hbase a).symm.trans (hbase b)) (sIn : ℝ)
    exact hc.comp (NNReal.continuous_coe.comp (continuous_const.max continuous_id))
  -- the progressive version of the input
  set H₀ : ℝ≥0 → Ω → Λ × Fin M → Λ × Fin M → ℂ := fun t ω =>
    if sIn ≤ t then Matrix.of.symm (H sIn ω) + ∑ ι, (V ι t ω - V ι sIn ω) • v ι + J' t ω else 0 with hH₀
  have hH₀prog : IsStronglyProgressive ℱ H₀ := by
    intro T
    rcases le_or_gt sIn T with hT | hT
    swap
    · have : (fun p : Set.Iic T × Ω => H₀ p.1 p.2) = fun _ => 0 := by
        funext p
        exact ite_eq_right (not_le.2 (lt_of_le_of_lt p.1.2 hT))
      rw [this]
      exact stronglyMeasurable_const
    have hH : @StronglyMeasurable Ω _ _ (ℱ T) fun ω => Matrix.of.symm (H sIn ω) := by
      let : MeasurableSpace Ω := ℱ T
      have h : Measurable (H sIn) := hmeas.mono (ℱ.mono hT) le_rfl
      exact Measurable.stronglyMeasurable (β := Λ × Fin M → Λ × Fin M → ℂ) h
    have hVs : ∀ ι, @StronglyMeasurable Ω _ _ (ℱ T) (V ι sIn) := fun ι =>
      ((hV.prog ι).stronglyAdapted sIn).mono (ℱ.mono hT)
    have hVp := fun ι => hV.prog ι T
    have hJp := hJ'prog T
    let : MeasurableSpace Ω := ℱ T
    refine StronglyMeasurable.ite ?_ (((hH.comp_measurable measurable_snd).add
      (Finset.stronglyMeasurable_fun_sum _ fun ι _ =>
        ((hVp ι).sub ((hVs ι).comp_measurable measurable_snd)).smul_const (v ι))).add hJp) stronglyMeasurable_const
    exact measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)
  set X : ℝ≥0 → Ω → State Λ M := fun t ω => ((t : ℝ), H₀ t ω) with hX
  have hXprog : IsStronglyProgressive ℱ X := fun T =>
    ((measurable_subtype_coe.comp measurable_fst).coe_nnreal_real.stronglyMeasurable).prodMk (hH₀prog T)
  -- the Itô decomposition of the state
  have hN : IsItoIntegral P ℱ Wc (fun ι _ _ => (((0 : ℝ), v ι) : State Λ M))
      (fun t ω => ((0 : ℝ), ∑ ι, V ι t ω • v ι)) := by
    have h := isItoIntegral_const hWc hV (fun ι => (((0 : ℝ), v ι) : State Λ M))
    have e : (fun (t : ℝ≥0) ω => ∑ ι, V ι t ω • (((0 : ℝ), v ι) : State Λ M)) =
        fun t ω => ((0 : ℝ), ∑ ι, V ι t ω • v ι) := by
      funext t ω
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum]
    rwa [e] at h
  set τ : Ω → WithTop ℝ≥0 := fun ω => min (σ ω) (sFin : WithTop ℝ≥0) with hτ
  have hτst : IsStoppingTime ℱ τ := hσ.min_const sFin
  have hτle : ∀ (t : ℝ≥0) ω, (sIn ≤ t ∧ (t : WithTop ℝ≥0) ≤ τ ω) ↔ live t ω := by
    intro t ω
    simp only [hτ, le_min_iff, WithTop.coe_le_coe, live]
    tauto
  set D : ℝ≥0 → Ω → State Λ M := fun t ω => (1, Hp t ω) with hD
  have hDint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => D s.toNNReal ω) volume sIn t := by
    filter_upwards [hint] with ω h t
    exact ⟨(intervalIntegrable_const (c := (1 : ℝ))).1.prodMk (h t).1,
      (intervalIntegrable_const (c := (1 : ℝ))).2.prodMk (h t).2⟩
  -- the facts on a good path
  have good : ∀ᵐ ω ∂P, (∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => Hp s.toNNReal ω) volume sIn t) ∧
      (∀ t, live t ω → H₀ t ω = Matrix.of.symm (H t ω) ∧ X t ω ∈ U) ∧
      (∀ t : ℝ≥0, sIn ≤ t → X t ω = X sIn ω + ((((0 : ℝ), ∑ ι, V ι t ω • v ι) : State Λ M) -
        ((0 : ℝ), ∑ ι, V ι sIn ω • v ι)) + timeIntegral (fun s => D s ω) sIn t) ∧
      (∀ t : ℝ≥0, ContinuousOn (fun s : ℝ => X s.toNNReal ω) (Set.uIcc (sIn : ℝ) t) ∨ t < sIn) := by
    filter_upwards [hV.eq, hint, hrel, hmem] with ω hVω hI hR hB
    have hJc := hJint ω hI
    have hJ'J : ∀ t, J' t ω = J t ω := hJ'eq ω hJc
    have hJ0 : J sIn ω = 0 := by simp only [hJ, max_self, intervalIntegral.integral_same]
    have hH₀eq : ∀ t, sIn ≤ t → H₀ t ω = Matrix.of.symm (H sIn ω) + ∑ ι, (V ι t ω - V ι sIn ω) • v ι + J t ω := by
      intro t ht
      simp only [hH₀, ite_eq_left ht, hJ'J]
    have hH₀s : H₀ sIn ω = Matrix.of.symm (H sIn ω) := by
      rw [hH₀eq sIn le_rfl, hJ0]
      simp only [sub_self, zero_smul, Finset.sum_const_zero, add_zero]
    refine ⟨hI, fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩
    · have hJt : J t ω = timeIntegral (fun s => Hp s ω) sIn t := by
        simp only [hJ, max_eq_right ht.1, timeIntegral]
      have hrelt := hR t ht.1 ht.2.1
      have heq : H₀ t ω = Matrix.of.symm (H t ω) := by
        rw [hH₀eq t ht.1, hJt, hrelt]
        have e : ∑ ι, (V ι t ω - V ι sIn ω) • v ι = Matrix.of.symm (∑ ι : CubeDirection Λ M,
            ((Wc ι t ω - Wc ι sIn ω : ℝ) : ℂ) • direction S ι) := by
          funext i j
          simp only [Finset.sum_apply, Pi.smul_apply, Matrix.of_symm_apply, Matrix.sum_apply, Matrix.smul_apply, hv,
            (hVω _).2, Complex.coe_smul]
        rw [e]
        rfl
      refine ⟨heq, ?_⟩
      change ((t : ℝ), H₀ t ω) ∈ U
      rw [heq]
      exact hB t ht.1 ht.2.1 ht.2.2
    · have hDi : IntervalIntegrable (fun s : ℝ => D s.toNNReal ω) volume sIn t :=
        ⟨(intervalIntegrable_const (c := (1 : ℝ))).1.prodMk (hI t).1,
          (intervalIntegrable_const (c := (1 : ℝ))).2.prodMk (hI t).2⟩
      have hti : timeIntegral (fun s => D s ω) sIn t = ((t : ℝ) - sIn, J t ω) := by
        refine Prod.ext ?_ ?_
        · have h := (ContinuousLinearMap.fst ℝ ℝ (Λ × Fin M → Λ × Fin M → ℂ)).intervalIntegral_comp_comm hDi
          refine h.symm.trans ?_
          simp [hD]
        · have h := (ContinuousLinearMap.snd ℝ ℝ (Λ × Fin M → Λ × Fin M → ℂ)).intervalIntegral_comp_comm hDi
          refine h.symm.trans ?_
          simp only [hJ, max_eq_right ht]
          rfl
      rw [hti]
      refine Prod.ext ?_ ?_
      · change (t : ℝ) = (sIn : ℝ) + (0 - 0) + ((t : ℝ) - sIn)
        ring
      · change H₀ t ω = H₀ sIn ω + (∑ ι, V ι t ω • v ι - ∑ ι, V ι sIn ω • v ι) + J t ω
        rw [hH₀s, hH₀eq t ht]
        simp only [sub_smul, Finset.sum_sub_distrib]
    · rcases lt_or_ge t sIn with h | h
      · exact Or.inr h
      refine Or.inl ?_
      have hc : Continuous fun s : ℝ => (((s.toNNReal : ℝ), Matrix.of.symm (H sIn ω) +
          ∑ ι, (V ι s.toNNReal ω - V ι sIn ω) • v ι + J s.toNNReal ω) : State Λ M) := by
        refine (NNReal.continuous_coe.comp continuous_real_toNNReal).prodMk ?_
        refine (continuous_const.add (continuous_finsetSum _ fun ι _ => ?_)).add (hJc.comp continuous_real_toNNReal)
        exact (((hVω ι).1.comp continuous_real_toNNReal).sub continuous_const).smul continuous_const
      refine hc.continuousOn.congr fun s hs => ?_
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 h)] at hs
      have : sIn ≤ s.toNNReal := Real.le_toNNReal_iff_coe_le (sIn.coe_nonneg.trans hs.1) |>.2 hs.1
      simp only [hX, hH₀eq _ this]
  have hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      X t ω = X sIn ω + ((((0 : ℝ), ∑ ι, V ι t ω • v ι) : State Λ M) - ((0 : ℝ), ∑ ι, V ι sIn ω • v ι)) +
        timeIntegral (fun s => D s ω) sIn t ∧ X t ω ∈ U := by
    filter_upwards [good] with ω h t h1 h2
    exact ⟨h.2.2.1 t h1, (h.2.1 t ((hτle t ω).1 ⟨h1, h2⟩)).2⟩
  obtain ⟨Nφ, hNφ, hφform⟩ := hIto Ω mΩ P ℱ _ Wc hWc (State Λ M) F U φ hU hφ sIn τ hτst X _ _ D hXprog hN
    hDint hdec
  have hset : ∀ s : ℝ≥0, {ω' | sIn ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'} = {ω' | live s ω'} := fun s =>
    Set.ext fun ω => hτle s ω
  refine ⟨fun t ω => Matrix.of (H₀ t ω), hH₀prog, ?_, Nφ, ?_, ?_⟩
  · filter_upwards [good] with ω h t h1 h2 h3
    rw [(h.2.1 t ⟨h1, h2, h3⟩).1]
    rfl
  · simp only [hset] at hNφ
    exact hNφ
  filter_upwards [good, hφform] with ω h hφf t ht1 ht2 ht3
  have ht : live t ω := ⟨ht1, ht2, ht3⟩
  have hsIn : live sIn ω := ⟨le_rfl, ht.1.trans ht.2.1, (WithTop.coe_le_coe.2 ht.1).trans ht.2.2⟩
  have hsτ := ((hτle sIn ω).2 hsIn).2
  have htτ := ((hτle t ω).2 ht).2
  have hXs : ∀ s : ℝ≥0, live s ω → X s ω = (((s : ℝ), Matrix.of.symm (H s ω)) : State Λ M) := by
    intro s hs
    change ((s : ℝ), H₀ s ω) = _
    rw [(h.2.1 s hs).1]
  have hlives : ∀ s ∈ Set.uIcc (sIn : ℝ) t, live s.toNNReal ω := by
    intro s hs
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 ht.1)] at hs
    have h0 : 0 ≤ s := sIn.coe_nonneg.trans hs.1
    have h1 : sIn ≤ s.toNNReal := (Real.le_toNNReal_iff_coe_le h0).2 hs.1
    have h2 : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    exact ⟨h1, h2.trans ht.2.1, (WithTop.coe_le_coe.2 h2).trans ht.2.2⟩
  have hcont : ContinuousOn (fun s : ℝ => X s.toNNReal ω) (Set.uIcc (sIn : ℝ) t) :=
    (h.2.2.2 t).resolve_right (not_lt.2 ht.1)
  have hmaps : Set.MapsTo (fun s : ℝ => X s.toNNReal ω) (Set.uIcc (sIn : ℝ) t) U := fun s hs =>
    (h.2.1 _ (hlives s hs)).2
  have hDi := (h.1 t)
  have hDt : IntervalIntegrable (fun s : ℝ => D s.toNNReal ω) volume sIn t :=
    ⟨(intervalIntegrable_const (c := (1 : ℝ))).1.prodMk hDi.1, (intervalIntegrable_const (c := (1 : ℝ))).2.prodMk hDi.2⟩
  have hpt : ∀ s ∈ Set.uIcc (sIn : ℝ) t, fderiv ℝ φ (X s.toNNReal ω) (D s.toNNReal ω) + (1 / 2 : ℝ) • ∑ ι,
      fderiv ℝ (fderiv ℝ φ) (X s.toNNReal ω) (0, v ι) (0, v ι) =
        stateDrift S φ (H s.toNNReal ω) (Hdr s.toNNReal ω) s.toNNReal := by
    intro s hs
    rw [hXs _ (hlives s hs)]
    rfl
  have hint' : IntervalIntegrable (fun s : ℝ => fderiv ℝ φ (X s.toNNReal ω) (D s.toNNReal ω) +
      (1 / 2 : ℝ) • ∑ ι, fderiv ℝ (fderiv ℝ φ) (X s.toNNReal ω) (0, v ι) (0, v ι)) volume sIn t := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (by norm_num)
    refine (intervalIntegrable_clm_apply (h1.continuousOn.comp hcont hmaps) hDt).add ?_
    refine ContinuousOn.intervalIntegrable (ContinuousOn.const_smul ?_ (1 / 2 : ℝ))
    have h2 : ContinuousOn (fun s : ℝ => fderiv ℝ (fderiv ℝ φ) (X s.toNNReal ω)) (Set.uIcc (sIn : ℝ) t) :=
      (h1.continuousOn_fderiv_of_isOpen hU le_rfl).comp hcont hmaps
    exact continuousOn_finsetSum _ fun ι _ => (h2.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hN0 : Nφ sIn ω = 0 := by
    have h' := hφf sIn le_rfl hsτ
    rw [timeIntegral, intervalIntegral.integral_same, add_zero] at h'
    exact left_eq_add.1 h'
  refine ⟨hcont.congr fun s hs => (hXs _ (hlives s hs)).symm, hint'.congr fun s hs => hpt s (Set.uIoc_subset_uIcc hs),
    ?_⟩
  rw [← hXs t ht, ← hXs sIn hsIn, hN0, sub_zero, hφf t ht.1 htτ]
  congr 1
  exact intervalIntegral.integral_congr fun s hs => hpt s hs

end QD.Lib.TraceIto
