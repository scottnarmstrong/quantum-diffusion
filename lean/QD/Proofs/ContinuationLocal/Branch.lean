module

public import QD.Lib.TraceCalculus

/-!
# Lemma 11.3: the branch through the current input as a `C²` function of the root variation

At the time `s`, a solution `g` of the trace equation with invertible Jacobian extends to a `C²` solution `φ` of the trace equation
with the shift `(1 - s)S - uP` and input `H'`, near `(u, H') = (0, H)`, with the derivative formulas of `QD.Lib.TraceCalculus`
(proof of Lemma 11.3, Step 1: "Vary the input by the Brownian directions of just this root for time `u`").
-/

@[expose] public section

open Filter
open scoped Topology Matrix
open QD.Lib.TraceCalculus

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The base state `(0, H)`. -/
def baseState (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : State Λ M := (0, Matrix.of.symm H)

lemma shiftArg_baseState (S P : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) :
    shiftArg (S - s • S) P z (baseState H) g = shiftedArg H S s z g := by
  rw [shiftArg, baseState, zero_smul, sub_zero, orbDiag_cplx_sub_smul]
  rfl

lemma shiftRes_baseState (S P : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) :
    shiftRes (S - s • S) P z (baseState H) g = shiftedResolvent H S s z g := by
  rw [shiftRes, shiftArg_baseState]
  rfl

/-- The branch through `(0, H)`. -/
theorem exists_branch (S P : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ)
    (hA : IsUnit (shiftedArg H S s z g)) (hg : ∀ x, g x = siteTrace (shiftedResolvent H S s z g) x)
    (hJ : IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H S s z g) (shiftedResolvent H S s z g) * cplx S))) :
    ∃ (U : Set (State Λ M)) (φ : State Λ M → Λ → ℂ) (Ψ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ),
      IsOpen U ∧ baseState H ∈ U ∧ ContDiffOn ℝ 2 φ U ∧ ContDiffOn ℝ 2 Ψ U ∧ φ (baseState H) = g ∧
        (∀ x ∈ U, (x, φ x) ∈ shiftGood (S - s • S) P z) ∧ ∀ x ∈ U, ShiftFormulas (S - s • S) P z φ Ψ x := by
  have hb : ∀ x ∈ ({baseState H} : Set (State Λ M)), (x, (fun _ => g) x) ∈ shiftGood (S - s • S) P z ∧
      (fun _ => g) x = siteTraces (shiftRes (S - s • S) P z x ((fun _ => g) x)) := by
    rintro x rfl
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [shiftArg_baseState]
      exact hA
    · rw [shiftRes_baseState]
      change IsUnit (1 - twoRes (shiftedResolvent H S s z g) (shiftedResolvent H S s z g) * cplx (S - s • S - (0 : ℝ) • P))
      rw [zero_smul, sub_zero, twoRes_mul_cplx_sub_smul]
      exact hJ
    · rw [shiftRes_baseState]
      exact funext hg
  obtain ⟨U, φ, Ψ, hU, hKU, hφ, hΨ, hK, hsol, hF⟩ := exists_shiftSolution (S - s • S) P z {baseState H} (fun _ => g) hb
    (fun p hp ψ _ _ _ => by
      rw [Set.mem_singleton_iff] at hp
      subst hp
      exact Eventually.of_forall fun y hy => by rw [Set.mem_singleton_iff.1 hy]; assumption)
  exact ⟨U, φ, Ψ, hU, hKU rfl, hφ, hΨ, hK _ rfl, hsol, hF⟩

/-- The derivative formulas at the base state, in the notation of Lemma 6.1. -/
theorem formulas_base {S P : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    {φ : State Λ M → Λ → ℂ} {Ψ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ}
    (h : ShiftFormulas (S - s • S) P z φ Ψ (baseState H)) (hg : φ (baseState H) = g) :
    let G := shiftedResolvent H S s z g
    Ψ (baseState H) = Matrix.of.symm G ∧ g = siteTraces G ∧
      fderiv ℝ φ (baseState H) (1, 0) = -(traceSolve S s G *ᵥ siteTraces (G * orbDiag (cplx P *ᵥ g) * G)) ∧
      fderiv ℝ Ψ (baseState H) (1, 0) = Matrix.of.symm (-(G * (orbDiag (cplx P *ᵥ g) -
        ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ fderiv ℝ φ (baseState H) (1, 0))) * G)) ∧
      ∀ V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        let w : State Λ M := (0, Matrix.of.symm V)
        let V' := modDirection S s G V
        fderiv ℝ φ (baseState H) w = traceCoeff S s G V ∧
          fderiv ℝ Ψ (baseState H) w = Matrix.of.symm (-(G * V' * G)) ∧
          fderiv ℝ (fderiv ℝ φ) (baseState H) w w = traceSolve S s G *ᵥ ((2 : ℝ) • siteTraces (G * V' * G * V' * G)) ∧
          fderiv ℝ (fderiv ℝ Ψ) (baseState H) w w = Matrix.of.symm ((2 : ℝ) • (G * V' * G * V' * G) +
            ((1 - s : ℝ) : ℂ) • (G * orbDiag (cplx S *ᵥ fderiv ℝ (fderiv ℝ φ) (baseState H) w w) * G)) := by
  intro G
  obtain ⟨h1, h2, -, h4, h5⟩ := h
  have e0 : (baseState H).1 = 0 := rfl
  have eG : shiftRes (S - s • S) P z (baseState H) (φ (baseState H)) = G := by rw [hg, shiftRes_baseState]
  have eΦ : S - s • S - (baseState H).1 • P = S - s • S := by rw [e0, zero_smul, sub_zero]
  simp only [eG, eΦ, shiftSolve_sub_smul, orbDiag_cplx_sub_smul] at h1 h2 h4 h5
  refine ⟨h1, hg ▸ h2, ?_⟩
  obtain ⟨h4a, h4b⟩ := h4 0
  have e1 : (Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Λ × Fin M → Λ × Fin M → ℂ) = 0 := rfl
  rw [e1, zero_add, hg] at h4a h4b
  refine ⟨h4a, h4b, fun V => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := h5 V
  have hf : -(traceSolve S s G *ᵥ siteTraces (G * V * G)) = traceCoeff S s G V := rfl
  have hV : V - ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ traceCoeff S s G V) = modDirection S s G V := rfl
  simp only [hf] at g1 g2 g3 g4
  simp only [hV] at g2 g3 g4
  intro w V'
  refine ⟨g1, g2, g3, ?_⟩
  rw [g4, Matrix.mul_smul, Matrix.smul_mul]

end QD.ContinuationLocal
