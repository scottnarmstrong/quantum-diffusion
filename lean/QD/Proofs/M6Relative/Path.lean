module

public import QD.Lib.M6Path

/-!
# Lemma 10.7: the closed set of the stopped path (§10.2)

The good unknowns are the closure of those at which the stopping bounds hold (`okSet`): every closed deterministic consequence of
the bounds then holds at every time up to the exit time. A solution with the bounds of `M6ToStopClaim` satisfies the basic
conditions of `QD.Lib.M6Path.Setup.Base`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The unknowns at which a predicate `Ok` of the time, the input and the trace field holds, with `G` the resolvent and `J` the
inverse Jacobian. -/
def okSet (S : Matrix Λ Λ ℝ) (z : ℂ) (T : ℝ) (Ok : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop) :
    Set (Unknowns Λ M) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ T ∧ Ok p.1 (input S p.2.1) p.2.2.1 ∧
    p.2.2.2.1 = shiftedResolvent (input S p.2.1) S p.1 z p.2.2.1 ∧ p.2.2.2.2 = traceSolve S p.1 p.2.2.2.1}

/-- A closed consequence of `Ok` holds on the closure. -/
lemma closure_okSet_subset {S : Matrix Λ Λ ℝ} {z : ℂ} {T : ℝ}
    {Ok : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop} {C : Set (Unknowns Λ M)} (hC : IsClosed C)
    (h : ∀ t v g, 0 ≤ t → t ≤ T → Ok t (input S v) g →
      (t, v, g, shiftedResolvent (input S v) S t z g, traceSolve S t (shiftedResolvent (input S v) S t z g)) ∈ C) :
    closure (okSet S z T Ok) ⊆ C := by
  refine closure_minimal ?_ hC
  rintro ⟨t, v, g, G, J⟩ ⟨h0, hT, hok, hG, hJ⟩
  simp only at hG hJ
  subst hG hJ
  exact h t v g h0 hT hok

/-- A point with `Ok` and the basic conditions is good. -/
lemma mem_good_of_ok (D : Setup Λ M) {Ok : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop} {t : ℝ}
    {v : CubeDirection Λ M → ℝ} {g : Λ → ℂ} (ht0 : 0 ≤ t) (htT : t ≤ D.T) (hok : Ok t (input D.S v) g)
    (hbase : D.Base t (input D.S v) g (shiftedResolvent (input D.S v) D.S t D.z g)
      (traceSolve D.S t (shiftedResolvent (input D.S v) D.S t D.z g))) :
    (t, v) ∈ D.good (closure (okSet D.S D.z D.T Ok)) :=
  ⟨⟨ht0, htT⟩, g, _, _, hbase, subset_closure ⟨ht0, htT, hok, rfl, rfl⟩⟩

/-- The basic conditions from the solution and the bounds of `M6ToStopClaim` (floor, `‖G‖ ≤ Ch²`, the invertible Jacobian
and
`‖𝓘‖ + τ‖X⁺‖ ≤ C`) and the closeness to `m`. -/
lemma base_of_bounds (D : Setup Λ M) {t : ℝ} (htT : t ≤ D.T) (ht1 : t ≤ 1) {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g : Λ → ℂ} (hsol : SolvesShifted H' D.S t D.z g) (hup : 0 < D.z.im → ∀ x, 0 ≤ (g x).im)
    (hlen0 : 0 < heightLength (1 - t) D.z.im)
    (hfloor : ∀ x, D.c * heightLength (1 - t) D.z.im ^ (-2 : ℝ) ≤ D.z.im + (1 - t) * (D.S *ᵥ fun y => (g y).im) x)
    (hGn : matOpNorm (shiftedResolvent H' D.S t D.z g) ≤ D.C * heightLength (1 - t) D.z.im ^ 2)
    (hclose : ∀ x, ‖g x - D.m‖ ≤ D.ε)
    (hU : IsUnit (1 - ((1 - t : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H' D.S t D.z g) (shiftedResolvent H' D.S t D.z g) * cplx D.S)))
    (hJn : matOpNorm (traceSolve D.S t (shiftedResolvent H' D.S t D.z g)) +
      (1 - t) * matOpNorm (twoRes (shiftedResolvent H' D.S t D.z g) (shiftedResolvent H' D.S t D.z g)ᴴ) ≤ D.C) :
    D.Base t H' g (shiftedResolvent H' D.S t D.z g) (traceSolve D.S t (shiftedResolvent H' D.S t D.z g)) := by
  have hlen := D.len_eq htT
  refine ⟨?_, hsol.2, hup, fun x => ?_, ?_, hclose, ?_, ?_⟩
  · exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hsol.1)
  · have h1 := hfloor x
    rw [Real.rpow_neg hlen0.le, Real.rpow_two] at h1
    rw [hlen]
    exact h1
  · rw [hlen]
    exact hGn
  · exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hU)
  · refine le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 ht1) ?_)) hJn
    exact norm_nonneg
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (twoRes (shiftedResolvent H' D.S t D.z g) (shiftedResolvent H' D.S t D.z g)ᴴ))

end QD.M6Relative
