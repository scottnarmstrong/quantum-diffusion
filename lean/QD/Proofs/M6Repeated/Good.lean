module

public import QD.Lib.M6Path
public import QD.Proofs.M6Repeated.Setup
public import QD.Proofs.M6Repeated.Forcing

/-!
# Lemma 10.6: the closed set of good unknowns (§10.2)

The good unknowns are the closure of the image of the solutions with a property `Ok` (the branch and the stopping bounds)
under `q ↦ (t, v, g, G, J)`, `G` the resolvent and `J` the inverse Jacobian. A continuous bound that holds at the image holds on
the closure (`le_on_goodUnknowns`); for the noise of (10.20) this is `noise_on_goodUnknowns`. A solution with the bounds
of `M6ToStopClaim` satisfies the conditions `QD.Lib.M6Path.Setup.Base` (`base_of_toStop`).
-/

@[expose] public section

open Set
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Repeated

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The unknowns of a trace field `g` at the time `t` and the coordinates `v`. -/
noncomputable def unknownsOf (S : Matrix Λ Λ ℝ) (z : ℂ) (q : ℝ × (CubeDirection Λ M → ℝ) × (Λ → ℂ)) : Unknowns Λ M :=
  (q.1, q.2.1, q.2.2, shiftedResolvent (input S q.2.1) S q.1 z q.2.2,
    traceSolve S q.1 (shiftedResolvent (input S q.2.1) S q.1 z q.2.2))

/-- The good unknowns: the closure of the unknowns of the solutions with `Ok` at times in `[0, T]`. -/
def goodUnknowns (S : Matrix Λ Λ ℝ) (z : ℂ) (T : ℝ) (Ok : ℝ → (CubeDirection Λ M → ℝ) → (Λ → ℂ) → Prop) :
    Set (Unknowns Λ M) :=
  closure (unknownsOf S z '' {q | q.1 ∈ Icc 0 T ∧ Ok q.1 q.2.1 q.2.2})

lemma mem_goodUnknowns {S : Matrix Λ Λ ℝ} {z : ℂ} {T : ℝ} {Ok : ℝ → (CubeDirection Λ M → ℝ) → (Λ → ℂ) → Prop}
    {t : ℝ} {v : CubeDirection Λ M → ℝ} {g : Λ → ℂ} (ht : t ∈ Icc 0 T) (hok : Ok t v g) :
    unknownsOf S z (t, v, g) ∈ goodUnknowns S z T Ok :=
  subset_closure ⟨(t, v, g), ⟨ht, hok⟩, rfl⟩

lemma time_mem_of_goodUnknowns {S : Matrix Λ Λ ℝ} {z : ℂ} {T : ℝ}
    {Ok : ℝ → (CubeDirection Λ M → ℝ) → (Λ → ℂ) → Prop} {p : Unknowns Λ M} (hp : p ∈ goodUnknowns S z T Ok) :
    p.1 ∈ Icc 0 T := by
  have h : goodUnknowns S z T Ok ⊆ {p : Unknowns Λ M | p.1 ∈ Icc 0 T} := by
    refine closure_minimal ?_ (isClosed_Icc.preimage continuous_fst)
    rintro _ ⟨q, hq, rfl⟩
    exact hq.1
  exact h hp

/-- **A continuous bound passes to the closure.** -/
lemma le_on_goodUnknowns {S : Matrix Λ Λ ℝ} {z : ℂ} {T : ℝ} {Ok : ℝ → (CubeDirection Λ M → ℝ) → (Λ → ℂ) → Prop}
    {φ : Unknowns Λ M → ℝ} {ψ : ℝ → ℝ} {p : Unknowns Λ M} (hp : p ∈ goodUnknowns S z T Ok) (hφ : ContinuousAt φ p)
    (hψ : ContinuousOn ψ (Icc 0 T))
    (hle : ∀ t v g, t ∈ Icc 0 T → Ok t v g → φ (unknownsOf S z (t, v, g)) ≤ ψ t) : φ p ≤ ψ p.1 := by
  have hmaps : MapsTo Prod.fst (unknownsOf S z '' {q | q.1 ∈ Icc 0 T ∧ Ok q.1 q.2.1 q.2.2}) (Icc 0 T) := by
    rintro _ ⟨q, hq, rfl⟩
    exact hq.1
  have hg : ContinuousWithinAt (fun p : Unknowns Λ M => ψ p.1)
      (unknownsOf S z '' {q | q.1 ∈ Icc 0 T ∧ Ok q.1 q.2.1 q.2.2}) p :=
    (hψ p.1 (time_mem_of_goodUnknowns hp)).comp continuousWithinAt_fst hmaps
  refine ContinuousWithinAt.closure_le (f := φ) hp hφ.continuousWithinAt hg ?_
  rintro _ ⟨⟨t, v, g⟩, ⟨ht, hok⟩, rfl⟩
  exact hle t v g ht hok

/-- **The noise on the good unknowns**: the bound `√(∑_ι |N_ι|²) ≤ C h f/M` of (10.20) at the solutions gives the
variance bound of `forcing_bound` at every good unknown with an invertible Jacobian. -/
lemma noise_on_goodUnknowns {S : Matrix Λ Λ ℝ} {z : ℂ} {T : ℝ} {Ok : ℝ → (CubeDirection Λ M → ℝ) → (Λ → ℂ) → Prop}
    (l : Bool) {Cpr q Cq : ℝ} (hM : 0 < M) (hCpq : 0 < Cpr * q) (hCq : 0 < Cq) (hTlt : T < 1 + z.im)
    (hok : ∀ t v g, t ∈ Icc 0 T → Ok t v g → ∀ x y,
      √(∑ ι : CubeDirection Λ M, ‖pairNoise S t (shiftedResolvent (input S v) S t z g)
        (secondRes l (shiftedResolvent (input S v) S t z g)) ι x y‖ ^ 2) ≤
        Cq * heightLength (1 - t) z.im * prof z.im Cpr q x y t / M)
    {p : Unknowns Λ M} (hp : p ∈ goodUnknowns S z T Ok)
    (hU : IsUnit (1 - ((1 - p.1 : ℝ) : ℂ) • (twoRes p.2.2.2.1 p.2.2.2.1 * cplx S))) (x y : Λ) :
    ∑ ι : CubeDirection Λ M, ‖pairNoise S p.1 p.2.2.2.1 (secondRes l p.2.2.2.1) ι x y‖ ^ 2 ≤
      weight z.im Cpr q Cq M x y p.1 := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  set φ₀ : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℝ := fun r =>
    √(∑ ι : CubeDirection Λ M, ‖pairNoise S r.1 r.2 (secondRes l r.2) ι x y‖ ^ 2) with hφ₀
  have hφ : ContinuousAt (fun p : Unknowns Λ M => φ₀ (p.1, p.2.2.2.1)) p :=
    (continuousAt_noise S l hU x y).comp (f := fun p : Unknowns Λ M => (p.1, p.2.2.2.1))
      (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
        continuous_snd)))).continuousAt
  have hψ : ContinuousOn (fun t => √(weight z.im Cpr q Cq M x y t)) (Icc 0 T) :=
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_weight hCpq hTlt x y)).mono fun t ht => ht.2
  have hle := le_on_goodUnknowns (φ := fun p : Unknowns Λ M => φ₀ (p.1, p.2.2.2.1)) hp hφ hψ fun t v g ht hk => by
    have hb : 0 < 1 - t + z.im := by linarith [ht.2]
    have h0 : 0 ≤ Cq * heightLength (1 - t) z.im * prof z.im Cpr q x y t / M :=
      div_nonneg (mul_nonneg (mul_nonneg hCq.le (Real.rpow_pos_of_pos hb _).le) (prof_pos hCpq hb x y).le) hMr.le
    refine (hok t v g ht hk x y).trans (le_of_eq ?_)
    rw [weight, Real.sqrt_sq h0]
  have hs0 : 0 ≤ ∑ ι : CubeDirection Λ M, ‖pairNoise S p.1 p.2.2.2.1 (secondRes l p.2.2.2.1) ι x y‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw0 : 0 ≤ weight z.im Cpr q Cq M x y p.1 := sq_nonneg _
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rwa [Real.sq_sqrt hs0, Real.sq_sqrt hw0] at h2

/-- A solution of the paper with the bounds of `M6ToStopClaim` (floor, `‖G‖ ≤ Ch²`, the invertible Jacobian,
`‖𝓘‖ + τ‖X⁺‖ ≤ C`)
and the closeness to `m` satisfies the conditions of the stopped path. -/
lemma base_of_toStop (D : Setup Λ M) {t : ℝ} (htT : t ≤ D.T) (ht1 : t ≤ 1) (hη0 : 0 ≤ D.z.im)
    {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (hbr : if 0 < D.z.im then IsUpperSolution H' D.S t D.z g else IsPositiveBranch H' D.S t D.z.re g)
    (hlen0 : 0 < heightLength (1 - t) D.z.im) (hclose : ∀ x, ‖g x - D.m‖ ≤ D.ε)
    (hstop : (∀ x, D.c * heightLength (1 - t) D.z.im ^ (-2 : ℝ) ≤
        D.z.im + (1 - t) * (D.S *ᵥ fun y => (g y).im) x) ∧
      matOpNorm (shiftedResolvent H' D.S t D.z g) ≤ D.C * heightLength (1 - t) D.z.im ^ 2 ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H' D.S t D.z g) (shiftedResolvent H' D.S t D.z g) *
        cplx D.S)) ∧
      matOpNorm (traceSolve D.S t (shiftedResolvent H' D.S t D.z g)) +
        (1 - t) * matOpNorm (twoRes (shiftedResolvent H' D.S t D.z g) (shiftedResolvent H' D.S t D.z g)ᴴ) ≤ D.C) :
    D.Base t H' g (shiftedResolvent H' D.S t D.z g) (traceSolve D.S t (shiftedResolvent H' D.S t D.z g)) := by
  obtain ⟨hfl, hG, hU, hJ⟩ := hstop
  have hsol : SolvesShifted H' D.S t D.z g := by
    by_cases hpos : 0 < D.z.im
    · rw [ite_eq_left hpos] at hbr
      exact hbr.2.1
    · rw [ite_eq_right hpos] at hbr
      have hz : D.z = (D.z.re : ℂ) := Complex.ext rfl (le_antisymm (not_lt.1 hpos) hη0)
      rw [hz]
      exact hbr.2.1
  have hlen := D.len_eq htT
  have hτ : 0 ≤ matOpNorm (twoRes (shiftedResolvent H' D.S t D.z g) (shiftedResolvent H' D.S t D.z g)ᴴ) :=
    norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (twoRes (shiftedResolvent H' D.S t D.z g) (shiftedResolvent H' D.S t D.z g)ᴴ))
  constructor
  · exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hsol.1)
  · exact hsol.2
  · intro hpos x
    rw [ite_eq_left hpos] at hbr
    exact hbr.2.2 x
  · intro x
    rw [hlen, ← Real.rpow_two, ← Real.rpow_neg hlen0.le]
    exact hfl x
  · rw [hlen]
    exact hG
  · exact hclose
  · exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hU)
  · exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 ht1) hτ)).trans hJ

end QD.M6Repeated
