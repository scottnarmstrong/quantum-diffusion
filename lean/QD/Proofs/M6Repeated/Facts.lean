module

public import QD.Defs.M6.Stopping
public import QD.Lib.Walk
public import QD.Lib.HeightLength
public import QD.Proofs.M6Repeated.Good

/-!
# Lemma 10.6: the data of the stopped path (§10.2)

The final time `T = min 1 (1 + η - H⁻²)` (`H = min(M^b, An)`), the property `OkAt` (the branch and the stopping bounds), the
deterministic bounds `PointBounds` at a solution with `OkAt` (from `M6ToStopClaim` and (10.20)), and from them the
hypotheses of `forcing_run` for the setup `⟨S, z, m, T, M^{-0.49}, c, C⟩` with the good unknowns of `OkAt`.
-/

@[expose] public section

open Set
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Repeated

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The branch and the stopping bounds at the time `t` and the coordinates `v`. -/
def OkAt (S : Matrix Λ Λ ℝ) (Cpr q CH Cpos Cmom Cop : ℝ) (z m : ℂ) (t : ℝ) (v : CubeDirection Λ M → ℝ) (g : Λ → ℂ) :
    Prop :=
  (if 0 < z.im then IsUpperSolution (input S v) S t z g else IsPositiveBranch (input S v) S t z.re g) ∧
    M6.StoppingBounds S Cpr q CH Cpos Cmom Cop t z.im z m (input S v) g

/-- The bounds of `M6ToStopClaim` and (10.20) at a solution. -/
def PointBounds (S : Matrix Λ Λ ℝ) (Cpr q Cq C c : ℝ) (z : ℂ) (t : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g : Λ → ℂ) : Prop :=
  ((∀ x, c * heightLength (1 - t) z.im ^ (-2 : ℝ) ≤ z.im + (1 - t) * (S *ᵥ fun y => (g y).im) x) ∧
    matOpNorm (shiftedResolvent H' S t z g) ≤ C * heightLength (1 - t) z.im ^ 2 ∧
    IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H' S t z g) (shiftedResolvent H' S t z g) * cplx S)) ∧
    matOpNorm (traceSolve S t (shiftedResolvent H' S t z g)) +
      (1 - t) * matOpNorm (twoRes (shiftedResolvent H' S t z g) (shiftedResolvent H' S t z g)ᴴ) ≤ C) ∧
  ∀ (l : Bool) (x y : Λ),
    √(∑ ι : CubeDirection Λ M, ‖pairNoise S t (shiftedResolvent H' S t z g)
      (secondRes l (shiftedResolvent H' S t z g)) ι x y‖ ^ 2) ≤
      Cq * heightLength (1 - t) z.im * prof z.im Cpr q x y t / M ∧
    ∑ r : Root Λ, ‖pairRootDrift S t (shiftedResolvent H' S t z g) (secondRes l (shiftedResolvent H' S t z g)) r x y‖ ≤
      Cq * heightLength (1 - t) z.im ^ 2 * prof z.im Cpr q x y t / (M : ℝ) ^ 2

/-- `x^{-1/2} ≤ H ↔ H⁻² ≤ x`. -/
lemma rpow_half_le_iff {x H : ℝ} (hx : 0 < x) (hH : 0 < H) : x ^ (-(1 / 2 : ℝ)) ≤ H ↔ (H ^ 2)⁻¹ ≤ x := by
  rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, inv_le_comm₀ (Real.sqrt_pos.2 hx) hH,
    Real.le_sqrt (inv_nonneg.2 hH.le) hx.le, inv_pow]

/-- **The final time** `T = min 1 (1 + η - H⁻²)`: every time up to `T` is in the range, and every time in the range is at most
`T`. -/
lemma final_time {η H : ℝ} (hη : 0 ≤ η) (hH : 0 < H) (hstart : heightLength 1 η ≤ H) :
    0 ≤ min 1 (1 + η - (H ^ 2)⁻¹) ∧ min 1 (1 + η - (H ^ 2)⁻¹) ≤ 1 ∧ 0 < 1 - min 1 (1 + η - (H ^ 2)⁻¹) + η ∧
      (η = 0 → min 1 (1 + η - (H ^ 2)⁻¹) < 1) ∧
      (∀ t, t ≤ min 1 (1 + η - (H ^ 2)⁻¹) → 0 < 1 - t + η ∧ heightLength (1 - t) η ≤ H) ∧
      ∀ s, s ≤ 1 → (η = 0 → s < 1) → heightLength (1 - s) η ≤ H → s ≤ min 1 (1 + η - (H ^ 2)⁻¹) := by
  have hi : 0 < (H ^ 2)⁻¹ := inv_pos.2 (pow_pos hH 2)
  have h0 := (rpow_half_le_iff (show 0 < 1 + η by linarith) hH).1 hstart
  have hT : (H ^ 2)⁻¹ ≤ 1 - min 1 (1 + η - (H ^ 2)⁻¹) + η := by
    have := min_le_right 1 (1 + η - (H ^ 2)⁻¹)
    linarith
  refine ⟨le_min zero_le_one (by linarith), min_le_left _ _, hi.trans_le hT, fun h0' => ?_, fun t ht => ?_,
    fun s hs1 hs0 hs => ?_⟩
  · have := min_le_right 1 (1 + η - (H ^ 2)⁻¹)
    rw [h0'] at this
    linarith
  · have hb : (H ^ 2)⁻¹ ≤ 1 - t + η := by linarith
    exact ⟨hi.trans_le hb, (rpow_half_le_iff (hi.trans_le hb) hH).2 hb⟩
  · have hb : 0 < 1 - s + η := by
      rcases hη.lt_or_eq with h | h
      · linarith
      · have := hs0 h.symm
        linarith
    have := (rpow_half_le_iff hb hH).1 hs
    exact le_min hs1 (by linarith)

/-- The setup of the stopped path. -/
noncomputable abbrev pathSetup (cd : Cond) (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (z m : ℂ) (T c C : ℝ) : Setup Λ M :=
  ⟨walkMatrix cd Λ, z, m, T, (M : ℝ) ^ (-0.49 : ℝ), c, C⟩

/-- The good unknowns of the stopped path. -/
abbrev pathGood (cd : Cond) (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (Cpr q CH Cpos Cmom Cop : ℝ) (z m : ℂ) (T : ℝ) :
    Set (Unknowns Λ M) :=
  goodUnknowns (walkMatrix cd Λ) z T (OkAt (walkMatrix cd Λ) Cpr q CH Cpos Cmom Cop z m)

/-- A solution with `OkAt` and the point bounds satisfies the conditions and its unknowns are good. -/
lemma base_of_okAt {cd : Cond} {z m : ℂ} {T c C Cpr q CH Cpos Cmom Cop Cq : ℝ} (hη0 : 0 ≤ z.im) (hT1 : T ≤ 1)
    (hTb : 0 < 1 - T + z.im) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) {v : CubeDirection Λ M → ℝ} {g : Λ → ℂ}
    (hok : OkAt (walkMatrix cd Λ) Cpr q CH Cpos Cmom Cop z m t v g)
    (hpb : PointBounds (walkMatrix cd Λ) Cpr q Cq C c z t (input (walkMatrix cd Λ) v) g) :
    (pathSetup cd Λ M z m T c C).Base t (input (walkMatrix cd Λ) v) g
        (shiftedResolvent (input (walkMatrix cd Λ) v) (walkMatrix cd Λ) t z g)
        (traceSolve (walkMatrix cd Λ) t (shiftedResolvent (input (walkMatrix cd Λ) v) (walkMatrix cd Λ) t z g)) ∧
      ((t, v, g, shiftedResolvent (input (walkMatrix cd Λ) v) (walkMatrix cd Λ) t z g,
        traceSolve (walkMatrix cd Λ) t (shiftedResolvent (input (walkMatrix cd Λ) v) (walkMatrix cd Λ) t z g)) :
          Unknowns Λ M) ∈ pathGood cd Λ M Cpr q CH Cpos Cmom Cop z m T := by
  refine ⟨base_of_toStop (pathSetup cd Λ M z m T c C) htT (htT.trans hT1) hη0 hok.1
    (Real.rpow_pos_of_pos (by linarith) _) hok.2.2.2.2.1 hpb.1, ?_⟩
  exact mem_goodUnknowns ⟨ht0, htT⟩ hok

end QD.M6Repeated
