module

public import QD.Lib.M6Path
public import QD.Lib.CoeffContinuity
public import QD.Lib.BranchRegularity.Closed
public import QD.Defs.M6.Stopping
public import QD.Lib.BlockRunGood
public import QD.Lib.BlockRunGoodClosed

/-!
# Lemma 10.9: the closed set of good unknowns for one block

Up to the stopping time the proof reads, for the block `(x, y)`, the moment bound of the stopping time, the scalar test bound
and the drift bound of (10.36), and the Schatten-8 bracket bounds of (10.34) (before the end `T_f` of the far
interval) and of (10.35) (after it). With the inverse Jacobian `J` as a further unknown (`(1 - τ X S) J = 1`) these are
continuous functions of the unknowns on the closed set where that equation holds, so the set of unknowns satisfying them is
closed (`isClosed_goodF`). The far and near conditions are written with `T_f ≤ t` and `t ≤ T_f`, which are closed.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M6Moment

open QD.Lib.BlockRun

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The bounds read up to the stopping time, at the time `t` with the resolvent `G`. -/
structure Bounds (D : Setup Λ M) (K : Consts) (x y : Λ) (t : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop where
  mom : M6.blockMoment G x y ≤ K.Cmom * prof D K t x y
  scalar : ∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
    ∑ ι, ‖star ψ ⬝ᵥ (noise D.S t G x y ι *ᵥ ψ')‖ ^ 2 ≤
      K.CB * K.Cop ^ 4 / M * ∑ w : Λ, prof D K t x w * prof D K t w y
  drift : matOpNorm (∑ b : Root Λ, block (rootDrift D.S t G b) x y) ≤
    K.CqB / (M : ℝ) ^ 2 * min (D.len t ^ (3 / 2 : ℝ)) (D.len t ^ 2 * profile K.Cpr K.q (D.len t) x.1 y.1)
  far : K.Tf ≤ t ∨
    ((M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 8 (brL (noise D.S t G x y)) ≤
        K.CB * K.Cmom * D.len t ^ 2 * prof D K t x y ∧
      (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 8 (brR (noise D.S t G x y)) ≤
        K.CB * K.Cmom * D.len t ^ 2 * prof D K t x y)
  near : t ≤ K.Tf ∨
    ((M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 8 (brL (noise D.S t G x y)) ≤ K.CB * K.Cmom ^ (3 / 4 : ℝ) * D.len t ∧
      (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 8 (brR (noise D.S t G x y)) ≤ K.CB * K.Cmom ^ (3 / 4 : ℝ) * D.len t)

/-- The good unknowns of the block `(x, y)`. -/
def goodF (D : Setup Λ M) (K : Consts) (x y : Λ) : Set (Unknowns Λ M) :=
  jacSet D ∩ {u | Bounds D K x y u.1 u.2.2.2.1}

/-- The good unknowns of a block form a closed set. -/
theorem isClosed_goodF (D : Setup Λ M) (K : Consts) (hCpr : 0 < K.Cpr) (hq : 0 < K.q) (hT : 0 < 1 - D.T + D.z.im)
    (x y : Λ) : IsClosed (goodF D K x y) := by
  set A := jacSet D with hAdef
  have e : goodF D K x y = A ∩ {u | M6.blockMoment u.2.2.2.1 x y ≤ K.Cmom * prof D K u.1 x y ∧
      (∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
        ∑ ι, ‖star ψ ⬝ᵥ (noise D.S u.1 u.2.2.2.1 x y ι *ᵥ ψ')‖ ^ 2 ≤
          K.CB * K.Cop ^ 4 / M * ∑ w : Λ, prof D K u.1 x w * prof D K u.1 w y) ∧
      matOpNorm (∑ b : Root Λ, block (rootDrift D.S u.1 u.2.2.2.1 b) x y) ≤
        K.CqB / (M : ℝ) ^ 2 * min (D.len u.1 ^ (3 / 2 : ℝ)) (D.len u.1 ^ 2 * profile K.Cpr K.q (D.len u.1) x.1 y.1) ∧
      (K.Tf ≤ u.1 ∨
        ((M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 8 (brL (noise D.S u.1 u.2.2.2.1 x y)) ≤
            K.CB * K.Cmom * D.len u.1 ^ 2 * prof D K u.1 x y ∧
          (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 8 (brR (noise D.S u.1 u.2.2.2.1 x y)) ≤
            K.CB * K.Cmom * D.len u.1 ^ 2 * prof D K u.1 x y)) ∧
      (u.1 ≤ K.Tf ∨
        ((M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 8 (brL (noise D.S u.1 u.2.2.2.1 x y)) ≤
            K.CB * K.Cmom ^ (3 / 4 : ℝ) * D.len u.1 ∧
          (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 8 (brR (noise D.S u.1 u.2.2.2.1 x y)) ≤
            K.CB * K.Cmom ^ (3 / 4 : ℝ) * D.len u.1))} := by
    ext u
    simp only [goodF, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact and_congr_right fun _ => ⟨fun h => ⟨h.mom, h.scalar, h.drift, h.far, h.near⟩,
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
  rw [e]
  exact isClosed_good_bounds D K hCpr hq hT x y
    (continuous_const.mul (QD.Lib.BranchRegularity.continuous_schattenNorm (by norm_num))) K.Cmom (K.Cmom ^ (3 / 4 : ℝ))

end QD.M6Moment
