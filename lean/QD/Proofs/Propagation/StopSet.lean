module

public import QD.Proofs.Propagation.RealClosed
public import QD.Proofs.Propagation.StopConds

/-!
# Proposition 11.1: the closed set of the common stop, assembled

Source: (the common stop `σ`, "the first contact with one of the following bounds"). The conditions
on a state `(t, H_t, H_{s_J})` with branches `g` at `t` and `g₀` at `s_J`, besides those of `QD.Propagation.CoreAt` (the branch
and the bounds of Definition 8.9 at `R`, `ε₂`): the basic bounds Definition 8.6 at `(J, R)` and at `(J, R')` (`R' = J^{10⁻¹⁶}`),
the off-diagonal bound (8.4) and the moment condition (8.10), the distances to the reference (opposite and
equal signs) at most `ε_d`, at a real parameter the two inverses, the relative error and the two cell root mean squares at most
`ε_d`, the path norms (11.7), the block change `J^{-1/4}` from `s_J`, and the displacement errors at most one. The tests
are not among them (the boxes change at the doubling times): they are controlled by the exit of Proposition 8.11.
The set is closed (`isClosed_stopSet`).
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix ComplexConjugate

namespace QD.Propagation

open QD.Lib.BranchRegularity

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)}

/-- The further conditions of the common stop at `(t, H, H₀)` with branches `g`, `g₀`. -/
def stopQ (c : Cond) (U : List ℂ) (η : ℝ) (n : ℕ) (J R R' εd sJ : ℝ) (𝒢 : Finpartition Λ) (t : ℝ)
    (H H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g g₀ : ℂ → Λ → ℂ) : Prop :=
  (∀ z ∈ U, M4.BasicBounds n J R (heightLength (1 - t) η) (shiftedResolvent H₀ (walkMatrix c Λ) sJ z (g₀ z))
    (shiftedResolvent H (walkMatrix c Λ) t z (g z))) ∧
  (∀ z ∈ U, M4.BasicBounds n J R' (heightLength (1 - t) η) (shiftedResolvent H₀ (walkMatrix c Λ) sJ z (g₀ z))
    (shiftedResolvent H (walkMatrix c Λ) t z (g z))) ∧
  M4.OffDiagonalBound R H ∧
  (∀ z ∈ U, M4.MomentHyp (walkMatrix c Λ) t η (mscOf z) (shiftedResolvent H (walkMatrix c Λ) t z (g z))) ∧
  (∀ z₁ ∈ U, ∀ z₂ ∈ U,
    distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) t z₁ (conj z₂) (mscOf z₁) (mscLowOf z₂) (g z₁) (fun x => conj (g z₂ x))
      (twoRes (shiftedResolvent H (walkMatrix c Λ) t z₁ (g z₁))
        (shiftedResolvent H (walkMatrix c Λ) t z₂ (g z₂))ᴴ) ≤ ENNReal.ofReal εd) ∧
  (∀ z₁ ∈ U, ∀ z₂ ∈ U,
    distSame (1 - t) η (twoRes (shiftedResolvent H (walkMatrix c Λ) t z₁ (g z₁))
        (shiftedResolvent H (walkMatrix c Λ) t z₂ (g z₂)))
      (walkKernel (walkMatrix c Λ) t (mscOf z₁) (mscOf z₂)) ≤ εd) ∧
  (η = 0 → ∀ z ∈ U, RealConds (walkMatrix c Λ) (cellAverage 𝒢) εd εd t H g z) ∧
  (η = 0 → ∀ z ∈ U, ∀ Q ∈ 𝒢.parts,
    √(boxMean Q (fun x => ‖(g z x).im - (mscBoundary z.re).im‖ ^ 2)) ≤ εd ∧ rmsDeviation Q (g z) (mscBoundary z.re) ≤ εd) ∧
  M7.PathNormBound R H ∧
  (∀ z ∈ U, M7.BlockChangeBound (J ^ (-(1 / 4 : ℝ))) (shiftedResolvent H₀ (walkMatrix c Λ) sJ z (g₀ z))
    (shiftedResolvent H (walkMatrix c Λ) t z (g z))) ∧
  (∀ z ∈ U, ∀ i : Fin 3,
    displacementError (1 - t) η i (twoRes (shiftedResolvent H (walkMatrix c Λ) t z (g z))
      (shiftedResolvent H (walkMatrix c Λ) t z (g z))ᴴ) (walkKernel (walkMatrix c Λ) t (mscOf z) (mscLowOf z)) ≤ 1)

/-- A condition that passes to limits when a fixed proposition holds, as an implication from it. -/
lemma LimitClosed.imp {c : Cond} {U : List ℂ} {η : ℝ} {n : ℕ} {R ε₂ sJ sF : ℝ} {p : Prop}
    {Q : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (ℂ → Λ → ℂ) → (ℂ → Λ → ℂ) → Prop}
    (h : p → LimitClosed c U η n R ε₂ sJ sF Q) :
    LimitClosed (M := M) (Λ := Λ) c U η n R ε₂ sJ sF fun t H H₀ g g₀ => p → Q t H H₀ g g₀ :=
  fun tk t Hk H₀k H H₀ gk g₀k g g₀ ht hH hH₀ h1 h2 hconv hk hc hc₀ hcl hcl₀ hQ hp =>
    h hp tk t Hk H₀k H H₀ gk g₀k g g₀ ht hH hH₀ h1 h2 hconv hk hc hc₀ hcl hcl₀ fun k => hQ k hp

/-- The set of the common stop. -/
def stopSet (c : Cond) (U : List ℂ) (η : ℝ) (n : ℕ) (J R R' ε₂ εd sJ sF : ℝ) (𝒢 : Finpartition Λ) :
    Set (State (Λ × Fin M)) :=
  region (walkMatrix c Λ) U η n R ε₂ sJ sF (stopQ c U η n J R R' εd sJ 𝒢)

/-- **The set of the common stop is closed.** -/
theorem isClosed_stopSet {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {U : List ℂ} {η δ ε₂ εd J R R' sJ sF : ℝ} {n : ℕ} (𝒢 : Finpartition Λ) (hR : 0 < R) (hη : 0 ≤ η) (hδ : 0 < δ)
    (hε : 2 * ε₂ < δ)
    (hU : ∀ z ∈ U, z.im = η ∧ z.re ^ 2 ≤ 4 ∧ 1 / 2 + δ ≤ ‖(mscBoundary z.re * mscBoundary z.re)⁻¹ - 1 / 2‖)
    (hU' : ∀ z ∈ U, z.re ^ 2 < 4 ∧ 8 * εd ≤ (mscBoundary z.re).im) (hU1 : η = 0 → ∀ z₁ ∈ U, ∀ z₂ ∈ U, z₁ = z₂)
    (hεd : 0 ≤ εd) (hεd1 : εd ≤ 1 / 256) (hsJ : 0 ≤ sJ) (hsF : sF ≤ 1) (hsF1 : η = 0 → sF < 1) :
    IsClosed (stopSet (M := M) c U η n J R R' ε₂ εd sJ sF 𝒢) := by
  have hU2 : ∀ z ∈ U, z.im = η ∧ z.re ^ 2 < 4 := fun z hz => ⟨(hU z hz).1, (hU' z hz).1⟩
  have hU3 : η = 0 → ∀ z ∈ U, z.im = 0 ∧ z.re ^ 2 < 4 ∧ 8 * εd ≤ (mscBoundary z.re).im := fun h0 z hz =>
    ⟨(hU z hz).1.trans h0, hU' z hz⟩
  refine isClosed_region hc hdeg hM hR hη hδ hε hU hsJ hsF hsF1 ?_
  exact (limitClosed_basic hη hsF hsF1).and ((limitClosed_basic hη hsF hsF1).and (limitClosed_offDiagonal.and
    ((limitClosed_moment hc hdeg hη hδ hU hsJ hsF hsF1).and
    ((limitClosed_distOpp hc hdeg (cellAverage 𝒢) _ hη hU2 hU1 hsJ hsF hsF1).and
    ((limitClosed_distSame hc hdeg hη hδ hU hU1 hsJ hsF hsF1).and
    ((limitClosed_real hc hdeg (cellAverage 𝒢) hεd hεd1 hU3 hsJ hsF1).and
    ((LimitClosed.imp fun _ => limitClosed_cells 𝒢 εd).and (limitClosed_pathNorm.and (limitClosed_blockChange.and
    (limitClosed_displacement hc hdeg hη hU2 hsJ hsF hsF1))))))))))

end QD.Propagation
