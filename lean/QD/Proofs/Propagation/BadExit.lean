module

public import QD.Proofs.Propagation.BadRight
public import QD.Proofs.Propagation.Tests
public import QD.Proofs.Propagation.Exit
public import QD.Proofs.Propagation.Workaround
public import QD.Lib.BranchRegularity.OkRight

/-!
# Proposition 11.1, Step 3: the common stop is not after the exit of Proposition 8.11

proof of Proposition 11.1 ("The common stop `σ` is no later than the exit time of Definition 8.10 for either upper
parameter, since the bounds of Definition 8.6 and Definition 8.9 hold up to `σ`. In particular (8.10) is imposed there
from the outset"). Along a continuous input whose state stays in the set of the stop on `[s_J, σ]`, the predicate `ok` of the
exit of Proposition 8.11 (`QD.Lib.BranchRegularity.okAt`, for the continuation, with the canonical branches) holds at every
time
before `σ` at which the tests hold (`okAt_of_mem`). If the tests hold with the factor `3/4` up to the exit (the conclusion of
Proposition 8.11 off its event), they hold with the factor one just after each such time (`eventually_continuationTests`,
with the
right-continuity of the resolvent), and the exit is not before `σ` (`le_exitTime_of_step`).
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix NNReal

namespace QD.Propagation

open QD.Lib.BranchRegularity

variable {B : Base} {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF : ℝ≥0} {R R' ε₂ εd : ℝ} {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- The basic bounds at `R` at a state of the set of the stop, for the canonical branches. -/
lemma basic_of_mem (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {u : ℝ≥0} (hu : u ≤ sF)
    (hx : pathState sJ u H ∈ stopSet (M := M) c U η n J R R' ε₂ εd sJ sF 𝒢) {z : ℂ} (hz : z ∈ U) :
    M4.BasicBounds n J R (heightLength (1 - u) η) (resOf (walkMatrix c Λ) (H sJ) sJ z)
      (resOf (walkMatrix c Λ) (H u) u z) := by
  obtain ⟨-, -, g, g₀, hg, hg₀, -, -, hQ⟩ := mem_stopSet_branchOf hy hst hM hu hx
  have h := hQ.1 z hz
  rw [hg z hz, hg₀ z hz] at h
  exact h

/-- **The predicate `ok` of the exit** at a time of the set of the stop at which the tests hold. -/
lemma okAt_of_mem (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {u : ℝ≥0} (hu : u ≤ sF)
    (hx : pathState sJ u H ∈ stopSet (M := M) c U η n J R R' ε₂ εd sJ sF 𝒢) {z : ℂ} (hz : z ∈ U) {qpol qStar : ℕ}
    {Cd : ℝ} {further : List (ℕ × ℝ)} {qmax : ℝ≥0 → ℕ}
    (htest : M4.ContinuationTests 1 (walkMatrix c Λ) (branchOf (walkMatrix c Λ) (H sJ) sJ z)
      (resOf (walkMatrix c Λ) (H sJ) sJ z) (resOf (walkMatrix c Λ) (H u) u z) n J η u sJ sF qStar Cd further) :
    okAt true n J R ε₂ η (mscOf z) z (walkMatrix c Λ) J sJ sF qpol qStar Cd further qmax
      (branchOf (walkMatrix c Λ) (H sJ) sJ z) (resOf (walkMatrix c Λ) (H sJ) sJ z) H
      (fun u => branchOf (walkMatrix c Λ) (H u) u z) (u : ℝ) := by
  obtain ⟨-, -, g, g₀, hg, -, -, -, hQ⟩ := mem_stopSet_branchOf hy hst hM hu hx
  have hcore := core_branchOf hy hst hM hu hx hz
  have hmom := hQ.2.2.2.1 z hz
  rw [hg z hz] at hmom
  simp only [okAt, Real.toNNReal_coe]
  exact ⟨hcore.1, basic_of_mem hy hst hM hu hx hz, fun _ => hQ.2.2.1, hcore.2, fun _ => hmom,
    fun h => absurd h (by decide), htest⟩

/-- **The common stop is not after the exit of Proposition 8.11.** -/
theorem le_exitTime_of_mem (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {δ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hε : 2 * ε₂ < δ)
    (hU : ∀ z ∈ U, z.re ^ 2 ≤ 4 ∧ 1 / 2 + δ ≤ ‖(mscBoundary z.re * mscBoundary z.re)⁻¹ - 1 / 2‖)
    (hHc : Continuous H) {σ : ℝ≥0} (hJσ : sJ ≤ σ) (hσF : σ ≤ sF)
    (hF : ∀ u, sJ ≤ u → u ≤ σ → pathState sJ u H ∈ stopSet (M := M) c U η n J R R' ε₂ εd sJ sF 𝒢)
    {z : ℂ} (hz : z ∈ U) {qpol qStar : ℕ} {Cd : ℝ} (hCd : 0 < Cd) {further : List (ℕ × ℝ)}
    (hfur : ∀ F ∈ further, 0 < F.2) {qmax : ℝ≥0 → ℕ}
    (hT : ∀ u : ℝ≥0, sJ ≤ u → (u : ℝ) ≤ M4.exitTime sJ sF (okAt true n J R ε₂ η (mscOf z) z (walkMatrix c Λ) J sJ sF
        qpol qStar Cd further qmax (branchOf (walkMatrix c Λ) (H sJ) sJ z) (resOf (walkMatrix c Λ) (H sJ) sJ z) H
        (fun u => branchOf (walkMatrix c Λ) (H u) u z)) →
      M4.ContinuationTests (3 / 4) (walkMatrix c Λ) (branchOf (walkMatrix c Λ) (H sJ) sJ z)
        (resOf (walkMatrix c Λ) (H sJ) sJ z) (resOf (walkMatrix c Λ) (H u) u z) n J η u sJ sF qStar Cd further) :
    (σ : ℝ) ≤ M4.exitTime sJ sF (okAt true n J R ε₂ η (mscOf z) z (walkMatrix c Λ) J sJ sF qpol qStar Cd further qmax
      (branchOf (walkMatrix c Λ) (H sJ) sJ z) (resOf (walkMatrix c Λ) (H sJ) sJ z) H
      (fun u => branchOf (walkMatrix c Λ) (H u) u z)) := by
  have hJ0 : 0 < J := by linarith [hst.two_le]
  refine le_exitTime_of_step (NNReal.coe_le_coe.2 (hJσ.trans hσF)) (NNReal.coe_le_coe.2 hσF) fun t ht1 ht2 ht3 => ?_
  have ht0 : 0 ≤ t := (NNReal.coe_nonneg sJ).trans ht1
  set u := t.toNNReal with hu
  have hut : (u : ℝ) = t := Real.coe_toNNReal t ht0
  have hJu : sJ ≤ u := by rw [← NNReal.coe_le_coe, hut]; exact ht1
  have huσ : u < σ := by rw [← NNReal.coe_lt_coe, hut]; exact ht2
  have huF : u ≤ sF := huσ.le.trans hσF
  have hx := hF u hJu huσ.le
  have hb := basic_of_mem hy hst hM huF hx hz
  have h34 := hT u hJu (by rw [hut]; exact ht3)
  have h1 := continuationTests_mono_theta (θ' := 1) (by norm_num) (by norm_num)
    (testU_nonneg_of_basicBounds hR hb) h34
  refine ⟨by rw [← hut]; exact okAt_of_mem hy hst hM huF hx hz h1, ?_⟩
  have hG := tendsto_res_right hy hst hM hR hδ hε hU hHc hσF hJu huσ hF hz
  rw [hut] at hG h34
  have htF : t ≤ (sF : ℝ) := hut ▸ NNReal.coe_le_coe.2 huF
  have hev := eventually_continuationTests (θ := 3 / 4) (by norm_num) hJ0 hCd hfur
    (fun x₀ ψ hψ => testU_pos_of_basicBounds hR hb x₀ hψ) (sIn := (sJ : ℝ)) (sFin := (sF : ℝ)) ht1
    (hst.pos_of_le htF) hG h34
  filter_upwards [hev, Ioo_mem_nhdsGT ht2] with s hs hsσ
  have hs0 : 0 ≤ s := ht0.trans hsσ.1.le
  have hvs : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs0
  have hJv : sJ ≤ s.toNNReal := by rw [← NNReal.coe_le_coe, hvs]; exact ht1.trans hsσ.1.le
  have hvσ : s.toNNReal ≤ σ := by rw [← NNReal.coe_le_coe, hvs]; exact hsσ.2.le
  have h := okAt_of_mem (qpol := qpol) (qmax := qmax) hy hst hM (hvσ.trans hσF) (hF _ hJv hvσ) hz
    (by rw [hvs]; exact hs)
  rwa [hvs] at h

end QD.Propagation
