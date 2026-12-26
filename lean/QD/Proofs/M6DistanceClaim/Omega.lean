module

public import QD.Proofs.M6DistanceClaim.RealLive
public import QD.Proofs.M6DistanceClaim.Zero

/-!
# `M6DistanceClaim`: one path up to the stopping time

For one path outside the event of Lemma 10.7 with `H_0 = 0`: the path is live up to `s` (`LiveAt`), the comparisons hold
at the doubling times (`RelF`) and `M6ToStopClaim` gives the Ward identities and the bounds for uniqueness (`StopF`). Then
`g_0 = m𝟙`, `G_0 = m Id`, and the chain gives the distance and the relative error at `s` (§10.4).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal NNReal Matrix.Norms.L2Operator

namespace QD.M6DistanceClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The path is live up to `s`: in the range, on the branch, and within the stopping bounds (`Live` of the statements). -/
def LiveAt (S : Matrix Λ Λ ℝ) (Cpr q CH Cpos Cmom Cop b A : ℝ) (n : ℕ) (E η : ℝ) (m : ℂ)
    (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gp : ℝ≥0 → Λ → ℂ) (s : ℝ≥0) : Prop :=
  ∀ u : ℝ≥0, u ≤ s → (u : ℝ) ≤ 1 ∧ (η = 0 → (u : ℝ) < 1) ∧ heightLength (1 - u) η ≤ min ((M : ℝ) ^ b) (A * n) ∧
    (if 0 < η then IsUpperSolution (H u) S u ⟨E, η⟩ (gp u) else IsPositiveBranch (H u) S u E (gp u)) ∧
    M6.StoppingBounds S Cpr q CH Cpos Cmom Cop u η ⟨E, η⟩ m (H u) (gp u)

/-- The comparisons of Lemma 10.7 along the path (outside its exceptional event). -/
def RelF (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Cpr q CH Cpos Cmom Cop b A : ℝ) (n : ℕ) (E η : ℝ) (m : ℂ) (Cq : ℝ)
    (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gp : ℝ≥0 → Λ → ℂ) : Prop :=
  ∀ s : ℝ≥0, LiveAt S Cpr q CH Cpos Cmom Cop b A n E η m H gp s → ∀ sa : ℝ≥0, sa ≤ s →
    (∃ k : ℕ, heightLength (1 - sa) η = heightLength (1 - ((0 : ℝ≥0) : ℝ)) η * 2 ^ k) →
    heightLength (1 - s) η ≤ 2 * heightLength (1 - sa) η →
    IsUnit (1 - ((s - sa : ℝ) : ℂ) • (xPlus S H ⟨E, η⟩ gp sa * cplx S)) ∧
    M7.contErrorOpp S 𝒬 s sa (specGap ⟨E, η⟩ (conj ⟨E, η⟩)) (vStarPair m (conj m)) (vGap gp s) (xPlus S H ⟨E, η⟩ gp s)
        (vGap gp sa) (xPlus S H ⟨E, η⟩ gp sa) ≤ ENNReal.ofReal (Cq * (M : ℝ) ^ (-0.516 : ℝ)) ∧
    (η = 0 →
      IsUnit (1 + ((1 - s : ℝ) : ℂ) • (continuation S (s - sa) (xPlus S H ⟨E, η⟩ gp sa) * (1 - cplx S))) ∧
      relNorm (energyForm S (1 - s) 0)
          (comparisonC (transformT 𝒬 (1 - s) 0 (vStarPair m (conj m)) (vGap gp s)) (transfer S (1 - s) (xPlus S H ⟨E, η⟩ gp s)) -
            comparisonC (transformT 𝒬 (1 - s) 0 (vStarPair m (conj m)) (vGap gp sa))
              (transfer S (1 - s) (continuation S (s - sa) (xPlus S H ⟨E, η⟩ gp sa)))) ≤
        ENNReal.ofReal (Cq * (M : ℝ) ^ (-0.516 : ℝ)))

/-- The facts of `M6ToStopClaim` used here: lower bound on `η + τ S Im g`, `‖G‖`, the Ward identities and the Jacobian.
-/
def StopF (S : Matrix Λ Λ ℝ) (Cpr q CH Cpos Cmom Cop b A : ℝ) (n : ℕ) (E η : ℝ) (m : ℂ) (C c : ℝ) : Prop :=
  ∀ (u : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ), 0 ≤ u → u ≤ 1 → (η = 0 → u < 1) →
    heightLength (1 - u) η ≤ min ((M : ℝ) ^ b) (A * n) → H'.IsHermitian → IsRangeOne H' →
    (if 0 < η then IsUpperSolution H' S u ⟨E, η⟩ g else IsPositiveBranch H' S u E g) →
    M6.StoppingBounds S Cpr q CH Cpos Cmom Cop u η ⟨E, η⟩ m H' g →
    (∀ x, c * heightLength (1 - u) η ^ (-2 : ℝ) ≤ η + (1 - u) * (S *ᵥ fun y => (g y).im) x) ∧
    matOpNorm (shiftedResolvent H' S u ⟨E, η⟩ g) ≤ C * heightLength (1 - u) η ^ 2 ∧
    WardPair S (1 - u) (η : ℂ) (fun x => ((g x).im : ℂ))
      (twoRes (shiftedResolvent H' S u ⟨E, η⟩ g) (shiftedResolvent H' S u ⟨E, η⟩ g)ᴴ) ∧
    IsUnit (1 - ((1 - u : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H' S u ⟨E, η⟩ g) (shiftedResolvent H' S u ⟨E, η⟩ g) * cplx S)) ∧
    matOpNorm (traceSolve S u (shiftedResolvent H' S u ⟨E, η⟩ g)) +
      (1 - u) * matOpNorm (twoRes (shiftedResolvent H' S u ⟨E, η⟩ g) (shiftedResolvent H' S u ⟨E, η⟩ g)ᴴ) ≤ C

lemma liveAt_mono {S : Matrix Λ Λ ℝ} {Cpr q CH Cpos Cmom Cop b A : ℝ} {n : ℕ} {E η : ℝ} {m : ℂ}
    {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gp : ℝ≥0 → Λ → ℂ} {s u : ℝ≥0}
    (h : LiveAt S Cpr q CH Cpos Cmom Cop b A n E η m H gp s) (hu : u ≤ s) :
    LiveAt S Cpr q CH Cpos Cmom Cop b A n E η m H gp u :=
  fun w hw => h w (hw.trans hu)

/-- The data at zero: `g_0 = m𝟙` and `G_0 = m Id`. -/
lemma omega_start (hM : 0 < M) {S : Matrix Λ Λ ℝ} (hSnorm : ‖cplx S‖ ≤ 1) (hS0 : ∀ x y, 0 ≤ S x y)
    (hS1 : ∀ x, ∑ y, S x y = 1) {Cpr q CH Cpos Cmom Cop b A : ℝ} {n : ℕ} {E η : ℝ} {m : ℂ} {CT cT θ : ℝ}
    (hη0 : 0 ≤ η) (hm : ‖m‖ ≤ 1) (hcT : 0 < cT) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hsmall : CT * ((1 - 0) ^ 2 * CT * (2 / cT) * (2 * θ)) < 1) (hθ : (M : ℝ) ^ (-0.49 : ℝ) ≤ θ)
    (hstop : StopF (M := M) S Cpr q CH Cpos Cmom Cop b A n E η m CT cT)
    (hstart : (if 0 < η then IsUpperSolution (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 ⟨E, η⟩ (fun _ => m)
        else IsPositiveBranch (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 E (fun _ => m)) ∧
      shiftedResolvent (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 ⟨E, η⟩ (fun _ => m) =
        m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ∧
      M6.StoppingBounds S Cpr q CH Cpos Cmom Cop 0 η ⟨E, η⟩ m (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (fun _ => m))
    (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gp : ℝ≥0 → Λ → ℂ) (hH0 : H 0 = 0) {s : ℝ≥0}
    (hL : LiveAt S Cpr q CH Cpos Cmom Cop b A n E η m H gp s) :
    gp 0 = (fun _ => m) ∧ shiftedResolvent (H 0) S ((0 : ℝ≥0) : ℝ) ⟨E, η⟩ (gp 0) = m • 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hL 0 zero_le
  rw [NNReal.coe_zero] at h1 h2 h3
  rw [hH0, NNReal.coe_zero] at h4 h5
  have hz := hstop 0 0 (gp 0) le_rfl h1 h2 h3 Matrix.isHermitian_zero (fun _ _ _ _ => by ext; simp [block]) h4 h5
  have hc := hstop 0 0 (fun _ => m) le_rfl h1 h2 h3 Matrix.isHermitian_zero (fun _ _ _ _ => by ext; simp [block])
    hstart.1 hstart.2.2
  have hg : (fun _ => m) = gp 0 := start_unique hM S hSnorm hS0 hS1 hcT hη0 hθ0 hθ1 hsmall hm
    (QD.Lib.BranchSolves.solves_of_branch hη0 hstart.1) (QD.Lib.BranchSolves.solves_of_branch hη0 h4) hc.1 hz.1 hc.2.1 hc.2.2.2.1 hc.2.2.2.2
    (fun _ => by rw [sub_self, norm_zero]; exact hθ0)
    (fun x => (h5.2.2.2.1 x).trans hθ)
  refine ⟨hg.symm, ?_⟩
  rw [hH0, NNReal.coe_zero, ← hg]
  exact hstart.2.1

end QD.M6DistanceClaim
