module

public import QD.Defs.M13.RowsEvent

/-!
# The event of §18 at an entry with `η > 0` (§18.1)

`event_facts`: on `M13.RowsEvent`, at an entry `(E', η, U)` with `η > 0`, the upper solutions `gU z` at `s_J` of the initial
estimate (Definition 10.2), with the crude bounds (i), and, from the event of Proposition 11.1 with the comparison time
`s_a = s_J`, for
every `s ∈ [s_J, 1]` and every choice of the branches at `s`: the block change `≤ J^{-1/4}`, the two distances at the repeated
parameter `z`, the invertibility and the tests (`θ = 1`), all with the branch `gU` at `s_J`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal

namespace QD.RowsEvolution

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma mscUp_of_im_pos {z : ℂ} (hz : 0 < z.im) : M13.mscUp z = scStieltjes z := by
  simp [M13.mscUp, hz]

lemma mscLow_of_im_pos {z : ℂ} (hz : 0 < z.im) : M13.mscLow z = scStieltjes (conj z) := by
  simp [M13.mscLow, hz]

/-- **The event at an entry with `η > 0`.** -/
theorem event_facts {p : M9.Params} {κ : M13.RowsConstants} {μ : ℝ} {c : Cond} {j : ℕ} [Nonempty Λ] {n : ℕ}
    {𝒢 : Finpartition Λ} {𝓛 : List (ℝ × ℝ × List ℂ)} {Ta : Finset ℝ≥0} {Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hev : M13.RowsEvent p κ μ c M j Λ n 𝒢 𝓛 Ta Hs) {e : ℝ × ℝ × List ℂ} (he : e ∈ 𝓛) (hη : 0 < e.2.1)
    (hT0 : 0 ≤ timeOf (lengthJ M p.B j)) (hT1 : timeOf (lengthJ M p.B j) ≤ 1)
    (hU : ∀ z ∈ e.2.2, z.im = e.2.1) :
    ∃ gU : ℂ → Λ → ℂ, ∀ z ∈ e.2.2,
      IsUpperSolution (Hs (timeOf (lengthJ M p.B j)).toNNReal) (walkMatrix c Λ) (timeOf (lengthJ M p.B j)) z (gU z) ∧
      CrudeBoundsCore κ.Cpr κ.q₀ (lengthJ M p.B j) (lengthJ M p.B j ^ p.ν₀) (Hs (timeOf (lengthJ M p.B j)).toNNReal)
        (shiftedResolvent (Hs (timeOf (lengthJ M p.B j)).toNNReal) (walkMatrix c Λ) (timeOf (lengthJ M p.B j)) z
          (gU z)) ∧
      ∀ s : ℝ≥0, (timeOf (lengthJ M p.B j)).toNNReal ≤ s → (s : ℝ) ≤ 1 →
      ∀ gs : ℂ → Λ → ℂ, (∀ z ∈ e.2.2, M4.IsStabilityBranch (Hs s) (walkMatrix c Λ) s z (gs z)) →
        (∀ x y, matOpNorm (block (shiftedResolvent (Hs s) (walkMatrix c Λ) s z (gs z) -
          shiftedResolvent (Hs (timeOf (lengthJ M p.B j)).toNNReal) (walkMatrix c Λ) (timeOf (lengthJ M p.B j)) z
            (gU z)) x y) ≤ lengthJ M p.B j ^ (-(1 / 4 : ℝ))) ∧
        distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) s z (conj z) (scStieltjes z) (scStieltjes (conj z)) (gs z)
            (fun x => conj (gs z x))
            (twoRes (shiftedResolvent (Hs s) (walkMatrix c Λ) s z (gs z))
              (shiftedResolvent (Hs s) (walkMatrix c Λ) s z (gs z))ᴴ) ≤
          ENNReal.ofReal (κ.Cdist * μ + κ.Cprop * lengthJ M p.B j ^ (-0.1 : ℝ)) ∧
        distSame (1 - s) e.2.1 (twoRes (shiftedResolvent (Hs s) (walkMatrix c Λ) s z (gs z))
            (shiftedResolvent (Hs s) (walkMatrix c Λ) s z (gs z)))
            (walkKernel (walkMatrix c Λ) s (scStieltjes z) (scStieltjes z)) ≤
          κ.Cdist * (heightLength (1 - timeOf (lengthJ M p.B j)) e.2.1 / heightLength (1 - s) e.2.1) ^ 2 * μ +
            κ.Cprop * lengthJ M p.B j ^ (-0.1 : ℝ) ∧
        IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent (Hs s) (walkMatrix c Λ) s z (gs z))
          (shiftedResolvent (Hs s) (walkMatrix c Λ) s z (gs z)) * cplx (walkMatrix c Λ))) ∧
        M4.ContinuationTests 1 (walkMatrix c Λ) (gU z)
          (shiftedResolvent (Hs (timeOf (lengthJ M p.B j)).toNNReal) (walkMatrix c Λ) (timeOf (lengthJ M p.B j)) z
            (gU z))
          (shiftedResolvent (Hs s) (walkMatrix c Λ) s z (gs z)) n (lengthJ M p.B j) e.2.1 s
          (timeOf (lengthJ M p.B j)) 1 κ.qStar κ.Cd κ.further := by
  have hsJr : ((timeOf (lengthJ M p.B j)).toNNReal : ℝ) = timeOf (lengthJ M p.B j) := Real.coe_toNNReal _ hT0
  obtain ⟨-, hinit, hprop, -, -⟩ := hev e he
  simp only [hη.ne', ↓reduceIte] at hinit
  obtain ⟨-, -, gU, hup, hcrude, -, -, -⟩ := hinit
  have hsF : (M7.finalTime n e.2.1).toNNReal = 1 := by
    simp [M7.finalTime, hη.ne']
  have hsJF : (timeOf (lengthJ M p.B j)).toNNReal ≤ (M7.finalTime n e.2.1).toNNReal := by
    rw [hsF, ← NNReal.coe_le_coe, hsJr, NNReal.coe_one]; exact hT1
  have hP := hprop (timeOf (lengthJ M p.B j)).toNNReal (Finset.mem_insert_self _ _) hsJF
  rw [hsF] at hP
  obtain ⟨-, -, hblock, hrest⟩ := hP
  have hBrJ : ∀ z ∈ e.2.2, M4.IsStabilityBranch (Hs (timeOf (lengthJ M p.B j)).toNNReal) (walkMatrix c Λ)
      ((timeOf (lengthJ M p.B j)).toNNReal : ℝ) z (gU z) := fun z hz => by
    rw [hsJr]; exact Or.inl (hup z hz)
  refine ⟨gU, fun z hz => ⟨hup z hz, hcrude z hz, fun s hs hs1 gs hgs => ?_⟩⟩
  have hzi : 0 < z.im := (hU z hz).symm ▸ hη
  have hs1' : s ≤ 1 := by rw [← NNReal.coe_le_coe, NNReal.coe_one]; exact hs1
  have hb := fun x y =>
    (hblock (timeOf (lengthJ M p.B j)).toNNReal s le_rfl hs hs1' gU gs hBrJ hgs z hz x y).2
  obtain ⟨hdists, hunits, -, -, -, htests, -⟩ := hrest s hs hs1' gU gs gU hBrJ hgs hBrJ
  obtain ⟨hdW, hdS⟩ := hdists z hz z hz
  simp only [hsJr, mscUp_of_im_pos hzi, mscLow_of_im_pos hzi] at hb hdW hdS
  have ht := htests z hz
  simp only [hsJr, NNReal.coe_one] at ht
  exact ⟨hb, hdW, hdS, (hunits z hz).1, ht⟩

end QD.RowsEvolution
