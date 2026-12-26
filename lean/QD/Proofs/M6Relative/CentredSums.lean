module

public import QD.Proofs.M6Relative.CentredZero
public import QD.Lib.M8TailShared

/-!
# Lemma 10.7, Step 5: zero sums of `C°_{τ'}` itself at a horizon

"Both the row and column sums of each noise coefficient and of each separate group drift of `C°_{τ'}` … vanish. This is the
cancellation of Lemma 6.3." The mesh step (Lemma 6.15) also reads the zero sums of the difference of the two
`C°` expressions at every horizon between the time reached and the next mesh point: this is the first clause of
Lemma 6.3's `Good` for `C°_{τ'}` (the value at the base point). At one time `t ≤ s'` with
`(s' - t)(1 - t + η)⁻¹ ≤ 3/4`, on the branch at `z = E + iη`, with the inverse Jacobian and the distance
`(1 - t + |Δ|)‖X⁺_t - K⁺_t‖ ≤ ε ≤ 1/256`, `C°_{1-s'}` of `(Im g, 𝒴_{s'})` has zero row and column sums (`circ_map_zero_sums`;
the invertibility of `1 - (s' - t)X⁺S` it needs is the first clause of `QD.Lib.SliceFacts.slice`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Relative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

open QD.Lib.M8TailShared (norm_specGap_conj)

/-- **Zero sums of `C°_{τ'}` itself** at one time and horizon (the first clause of Lemma 6.3's `Good` for `C°`). -/
lemma circ_map_zero_sums (hCanc : QD.M2Cancellation.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {n : ℕ} (hΛ : IsCubeOfSide Λ n) {cd : Cond}
    (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M) (𝒢 : Finpartition Λ) {z : ℂ}
    (hzre : z.re ∈ Set.Icc a b') (hη0 : 0 ≤ z.im) (hη1 : z.im ≤ 1) {t s' ε : ℝ} (ht : 0 ≤ t) (hts : t ≤ s')
    (hs1 : s' ≤ 1) (hs0 : z.im = 0 → s' < 1) (hδH : (s' - t) * (1 - t + z.im)⁻¹ ≤ 3 / 4)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {g : Λ → ℂ}
    (hbr : if 0 < z.im then IsUpperSolution H (walkMatrix cd Λ) t z g
      else IsPositiveBranch H (walkMatrix cd Λ) t z.re g)
    (hJ : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix cd Λ) t z g)
      (shiftedResolvent H (walkMatrix cd Λ) t z g) * cplx (walkMatrix cd Λ))))
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 256)
    (hdist : (1 - t + ‖specGap z (conj z)‖) * matOpNorm (twoRes (shiftedResolvent H (walkMatrix cd Λ) t z g)
      (shiftedResolvent H (walkMatrix cd Λ) t z g)ᴴ - walkKernel (walkMatrix cd Λ) t
        (if 0 < z.im then scStieltjes z else mscBoundary z.re)
        (conj (if 0 < z.im then scStieltjes z else mscBoundary z.re))) ≤ ε) :
    HasZeroSums (centredCirc (walkMatrix cd Λ) (1 - s') (specGap z (conj z)) (pairStar z)
      (continuation (walkMatrix cd Λ) (s' - t) (twoRes (shiftedResolvent H (walkMatrix cd Λ) t z g)
        (shiftedResolvent H (walkMatrix cd Λ) t z g)ᴴ))
      (transformT (cellAverage 𝒢) (1 - s') (specGap z (conj z)) (pairStar z) (traceGap g fun x => conj (g x)))) := by
  set S := walkMatrix cd Λ with hS
  have hbr' : M4.IsStabilityBranch H S t z g := by
    by_cases h : 0 < z.im
    · simp only [h, ↓reduceIte] at hbr
      exact Or.inl hbr
    · simp only [h, ↓reduceIte] at hbr
      exact Or.inr ⟨le_antisymm (not_lt.1 h) hη0, hbr⟩
  have hpos : 0 < 1 - t + z.im := by
    rcases hη0.lt_or_eq with h | h
    · linarith
    · linarith [hs0 h.symm]
  have h := QD.Lib.SliceFacts.slice hCanc hcs hcs' ha hab hb' hΛ hcd hdeg hM 𝒢 hzre hzre hη0 hη1 ht hts hs1 hs0 hpos
    hδH hH (Complex.eta z).symm (Complex.eta z).symm hbr' hbr' rfl rfl hJ hJ rfl rfl hε hε' hdist
  have hinv := h.1
  have hpos' : 0 < ‖specGap z (conj z)‖ + (1 - s') := by
    rw [norm_specGap_conj hη0]
    rcases hη0.lt_or_eq with h | h
    · linarith
    · linarith [hs0 h.symm]
  have hC := hCanc cstar hcs hcs' a b' ha hab hb' n Λ hΛ cd hcd hdeg M hM 𝒢 z z hzre hzre hη0 hη1 rfl
    t s' H g g ht hts hs1 hH (by
      intro zg hzg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hzg
      rcases hzg with rfl | rfl <;> exact ⟨hbr, hJ⟩)
  dsimp only at hC
  have eL : shiftedResolvent H S t (conj z) (fun x => conj (g x)) = (shiftedResolvent H S t z g)ᴴ :=
    Lib.PairIncrement.sideRes_eq hH S t true z g
  rw [← hS, eL] at hC
  have hG := ((hC hinv hpos').1).1
  have em : (if 0 < z.im then scStieltjes (conj z) else conj (mscBoundary z.re)) =
      conj (if 0 < z.im then scStieltjes z else mscBoundary z.re) := by
    split_ifs
    · exact Lib.Semicircle.scStieltjes_conj z
    · rfl
  simp only [Equiv.apply_symm_apply] at hG
  rw [em] at hG
  exact hG

end QD.M6Relative
