module

public import QD.Lib.SliceFacts
public import QD.Proofs.M6Relative.Start
public import QD.Proofs.M6Relative.RealBoxes

/-!
# Lemma 10.7 at `η = 0`, Step 2: zero sums of the coefficients of `𝒞_{τ'}` (proof of Lemma 10.7)

"Both the row and column sums of each noise coefficient and of each separate group drift of `C°_{τ'}` and `𝒞_{τ'}` vanish. This
is the cancellation of Lemma 6.3." At one time `t ≤ s' < 1` with `(s' - t)(1 - t)⁻¹ ≤ 3/4`, on the positive
branch at `z = E + i0` with the inverse Jacobian and the distance `(1 - t)‖X⁺ - K⁺_t‖ ≤ ε ≤ 1/256`, the last clause of
`QD.Lib.SliceFacts.slice` (the pair `(z, z̄)`, `E₁ = E₂ = E`) gives the zero sums of every noise coefficient and root drift of
`𝒞_{τ'}` (`comparison_zero_sums`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.M6Relative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma pairStar_real (E : ℝ) : pairStar (⟨E, 0⟩ : ℂ) = vStarPair (mscBoundary E) (conj (mscBoundary E)) := by
  simp [pairStar]

/-- **Zero sums of the coefficients of `𝒞_{τ'}`** at one time, at `η = 0`. -/
lemma comparison_zero_sums (hCanc : QD.M2Cancellation.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {n : ℕ} (hΛ : IsCubeOfSide Λ n) {cd : Cond} (hcd : ∀ x j, cstar ≤ cd x j)
    (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M) (𝒢 : Finpartition Λ) {E : ℝ} (hE : E ∈ Set.Icc a b') {t s' ε : ℝ}
    (ht : 0 ≤ t) (hts : t ≤ s') (hs1 : s' < 1) (hδH : (s' - t) * (1 - t)⁻¹ ≤ 3 / 4)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {g : Λ → ℂ}
    (hbr : IsPositiveBranch H (walkMatrix cd Λ) t E g)
    (hJ : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g)
      (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g) * cplx (walkMatrix cd Λ))))
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 256)
    (hdist : (1 - t) * ‖twoRes (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g)
      (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g)ᴴ -
        walkKernel (walkMatrix cd Λ) t (mscBoundary E) (conj (mscBoundary E))‖ ≤ ε) :
    (∀ ι, HasZeroSums (M7.comparisonNoise (walkMatrix cd Λ) (cellAverage 𝒢) 0 (pairStar ⟨E, 0⟩) t s'
      (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g) (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g)ᴴ ι)) ∧
    ∀ r, HasZeroSums (M7.comparisonRootDrift (walkMatrix cd Λ) (cellAverage 𝒢) 0 (pairStar ⟨E, 0⟩) t s'
      (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g) (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g)ᴴ r) := by
  have hbr' : M4.IsStabilityBranch H (walkMatrix cd Λ) t ⟨E, 0⟩ g := Or.inr ⟨rfl, hbr⟩
  have hm : mscBoundary E = if 0 < (0 : ℝ) then scStieltjes ⟨E, 0⟩ else mscBoundary E := by simp
  have hgap : ‖specGap (⟨E, 0⟩ : ℂ) (conj ⟨E, 0⟩)‖ = 0 := by
    rw [QD.Lib.SpecGapConj.specGap_conj]
    simp
  have hdist' : (1 - t + ‖specGap (⟨E, 0⟩ : ℂ) (conj ⟨E, 0⟩)‖) *
      matOpNorm (twoRes (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g)
        (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g)ᴴ -
          walkKernel (walkMatrix cd Λ) t (mscBoundary E) (conj (mscBoundary E))) ≤ ε := by
    rw [hgap, add_zero]
    exact hdist
  have h := QD.Lib.SliceFacts.slice hCanc hcs hcs' ha hab hb' hΛ hcd hdeg hM 𝒢 hE hE le_rfl zero_le_one ht hts hs1.le
    (fun _ => hs1) (by linarith) (by simpa using hδH) hH rfl rfl hbr' hbr' rfl rfl hJ hJ hm hm hε hε' hdist'
  obtain ⟨-, h1, h2⟩ := h.2.2.2.2 rfl rfl
  rw [pairStar_real]
  exact ⟨h1, h2⟩

/-- **Zero sums of `𝒞_{τ'}` itself** at one time and horizon, at `η = 0` (the first clause of Lemma 6.3's `Good` for
the comparison map; read by the mesh step). -/
lemma comparison_map_zero_sums (hCanc : QD.M2Cancellation.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar)
    (hcs' : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {n : ℕ} (hΛ : IsCubeOfSide Λ n) {cd : Cond}
    (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M) (𝒢 : Finpartition Λ) {E : ℝ}
    (hE : E ∈ Set.Icc a b') {t s' ε : ℝ} (ht : 0 ≤ t) (hts : t ≤ s') (hs1 : s' < 1)
    (hδH : (s' - t) * (1 - t)⁻¹ ≤ 3 / 4) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {g : Λ → ℂ}
    (hbr : IsPositiveBranch H (walkMatrix cd Λ) t E g)
    (hJ : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g)
      (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g) * cplx (walkMatrix cd Λ))))
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 256)
    (hdist : (1 - t) * ‖twoRes (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g)
      (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g)ᴴ -
        walkKernel (walkMatrix cd Λ) t (mscBoundary E) (conj (mscBoundary E))‖ ≤ ε) :
    HasZeroSums (comparisonC (transformT (cellAverage 𝒢) (1 - s') 0 (pairStar ⟨E, 0⟩) (traceGap g fun x => conj (g x)))
      (transfer (walkMatrix cd Λ) (1 - s') (continuation (walkMatrix cd Λ) (s' - t)
        (twoRes (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g)
          (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g)ᴴ)))) := by
  set S := walkMatrix cd Λ with hS
  have hbr' : M4.IsStabilityBranch H S t ⟨E, 0⟩ g := Or.inr ⟨rfl, hbr⟩
  have hm : mscBoundary E = if 0 < (0 : ℝ) then scStieltjes ⟨E, 0⟩ else mscBoundary E := by simp
  have hgap : ‖specGap (⟨E, 0⟩ : ℂ) (conj ⟨E, 0⟩)‖ = 0 := by
    rw [QD.Lib.SpecGapConj.specGap_conj]
    simp
  have hdist' : (1 - t + ‖specGap (⟨E, 0⟩ : ℂ) (conj ⟨E, 0⟩)‖) *
      matOpNorm (twoRes (shiftedResolvent H S t ⟨E, 0⟩ g) (shiftedResolvent H S t ⟨E, 0⟩ g)ᴴ -
          walkKernel S t (mscBoundary E) (conj (mscBoundary E))) ≤ ε := by
    rw [hgap, add_zero]
    exact hdist
  have h := QD.Lib.SliceFacts.slice hCanc hcs hcs' ha hab hb' hΛ hcd hdeg hM 𝒢 hE hE le_rfl zero_le_one ht hts hs1.le
    (fun _ => hs1) (by linarith) (by simpa using hδH) hH rfl rfl hbr' hbr' rfl rfl hJ hJ hm hm hε hε' hdist'
  have hinv := h.1
  have hreal := (h.2.2.2.2 rfl rfl).1
  have hpos : 0 < ‖specGap (⟨E, 0⟩ : ℂ) (conj ⟨E, 0⟩)‖ + (1 - s') := by
    rw [hgap]
    linarith
  have hC := hCanc cstar hcs hcs' a b' ha hab hb' n Λ hΛ cd hcd hdeg M hM 𝒢 ⟨E, 0⟩ ⟨E, 0⟩ hE hE le_rfl zero_le_one rfl
    t s' H g g ht hts hs1.le hH (by
      intro zg hzg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hzg
      rcases hzg with rfl | rfl <;> exact ⟨by simpa using hbr, hJ⟩)
  dsimp only at hC
  have eL : shiftedResolvent H S t (conj ⟨E, 0⟩) (fun x => conj (g x)) = (shiftedResolvent H S t ⟨E, 0⟩ g)ᴴ :=
    Lib.PairIncrement.sideRes_eq hH S t true ⟨E, 0⟩ g
  rw [← hS, eL] at hC
  have hG := (hC hinv hpos).2.1 hreal
  have eα : ∀ v : ℂ, alphaTau (1 - s') (specGap (⟨E, 0⟩ : ℂ) (conj ⟨E, 0⟩)) v = 0 := by
    intro v
    rw [alphaTau, QD.Lib.SpecGapConj.specGap_conj]
    simp
  have e0 : specGap (⟨E, 0⟩ : ℂ) (conj ⟨E, 0⟩) = 0 := by
    rw [QD.Lib.SpecGapConj.specGap_conj]
    simp
  have h1 := hG.1
  simp only [eα, zero_smul, sub_zero, Equiv.apply_symm_apply] at h1
  rw [e0] at h1
  convert h1 using 3
  simp [pairStar]

end QD.M6Relative
