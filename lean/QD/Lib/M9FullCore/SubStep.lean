module

public import QD.Lib.M9FullCore.Shift
public import QD.Lib.M9FullCore.Old
public import QD.Lib.M9FullCore.SubChange

/-!
# Lemma 14.20: Step 1 on a subcube, from `E` to `z₀ = E + iJ^{-10}`

"Use Lemma 14.19 on the subcubes to pass to `E + iJ^{-10}`". On one subcube, with
the hypotheses of Lemma 14.19 at `z₀ = E` (from `change_hyps_sub`), its conclusion (for `Cpar ≥ 1`) and the conclusion of
Proposition 12.1 from `E` to `z₀` (`par_single`, here `ParStep`), there is an upper solution `g'` at `z₀` with
* the block profile, the imaginary floor and the tails of Lemma 14.19, and its displacement estimates;
* `‖g' - g‖_∞ ≤ J^{-7}`, `‖G' - G‖ ≤ J^{-5}`;
* both two-resolvent errors against the kernels at `msc(z₀)` within `‖X - K(E)‖ + J^{-5} + 32κτ⁻²` (`kernel_shift_le`);
* the cell root mean squares against `msc(z₀)` within `J^{-7} + κ` of those at `E` (`rmsDeviation_le_of_near`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The conclusion of Proposition 12.1 for one parameter (`par_single`) from `z` to `z'`. -/
def ParStep (J : ℝ) (c : Cond) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z z' : ℂ) (g : Λ → ℂ) : Prop :=
  (∃ g' : Λ → ℂ, M4.IsStabilityBranch H (walkMatrix c Λ) (timeOf J) z' g') ∧
  ∀ g' : Λ → ℂ, M4.IsStabilityBranch H (walkMatrix c Λ) (timeOf J) z' g' →
    (∀ x x' y, ‖g' x - g x‖ + matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z' g' -
      shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g) x' y) ≤ J ^ (-7 : ℝ)) ∧
    matOpNorm (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z' g' -
      shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g) ≤ J ^ (-5 : ℝ) ∧
    matOpNorm (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z' g')
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z' g')ᴴ -
      twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)ᴴ) ≤ J ^ (-5 : ℝ) ∧
    matOpNorm (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z' g')
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z' g') -
      twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)) ≤ J ^ (-5 : ℝ)

/-- `par_single` in the form `ParStep`. -/
theorem parStep_of (hPar : QD.Paramchange.Stmt) : ∃ h₀ : ℝ, ∀ J : ℝ, h₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ], IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (M : ℕ), 0 < M → ∀ (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H.IsHermitian →
    ∀ (z z' : ℂ) (g : Λ → ℂ), 0 ≤ z.im → z.im ≤ J ^ (-10 : ℝ) → 0 ≤ z'.im → z'.im ≤ J ^ (-10 : ℝ) →
      ‖z' - z‖ ≤ J ^ (-10 : ℝ) → M4.IsStabilityBranch H (walkMatrix c Λ) (timeOf J) z g → ParOld J c H z g →
      ParStep J c H z z' g := by
  obtain ⟨h₀, hh⟩ := par_single hPar
  exact ⟨h₀, fun J hJ cstar hc0 hc1 n Λ _ hΛ c hc hdeg M hM H hH z z' g h1 h2 h3 h4 h5 h6 h7 =>
    hh J hJ cstar hc0 hc1 n Λ hΛ c hc hdeg M hM H hH z z' g h1 h2 h3 h4 h5 h6 h7⟩

/-- The norm of `z₀ - E` for `z₀ = E + ηi`. -/
lemma norm_upper_sub (E η : ℝ) (hη : 0 ≤ η) : ‖(E : ℂ) + ((η : ℝ) : ℂ) * Complex.I - (E : ℂ)‖ = η := by
  rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hη]

/-- A branch at a parameter in the upper half-plane is the upper solution. (Moved from
`QD.M8PersistClaim` (`TestsSetup.lean`), unchanged.) -/
lemma upper_of_branch {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} {g : Λ → ℂ}
    (hz : 0 < z.im) (h : M4.IsStabilityBranch H S s z g) : IsUpperSolution H S s z g :=
  h.resolve_right fun h' => hz.ne' h'.1

/-- **Step 1 on one subcube**: from the hypotheses and conclusion of Lemma 14.19 at `z₀ = E` and Proposition 12.1 from `E` to
`z₀ = E + iJ^{-10}`, the upper solution at `z₀` and its bounds. -/
theorem sub_step [Nonempty Λ] {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {J A E Cpar C₂ δ r₂ tl Cpr qMid γ₁ : ℝ} (hJ : 1 < J)
    (hE : |E| ≤ A) (hA : A < 2) (hκ : J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64)) ≤ 1 / 2) (hCpar : 1 ≤ Cpar)
    {g : Λ → ℂ} {𝒢 : Finpartition Λ}
    (hchg : ∀ (z : ℂ) (g' : Λ → ℂ), (0 ≤ z.im ∧ ‖z - E‖ ≤ Cpar * J ^ (-10 : ℝ) ∧ (z.im = 0 → z = E)) →
      M4.IsStabilityBranch H (walkMatrix c Λ) (timeOf J) z g' →
      (∀ x y : Λ, matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g') x y) ≤
        C₂ * J ^ γ₁ * profile Cpr qMid J x.1 y.1) ∧
      (∀ x : Λ, Matrix.PosSemidef (matImPart (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g') x x) -
        (((C₂⁻¹ * J ^ (-γ₁)) : ℝ) : ℂ) • 1)) ∧
      BlockTailsAtMost r₂ tl (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g') ∧
      ∀ k, |displacementError (tauOf J) z.im k
          (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g')
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g')ᴴ)
          (walkKernel (walkMatrix c Λ) (timeOf J) (if z.im = 0 then mscBoundary z.re else scStieltjes z)
            (conj (if z.im = 0 then mscBoundary z.re else scStieltjes z))) -
        displacementError (tauOf J) (E : ℂ).im k
          (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ)
          (walkKernel (walkMatrix c Λ) (timeOf J)
            (if (E : ℂ).im = 0 then mscBoundary (E : ℂ).re else scStieltjes (E : ℂ))
            (conj (if (E : ℂ).im = 0 then mscBoundary (E : ℂ).re else scStieltjes (E : ℂ))))| ≤ δ)
    (hpar : ParStep J c H (E : ℂ) ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) g) :
    let S := walkMatrix c Λ
    let z₀ := (E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I
    let G := shiftedResolvent H S (timeOf J) (E : ℂ) g
    let m₀ := scStieltjes z₀
    let κ := J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))
    ∃ g' : Λ → ℂ, IsUpperSolution H S (timeOf J) z₀ g' ∧
      let G' := shiftedResolvent H S (timeOf J) z₀ g'
      (∀ x y : Λ, matOpNorm (block G' x y) ≤ C₂ * J ^ γ₁ * profile Cpr qMid J x.1 y.1) ∧
      (∀ x : Λ, Matrix.PosSemidef (matImPart (block G' x x) - (((C₂⁻¹ * J ^ (-γ₁)) : ℝ) : ℂ) • 1)) ∧
      BlockTailsAtMost r₂ tl G' ∧
      (∀ k, displacementError (tauOf J) (J ^ (-10 : ℝ)) k (twoRes G' G'ᴴ) (walkKernel S (timeOf J) m₀ (conj m₀)) ≤
        displacementError (tauOf J) 0 k (twoRes G Gᴴ) (walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E))) +
          δ) ∧
      (∀ x : Λ, ‖g' x - g x‖ ≤ J ^ (-7 : ℝ)) ∧
      matOpNorm (G' - G) ≤ J ^ (-5 : ℝ) ∧
      matOpNorm (twoRes G' G'ᴴ - walkKernel S (timeOf J) m₀ (conj m₀)) ≤
        matOpNorm (twoRes G Gᴴ - walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E))) + J ^ (-5 : ℝ) +
          32 * κ * (tauOf J)⁻¹ ^ 2 ∧
      matOpNorm (twoRes G' G' - walkKernel S (timeOf J) m₀ m₀) ≤
        matOpNorm (twoRes G G - walkKernel S (timeOf J) (mscBoundary E) (mscBoundary E)) + J ^ (-5 : ℝ) +
          32 * κ * (tauOf J)⁻¹ ^ 2 ∧
      ∀ Q ∈ 𝒢.parts, rmsDeviation Q g' m₀ ≤ rmsDeviation Q g (mscBoundary E) + (J ^ (-7 : ℝ) + κ) := by
  intro S z₀ G m₀ κ
  have hJ0 : 0 < J := by linarith
  have hη : 0 < J ^ (-10 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hη1 : J ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ.le (by norm_num)
  have hz₀ : z₀ = ⟨E, J ^ (-10 : ℝ)⟩ := upper_eq E _
  have hz₀im : z₀.im = J ^ (-10 : ℝ) := by rw [hz₀]
  obtain ⟨⟨g', hg'⟩, hall⟩ := hpar
  obtain ⟨h7, h5, hXp, hXpp⟩ := hall g' hg'
  have hnear : 0 ≤ z₀.im ∧ ‖z₀ - E‖ ≤ Cpar * J ^ (-10 : ℝ) ∧ (z₀.im = 0 → z₀ = E) := by
    refine ⟨hz₀im ▸ hη.le, ?_, fun h => absurd h (hz₀im ▸ hη.ne')⟩
    rw [norm_upper_sub E _ hη.le]
    nlinarith
  obtain ⟨hblk, him, htl, hdisp⟩ := hchg z₀ g' hnear hg'
  have hmz : (if z₀.im = 0 then mscBoundary z₀.re else scStieltjes z₀) = m₀ := by
    rw [ite_eq_right_iff.2 (fun h => absurd h (hz₀im ▸ hη.ne'))]
  have hmE := mOf_real E
  rw [hmz, hmE, hz₀im, Complex.ofReal_im] at hdisp
  have hτ0 : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hτ1 : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ.le (by norm_num)
  have hs0 : 0 ≤ timeOf J := by simp only [timeOf]; linarith
  have hs1 : timeOf J < 1 := by simp only [timeOf]; linarith
  have h1s : (1 - timeOf J)⁻¹ = (tauOf J)⁻¹ := by rw [one_sub_timeOf]
  obtain ⟨hK1, hK2⟩ := kernel_shift_le (QD.Lib.Moment.norm_cplx_walkMatrix_le (Λ := Λ) hc hdeg) hs0 hs1 hE hA hη hη1 hκ
  rw [h1s, ← hz₀] at hK1 hK2
  have hg7 : ∀ x : Λ, ‖g' x - g x‖ ≤ J ^ (-7 : ℝ) := fun x => by
    have := h7 x x x
    have h0 : 0 ≤ matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z₀ g' -
        shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x x) := norm_nonneg _
    linarith
  have tri3 : ∀ X' X K' K : Matrix Λ Λ ℂ, matOpNorm (X' - K') ≤ matOpNorm (X - K) + matOpNorm (X' - X) + ‖K' - K‖ := by
    intro X' X K' K
    have e : X' - K' = (X - K) + (X' - X) - (K' - K) := by abel
    rw [e, QD.Lib.Moment.matOpNorm_eq_norm, QD.Lib.Moment.matOpNorm_eq_norm,
      QD.Lib.Moment.matOpNorm_eq_norm]
    linarith [norm_sub_le (X - K + (X' - X)) (K' - K), norm_add_le (X - K) (X' - X)]
  have hm0E : ‖mscBoundary E - m₀‖ ≤ κ := by
    rw [norm_sub_rev]
    change ‖scStieltjes z₀ - mscBoundary E‖ ≤ κ
    rw [hz₀]
    exact norm_scStieltjes_sub_msc_le hE hA hη hη1
  refine ⟨g', upper_of_branch (hz₀im ▸ hη) hg', hblk, him, htl, fun k => ?_, hg7, h5, ?_, ?_, ?_⟩
  · have := hdisp k
    rw [abs_le] at this
    linarith [this.2]
  · refine (tri3 _ (twoRes G Gᴴ) _ (walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E)))).trans ?_
    linarith [hXp, hK1]
  · refine (tri3 _ (twoRes G G) _ (walkKernel S (timeOf J) (mscBoundary E) (mscBoundary E))).trans ?_
    linarith [hXpp, hK2]
  · intro Q hQ
    refine (rmsDeviation_le_of_near Q (m := mscBoundary E) (Real.rpow_nonneg hJ0.le _) hg7).trans ?_
    linarith [hm0E]

end QD.Lib.M9FullCore
