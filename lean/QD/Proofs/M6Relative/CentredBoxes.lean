module

public import QD.Lib.TransformLine
public import QD.Lib.ItoTools
public import QD.Lib.Lattice
public import QD.Proofs.M6Relative.CentredState

/-!
# Lemma 10.7, Step 2: the box increments of `C°_{τ'}` and their zero sums (proof of Lemma 10.7)

"Both the row and column sums of each noise coefficient and of each separate group drift of `C°_{τ'}` … vanish. This is the
cancellation of Lemma 6.3." (at each live time: `QD.Lib.SliceFacts.slice`, a hypothesis `hzero` here.)

"For each box `Λ'` let `Y_{Λ'}` be the increment obtained by integrating only the coefficients assigned to that box"
(`circ_boxes` in `CentredCirc.lean`, by `boxes_of_decomp`): here the zero sums of sums, time integrals and Itô integrals, and
the coefficients of `C°_{τ'}` along the path (`circAt`, `noiseAt`, `rootDriftAt`, `boxDrift`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal

namespace QD.M6Relative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `v_* = (m - m̄)/(2i)` for the opposite-sign pair `(z, z̄)` (`m = msc(z)`, or `msc(E + i0)` at `η = 0`). -/
noncomputable def pairStar (z : ℂ) : ℂ :=
  vStarPair (if 0 < z.im then scStieltjes z else mscBoundary z.re)
    (conj (if 0 < z.im then scStieltjes z else mscBoundary z.re))

/-! ### Zero sums of sums, time integrals and Itô integrals -/

lemma hasZeroSums_zero : HasZeroSums (0 : Matrix Λ Λ ℂ) :=
  ⟨Matrix.zero_mulVec _, Matrix.vecMul_zero _⟩

lemma hasZeroSums_add {A B : Matrix Λ Λ ℂ} (hA : HasZeroSums A) (hB : HasZeroSums B) : HasZeroSums (A + B) :=
  ⟨by rw [Matrix.add_mulVec, hA.1, hB.1, add_zero], by rw [Matrix.vecMul_add, hA.2, hB.2, add_zero]⟩

lemma hasZeroSums_sum {γ : Type*} (s : Finset γ) {A : γ → Matrix Λ Λ ℂ} (h : ∀ r ∈ s, HasZeroSums (A r)) :
    HasZeroSums (∑ r ∈ s, A r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasZeroSums_zero (Λ := Λ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasZeroSums_add (h a (Finset.mem_insert_self a s)) (ih fun r hr => h r (Finset.mem_insert_of_mem hr))

/-- The time integral of matrices with zero sums at the times of the interval has zero sums. -/
lemma hasZeroSums_timeIntegral {f : ℝ≥0 → Λ → Λ → ℂ} {s₀ t : ℝ≥0} (hst : s₀ ≤ t)
    (hf : ∀ u : ℝ≥0, s₀ ≤ u → u ≤ t → HasZeroSums (Matrix.of (f u))) :
    HasZeroSums (Matrix.of (timeIntegral f s₀ t)) := by
  have key : ∀ L : (Λ → Λ → ℂ) →ₗ[ℝ] (Λ → ℂ), (∀ u, s₀ ≤ u → u ≤ t → L (f u) = 0) →
      L (timeIntegral f s₀ t) = 0 := by
    intro L hL
    by_cases hi : IntervalIntegrable (fun s : ℝ => f s.toNNReal) volume s₀ t
    · have hc := (LinearMap.toContinuousLinearMap L).intervalIntegral_comp_comm hi
      simp only [LinearMap.coe_toContinuousLinearMap'] at hc
      rw [timeIntegral, ← hc]
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : Λ → ℂ)) fun r hr => ?_).trans
        intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 hst)] at hr
      exact hL _ (NNReal.le_toNNReal_of_coe_le hr.1) ((Real.toNNReal_le_iff_le_coe).2 hr.2)
    · rw [timeIntegral, intervalIntegral.integral_undef hi, map_zero]
  exact ⟨key (rowSumL Λ ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap) fun u h1 h2 => (hf u h1 h2).1,
    key (colSumL Λ ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap) fun u h1 h2 => (hf u h1 h2).2⟩

/-- An Itô integral of integrands with zero sums almost surely at all times has zero sums, almost surely at all times. -/
lemma ae_hasZeroSums_of_ae (hEx : QD.ItoIntegralExists.Stmt) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {κ : Type} [Fintype κ] {W : κ → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {B : κ → ℝ≥0 → Ω → (Λ → Λ → ℂ)} {I : ℝ≥0 → Ω → (Λ → Λ → ℂ)} (h : IsItoIntegral P ℱ W B I)
    (hB : ∀ᵐ ω ∂P, ∀ i t, HasZeroSums (Matrix.of (B i t ω))) : ∀ᵐ ω ∂P, ∀ t, HasZeroSums (Matrix.of (I t ω)) := by
  have key : ∀ L : (Λ → Λ → ℂ) →ₗ[ℝ] (Λ → ℂ), (∀ᵐ ω ∂P, ∀ i t, L (B i t ω) = 0) → ∀ᵐ ω ∂P, ∀ t, L (I t ω) = 0 := by
    intro L hL
    have h1 := QD.Lib.Ito.isItoIntegral_linearMap h L
    have h0 := isItoIntegral_zero (P := P) (ℱ := ℱ) (W := W) (E := Λ → ℂ)
    refine (hEx Ω mΩ P ℱ κ W hW (Λ → ℂ)).2.2.1 _ _ _ _ ?_ h1 h0
    filter_upwards [hL] with ω hω i
    exact ae_of_all _ fun s _ => hω i _
  filter_upwards [key (rowSumL Λ ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap)
      (by filter_upwards [hB] with ω hω i t using (hω i t).1),
    key (colSumL Λ ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap)
      (by filter_upwards [hB] with ω hω i t using (hω i t).2)] with ω h1 h2 t
  exact ⟨h1 t, h2 t⟩

/-! ### The box increments -/

section Path

variable (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (z : ℂ) (s' : ℝ) {Ω : Type*} (W : LatticeDirection M → ℝ≥0 → Ω → ℝ)
  (gs : ℝ≥0 → Ω → Λ → ℂ)

/-- `C°_{τ'}` (`τ' = 1 - s'`) of the state `(v_t, 𝒴_t)` along the path. -/
noncomputable def circAt (t : ℝ≥0) (ω : Ω) : Λ → Λ → ℂ :=
  M7.centredCircMap S 𝒬 (1 - s') (specGap z (conj z)) (pairStar z)
    (M7.contPoint S t s' (pathG S W z gs t ω) (pathG S W z gs t ω)ᴴ)

/-- The noise coefficient of `C°_{τ'}` in the direction `ι` along the path. -/
noncomputable def noiseAt (ι : CubeDirection Λ M) (t : ℝ≥0) (ω : Ω) : Λ → Λ → ℂ :=
  Matrix.of.symm (M7.centredCircNoise S 𝒬 (specGap z (conj z)) (pairStar z) t s' (pathG S W z gs t ω)
    (pathG S W z gs t ω)ᴴ ι)

/-- The drift of `C°_{τ'}` from the root `r` along the path. -/
noncomputable def rootDriftAt (r : Root Λ) (t : ℝ≥0) (ω : Ω) : Λ → Λ → ℂ :=
  Matrix.of.symm (M7.centredCircRootDrift S 𝒬 (specGap z (conj z)) (pairStar z) t s' (pathG S W z gs t ω)
    (pathG S W z gs t ω)ᴴ r)

/-- The drift of `C°_{τ'}` from the roots of the box `b` along the path. -/
noncomputable def boxDrift {β : Type*} [DecidableEq β] (box : Root Λ → β) (b : β) (t : ℝ≥0) (ω : Ω) : Λ → Λ → ℂ :=
  ∑ r ∈ Finset.univ.filter (fun r => box r = b), rootDriftAt S 𝒬 z s' W gs r t ω

end Path

end QD.M6Relative
