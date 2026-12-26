module

public import QD.Proofs.Initial.PathDefs
public import QD.Proofs.Initial.PathKer
public import QD.Lib.BranchRegularity.Margin
public import QD.Lib.BranchRegularity.Thresholds
public import QD.Lib.PropagationShared
public import QD.Lib.CubeBox

/-!
# Proposition 10.3: facts about the branch of the statements

The semicircle value `m` (`Im m > 0`, `|m| = 1` at `η = 0`), the continuity of the walk kernels in time, the branch as a
solution, `Im g > 0` and the Ward identity at a real energy, and the degenerate empty cube.
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.Initial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The branch of the statements at a parameter. -/
def BranchOf (S : Matrix Λ Λ ℝ) (E η : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (s : ℝ) (g : Λ → ℂ) : Prop :=
  if 0 < η then IsUpperSolution H S s ⟨E, η⟩ g else IsPositiveBranch H S s E g

lemma sq_lt_four {a b' E : ℝ} (ha : -2 < a) (hb' : b' < 2) (haE : a ≤ E) (hEb : E ≤ b') : E ^ 2 < 4 := by
  nlinarith

/-- The semicircle value of the statements. -/
lemma m_facts {E η : ℝ} (hE : E ^ 2 < 4) :
    let m : ℂ := if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E
    0 < m.im ∧ (η = 0 → ‖m‖ = 1) := by
  intro m
  by_cases hpos : 0 < η
  · have hm : m = scStieltjes ⟨E, η⟩ := by simp [m, hpos]
    rw [hm]
    exact ⟨QD.Lib.PropagationShared.im_scStieltjes_pos' hpos, fun h => absurd h hpos.ne'⟩
  · have hm : m = mscBoundary E := by simp [m, hpos]
    rw [hm, QD.Lib.BranchRegularity.mscBoundary_im]
    refine ⟨div_pos (Real.sqrt_pos.2 (by linarith)) two_pos, fun _ =>
      QD.Lib.BranchRegularity.norm_mscBoundary hE.le⟩

lemma lam_margin {E : ℝ} (hE : E ^ 2 < 4) : 1 / 2 < ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖ := by
  have h := QD.Lib.BranchRegularity.norm_lam_sub_half_sq hE.le
  have h0 := norm_nonneg ((mscBoundary E * mscBoundary E)⁻¹ - 1 / 2)
  nlinarith

/-- The branch solves the shifted equation at `z = E + iη`. -/
lemma BranchOf.solves {S : Matrix Λ Λ ℝ} {E η : ℝ} (hη : 0 ≤ η) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s : ℝ}
    {g : Λ → ℂ} (h : BranchOf S E η H s g) : SolvesShifted H S s ⟨E, η⟩ g := by
  unfold BranchOf at h
  by_cases hpos : 0 < η
  · simp only [hpos, ↓reduceIte] at h
    exact h.2.1
  · simp only [hpos, ↓reduceIte] at h
    have hz : (⟨E, η⟩ : ℂ) = (E : ℂ) := Complex.ext rfl (le_antisymm (not_lt.1 hpos) hη)
    rw [hz]
    exact h.2.1

/-- At a real energy the branch has `Im g > 0` and the Ward identity. -/
lemma BranchOf.real (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {E η : ℝ} (hη : η = 0)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {s : ℝ} (hs0 : 0 ≤ s) {g : Λ → ℂ}
    (h : BranchOf (walkMatrix c Λ) E η H s g) :
    (∀ a, 0 < (g a).im) ∧ WardPair (walkMatrix c Λ) (1 - s) 0 (fun a => ((g a).im : ℂ))
      (twoRes (shiftedResolvent H (walkMatrix c Λ) s ⟨E, η⟩ g) (shiftedResolvent H (walkMatrix c Λ) s ⟨E, η⟩ g)ᴴ) := by
  unfold BranchOf at h
  simp only [hη, lt_irrefl, ↓reduceIte] at h
  have hz : (⟨E, η⟩ : ℂ) = (E : ℂ) := Complex.ext rfl hη
  rw [hz]
  obtain ⟨-, -, hreal⟩ := hstab cstar hc0 hc1 Λ hbox c hc hdeg M hM H hH s hs0 h.1.le
  exact ⟨(hreal (by linarith [h.1]) E g h).2.1, QD.Lib.Smooth.ward_pair hH h⟩

/-- The walk kernels are continuous in time. -/
lemma kernels_continuousAt {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {E η : ℝ}
    (hE : E ^ 2 < 4) (hη : 0 ≤ η) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ht : η = 0 → t < 1) :
    let m : ℂ := if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E
    ContinuousAt (fun u => walkKernel (walkMatrix c Λ) u m m) t ∧
      ContinuousAt (fun u => walkKernel (walkMatrix c Λ) u m (conj m)) t :=
  QD.Lib.BranchRegularity.continuousAt_walkKernels hc hdeg hη hE.le (lam_margin hE) ht0 ht1 ht

/-- `0 < τ + η` on the admissible times. -/
lemma tau_pos {η t : ℝ} (hη : 0 ≤ η) (ht1 : t ≤ 1) (ht : η = 0 → t < 1) : 0 < 1 - t + η := by
  rcases hη.lt_or_eq with h | h
  · linarith
  · have := ht h.symm
    linarith

/-! ### The empty cube -/

lemma matOpNorm_of_isEmpty {n : Type*} [Fintype n] [DecidableEq n] [IsEmpty n] (A : Matrix n n ℂ) : matOpNorm A = 0 := by
  rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm, Subsingleton.elim A 0, norm_zero]

lemma relNorm_of_isEmpty {n : Type*} [Fintype n] [IsEmpty n] (Φ Y : Matrix n n ℂ) : relNorm Φ Y = 0 := by
  refine le_antisymm (sInf_le fun f w => ?_) (by simp)
  simp [dotProduct]

lemma branchOf_of_isEmpty [IsEmpty Λ] (S : Matrix Λ Λ ℝ) {E η : ℝ} (hη : 0 ≤ η)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {s : ℝ} (hs : η = 0 → s < 1) (g : Λ → ℂ) : BranchOf S E η H s g := by
  unfold BranchOf
  by_cases hpos : 0 < η
  · simp only [hpos, ↓reduceIte]
    exact ⟨hpos, ⟨isUnit_of_subsingleton _, fun x => isEmptyElim x⟩, fun x => isEmptyElim x⟩
  · simp only [hpos, ↓reduceIte]
    exact ⟨hs (le_antisymm (not_lt.1 hpos) hη), ⟨isUnit_of_subsingleton _, fun x => isEmptyElim x⟩,
      fun x => isEmptyElim x, isUnit_of_subsingleton _⟩

lemma stoppingBounds_of_isEmpty [IsEmpty Λ] (S : Matrix Λ Λ ℝ) {Cpr q CH Cpos Cmom Cop s η : ℝ} {z m : ℂ}
    (hCH : 0 ≤ CH) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) :
    M6.StoppingBounds S Cpr q CH Cpos Cmom Cop s η z m H g := by
  refine ⟨by rw [matOpNorm_of_isEmpty]; exact hCH, ?_, fun _ => ⟨isUnit_of_subsingleton _, ?_⟩,
    fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
    fun x => isEmptyElim x⟩
  · simp [distFromWalk, distOpp, matOpNorm_of_isEmpty, relNorm_of_isEmpty]
  · simp [relError, relNorm_of_isEmpty]

lemma isBox_or_isEmpty {n : ℕ} (h : IsCubeOfSide Λ n) : IsBox Λ ∨ IsEmpty Λ := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · right
    obtain ⟨a, rfl⟩ := h
    refine ⟨fun x => ?_⟩
    obtain ⟨x, hx⟩ := x
    subst hn
    simp only [cube, box, Finset.mem_Icc] at hx
    have h1 := hx.1 0
    have h2 := hx.2 0
    simp only [Nat.cast_zero, add_zero] at h1 h2
    linarith
  · exact Or.inl (QD.Lib.CubeBox.isBox_of_isCubeOfSide h hn)

end QD.Initial
