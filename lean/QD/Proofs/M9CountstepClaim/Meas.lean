module

public import QD.Lib.ClauseSetOpen
public import QD.Lib.BranchRegularity.ClosedBounds
public import QD.Lib.MeasurableFrame
public import QD.Defs.M1.Walk
public import QD.Defs.M5.Linear

/-!
# `M9CountstepClaim`: measurability of the matrix events moved between `H^Λ_1` and `s_J^{-1/2} H^Λ_{s_J}`

The time-one law (§14.3) moves the probability of a measurable set of matrices. The two sets moved here have the form
"there is a matrix `u` in a compact set `K` with `p u Z` in a closed set `C`", with `p` continuous in `u` and measurable in `Z`:
the count event of Proposition 13.3 (an isometry `V` with `V^* Im G V ⪰ t`), and the event of Lemma 14.8 with its matrix `Y`
bounded entrywise. Such a set is the complement of "`p u Z ∉ C` for all `u ∈ K`", which is measurable
(`QD.Lib.ClauseSetOpen.measurableSet_forall_mem_isOpen`).
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ComplexOrder

namespace QD.M9CountstepClaim

section General

variable {X E D : Type*} [MeasurableSpace X] [TopologicalSpace E] [SecondCountableTopology E]
  [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]

/-- "Some `u` of a compact set has `p u x` in a closed set" is measurable in `x`. -/
lemma measurableSet_exists_mem {K : Set E} (hK : IsCompact K) (p : E → X → D) (hc : ∀ x, Continuous fun u => p u x)
    (hm : ∀ u, Measurable (p u)) {C : Set D} (hC : IsClosed C) : MeasurableSet {x | ∃ u ∈ K, p u x ∈ C} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h := QD.Lib.ClauseSetOpen.measurableSet_forall_mem_isOpen (K := K) (fun u x => p u.1 x)
    (fun x => (hc x).comp continuous_subtype_val) (fun u => hm u.1) hC.isOpen_compl
  have e : {x | ∃ u ∈ K, p u x ∈ C} = {x | ∀ u : K, p u.1 x ∈ Cᶜ}ᶜ := by
    ext x
    simp
  rw [e]
  exact h.compl

end General

/-- A closed set of matrices with bounded entries is compact. -/
lemma isCompact_of_entry_le {a b : Type*} [Fintype a] [Fintype b] {K : Set (a → b → ℂ)} (hK : IsClosed K) {r : ℝ}
    (h : ∀ u ∈ K, ∀ i j, ‖u i j‖ ≤ r) : IsCompact K := by
  refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) r).of_isClosed_subset hK ?_
  intro u hu
  simp only [Set.mem_univ_pi, Metric.mem_closedBall, dist_zero_right]
  exact h u hu

lemma continuous_matrix_of {a b : Type*} : Continuous fun v : a → b → ℂ => Matrix.of v := continuous_id

lemma continuous_matrix_of_symm {a b : Type*} : Continuous fun A : Matrix a b ℂ => Matrix.of.symm A := continuous_id

/-- Positive semidefiniteness, read on the entries, is closed. -/
lemma isClosed_posSemidef_of {a : Type*} [Fintype a] : IsClosed {f : a → a → ℂ | (Matrix.of f).PosSemidef} :=
  QD.Lib.BranchRegularity.isClosed_posSemidef.preimage continuous_matrix_of

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma measurable_matResolvent (z : ℂ) : Measurable fun Z : Matrix n n ℂ => matResolvent Z z :=
  QD.Lib.MeasurableFrame.measurable_inv ((continuous_id.sub continuous_const).measurable)

omit [Fintype n] [DecidableEq n] in
lemma continuous_matImPart : Continuous fun A : Matrix n n ℂ => matImPart A := by
  unfold matImPart
  exact (continuous_const : Continuous fun _ : Matrix n n ℂ => (2 * Complex.I)⁻¹).smul
    (continuous_id.sub (continuous_id.matrix_conjTranspose : Continuous fun A : Matrix n n ℂ => Aᴴ))

lemma measurable_imResolvent (z : ℂ) : Measurable fun Z : Matrix n n ℂ => matImPart (matResolvent Z z) :=
  continuous_matImPart.measurable.comp (measurable_matResolvent z)

/-- The positive count event of Proposition 13.3 for a projection `Pa`, a parameter `z`, `q` directions and the threshold
`t`. -/
def countSet (Pa : Matrix n n ℂ) (z : ℂ) (q : ℕ) (t : ℝ) : Set (Matrix n n ℂ) :=
  {Z | ∃ V : Matrix n (Fin q) ℂ, Pa * V = V ∧ Vᴴ * V = 1 ∧ (Vᴴ * matImPart (matResolvent Z z) * V - (t : ℂ) • 1).PosSemidef}

omit [DecidableEq n] in
/-- The entries of an isometry are at most one. -/
lemma norm_entry_le_one_of_isometry {q : ℕ} {V : Matrix n (Fin q) ℂ} (hV : Vᴴ * V = 1) (i : n) (j : Fin q) :
    ‖V i j‖ ≤ 1 := by
  have h := congrFun (congrFun hV j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have hsum : ∑ k, ‖V k j‖ ^ 2 = 1 := by
    have h' := congrArg Complex.re h
    rw [Complex.re_sum, Complex.one_re] at h'
    rw [← h']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hle : ‖V i j‖ ^ 2 ≤ 1 := hsum ▸ Finset.single_le_sum (fun k _ => sq_nonneg ‖V k j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (V i j)]

lemma measurableSet_countSet (Pa : Matrix n n ℂ) (z : ℂ) (q : ℕ) (t : ℝ) : MeasurableSet (countSet Pa z q t) := by
  set K : Set (n → Fin q → ℂ) := {v | Pa * Matrix.of v = Matrix.of v ∧ (Matrix.of v)ᴴ * Matrix.of v = 1} with hK
  have hKc : IsClosed K := by
    refine IsClosed.inter (isClosed_eq (continuous_const.matrix_mul continuous_matrix_of) continuous_matrix_of) ?_
    exact isClosed_eq ((continuous_matrix_of.matrix_conjTranspose).matrix_mul continuous_matrix_of) continuous_const
  have hKb : ∀ v ∈ K, ∀ i j, ‖v i j‖ ≤ 1 := fun v hv i j => norm_entry_le_one_of_isometry hv.2 i j
  have hcpt : IsCompact K := isCompact_of_entry_le hKc hKb
  set p : (n → Fin q → ℂ) → Matrix n n ℂ → (Fin q → Fin q → ℂ) := fun v Z =>
    Matrix.of.symm ((Matrix.of v)ᴴ * matImPart (matResolvent Z z) * Matrix.of v - (t : ℂ) • 1) with hp
  have hc : ∀ Z, Continuous fun v => p v Z := by
    intro Z
    refine continuous_matrix_of_symm.comp (Continuous.sub ?_ continuous_const)
    exact (continuous_matrix_of.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_matrix_of
  have hm : ∀ v, Measurable (p v) := by
    intro v
    have hA : Continuous fun A : Matrix n n ℂ =>
        Matrix.of.symm ((Matrix.of v)ᴴ * A * Matrix.of v - (t : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ)) := by
      refine continuous_matrix_of_symm.comp (Continuous.sub ?_ continuous_const)
      exact ((continuous_const : Continuous fun _ : Matrix n n ℂ => (Matrix.of v)ᴴ).matrix_mul continuous_id).matrix_mul
        continuous_const
    exact hA.measurable.comp (measurable_imResolvent z)
  have h := measurableSet_exists_mem hcpt p hc hm isClosed_posSemidef_of
  convert h using 1
  ext Z
  simp only [Set.mem_ofPred_eq, hp, Equiv.apply_symm_apply, hK]
  constructor
  · rintro ⟨V, h1, h2, h3⟩
    exact ⟨Matrix.of.symm V, ⟨h1, h2⟩, h3⟩
  · rintro ⟨V, ⟨h1, h2⟩, h3⟩
    exact ⟨Matrix.of V, h1, h2, h3⟩

/-- The event of Lemma 14.8 with the matrix `Y` in a set `KY`. -/
def goodSet (PQ : Matrix n n ℂ) (z : ℂ) (L ε : ℝ) (KY : Set (Matrix n n ℂ)) : Set (Matrix n n ℂ) :=
  {Z | ∃ Y ∈ KY, ((L : ℂ) • (PQ * matImPart (matResolvent Z z) * PQ) + (ε : ℂ) • PQ - Y).PosSemidef}

lemma measurableSet_goodSet (PQ : Matrix n n ℂ) (z : ℂ) (L ε : ℝ) {KY : Set (Matrix n n ℂ)} (hKc : IsClosed KY) {r : ℝ}
    (hKb : ∀ Y ∈ KY, ∀ i j, ‖Y i j‖ ≤ r) : MeasurableSet (goodSet PQ z L ε KY) := by
  set K : Set (n → n → ℂ) := {v | Matrix.of v ∈ KY} with hK
  have hKc' : IsClosed K := hKc.preimage continuous_matrix_of
  have hKb' : ∀ v ∈ K, ∀ i j, ‖v i j‖ ≤ r := fun v hv i j => hKb _ hv i j
  set p : (n → n → ℂ) → Matrix n n ℂ → (n → n → ℂ) := fun v Z =>
    Matrix.of.symm ((L : ℂ) • (PQ * matImPart (matResolvent Z z) * PQ) + (ε : ℂ) • PQ - Matrix.of v) with hp
  have hc : ∀ Z, Continuous fun v => p v Z := fun Z =>
    continuous_matrix_of_symm.comp (continuous_const.sub continuous_matrix_of)
  have hm : ∀ v, Measurable (p v) := by
    intro v
    have hA : Continuous fun A : Matrix n n ℂ =>
        Matrix.of.symm ((L : ℂ) • (PQ * A * PQ) + (ε : ℂ) • PQ - Matrix.of v) := by
      refine continuous_matrix_of_symm.comp (Continuous.sub (Continuous.add ?_ continuous_const) continuous_const)
      exact (continuous_const : Continuous fun _ : Matrix n n ℂ => (L : ℂ)).smul
        (((continuous_const : Continuous fun _ : Matrix n n ℂ => PQ).matrix_mul continuous_id).matrix_mul continuous_const)
    exact hA.measurable.comp (measurable_imResolvent z)
  have h := measurableSet_exists_mem (isCompact_of_entry_le hKc' hKb') p hc hm isClosed_posSemidef_of
  convert h using 1
  ext Z
  simp only [goodSet, Set.mem_ofPred_eq, hp, Equiv.apply_symm_apply, hK]
  constructor
  · rintro ⟨Y, h1, h2⟩
    exact ⟨Matrix.of.symm Y, h1, h2⟩
  · rintro ⟨Y, h1, h2⟩
    exact ⟨Matrix.of Y, h1, h2⟩

end QD.M9CountstepClaim
