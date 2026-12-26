module

public import QD.Lib.FContState.BItoJoint
public import QD.Lib.FContState.BItoC

/-!
# `QD.Lib.FContState` (from Proposition 11.5), Step 2: the increments over the groups of roots, their sum and their zero sums

proof of Proposition 11.5 ("The exact integrated increment `Y` of a centered matrix on one group of roots has zero sums by
Lemma 11.3"). An increment process over a group of roots (`QD.M3.IsGroupIncrement`) whose noise coefficients and
drift have zero row and column sums on the live interval has zero row and column sums (`groupIncrement_zeroSums`): the row sums
of the martingale part are the Itô integrals of zero (`ItoIntegralExists`, uniqueness), those of the drift part are
integrals of zero.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.Lib.FContState

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {κ : Type} [Fintype κ] {W : κ → ℝ≥0 → Ω → ℝ}

/-- The row sum at `x` and the column sum at `y` of a matrix, as real linear maps. -/
noncomputable def rowSumL (x : Λ) : Matrix Λ Λ ℂ →ₗ[ℝ] ℂ where
  toFun K := ∑ y, K x y
  map_add' K L := by simp [Finset.sum_add_distrib]
  map_smul' c K := by simp [Finset.smul_sum]

/-- The column sum at `y`, as a real linear map. -/
noncomputable def colSumL (y : Λ) : Matrix Λ Λ ℂ →ₗ[ℝ] ℂ where
  toFun K := ∑ x, K x y
  map_add' K L := by simp [Finset.sum_add_distrib]
  map_smul' c K := by simp [Finset.smul_sum]

/-- The row sum of an entrywise time integral of a function with integrable entries. -/
lemma sum_matTimeIntegral {Z : ℝ≥0 → Matrix Λ Λ ℂ} {a b : ℝ≥0}
    (hZ : ∀ x y, IntervalIntegrable (fun r : ℝ => Z r.toNNReal x y) volume a b) (x : Λ) :
    ∑ y, M3.matTimeIntegral Z a b x y = timeIntegral (fun s => ∑ y, Z s x y) a b := by
  simp only [M3.matTimeIntegral, Matrix.of_apply, timeIntegral]
  exact (intervalIntegral.integral_finsetSum fun y _ => hZ x y).symm

/-- The column sum of an entrywise time integral of a function with integrable entries. -/
lemma sum_matTimeIntegral' {Z : ℝ≥0 → Matrix Λ Λ ℂ} {a b : ℝ≥0}
    (hZ : ∀ x y, IntervalIntegrable (fun r : ℝ => Z r.toNNReal x y) volume a b) (y : Λ) :
    ∑ x, M3.matTimeIntegral Z a b x y = timeIntegral (fun s => ∑ x, Z s x y) a b := by
  simp only [M3.matTimeIntegral, Matrix.of_apply, timeIntegral]
  exact (intervalIntegral.integral_finsetSum fun x _ => hZ x y).symm

/-- The entrywise time integral is additive for functions with integrable entries. -/
lemma matTimeIntegral_sum {K : Type*} (s : Finset K) {Z : K → ℝ≥0 → Matrix Λ Λ ℂ} {a b : ℝ≥0}
    (hZ : ∀ k ∈ s, ∀ x y, IntervalIntegrable (fun r : ℝ => Z k r.toNNReal x y) volume a b) :
    ∑ k ∈ s, M3.matTimeIntegral (Z k) a b = M3.matTimeIntegral (fun u => ∑ k ∈ s, Z k u) a b := by
  ext x y
  simp only [M3.matTimeIntegral, Matrix.sum_apply, Matrix.of_apply, timeIntegral]
  exact (intervalIntegral.integral_finsetSum fun k hk => hZ k hk x y).symm

/-- The cut drift of a group is the sum of the cut root drifts. -/
lemma cut_sum {K : Type*} (s : Finset K) (c : Prop) [Decidable c] (Z : K → Matrix Λ Λ ℂ) :
    (if c then ∑ k ∈ s, Z k else 0) = ∑ k ∈ s, if c then Z k else 0 := by
  split_ifs <;> simp

/-- **The increments over the groups of a partition of the roots add up to the increment over all roots.** -/
theorem exists_groupIncrements (hIE : QD.ItoIntegralExists.Stmt) {Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianFamily P ℱ Wc) {K : Type} [Fintype K] [DecidableEq K] (grp : Root Λ → K) {sIn : ℝ≥0}
    {σ : Ω → ℝ≥0} {N : CubeDirection Λ M → ℝ≥0 → Ω → Matrix Λ Λ ℂ} {Dr : Root Λ → ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    (hBp : ∀ ι, IsStronglyProgressive ℱ
      (fun t ω => (show Λ → Λ → ℂ from if sIn < t ∧ t ≤ σ ω then N ι t ω else 0)))
    (hBs : ∀ᵐ ω ∂P, ∀ ι (t : ℝ≥0), IntervalIntegrable (fun s : ℝ =>
      ‖(show Λ → Λ → ℂ from if sIn < s.toNNReal ∧ s.toNNReal ≤ σ ω then N ι s.toNNReal ω else 0)‖ ^ 2) volume 0 t)
    (hDi : ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → ∀ r x y, IntervalIntegrable
      (fun s : ℝ => (if s.toNNReal ≤ σ ω then Dr r s.toNNReal ω else 0) x y) volume sIn t)
    {Iu : ℝ≥0 → Ω → Matrix Λ Λ ℂ} (hIu : M3.IsGroupIncrement P ℱ Wc Finset.univ sIn σ N (fun t ω => ∑ r, Dr r t ω) Iu) :
    ∃ I : K → ℝ≥0 → Ω → Matrix Λ Λ ℂ,
      (∀ k, M3.IsGroupIncrement P ℱ Wc (Finset.univ.filter (grp · = k)) sIn σ N
        (fun t ω => ∑ r ∈ Finset.univ.filter (grp · = k), Dr r t ω) (I k)) ∧
      ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → ∑ k, I k t ω = Iu t ω := by
  classical
  let B : K → CubeDirection Λ M → ℝ≥0 → Ω → Λ → Λ → ℂ := fun k ι t ω =>
    show Λ → Λ → ℂ from if ι.root ∈ Finset.univ.filter (grp · = k) ∧ sIn < t ∧ t ≤ σ ω then N ι t ω else 0
  let B₀ : CubeDirection Λ M → ℝ≥0 → Ω → Λ → Λ → ℂ := fun ι t ω =>
    show Λ → Λ → ℂ from if sIn < t ∧ t ≤ σ ω then N ι t ω else 0
  have hBk : ∀ k ι t ω, B k ι t ω = if grp ι.root = k then B₀ ι t ω else 0 := by
    intro k ι t ω
    by_cases h : grp ι.root = k
    · simp only [B, B₀, Finset.mem_filter, Finset.mem_univ, true_and, h, ite_true]
    · simp only [B, B₀, Finset.mem_filter, Finset.mem_univ, true_and, h, false_and, ite_false]
      rfl
  have hp : ∀ k ι, IsStronglyProgressive ℱ (B k ι) := by
    intro k ι
    by_cases h : grp ι.root = k
    · have e : B k ι = B₀ ι := funext fun t => funext fun ω => by rw [hBk, ite_eq_left h]
      rw [e]
      exact hBp ι
    · have e : B k ι = fun _ _ => 0 := funext fun t => funext fun ω => by rw [hBk, ite_eq_right_iff.2 fun h' => absurd h' h]
      rw [e]
      exact isStronglyProgressive_const ℱ (0 : Λ → Λ → ℂ)
  have hs : ∀ k, ∀ᵐ ω ∂P, ∀ ι (t : ℝ≥0), IntervalIntegrable (fun s : ℝ => ‖B k ι s.toNNReal ω‖ ^ 2) volume 0 t := by
    intro k
    filter_upwards [hBs] with ω hω ι t
    by_cases h : grp ι.root = k
    · simp only [hBk, h, ite_true]
      exact hω ι t
    · simp [hBk, h]
  choose Mart hMart using fun k => (hIE Ω mΩ P ℱ (CubeDirection Λ M) Wc hW (Λ → Λ → ℂ)).1 (B k) (hp k) (hs k)
  let Zr : Root Λ → Ω → ℝ≥0 → Matrix Λ Λ ℂ := fun r ω u => if u ≤ σ ω then Dr r u ω else 0
  refine ⟨fun k t ω => Matrix.of (Mart k t ω) + M3.matTimeIntegral
    (fun u => if u ≤ σ ω then ∑ r ∈ Finset.univ.filter (grp · = k), Dr r u ω else 0) sIn t,
    fun k => ⟨fun t ω => Matrix.of (Mart k t ω), hMart k, fun t ω _ => rfl⟩, ?_⟩
  obtain ⟨Mu, hMu, hIue⟩ := hIu
  have hsum := isItoIntegral_sum hIE hW Finset.univ (fun k _ => hMart k)
  have e : (fun ι t ω => ∑ k, B k ι t ω) =
      fun ι t ω => if ι.root ∈ (Finset.univ : Finset (Root Λ)) ∧ sIn < t ∧ t ≤ σ ω then N ι t ω else 0 := by
    funext ι t ω
    simp only [hBk, Finset.sum_ite_eq, Finset.mem_univ, ite_true, true_and, B₀]
    rfl
  rw [e] at hsum
  have huniq := (hIE Ω mΩ P ℱ (CubeDirection Λ M) Wc hW (Λ → Λ → ℂ)).2.1 _ _ Mu hsum hMu
  filter_upwards [huniq, hDi] with ω hu hi t ht
  rw [hIue t ω ht, Finset.sum_add_distrib]
  congr 1
  · exact hu t
  · have hcut : ∀ k, (fun u => if u ≤ σ ω then ∑ r ∈ Finset.univ.filter (grp · = k), Dr r u ω else 0) =
        fun u => ∑ r ∈ Finset.univ.filter (grp · = k), Zr r ω u := fun k => funext fun u => cut_sum _ _ _
    have hcut' : (fun u => if u ≤ σ ω then ∑ r, Dr r u ω else 0) = fun u => ∑ r, Zr r ω u :=
      funext fun u => cut_sum _ _ _
    simp only [hcut, hcut']
    rw [← matTimeIntegral_sum (Z := fun r u => Zr r ω u) _ fun r _ x y => hi t ht r x y]
    rw [← Finset.sum_fiberwise Finset.univ grp (fun r => M3.matTimeIntegral (Zr r ω) sIn t)]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (matTimeIntegral_sum (Z := fun r u => Zr r ω u) _ fun r _ x y => hi t ht r x y).symm

end QD.Lib.FContState
