module

public import QD.Defs.M8.Count
public import QD.Defs.M2.Directions
public import QD.Lib.M6Path
public import QD.Lib.ItoTools
public import QD.Lib.MatrixNorms
public import QD.Lib.CompressResolvent
public import QD.Lib.ResidualBox.Cov
public import QD.Lib.BranchRegularity.Branch
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# Lemma 13.13, step 2: the local events on disjoint enlarged sets are independent

proof of Lemma 13.13: "Each event (13.6) depends only on the Gaussian entries with both ends in `Ω⁺`. For a
family of disjoint enlarged sets the events are independent".
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal
open QD.Lib.M6Path (input isHermitian_input continuous_input)
open QD.Lib.BranchRegularity (continuous_matOpNorm)

namespace QD.M8Transport

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Independence of disjoint blocks of an independent family -/

/-- Events depending on disjoint blocks of an independent family are independent. -/
lemma prob_iInter_blocks {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq ι]
    [DecidableEq κ] (ξ : ι → Ω → ℝ) (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ P) (I : κ → Finset ι)
    (B : ∀ j, Set (I j → ℝ)) (hB : ∀ j, MeasurableSet (B j)) (J : Finset κ) (hd : (J : Set κ).PairwiseDisjoint I) :
    P (⋂ j ∈ J, (fun ω (i : I j) => ξ i ω) ⁻¹' B j) = ∏ j ∈ J, P ((fun ω (i : I j) => ξ i ω) ⁻¹' B j) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.set_biInter_insert,
      ← ih (hd.subset (Finset.coe_subset.2 (Finset.subset_insert a s)))]
    have hdis : Disjoint (I a) (s.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun j hj => hd (Finset.mem_coe.2 (Finset.mem_insert_self a s))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hj)) fun h => ha (h ▸ hj)
    have hind := hi.indepFun_finset (I a) (s.biUnion I) hdis hm
    set C : Set (s.biUnion I → ℝ) :=
      ⋂ j : s, (fun v (i : I j.1) => v ⟨i.1, Finset.mem_biUnion.2 ⟨j.1, j.2, i.2⟩⟩) ⁻¹' B j.1 with hC
    have hCm : MeasurableSet C := MeasurableSet.iInter fun j =>
      (Measurable.of_eval fun i => measurable_pi_apply _) (hB j.1)
    have e : (⋂ j ∈ s, (fun ω (i : I j) => ξ i ω) ⁻¹' B j) = (fun ω (i : s.biUnion I) => ξ i ω) ⁻¹' C := by
      ext ω
      simp only [hC, Set.mem_iInter, Set.mem_preimage, Subtype.forall]
    rw [e]
    exact hind.measure_inter_preimage_eq_mul _ _ (hB a) hCm

/-! ### The local event as a function of the noise -/

/-- The directions whose sites lie in `T`. -/
noncomputable def localDirs (M : ℕ) (T : Finset Λ) : Finset (CubeDirection Λ M) :=
  Finset.univ.filter fun ι => QD.Lib.ResidualBox.rootSites ι.root ⊆ T

lemma disjoint_localDirs {T T' : Finset Λ} (h : Disjoint T T') : Disjoint (localDirs M T) (localDirs M T') := by
  refine Finset.disjoint_left.2 fun ι h1 h2 => ?_
  have hne : (QD.Lib.ResidualBox.rootSites ι.root).Nonempty := by
    cases ι.root with
    | inl x => exact ⟨x, (QD.Lib.ResidualBox.mem_rootSites_iff x _).2 (Or.inl rfl)⟩
    | inr b => exact ⟨b.1.1, (QD.Lib.ResidualBox.mem_rootSites_iff _ _).2 (Or.inr ⟨b, rfl, Or.inl rfl⟩)⟩
  obtain ⟨x, hx⟩ := hne
  exact Finset.disjoint_left.1 h ((Finset.mem_filter.1 h1).2 hx) ((Finset.mem_filter.1 h2).2 hx)

open scoped Classical in
/-- The noise with the coordinates `w` on `D` and zero elsewhere. -/
noncomputable def extNoise {D : Finset (CubeDirection Λ M)} (w : D → ℝ) : CubeDirection Λ M → ℝ :=
  fun ι => if h : ι ∈ D then w ⟨ι, h⟩ else 0

lemma continuous_extNoise (D : Finset (CubeDirection Λ M)) : Continuous fun w : D → ℝ => extNoise w := by
  refine continuous_pi fun ι => ?_
  unfold extNoise
  split_ifs with h
  · exact continuous_apply _
  · exact continuous_const

/-- The entries with both ends in `T` only read the local directions. -/
lemma input_extNoise (S : Matrix Λ Λ ℝ) (v : CubeDirection Λ M → ℝ) (T : Finset Λ) (p q : Λ × Fin M) (hp : p.1 ∈ T)
    (hq : q.1 ∈ T) : input S (extNoise fun ι : localDirs M T => v ι.1) p q = input S v p q := by
  simp only [input, Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun ι _ => ?_
  by_cases h : direction S ι p q = 0
  · rw [h, smul_zero, smul_zero]
  have hs := QD.Lib.MatrixNorms.direction_support S ι p q h
  have hι : ι ∈ localDirs M T := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    intro x hx
    rcases (QD.Lib.ResidualBox.mem_rootSites_iff x _).1 hx with h1 | ⟨b, h1, h2⟩
    · rw [h1] at hs
      exact hs.1 ▸ hp
    · rw [h1] at hs
      rcases hs with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases h2 with h2 | h2 <;> subst h2
      · exact h3 ▸ hp
      · exact h4 ▸ hq
      · exact h4 ▸ hq
      · exact h3 ▸ hp
  rw [extNoise, dite_eq_left hι]

/-- Goodness of a pair only reads the entries with both ends in `Ω⁺`. -/
lemma isGoodPair_congr {cdens cloc E : ℝ} {k : ℕ} {Q Q' : Finset (Fin 3 → ℤ)}
    (H H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (h : ∀ p q : Λ × Fin M, p.1 ∈ M8.regionPlus (M8.pairRegion Λ Q Q' k) →
      q.1 ∈ M8.regionPlus (M8.pairRegion Λ Q Q' k) → H p q = H' p q) :
    M8.IsGoodPair cdens cloc E k Λ Q Q' H ↔ M8.IsGoodPair cdens cloc E k Λ Q Q' H' := by
  set Ω := M8.pairRegion Λ Q Q' k with hΩ
  have hsub : Ω ⊆ M8.regionPlus Ω := Finset.subset_union_left
  have h1 : compress H (orbitalsOf M Ω) = compress H' (orbitalsOf M Ω) := by
    ext p q
    exact h p.1 q.1 (hsub (Finset.mem_product.1 p.2).1) (hsub (Finset.mem_product.1 q.2).1)
  have h2 : orbProjSet M (M8.sitesOf Ω) * H * orbProjSet M (M8.sitesOf (M8.regionPlus Ω \ Ω)) =
      orbProjSet M (M8.sitesOf Ω) * H' * orbProjSet M (M8.sitesOf (M8.regionPlus Ω \ Ω)) := by
    ext p q
    simp only [orbProjSet, Matrix.mul_diagonal, Matrix.diagonal_mul]
    split_ifs with hp hq
    · have hp' : p.1 ∈ Ω := (Finset.mem_map' (Function.Embedding.subtype _)).1 hp
      have hq' : q.1 ∈ M8.regionPlus Ω \ Ω := (Finset.mem_map' (Function.Embedding.subtype _)).1 hq
      rw [h p q (hsub hp') (Finset.mem_sdiff.1 hq').1]
    all_goals simp
  have h3 : M8.localResolvent H Ω E k = M8.localResolvent H' Ω E k := by
    unfold M8.localResolvent
    rw [h1]
  unfold M8.IsGoodPair
  dsimp only
  rw [← hΩ, h3, h2]

/-- The local resolvent is continuous in the noise. -/
lemma continuous_localResolvent (S : Matrix Λ Λ ℝ) (Ω : Finset Λ) (E : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Continuous fun v : CubeDirection Λ M → ℝ => M8.localResolvent (input S v) Ω E k := by
  set z : ℂ := (E : ℂ) + Complex.I * (((k : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ) with hz
  have hzim : 0 < z.im := by
    have : (0 : ℝ) < (k : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hk) _
    rw [hz, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add]
    exact this
  have hR : Continuous fun v : CubeDirection Λ M → ℝ => matResolvent (compress (input S v) (orbitalsOf M Ω)) z := by
    refine continuous_iff_continuousAt.2 fun v => ?_
    have hu := (Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.SchurComplement.isUnit_sub_smul
      ((isHermitian_input S v).submatrix (Subtype.val : orbitalsOf M Ω → Λ × Fin M)) hzim)
    have hA : Continuous fun v : CubeDirection Λ M → ℝ =>
        compress (input S v) (orbitalsOf M Ω) - z • (1 : Matrix (orbitalsOf M Ω) (orbitalsOf M Ω) ℂ) :=
      ((continuous_input S).matrix_submatrix _ _).sub continuous_const
    refine (continuousAt_matrix_inv _ ?_).comp (f := fun v => compress (input S v) (orbitalsOf M Ω) - z • 1)
      hA.continuousAt
    have := NormedRing.inverse_continuousAt hu.unit
    rwa [hu.unit_spec] at this
  refine continuous_matrix fun p q => ?_
  unfold M8.localResolvent M8.padZero
  split_ifs
  · exact hR.matrix_elem _ _
  all_goals exact continuous_const

lemma continuous_hsNorm {m n : Type*} [Fintype m] [Fintype n] :
    Continuous fun Z : Matrix m n ℂ => hsNorm Z := by
  unfold hsNorm
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_id.matrix_elem i j).norm).pow 2).sqrt

/-- The set of noises for which a pair is good is closed. -/
lemma isClosed_isGoodPair (S : Matrix Λ Λ ℝ) (cdens cloc E : ℝ) {k : ℕ} (hk : 1 ≤ k) (Q Q' : Finset (Fin 3 → ℤ)) :
    IsClosed {v : CubeDirection Λ M → ℝ | M8.IsGoodPair cdens cloc E k Λ Q Q' (input S v)} := by
  have hG := continuous_localResolvent (M := M) S (M8.pairRegion Λ Q Q' k) E hk
  unfold M8.IsGoodPair
  refine IsClosed.and ?_ ?_
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun Q₁ => isClosed_iInter fun _ => isClosed_iInter fun Q₁' => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const ?_
    exact (continuous_hsNorm.comp ((continuous_const.matrix_mul hG).matrix_mul continuous_const)).pow 2
  · refine isClosed_le (Continuous.mul ?_ ?_) continuous_const
    · exact continuous_matOpNorm.comp ((continuous_const.matrix_mul hG).matrix_mul continuous_const)
    · exact continuous_matOpNorm.comp ((continuous_const.matrix_mul (continuous_input S)).matrix_mul continuous_const)

/-- The probability that pairs with disjoint enlarged sets all fail is the product of the single probabilities. -/
lemma prob_all_bad {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (S : Matrix Λ Λ ℝ) (cdens cloc E : ℝ)
    {k : ℕ} (hk : 1 ≤ k) {r : ℕ} (Q Q' : Fin r → Finset (Fin 3 → ℤ))
    (hd : Pairwise fun i j => Disjoint (M8.regionPlus (M8.pairRegion Λ (Q i) (Q' i) k))
      (M8.regionPlus (M8.pairRegion Λ (Q j) (Q' j) k))) :
    P (⋂ j, {ω | ¬ M8.IsGoodPair cdens cloc E k Λ (Q j) (Q' j) (hermitianBM S W 1 ω)}) =
      ∏ j, P {ω | ¬ M8.IsGoodPair cdens cloc E k Λ (Q j) (Q' j) (hermitianBM S W 1 ω)} := by
  classical
  have : IsProbabilityMeasure P := hW.1
  have hc := QD.Lib.ItoTools.brownian_subfamily hW (QD.Lib.toLattice_injective (Λ := Λ) (M := M))
  set ξ : CubeDirection Λ M → Ω → ℝ := fun ι ω => W ι.toLattice 1 ω with hξ
  have hm : ∀ ι, Measurable (ξ ι) := fun ι => (hc.2.2.2.1 ι 1).mono (ℱ.le 1) le_rfl
  have hi : iIndepFun ξ P := hc.2.2.1.comp (fun _ path => path 1) fun _ => measurable_pi_apply 1
  set D : Fin r → Finset (CubeDirection Λ M) :=
    fun j => localDirs M (M8.regionPlus (M8.pairRegion Λ (Q j) (Q' j) k)) with hD
  set B : ∀ j, Set (D j → ℝ) :=
    fun j => {w | ¬ M8.IsGoodPair cdens cloc E k Λ (Q j) (Q' j) (input S (extNoise w))} with hB
  have hBm : ∀ j, MeasurableSet (B j) := fun j =>
    (((isClosed_isGoodPair S cdens cloc E hk (Q j) (Q' j)).preimage (continuous_extNoise (D j))).measurableSet).compl
  have e : ∀ j, {ω | ¬ M8.IsGoodPair cdens cloc E k Λ (Q j) (Q' j) (hermitianBM S W 1 ω)} =
      (fun ω (ι : D j) => ξ ι ω) ⁻¹' B j := by
    intro j
    ext ω
    refine not_congr (isGoodPair_congr _ _ fun p q hp hq => ?_)
    rw [QD.Lib.M6Path.hermitianBM_eq_input]
    exact (input_extNoise S (QD.Lib.M6Path.coords W 1 ω) _ p q hp hq).symm
  have h := prob_iInter_blocks (P := P) ξ hm hi D B hBm Finset.univ
    fun i _ j _ hij => disjoint_localDirs (hd hij)
  simp only [Finset.mem_univ, Set.iInter_true] at h
  simp only [e]
  exact h

end QD.M8Transport
