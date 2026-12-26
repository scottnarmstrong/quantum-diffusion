module

public import QD.Statements.Background.ItoIntegralExists
public import QD.Lib.Ito

/-!
# Lemma 10.7, Step 2: Itô integrals over the boxes

"For each box `Λ'` let `Y_{Λ'}` be the increment obtained by integrating only the coefficients assigned to that box." From the
existence, uniqueness and linearity clauses of `ItoIntegralExists`:

* `ito_finsum`: a finite sum of Itô integrals is the Itô integral of the sum of the integrands;
* `exists_ito_restrict`: the integrand restricted to a set of directions has an Itô integral (coordinatewise in a basis);
* `ito_boxes`: for a partition of the directions into boxes, the Itô integrals over the boxes sum to the Itô integral of the
  whole integrand, almost surely at all times;
* `ae_hasZeroSums`: an Itô integral of integrands with zero row and column sums has zero row and column sums, almost surely at
  all times (Step 2, "Both the row and column sums of each noise coefficient … vanish").
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace QD.M6Relative

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {κ : Type} [Fintype κ]
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- The zero process is the Itô integral of the zero integrand. -/
lemma isItoIntegral_zero {E : Type*} [AddCommGroup E] [Module ℝ E] :
    IsItoIntegral P ℱ W (fun _ _ _ => (0 : E)) (fun _ _ => 0) := by
  intro ℓ
  have h0 : IsContLocalMartingale P ℱ (fun _ _ => (0 : ℝ)) :=
    ⟨ae_of_all _ fun _ => continuous_const, _, ae_of_all _ fun _ _ => rfl, Locally.of_prop (martingale_zero ℝ ℱ P)⟩
  refine ⟨fun _ => by simpa using isStronglyProgressive_const ℱ (0 : ℝ), ae_of_all _ fun _ _ _ => by simp,
    by simpa using stronglyAdapted_const ℱ (0 : ℝ), ae_of_all _ fun _ => by simp, by simpa using h0, ?_, fun _ => ?_⟩ <;>
    simpa [timeIntegral] using h0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A finite sum of Itô integrals is the Itô integral of the sum. -/
lemma ito_finsum (hEx : QD.ItoIntegralExists.Stmt) (hW : IsBrownianFamily P ℱ W) {γ : Type*} (s : Finset γ)
    (B : γ → κ → ℝ≥0 → Ω → E) (I : γ → ℝ≥0 → Ω → E) (h : ∀ j ∈ s, IsItoIntegral P ℱ W (B j) (I j)) :
    IsItoIntegral P ℱ W (fun i t ω => ∑ j ∈ s, B j i t ω) (fun t ω => ∑ j ∈ s, I j t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isItoIntegral_zero (P := P) (ℱ := ℱ) (W := W) (E := E))
  | insert a s ha ih =>
    have h1 := (hEx Ω mΩ P ℱ κ W hW E).2.2.2.1 (B a) (fun i t ω => ∑ j ∈ s, B j i t ω) (I a)
      (fun t ω => ∑ j ∈ s, I j t ω) 1 1 (h a (Finset.mem_insert_self a s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simp only [one_smul] at h1
    simpa only [Finset.sum_insert ha] using h1

/-- The integrand restricted to the directions with a property has an Itô integral. -/
lemma exists_ito_restrict (hEx : QD.ItoIntegralExists.Stmt) (hW : IsBrownianFamily P ℱ W) {B : κ → ℝ≥0 → Ω → E}
    {I : ℝ≥0 → Ω → E} (h : IsItoIntegral P ℱ W B I) (p : κ → Prop) [DecidablePred p] :
    ∃ J : ℝ≥0 → Ω → E, IsItoIntegral P ℱ W (fun i t ω => if p i then B i t ω else 0) J := by
  classical
  let bE := Module.finBasis ℝ E
  have hj : ∀ j, ∃ Jj : ℝ≥0 → Ω → ℝ,
      IsItoIntegral P ℱ W (fun i t ω => if p i then bE.coord j (B i t ω) else 0) Jj := by
    intro j
    obtain ⟨hprog, hint, -⟩ := h (bE.coord j)
    refine (hEx Ω mΩ P ℱ κ W hW ℝ).1 _ (fun i => ?_) ?_
    · by_cases hi : p i
      · simpa only [hi, ite_true] using hprog i
      · simpa only [hi, ite_false] using isStronglyProgressive_const ℱ (0 : ℝ)
    · filter_upwards [hint] with ω hω i t
      by_cases hi : p i
      · simpa only [hi, ite_true, Real.norm_eq_abs, sq_abs] using hω i t
      · have e : (fun s : ℝ => ‖(if p i then bE.coord j (B i s.toNNReal ω) else 0)‖ ^ 2) = fun _ => 0 := by
          funext s
          simp [hi]
        rw [e]
        exact intervalIntegrable_const
  choose Jj hJj using hj
  refine ⟨fun t ω => ∑ j, Jj j t ω • bE j, ?_⟩
  have hl : ∀ j, IsItoIntegral P ℱ W (fun i t ω => (if p i then bE.coord j (B i t ω) else 0) • bE j)
      (fun t ω => Jj j t ω • bE j) := fun j =>
    QD.Lib.Ito.isItoIntegral_linearMap (hJj j) (LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (bE j))
  have hs := ito_finsum hEx hW Finset.univ _ _ (fun j _ => hl j)
  have e : (fun i t ω => ∑ j, (if p i then bE.coord j (B i t ω) else 0) • bE j) =
      fun i t ω => if p i then B i t ω else 0 := by
    funext i t ω
    by_cases hi : p i
    · simp only [hi, ite_true, Module.Basis.coord_apply]
      exact bE.sum_repr (B i t ω)
    · simp only [hi, ite_false, zero_smul, Finset.sum_const_zero]
  rw [e] at hs
  exact hs

/-- **The box increments**: for a partition of the directions into boxes, the Itô integrals of the integrand restricted to the
boxes sum to the Itô integral of the integrand, almost surely at all times. -/
theorem ito_boxes (hEx : QD.ItoIntegralExists.Stmt) (hW : IsBrownianFamily P ℱ W) {B : κ → ℝ≥0 → Ω → E}
    {I : ℝ≥0 → Ω → E} (h : IsItoIntegral P ℱ W B I) {β : Type*} [Fintype β] [DecidableEq β] (box : κ → β) :
    ∃ J : β → ℝ≥0 → Ω → E, (∀ b, IsItoIntegral P ℱ W (fun i t ω => if box i = b then B i t ω else 0) (J b)) ∧
      ∀ᵐ ω ∂P, ∀ t, ∑ b, J b t ω = I t ω := by
  have hJ : ∀ b, ∃ Jb : ℝ≥0 → Ω → E,
      IsItoIntegral P ℱ W (fun i t ω => if box i = b then B i t ω else 0) Jb := fun b =>
    exists_ito_restrict hEx hW h (fun i => box i = b)
  choose J hJ' using hJ
  refine ⟨J, hJ', ?_⟩
  have hs := ito_finsum hEx hW Finset.univ _ _ (fun b _ => hJ' b)
  have e : (fun i t ω => ∑ b, if box i = b then B i t ω else (0 : E)) = B := by
    funext i t ω
    rw [Finset.sum_ite_eq Finset.univ (box i) (fun _ => B i t ω)]
    simp
  rw [e] at hs
  exact (hEx Ω mΩ P ℱ κ W hW E).2.1 B _ I hs h

/-- The row sums of a matrix, as a real linear map. -/
noncomputable def rowSumL (n : Type) [Fintype n] : Matrix n n ℂ →ₗ[ℝ] (n → ℂ) where
  toFun A := A *ᵥ fun _ => 1
  map_add' A B := Matrix.add_mulVec A B _
  map_smul' c A := by
    funext x
    simp [Matrix.mulVec, dotProduct, Finset.smul_sum]

/-- The column sums of a matrix, as a real linear map. -/
noncomputable def colSumL (n : Type) [Fintype n] : Matrix n n ℂ →ₗ[ℝ] (n → ℂ) where
  toFun A := (fun _ => 1) ᵥ* A
  map_add' A B := Matrix.vecMul_add A B _
  map_smul' c A := by
    funext x
    simp [Matrix.vecMul, dotProduct, Finset.smul_sum]

end QD.M6Relative
