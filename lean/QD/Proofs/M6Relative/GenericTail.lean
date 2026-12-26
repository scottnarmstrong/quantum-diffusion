module

public import QD.Lib.Walk
public import QD.Lib.Ito
public import QD.Proofs.M6Relative.GenericBoxes
public import QD.Proofs.M6Relative.RealMax

/-!
# Lemma 10.7, Steps 3–4 (generic, for `C°` and `𝒞`): the parts of a box increment outside the enlargements (proof of Lemma 10.7)

"Fix `o ∈ Λ'` and split `Y_{Λ'}` into parts anchored at `o`, according as both sites are in the first enlargement, both are in
the second but not both in the first, or one lies outside the second. For each tail entry, (10.22) and integration of the
drift give at most `CM^{0.48}` times the coefficient error of Step 3 times the number of groups in the box."

`trim U Z = P_U Z P_U` keeps the entries with both sites in `U`; it is a contraction (`norm_trim_le`). The middle part of a box
increment is `trim U₂ - trim U₁` of it, the outer part `Z - trim U₂ Z`; both are linear, of norm at most twice the norm, and vanish
on matrices supported in `U₁ × U₁` (resp. `U₂ × U₂`, for `U₁ ⊆ U₂`). Hence their coefficients are the approximation errors of
Step 3. `cut_increments`: a box-dependent linear map applied to the box increments is again a family of box increments
(`QD.Lib.Ito.isItoIntegral_linearMap`, the integral commutes with it), so `box_increments` bounds it at all live times at once.
`sum_entries_le`: the sum of the absolute entries over a set of pairs is at most the number of pairs times the norm of any matrix
with the same entries there.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.M6Relative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The projection on the sites of `Λ` in `U`. -/
noncomputable def projOn (U : Finset (Fin 3 → ℤ)) : Matrix Λ Λ ℂ :=
  Matrix.diagonal fun x => if x.1 ∈ U then 1 else 0

/-- `Z ↦ P_U Z P_U` on site matrices written as functions. -/
noncomputable def trim (U : Finset (Fin 3 → ℤ)) : (Λ → Λ → ℂ) →L[ℝ] (Λ → Λ → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z => Matrix.of.symm (projOn U * Matrix.of Z * projOn U)
      map_add' := fun Z Z' => by
        change Matrix.of.symm (projOn U * (Matrix.of Z + Matrix.of Z') * projOn U) = _
        rw [Matrix.mul_add, Matrix.add_mul]
        rfl
      map_smul' := fun c Z => by
        change Matrix.of.symm (projOn U * (c • Matrix.of Z) * projOn U) = _
        rw [Matrix.mul_smul, Matrix.smul_mul]
        rfl }

lemma trim_apply (U : Finset (Fin 3 → ℤ)) (Z : Λ → Λ → ℂ) (x y : Λ) :
    trim U Z x y = if x.1 ∈ U ∧ y.1 ∈ U then Z x y else 0 := by
  change ((projOn U * Matrix.of Z * projOn U : Matrix Λ Λ ℂ)) x y = _
  simp only [projOn, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  split_ifs with h1 h2 h3 <;> simp_all

lemma norm_trim_le (U : Finset (Fin 3 → ℤ)) (Z : Λ → Λ → ℂ) :
    ‖(Matrix.of (trim U Z) : Matrix Λ Λ ℂ)‖ ≤ ‖(Matrix.of Z : Matrix Λ Λ ℂ)‖ := by
  have hP : ‖(projOn U : Matrix Λ Λ ℂ)‖ ≤ 1 :=
    QD.Lib.Coeff.norm_diagonal_le_of zero_le_one fun x => by split_ifs <;> simp
  change ‖projOn U * Matrix.of Z * projOn U‖ ≤ _
  have h0 := norm_nonneg (Matrix.of Z : Matrix Λ Λ ℂ)
  calc ‖projOn U * Matrix.of Z * projOn U‖ ≤ ‖projOn U * Matrix.of Z‖ * ‖(projOn U : Matrix Λ Λ ℂ)‖ := norm_mul_le _ _
    _ ≤ (‖(projOn U : Matrix Λ Λ ℂ)‖ * ‖(Matrix.of Z : Matrix Λ Λ ℂ)‖) * 1 :=
        mul_le_mul (norm_mul_le _ _) hP (norm_nonneg _) (by positivity)
    _ ≤ 1 * ‖(Matrix.of Z : Matrix Λ Λ ℂ)‖ * 1 := by gcongr
    _ = _ := by ring

/-- `trim U` fixes the matrices supported in `U × U`. -/
lemma trim_of_supp {U : Finset (Fin 3 → ℤ)} {Z : Λ → Λ → ℂ} (h : ∀ x y, Z x y ≠ 0 → x.1 ∈ U ∧ y.1 ∈ U) :
    trim U Z = Z := by
  funext x y
  rw [trim_apply]
  split_ifs with hxy
  · rfl
  · by_contra hne
    exact hxy (h x y (Ne.symm hne))

/-- The middle part `trim U₂ - trim U₁`. -/
noncomputable def midCut (U₁ U₂ : Finset (Fin 3 → ℤ)) : (Λ → Λ → ℂ) →L[ℝ] (Λ → Λ → ℂ) :=
  trim U₂ - trim U₁

/-- The outer part `1 - trim U₂`. -/
noncomputable def outCut (U₂ : Finset (Fin 3 → ℤ)) : (Λ → Λ → ℂ) →L[ℝ] (Λ → Λ → ℂ) :=
  ContinuousLinearMap.id ℝ _ - trim U₂

lemma norm_sub_trim_le {A B : Λ → Λ → ℂ} (hB : ‖(Matrix.of B : Matrix Λ Λ ℂ)‖ ≤ ‖(Matrix.of A : Matrix Λ Λ ℂ)‖) :
    ‖(Matrix.of (A - B) : Matrix Λ Λ ℂ)‖ ≤ 2 * ‖(Matrix.of A : Matrix Λ Λ ℂ)‖ := by
  change ‖(Matrix.of A : Matrix Λ Λ ℂ) - Matrix.of B‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  linarith

lemma norm_midCut_le (U₁ U₂ : Finset (Fin 3 → ℤ)) (Z : Λ → Λ → ℂ) :
    ‖(Matrix.of (midCut U₁ U₂ Z) : Matrix Λ Λ ℂ)‖ ≤ 2 * ‖(Matrix.of Z : Matrix Λ Λ ℂ)‖ := by
  change ‖(Matrix.of (trim U₂ Z) : Matrix Λ Λ ℂ) - Matrix.of (trim U₁ Z)‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_trim_le U₂ Z, norm_trim_le U₁ Z]

lemma norm_outCut_le (U₂ : Finset (Fin 3 → ℤ)) (Z : Λ → Λ → ℂ) :
    ‖(Matrix.of (outCut U₂ Z) : Matrix Λ Λ ℂ)‖ ≤ 2 * ‖(Matrix.of Z : Matrix Λ Λ ℂ)‖ :=
  norm_sub_trim_le (norm_trim_le U₂ Z)

/-- The middle part only sees the error of an approximant supported in `U₁ × U₁`. -/
lemma norm_midCut_le_of_approx {U₁ U₂ : Finset (Fin 3 → ℤ)} (hU : U₁ ⊆ U₂) {Z Z' : Λ → Λ → ℂ}
    (h : ∀ x y, Z' x y ≠ 0 → x.1 ∈ U₁ ∧ y.1 ∈ U₁) :
    ‖(Matrix.of (midCut U₁ U₂ Z) : Matrix Λ Λ ℂ)‖ ≤ 2 * ‖(Matrix.of (Z - Z') : Matrix Λ Λ ℂ)‖ := by
  have h0 : midCut U₁ U₂ Z' = 0 := by
    change trim U₂ Z' - trim U₁ Z' = 0
    rw [trim_of_supp h, trim_of_supp fun x y hxy => ⟨hU (h x y hxy).1, hU (h x y hxy).2⟩, sub_self]
  have e : midCut U₁ U₂ Z = midCut U₁ U₂ (Z - Z') := by rw [map_sub, h0, sub_zero]
  rw [e]
  exact norm_midCut_le U₁ U₂ _

/-- The outer part only sees the error of an approximant supported in `U₂ × U₂`. -/
lemma norm_outCut_le_of_approx {U₂ : Finset (Fin 3 → ℤ)} {Z Z' : Λ → Λ → ℂ}
    (h : ∀ x y, Z' x y ≠ 0 → x.1 ∈ U₂ ∧ y.1 ∈ U₂) :
    ‖(Matrix.of (outCut U₂ Z) : Matrix Λ Λ ℂ)‖ ≤ 2 * ‖(Matrix.of (Z - Z') : Matrix Λ Λ ℂ)‖ := by
  have h0 : outCut U₂ Z' = 0 := by
    change Z' - trim U₂ Z' = 0
    rw [trim_of_supp h, sub_self]
  have e : outCut U₂ Z = outCut U₂ (Z - Z') := by rw [map_sub, h0, sub_zero]
  rw [e]
  exact norm_outCut_le U₂ _

lemma midCut_apply {U₁ U₂ : Finset (Fin 3 → ℤ)} (Z : Λ → Λ → ℂ) {x y : Λ} (h₂ : x.1 ∈ U₂ ∧ y.1 ∈ U₂)
    (h₁ : ¬(x.1 ∈ U₁ ∧ y.1 ∈ U₁)) : midCut U₁ U₂ Z x y = Z x y := by
  change trim U₂ Z x y - trim U₁ Z x y = _
  rw [trim_apply, trim_apply]
  split_ifs
  simp_all

lemma outCut_apply {U₂ : Finset (Fin 3 → ℤ)} (Z : Λ → Λ → ℂ) {x y : Λ} (h₂ : ¬(x.1 ∈ U₂ ∧ y.1 ∈ U₂)) :
    outCut U₂ Z x y = Z x y := by
  change Z x y - trim U₂ Z x y = _
  rw [trim_apply]
  split_ifs
  simp_all

/-- The sum of the absolute entries over a set of pairs where `Z` agrees with `Z'` is at most the number of pairs times `‖Z'‖`. -/
lemma sum_entries_le (s : Finset (Λ × Λ)) {Z Z' : Λ → Λ → ℂ} (h : ∀ p ∈ s, Z' p.1 p.2 = Z p.1 p.2) :
    ∑ p ∈ s, ‖Z p.1 p.2‖ ≤ s.card * ‖(Matrix.of Z' : Matrix Λ Λ ℂ)‖ := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [← h p hp]
  exact QD.Lib.Walk.norm_entry_le_norm (Matrix.of Z') p.1 p.2

/-- The variance of a family is at most the sum of the squared norms. -/
lemma familyVariance_le_sum_sq {κ n : Type*} [Fintype κ] [Fintype n] [DecidableEq n] (B : κ → Matrix n n ℂ) :
    familyVariance B ≤ ∑ i, ‖B i‖ ^ 2 := by
  have h1 : ‖∑ i, B i * (B i)ᴴ‖ ≤ ∑ i, ‖B i‖ ^ 2 := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    refine (norm_mul_le _ _).trans (le_of_eq ?_)
    rw [← Matrix.star_eq_conjTranspose, norm_star, sq])
  have h2 : ‖∑ i, (B i)ᴴ * B i‖ ≤ ∑ i, ‖B i‖ ^ 2 := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    refine (norm_mul_le _ _).trans (le_of_eq ?_)
    rw [← Matrix.star_eq_conjTranspose, norm_star, sq])
  exact max_le h1 h2

/-- **Box-dependent linear images of the box increments are small at all live times at once** (`box_increments` for the
images). -/
theorem cut_increments (hMax : QD.M6MaximumClaim.Stmt) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianFamily P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice)) {β : Type} [Fintype β] [DecidableEq β]
    (box : Root Λ → β) (L : β → (Λ → Λ → ℂ) →L[ℝ] (Λ → Λ → ℂ)) {B B₀ : CubeDirection Λ M → ℝ≥0 → Ω → (Λ → Λ → ℂ)}
    {J D : β → ℝ≥0 → Ω → (Λ → Λ → ℂ)} (σ : Ω → ℝ≥0) {s₀ s₁ : ℝ≥0} (hs : s₀ ≤ s₁)
    (hJ : ∀ b, IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice)
      (fun ι t ω => if box ι.root = b then B ι t ω else 0) (J b))
    (hB : ∀ᵐ ω ∂P, ∀ ι t, B ι t ω = if s₀ ≤ t ∧ t ≤ s₁ ∧ t ≤ σ ω then B₀ ι t ω else 0) {a d u : ℝ} (ha : 0 < a)
    (hu : 0 < u)
    (hvar : ∀ᵐ ω ∂P, ∀ t, s₀ ≤ t → t ≤ s₁ → t ≤ σ ω → ∀ b,
      familyVariance (fun ι => (Matrix.of (L b (if box ι.root = b then B₀ ι t ω else 0)) : Matrix Λ Λ ℂ)) ≤ a)
    (hd : ∀ᵐ ω ∂P, ∀ t, s₀ ≤ t → t ≤ s₁ → t ≤ σ ω → ∀ b, ‖(Matrix.of (L b (D b t ω)) : Matrix Λ Λ ℂ)‖ ≤ d)
    (hint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s₁ → t ≤ σ ω → ∀ b,
      IntervalIntegrable (fun r : ℝ => D b r.toNNReal ω) volume s₀ t) :
    ∃ E : Set Ω, P E ≤ ENNReal.ofReal (Fintype.card β * (2 * Fintype.card Λ) * Real.exp (-(u ^ 2) / 2)) ∧
      ∀ᵐ ω ∂P, ω ∉ E → ∀ t, s₀ ≤ t → t ≤ s₁ → t ≤ σ ω → ∀ b,
        ‖(Matrix.of (L b (J b t ω - J b s₀ ω + timeIntegral (fun r => D b r ω) s₀ t)) : Matrix Λ Λ ℂ)‖ ≤
          u * √(((s₁ : ℝ) - s₀) * a) + d * ((t : ℝ) - s₀) := by
  have ecut : ∀ (b : β) (F : CubeDirection Λ M → Λ → Λ → ℂ) (ι : CubeDirection Λ M),
      (if box ι.root = b then L (box ι.root) (F ι) else 0) = L b (if box ι.root = b then F ι else 0) := by
    intro b F ι
    split_ifs with h
    · rw [h]
    · rw [map_zero]
  have hJ' : ∀ b, IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice)
      (fun ι t ω => if box ι.root = b then L (box ι.root) (B ι t ω) else 0) (fun t ω => L b (J b t ω)) := by
    intro b
    have h := QD.Lib.Ito.isItoIntegral_linearMap (hJ b) (L b).toLinearMap
    have e : (fun ι t ω => if box ι.root = b then L (box ι.root) (B ι t ω) else 0) =
        fun ι t ω => (L b).toLinearMap (if box ι.root = b then B ι t ω else 0) := by
      funext ι t ω
      exact ecut b (fun ι => B ι t ω) ι
    rw [e]
    exact h
  have hB' : ∀ᵐ ω ∂P, ∀ ι t, L (box ι.root) (B ι t ω) =
      if s₀ ≤ t ∧ t ≤ s₁ ∧ t ≤ σ ω then L (box ι.root) (B₀ ι t ω) else 0 := by
    filter_upwards [hB] with ω hω ι t
    rw [hω ι t]
    split_ifs
    · rfl
    · exact map_zero _
  have hvar' : ∀ᵐ ω ∂P, ∀ t, s₀ ≤ t → t ≤ s₁ → t ≤ σ ω → ∀ b,
      familyVariance (fun ι => (Matrix.of (if box ι.root = b then L (box ι.root) (B₀ ι t ω) else 0) :
        Matrix Λ Λ ℂ)) ≤ a := by
    filter_upwards [hvar] with ω hω t h0 h1 h2 b
    have e : (fun ι => (Matrix.of (if box ι.root = b then L (box ι.root) (B₀ ι t ω) else 0) : Matrix Λ Λ ℂ)) =
        fun ι => (Matrix.of (L b (if box ι.root = b then B₀ ι t ω else 0)) : Matrix Λ Λ ℂ) := by
      funext ι
      rw [ecut b (fun ι => B₀ ι t ω) ι]
    rw [e]
    exact hω t h0 h1 h2 b
  have hint' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s₁ → t ≤ σ ω → ∀ b,
      IntervalIntegrable (fun r : ℝ => L b (D b r.toNNReal ω)) volume s₀ t := by
    filter_upwards [hint] with ω hω t h0 h1 h2 b
    have h := hω t h0 h1 h2 b
    exact ⟨(L b).integrable_comp h.1, (L b).integrable_comp h.2⟩
  obtain ⟨E, hE, hbd⟩ := box_increments hMax hW box (B := fun ι t ω => L (box ι.root) (B ι t ω))
    (B₀ := fun ι t ω => L (box ι.root) (B₀ ι t ω)) (J := fun b t ω => L b (J b t ω))
    (D := fun b t ω => L b (D b t ω)) σ hs hJ' hB' ha hu hvar' hd hint'
  refine ⟨E, hE, ?_⟩
  filter_upwards [hbd, hint] with ω hω hiω hE' t h0 h1 h2 b
  have e : L b (J b t ω - J b s₀ ω + timeIntegral (fun r => D b r ω) s₀ t) =
      L b (J b t ω) - L b (J b s₀ ω) + timeIntegral (fun r => L b (D b r ω)) s₀ t := by
    rw [map_add, map_sub]
    congr 1
    exact ((L b).intervalIntegral_comp_comm (hiω t h0 h1 h2 b)).symm
  rw [e]
  exact hω hE' t h0 h1 h2 b

end QD.M6Relative
