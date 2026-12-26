module

public import QD.Proofs.M8Corner.Coeff
public import QD.Defs.M8.Count
public import QD.Lib.ItoTools
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Lemma 13.14, step 2: the Gaussian auxiliary rows

In a basis that starts with an orthonormal basis `U` of the range of `P'`, the auxiliary rows split into the pivot part
`(Z, b)` and an independent orthogonal part, and `w = (-b Z⁻¹, 1) A (1 - U U^*) Φ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix ComplexConjugate

namespace QD.M8Corner

/-! ### Changes of coordinates of the noise -/

/-- A real linear isometry of complex vectors, on the measure of any set of noises. -/
lemma measure_isometry_preimage {m n : Type*} [Fintype m] [Fintype n] (L : (m → ℂ) ≃ₗ[ℝ] (n → ℂ))
    (hL : ∀ x, ∑ j, ‖L x j‖ ^ 2 = ∑ i, ‖x i‖ ^ 2) (S : Set (n × Bool → ℝ)) :
    stdGaussianVec (n × Bool) S = stdGaussianVec (m × Bool) {g | reim (L (cg g)) ∈ S} := by
  set T : (m × Bool → ℝ) ≃ₗ[ℝ] (n × Bool → ℝ) := cgEquiv.trans (L.trans cgEquiv.symm) with hT
  set e := T.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv with he
  have h : (stdGaussianVec (m × Bool)).map e = stdGaussianVec (n × Bool) := map_isometry L hL
  rw [← h, e.map_apply]
  rfl

/-- The marginal of the noise along an injective family of coordinates. -/
lemma map_comp_injective {κ κ' : Type*} [Fintype κ] [Fintype κ'] {h : κ' → κ} (hh : Function.Injective h) :
    (stdGaussianVec κ).map (fun g => g ∘ h) = stdGaussianVec κ' := by
  classical
  have hm : Measurable fun g : κ → ℝ => g ∘ h := Measurable.of_eval fun i => measurable_pi_apply (h i)
  unfold stdGaussianVec
  refine (Measure.pi_eq fun t ht => ?_).symm
  set u : κ → Set ℝ := Function.extend h t fun _ => Set.univ with hu
  have e : (fun g : κ → ℝ => g ∘ h) ⁻¹' Set.univ.pi t = Set.univ.pi u := by
    ext g
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
    constructor
    · intro H i
      by_cases hi : ∃ a, h a = i
      · obtain ⟨a, rfl⟩ := hi
        rw [hu, hh.extend_apply]
        exact H a
      · rw [hu, Function.extend_apply' _ _ _ hi]
        trivial
    · intro H a
      have := H (h a)
      rwa [hu, hh.extend_apply] at this
  rw [Measure.map_apply hm (MeasurableSet.univ_pi ht), e, Measure.pi_pi]
  symm
  refine Fintype.prod_of_injective h hh _ _ (fun i hi => ?_) fun a => ?_
  · rw [hu, Function.extend_apply' _ _ _ (by simpa using hi)]
    exact measure_univ
  · rw [hu, hh.extend_apply]

/-- An isometry with `p` columns completes to a unitary. -/
lemma exists_unitary_extension {N : Type*} [Fintype N] [DecidableEq N] {p : ℕ} (U : Matrix N (Fin p) ℂ)
    (hU : Uᴴ * U = 1) :
    ∃ U2 : Matrix N (Fin (Fintype.card N - p)) ℂ,
      (Matrix.fromCols U U2)ᴴ * Matrix.fromCols U U2 = 1 ∧ Matrix.fromCols U U2 * (Matrix.fromCols U U2)ᴴ = 1 := by
  have hp : p ≤ Fintype.card N := by
    have h1 : (Uᴴ * U).rank ≤ Fintype.card N := (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height U)
    rwa [hU, Matrix.rank_one, Fintype.card_fin] at h1
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ N) = Fintype.card (Fin p ⊕ Fin (Fintype.card N - p)) := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  set v : Fin p ⊕ Fin (Fintype.card N - p) → EuclideanSpace ℂ N :=
    Sum.elim (fun j => WithLp.toLp 2 fun i => U i j) (fun _ => 0) with hv
  have hin : ∀ a b : Fin p, inner ℂ (v (.inl a)) (v (.inl b)) = if a = b then (1 : ℂ) else 0 := by
    intro a b
    have h1 := congrFun (congrFun hU a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [← h1, hv, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.conjTranspose_apply, mul_comm]
  have ho : Orthonormal ℂ ((Set.range (Sum.inl : Fin p → Fin p ⊕ Fin (Fintype.card N - p))).domRestrict v) := by
    classical
    rw [orthonormal_iff_ite]
    rintro ⟨x, a, rfl⟩ ⟨y, b, rfl⟩
    change inner ℂ (v (.inl a)) (v (.inl b)) = _
    rw [hin]
    by_cases h : a = b
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right h, ite_eq_right]
      exact fun h' => h (Sum.inl_injective (Subtype.ext_iff.1 h'))
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq hcard
  set Q : Matrix N (Fin p ⊕ Fin (Fintype.card N - p)) ℂ := Matrix.of fun i k => b k i with hQ
  have h1 : Qᴴ * Q = 1 := by
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h2 := (orthonormal_iff_ite.1 b.orthonormal) k l
    rw [PiLp.inner_apply] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hQ, Matrix.conjTranspose_apply, mul_comm]
  have e : Fin p ⊕ Fin (Fintype.card N - p) ≃ N :=
    Fintype.equivOfCardEq (by rw [← hcard, finrank_euclideanSpace])
  have hQe : Matrix.fromCols U (Q.submatrix id Sum.inr) = Q := by
    ext i k
    rcases k with j | r
    · rw [Matrix.fromCols_apply_inl, hQ, Matrix.of_apply, hb _ ⟨j, rfl⟩]
      rfl
    · rfl
  refine ⟨Q.submatrix id Sum.inr, ?_, ?_⟩
  · rw [hQe, h1]
  · rw [hQe]
    exact (Matrix.mul_eq_one_comm_of_equiv e.symm).2 h1

/-! ### The row `w` in the rotated coordinates -/

variable {N R : Type*} [Fintype N] [Fintype R] {p : ℕ}

/-- The auxiliary rows of the noise. -/
def auxRows {m : Type*} (g : (Fin (p + 1) × m) × Bool → ℝ) : Matrix (Fin (p + 1)) m ℂ :=
  Matrix.of fun a i => cg g (a, i)

/-- The pivot part of the rotated noise. -/
def pivotPart (g : (Fin (p + 1) × (Fin p ⊕ R)) × Bool → ℝ) : (Fin (p + 1) × Fin p) × Bool → ℝ :=
  fun x => g ((x.1.1, Sum.inl x.1.2), x.2)

/-- The row `w` in the rotated coordinates, `∑ₐ cₐ ∑ᵣ A(a, r) Vᵢ(r)`. -/
noncomputable def wRow (V : N → R → ℂ) (g : (Fin (p + 1) × (Fin p ⊕ R)) × Bool → ℝ) (i : N) : ℂ :=
  ∑ q : Fin (p + 1) × R, coeffRow (pivotPart g) q.1 * V i q.2 * cg g (q.1, Sum.inr q.2)

/-- The change of coordinates `A' ↦ A' Qᴴ` of the rows. -/
def rotRows [DecidableEq N] [DecidableEq R] (Q : Matrix N (Fin p ⊕ R) ℂ) (h1 : Qᴴ * Q = 1) (h2 : Q * Qᴴ = 1) :
    (Fin (p + 1) × (Fin p ⊕ R) → ℂ) ≃ₗ[ℝ] (Fin (p + 1) × N → ℂ) where
  toFun x q := (Q.map star *ᵥ fun k => x (q.1, k)) q.2
  invFun y q := ((Q.map star)ᴴ *ᵥ fun i => y (q.1, i)) q.2
  left_inv x := by
    have h : (Q.map star)ᴴ * Q.map star = 1 := by
      have e : (Q.map star)ᴴ * Q.map star = (Qᴴ * Q).map star := by
        ext i j
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
      rw [e, h1, Matrix.map_one _ (star_zero ℂ) (star_one ℂ)]
    funext q
    change ((Q.map star)ᴴ *ᵥ (Q.map star *ᵥ fun k => x (q.1, k))) q.2 = x q
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  right_inv y := by
    have h : Q.map star * (Q.map star)ᴴ = 1 := by
      have e : Q.map star * (Q.map star)ᴴ = (Q * Qᴴ).map star := by
        ext i j
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
      rw [e, h2, Matrix.map_one _ (star_zero ℂ) (star_one ℂ)]
    funext q
    change (Q.map star *ᵥ ((Q.map star)ᴴ *ᵥ fun i => y (q.1, i))) q.2 = y q
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  map_add' x y := by
    funext q
    exact congrFun (Matrix.mulVec_add (Q.map star) (fun k => x (q.1, k)) fun k => y (q.1, k)) q.2
  map_smul' c x := by
    funext q
    exact congrFun (Matrix.mulVec_smul (Q.map star) c fun k => x (q.1, k)) q.2

lemma sum_normSq_rotRows [DecidableEq N] [DecidableEq R] (Q : Matrix N (Fin p ⊕ R) ℂ) (h1 : Qᴴ * Q = 1)
    (h2 : Q * Qᴴ = 1) (x : Fin (p + 1) × (Fin p ⊕ R) → ℂ) :
    ∑ q, ‖rotRows Q h1 h2 x q‖ ^ 2 = ∑ q, ‖x q‖ ^ 2 := by
  have h : (Q.map star)ᴴ * Q.map star = 1 := by
    have e : (Q.map star)ᴴ * Q.map star = (Qᴴ * Q).map star := by
      ext i j
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
    rw [e, h1, Matrix.map_one _ (star_zero ℂ) (star_one ℂ)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => sum_normSq_mulVec _ h fun k => x (a, k)

lemma auxRows_rotRows [DecidableEq N] [DecidableEq R] (Q : Matrix N (Fin p ⊕ R) ℂ) (h1 : Qᴴ * Q = 1)
    (h2 : Q * Qᴴ = 1) (g : (Fin (p + 1) × (Fin p ⊕ R)) × Bool → ℝ) :
    auxRows (reim (rotRows Q h1 h2 (cg g))) = auxRows g * Qᴴ := by
  ext a i
  rw [auxRows, Matrix.of_apply, cg_reim, Matrix.mul_apply]
  change (Q.map star *ᵥ fun k => cg g (a, k)) i = ∑ k, cg g (a, k) * star (Q i k)
  exact Finset.sum_congr rfl fun k _ => mul_comm (star (Q i k)) (cg g (a, k))

lemma coeffRow_vecMul {l : Type*} (g : (Fin (p + 1) × Fin p) × Bool → ℝ) (X : Matrix (Fin (p + 1)) l ℂ) (i : l) :
    (coeffRow g ᵥ* X) i =
      X (Fin.last p) i - ((noiseB g ᵥ* (noiseZ g)⁻¹) ᵥ* X.submatrix Fin.castSucc id) i := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, coeffRow, Fin.snoc_castSucc, Fin.snoc_last,
    one_mul, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Matrix.submatrix_apply, id_eq]
  ring

/-- **The interpolation row of the rotated rows** is `wRow`, where `Z` is invertible. -/
lemma interpRow_rot [DecidableEq R] {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {η : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {E : Fin p → Λ × Fin M} {U : Matrix (Λ × Fin M) (Fin p) ℂ} {R' : Matrix (Fin p) (Fin p) ℂ} (hR : IsUnit R')
    (U2 : Matrix (Λ × Fin M) R ℂ) (hQ : (Matrix.fromCols U U2)ᴴ * Matrix.fromCols U U2 = 1)
    (hΦ : (((Real.sqrt η : ℝ) : ℂ) • G).submatrix id E = U * R')
    (g : (Fin (p + 1) × (Fin p ⊕ R)) × Bool → ℝ) (hZ : (noiseZ (pivotPart g)).det ≠ 0) :
    let A := auxRows g * (Matrix.fromCols U U2)ᴴ
    IsUnit (((A * (((Real.sqrt η : ℝ) : ℂ) • G)).submatrix Fin.castSucc id).submatrix id E) ∧
      M8.interpRow η G A E = wRow (fun i r => (U2ᴴ * (((Real.sqrt η : ℝ) : ℂ) • G)) r i) g := by
  intro A
  set Φ := ((Real.sqrt η : ℝ) : ℂ) • G with hΦd
  set A1 : Matrix (Fin (p + 1)) (Fin p) ℂ := Matrix.of fun a j => cg g (a, Sum.inl j) with hA1
  set A2 : Matrix (Fin (p + 1)) R ℂ := Matrix.of fun a r => cg g (a, Sum.inr r) with hA2
  have hAQ : A = A1 * Uᴴ + A2 * U2ᴴ := by
    have e : auxRows g = Matrix.fromCols A1 A2 := by
      ext a k
      rcases k with j | r <;> rfl
    change auxRows g * (Matrix.fromCols U U2)ᴴ = A1 * Uᴴ + A2 * U2ᴴ
    rw [e, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromCols_mul_fromRows]
  have hQQ : Uᴴ * U = 1 ∧ U2ᴴ * U = 0 := by
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mul_fromCols,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at hQ
    exact ⟨hQ.1, hQ.2.2.1⟩
  have hAU : A * U = A1 := by
    rw [hAQ, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hQQ.1, hQQ.2, Matrix.mul_one, Matrix.mul_zero,
      add_zero]
  have hAE : (A * Φ).submatrix id E = A1 * R' := by
    have e : (A * Φ).submatrix id E = A * Φ.submatrix id E := by
      ext a j
      rfl
    rw [e, hΦ, ← Matrix.mul_assoc, hAU]
  set Z := noiseZ (pivotPart g) with hZd
  set b := noiseB (pivotPart g) with hbd
  have hZR : ((A * Φ).submatrix Fin.castSucc id).submatrix id E = Z * R' := by
    ext a j
    exact congrFun (congrFun hAE a.castSucc) j
  have hwE : (A * Φ) (Fin.last p) ∘ E = b ᵥ* R' := by
    funext j
    exact congrFun (congrFun hAE (Fin.last p)) j
  have hZu : IsUnit Z := (Matrix.isUnit_iff_isUnit_det Z).2 (isUnit_iff_ne_zero.2 hZ)
  refine ⟨hZR ▸ hZu.mul hR, ?_⟩
  have hd : ((A * Φ) (Fin.last p) ∘ E) ᵥ* (((A * Φ).submatrix Fin.castSucc id).submatrix id E)⁻¹ = b ᵥ* Z⁻¹ := by
    rw [hwE, hZR, Matrix.mul_inv_rev, Matrix.vecMul_vecMul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv R' ((Matrix.isUnit_iff_isUnit_det R').1 hR), Matrix.one_mul]
  set c := coeffRow (pivotPart g) with hc
  have hcv : ∀ (X : Matrix (Fin (p + 1)) (Fin p) ℂ) (i : Fin p),
      (c ᵥ* X) i = X (Fin.last p) i - ((b ᵥ* Z⁻¹) ᵥ* X.submatrix Fin.castSucc id) i :=
    fun X i => coeffRow_vecMul (pivotPart g) X i
  have hcA : c ᵥ* A1 = 0 := by
    funext j
    rw [hcv A1 j]
    have e : A1.submatrix Fin.castSucc id = Z := by
      ext a k
      rfl
    rw [e, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul Z ((Matrix.isUnit_iff_isUnit_det Z).1 hZu),
      Matrix.vecMul_one]
    exact sub_self (b j)
  have hw : M8.interpRow η G A E = c ᵥ* (A * Φ) := by
    funext i
    rw [hc, coeffRow_vecMul, ← hbd, ← hZd]
    change (A * Φ) (Fin.last p) i - ((((A * Φ) (Fin.last p) ∘ E) ᵥ*
      (((A * Φ).submatrix Fin.castSucc id).submatrix id E)⁻¹) ᵥ* (A * Φ).submatrix Fin.castSucc id) i = _
    rw [hd]
  rw [hw]
  have e : c ᵥ* (A * Φ) = (c ᵥ* A2) ᵥ* (U2ᴴ * Φ) := by
    rw [hAQ, Matrix.add_mul, Matrix.vecMul_add, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.vecMul_vecMul c A1,
      hcA, Matrix.zero_vecMul, zero_add, ← Matrix.vecMul_vecMul]
  rw [e]
  funext i
  simp only [wRow, Fintype.sum_prod_type, Matrix.vecMul, dotProduct, ← hc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hA2, Matrix.of_apply]
  ring

end QD.M8Corner
