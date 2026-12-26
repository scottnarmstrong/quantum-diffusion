module

public import QD.Proofs.M5Directions.Gauss
public import QD.Proofs.M5Directions.Eig
public import QD.Proofs.M5Directions.Decouple
public import QD.Defs.M5.Gaussian

/-!
# Exposed Gaussian columns

For disjoint sets `R` (rows) and `Bc` (exposed columns) of coordinates, the vector `(∑_{b ∈ Bc} H'_{ab} c_b)_{a ∈ R}` is a linear
image of the noise on the pairs joining `R` and `Bc` alone, a circular Gaussian with covariance
`diag(∑_b sd_{ab}² |c_b|²)` (proof of Proposition 9.2, `530`). With (9.29) this bounds the probability that a linear
image of it is small, conditionally on all other noise.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder

namespace QD.M5Directions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The pairs joining `R` and `Bc`, in either order. -/
def colPair (R Bc : Finset ι) (k : ι × ι) : Prop :=
  (k.1 ∈ R ∧ k.2 ∈ Bc) ∨ (k.1 ∈ Bc ∧ k.2 ∈ R)

instance instDecidablePredColPair (R Bc : Finset ι) : DecidablePred (colPair R Bc) := fun _ => by
  unfold colPair; infer_instance

/-- The exposed column vector `a ↦ ∑_{b ∈ Bc} H'_{ab} c_b` on the rows `R`, as a real-linear function of the noise. -/
noncomputable def colLin (sd : ι → ι → ℝ) (R Bc : Finset ι) (c : ι → ℂ) : (ι × ι → ℝ) →ₗ[ℝ] (ι → ℂ) where
  toFun g a := if a ∈ R then ∑ b ∈ Bc, gaussMatOfNoise sd g a b * c b else 0
  map_add' g h := by
    funext a
    by_cases ha : a ∈ R
    · simp only [ha, ↓reduceIte, Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [gaussMatOfNoise, Pi.add_apply]
      push_cast
      ring
    · simp [ha]
  map_smul' r g := by
    funext a
    by_cases ha : a ∈ R
    · simp only [ha, ↓reduceIte, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [gaussMatOfNoise, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
      push_cast
      ring
    · simp [ha]

/-- The noise on the pairs of `p`, extended by zero, as a real-linear map. -/
noncomputable def joinZero {κ : Type*} (p : κ → Prop) [DecidablePred p] : ({k // p k} → ℝ) →ₗ[ℝ] (κ → ℝ) where
  toFun f k := if hk : p k then f ⟨k, hk⟩ else 0
  map_add' f h := by
    funext k
    by_cases hk : p k <;> simp [hk]
  map_smul' r f := by
    funext k
    by_cases hk : p k <;> simp [hk]

omit [Fintype ι] in
/-- The exposed column depends only on the noise of the joining pairs. -/
lemma colLin_joinNoise (sd : ι → ι → ℝ) {R Bc : Finset ι} (c : ι → ℂ) (f : {k // colPair R Bc k} → ℝ)
    (h : {k // ¬ colPair R Bc k} → ℝ) :
    colLin sd R Bc c (joinNoise (colPair R Bc) f h) = colLin sd R Bc c (joinZero (colPair R Bc) f) := by
  funext a
  by_cases ha : a ∈ R
  · simp only [colLin, LinearMap.coe_mk, AddHom.coe_mk, ha, ↓reduceIte]
    refine Finset.sum_congr rfl fun b hb => ?_
    have h1 : colPair R Bc (a, b) := Or.inl ⟨ha, hb⟩
    have h2 : colPair R Bc (b, a) := Or.inr ⟨hb, ha⟩
    simp only [gaussMatOfNoise, joinNoise_apply, joinZero, LinearMap.coe_mk, AddHom.coe_mk, h1, h2, ↓reduceDIte]
  · simp [colLin, ha]

omit [Fintype ι] in
lemma joinZero_single {R Bc : Finset ι} (k : {k // colPair R Bc k}) :
    joinZero (colPair R Bc) (fun j => if k = j then (1 : ℝ) else 0) = fun k' => if k.1 = k' then 1 else 0 := by
  funext k'
  by_cases hk : colPair R Bc k'
  · simp only [joinZero, LinearMap.coe_mk, AddHom.coe_mk, hk, ↓reduceDIte, Subtype.ext_iff]
  · have : k.1 ≠ k' := fun h => hk (h ▸ k.2)
    simp [joinZero, hk, this]

lemma dot_colLin_single_left (sd : ι → ι → ℝ) {R Bc : Finset ι} (hRB : Disjoint R Bc) (c t : ι → ℂ) {a₀ b₀ : ι}
    (ha₀ : a₀ ∈ R) (hb₀ : b₀ ∈ Bc) :
    star t ⬝ᵥ colLin sd R Bc c (fun k => if (a₀, b₀) = k then 1 else 0) =
      star (t a₀) * c b₀ * ((sd a₀ b₀ / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
  have hne : ∀ x, x ∈ R → x ∈ Bc → False := fun x h1 h2 => Finset.disjoint_left.1 hRB h1 h2
  simp only [dotProduct, colLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.star_apply]
  rw [Finset.sum_eq_single a₀]
  · rw [ite_eq_left ha₀, Finset.sum_eq_single b₀]
    · have h1 : ¬ ((a₀, b₀) = (b₀, a₀)) := fun h => hne a₀ ha₀ (by rw [Prod.mk.injEq] at h; rw [h.1]; exact hb₀)
      simp only [gaussMatOfNoise, ↓reduceIte, h1]
      push_cast
      ring
    · intro b hb hbb
      have h1 : ¬ ((a₀, b₀) = (a₀, b)) := fun h => hbb (by rw [Prod.mk.injEq] at h; exact h.2.symm)
      have h2 : ¬ ((a₀, b₀) = (b, a₀)) := fun h => hne a₀ ha₀ (by rw [Prod.mk.injEq] at h; rw [h.1]; exact hb)
      simp [gaussMatOfNoise, h1, h2]
    · intro h; exact absurd hb₀ h
  · intro a _ haa
    by_cases ha : a ∈ R
    · rw [ite_eq_left ha]
      refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b hb => ?_))
      have h1 : ¬ ((a₀, b₀) = (a, b)) := fun h => haa (by rw [Prod.mk.injEq] at h; exact h.1.symm)
      have h2 : ¬ ((a₀, b₀) = (b, a)) := fun h => hne a₀ ha₀ (by rw [Prod.mk.injEq] at h; rw [h.1]; exact hb)
      simp [gaussMatOfNoise, h1, h2]
    · simp [ha]
  · intro h; exact absurd (Finset.mem_univ a₀) h

lemma dot_colLin_single_right (sd : ι → ι → ℝ) {R Bc : Finset ι} (hRB : Disjoint R Bc) (c t : ι → ℂ) {a₀ b₀ : ι}
    (ha₀ : a₀ ∈ R) (hb₀ : b₀ ∈ Bc) :
    star t ⬝ᵥ colLin sd R Bc c (fun k => if (b₀, a₀) = k then 1 else 0) =
      star (t a₀) * c b₀ * ((sd a₀ b₀ / 2 : ℝ) : ℂ) * (1 - Complex.I) := by
  have hne : ∀ x, x ∈ R → x ∈ Bc → False := fun x h1 h2 => Finset.disjoint_left.1 hRB h1 h2
  simp only [dotProduct, colLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.star_apply]
  rw [Finset.sum_eq_single a₀]
  · rw [ite_eq_left ha₀, Finset.sum_eq_single b₀]
    · have h1 : ¬ ((b₀, a₀) = (a₀, b₀)) := fun h => hne a₀ ha₀ (by rw [Prod.mk.injEq] at h; rw [← h.1]; exact hb₀)
      simp only [gaussMatOfNoise, ↓reduceIte, h1]
      push_cast
      ring
    · intro b hb hbb
      have h1 : ¬ ((b₀, a₀) = (a₀, b)) := fun h => hne a₀ ha₀ (by rw [Prod.mk.injEq] at h; rw [← h.1]; exact hb₀)
      have h2 : ¬ ((b₀, a₀) = (b, a₀)) := fun h => hbb (by rw [Prod.mk.injEq] at h; exact h.1.symm)
      simp [gaussMatOfNoise, h1, h2]
    · intro h; exact absurd hb₀ h
  · intro a _ haa
    by_cases ha : a ∈ R
    · rw [ite_eq_left ha]
      refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b hb => ?_))
      have h1 : ¬ ((b₀, a₀) = (a, b)) := fun h => hne a ha (by rw [Prod.mk.injEq] at h; rw [← h.1]; exact hb₀)
      have h2 : ¬ ((b₀, a₀) = (b, a)) := fun h => haa (by rw [Prod.mk.injEq] at h; exact h.2.symm)
      simp [gaussMatOfNoise, h1, h2]
    · simp [ha]
  · intro h; exact absurd (Finset.mem_univ a₀) h

lemma re_sq_add_re_sq (w : ℂ) : (w * (1 + Complex.I)).re ^ 2 + (w * (1 - Complex.I)).re ^ 2 = 2 * ‖w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.I_re, Complex.add_im, Complex.one_im,
    Complex.I_im, Complex.sub_re, Complex.sub_im]
  ring

/-- The quadratic form of the exposed column: that of a circular Gaussian with covariance `diag(∑_b sd_{ab}² |c_b|²)`. -/
lemma colLin_quad (sd : ι → ι → ℝ) {R Bc : Finset ι} (hRB : Disjoint R Bc) (c t : ι → ℂ) :
    ∑ k : {k // colPair R Bc k},
        (star t ⬝ᵥ colLin sd R Bc c (joinZero (colPair R Bc) (fun j => if k = j then 1 else 0))).re ^ 2 =
      (∑ a ∈ R, (∑ b ∈ Bc, sd a b ^ 2 * ‖c b‖ ^ 2) * ‖t a‖ ^ 2) / 2 := by
  simp_rw [joinZero_single]
  rw [← Finset.sum_subtype (Finset.univ.filter (colPair R Bc)) (by simp)
    (fun k => (star t ⬝ᵥ colLin sd R Bc c (fun k' => if k = k' then 1 else 0)).re ^ 2)]
  have hfil : Finset.univ.filter (colPair R Bc) = R ×ˢ Bc ∪ Bc ×ˢ R := by
    ext ⟨a, b⟩
    simp [colPair]
  have hdis : Disjoint (R ×ˢ Bc) (Bc ×ˢ R) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    exact Finset.disjoint_left.1 hRB (Finset.mem_product.1 h1).1 (Finset.mem_product.1 h2).1
  rw [hfil, Finset.sum_union hdis, Finset.sum_product, Finset.sum_product, Finset.sum_comm (s := Bc),
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [dot_colLin_single_left sd hRB c t ha hb, dot_colLin_single_right sd hRB c t ha hb, re_sq_add_re_sq]
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
  rw [mul_pow, mul_pow, div_pow, sq_abs]
  ring

/-- A form `≥ t` on all vectors: all eigenvalues are `≥ t`. -/
lemma card_le_eigCountAtLeast {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ} (hA : A.IsHermitian) {t : ℝ}
    (hform : ∀ x : m → ℂ, t * ∑ i, ‖x i‖ ^ 2 ≤ (star x ⬝ᵥ (A *ᵥ x)).re) : Fintype.card m ≤ eigCountAtLeast A t := by
  classical
  unfold eigCountAtLeast
  rw [Finset.filter_true_of_mem fun j hj => ?_, Finset.card_range]
  rw [Finset.mem_range] at hj
  rw [eigDesc_succ_eq hA j hj]
  refine le_eigenvalues₀_of_form hA (fun x => ?_) _
  rw [QD.Lib.MatrixBasics.star_dotProduct_self, Complex.ofReal_re]
  exact hform x

/-- (9.29) for a linear image `T 𝒲 c` of an exposed column, conditionally on the other noise `h`: if the covariance
`T diag(∑_b sd_{ab}² |c_b|²) T^*` is `≥ σ²`, the probability that `‖T 𝒲 c‖ ≤ ε` is at most `(e ε² / (q σ²))^q`, `q` the
dimension of the target. -/
theorem col_ball_le (hB : QD.M5BallClaim.Stmt) {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
    (sd : ι → ι → ℝ) {R Bc : Finset ι} (hRB : Disjoint R Bc) (c : ι → ℂ) (T : Matrix m ι ℂ) {σ ε : ℝ} (hσ : 0 < σ)
    (hε : 0 < ε) (hm : 1 ≤ Fintype.card m)
    (hcov : ∀ x : m → ℂ, σ ^ 2 * ∑ i, ‖x i‖ ^ 2 ≤
      ∑ a ∈ R, (∑ b ∈ Bc, sd a b ^ 2 * ‖c b‖ ^ 2) * ‖(Tᴴ *ᵥ x) a‖ ^ 2)
    (h : {k // ¬ colPair R Bc k} → ℝ) :
    noiseLaw {k // colPair R Bc k}
        {f | ∑ i, ‖(T *ᵥ colLin sd R Bc c (joinNoise (colPair R Bc) f h)) i‖ ^ 2 ≤ ε ^ 2} ≤
      ENNReal.ofReal ((Real.exp 1 * ε ^ 2 / (Fintype.card m * σ ^ 2)) ^ Fintype.card m) := by
  classical
  set L := (colLin sd R Bc c).comp (joinZero (colPair R Bc)) with hL
  set v : {k // colPair R Bc k} → m → ℂ := fun k => T *ᵥ L (fun j => if k = j then 1 else 0) with hv
  have hexp : ∀ f, T *ᵥ colLin sd R Bc c (joinNoise (colPair R Bc) f h) = ∑ k, f k • v k := by
    intro f
    rw [colLin_joinNoise, show colLin sd R Bc c (joinZero (colPair R Bc) f) = L f from rfl,
      LinearMap.pi_apply_eq_sum_univ L f, Matrix.mulVec_sum]
    simp only [hv, Matrix.mulVec_smul]
  set d : ι → ℝ := fun a => if a ∈ R then ∑ b ∈ Bc, sd a b ^ 2 * ‖c b‖ ^ 2 else 0 with hd
  have hd0 : ∀ a, 0 ≤ d a := fun a => by
    simp only [hd]; split_ifs <;> positivity
  set D : Matrix ι ι ℂ := Matrix.diagonal fun a => (d a : ℂ) with hD
  have hDpsd : D.PosSemidef :=
    Matrix.PosSemidef.diagonal fun a => by simpa only [Pi.zero_apply, Complex.zero_le_real] using hd0 a
  set Cov := T * D * Tᴴ with hCov
  have hCovpsd : Cov.PosSemidef := hDpsd.mul_mul_conjTranspose_same T
  have hform : ∀ x : m → ℂ, (star x ⬝ᵥ (Cov *ᵥ x)).re = ∑ a ∈ R, (∑ b ∈ Bc, sd a b ^ 2 * ‖c b‖ ^ 2) *
      ‖(Tᴴ *ᵥ x) a‖ ^ 2 := by
    intro x
    rw [hCov, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      show star x ᵥ* T = star (Tᴴ *ᵥ x) by rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]]
    set y := Tᴴ *ᵥ x
    rw [hD]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    rw [← Finset.sum_subset (Finset.subset_univ R) (fun a _ ha => by simp [hd, ha])]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [show (star (y a) * ((d a : ℂ) * y a)) = ((d a * ‖y a‖ ^ 2 : ℝ) : ℂ) by
      rw [Complex.ofReal_mul, mul_left_comm, Complex.star_def, mul_comm ((starRingEnd ℂ) (y a)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq], Complex.ofReal_re]
    simp [hd, ha]
  have hquad : ∀ x : m → ℂ, ∑ k, (star x ⬝ᵥ v k).re ^ 2 = (star x ⬝ᵥ (Cov *ᵥ x)).re / 2 := by
    intro x
    have : ∀ k, star x ⬝ᵥ v k = star (Tᴴ *ᵥ x) ⬝ᵥ L (fun j => if k = j then 1 else 0) := fun k => by
      rw [hv, Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    simp_rw [this]
    rw [hform, ← colLin_quad sd hRB c (Tᴴ *ᵥ x)]
    rfl
  have hcount : Fintype.card m ≤ eigCountAtLeast Cov (σ ^ 2) :=
    card_le_eigCountAtLeast hCovpsd.1 fun x => by rw [hform]; exact hcov x
  have hset : {f : {k // colPair R Bc k} → ℝ |
      ∑ i, ‖(T *ᵥ colLin sd R Bc c (joinNoise (colPair R Bc) f h)) i‖ ^ 2 ≤ ε ^ 2} =
      {f | ∑ i, ‖(∑ k, f k • v k) i‖ ^ 2 ≤ ε ^ 2} := by
    ext f
    simp only [Set.mem_ofPred_eq, hexp]
  rw [hset]
  exact noise_ball_le hB v hCovpsd hquad hm hσ hcount hε

end QD.M5Directions
