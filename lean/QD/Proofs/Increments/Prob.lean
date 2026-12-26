module

public import QD.Statements.M2.M2Maximal
public import QD.Statements.M2.M2NetsClaim
public import QD.Defs.M3.Increments
public import QD.Defs.M3.Columns
public import QD.Lib.Eigenbasis
public import QD.Lib.BlockNorm
public import QD.Lib.Ito

/-!
# Step 4 of the proof of proposition 7.1: the maximal inequality, time integrals and nets (proof of Proposition 7.1)
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator NNReal ENNReal

namespace QD.Increments

variable {Ω κ : Type} {mΩ : MeasurableSpace Ω} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- The martingale part of an increment leaves the ball of radius `√(w v)` with conditional probability at most
`(m + n) e^{-w/2}`, when the variance is at most `v k` and `k (s₁ - s₀) ≤ 1`. -/
lemma maximal_tail {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (hmax : QD.M2Maximal.Stmt)
    (hW : IsBrownianFamily P ℱ W) {B : κ → ℝ≥0 → Ω → Matrix m n ℂ} {Mart : ℝ≥0 → Ω → Matrix m n ℂ}
    (hI : IsItoIntegral P ℱ W B Mart) {s₀ s₁ : ℝ≥0} (hs : s₀ ≤ s₁) {v : Ω → ℝ} (hv : Measurable[ℱ s₀] v)
    (hv0 : ∀ ω, 0 < v ω) {k : ℝ} (hk : k * ((s₁ : ℝ) - s₀) ≤ 1)
    (hvar : ∀ᵐ ω ∂P, ∀ s, s₀ ≤ s → s ≤ s₁ → familyVariance (fun i => B i s ω) ≤ v ω * k) {w : ℝ} (hw : 0 < w)
    (A : Set Ω) (hA : MeasurableSet[ℱ s₀] A) :
    P (A ∩ {ω | ENNReal.ofReal √(w * v ω) ≤ ⨆ s ∈ Set.Icc s₀ s₁, ‖Mart s ω - Mart s₀ ω‖ₑ}) ≤
      ENNReal.ofReal ((Fintype.card m + Fintype.card n : ℝ) * Real.exp (-(w / 2))) * P A := by
  have hum : Measurable[ℱ s₀] (fun ω => √(w * v ω)) := (measurable_const.mul hv).sqrt
  have h := hmax Ω mΩ P ℱ κ W hW m n B Mart hI s₀ s₁ (fun _ ω => v ω * k) v hs (fun _ => hv.mul_const k) hv hv0
    (by
      filter_upwards [hvar] with ω hω
      refine ⟨intervalIntegrable_const, ?_, hω⟩
      have e : timeIntegral (fun _ => v ω * k) s₀ s₁ = v ω * (k * ((s₁ : ℝ) - s₀)) := by
        unfold timeIntegral
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [e]
      exact mul_le_of_le_one_right (hv0 ω).le hk)
    (fun ω => √(w * v ω)) hum (fun ω => Real.sqrt_pos.2 (mul_pos hw (hv0 ω))) A hA
  refine h.trans (le_of_eq ?_)
  have e : ∀ ω, -(√(w * v ω) ^ 2) / (2 * v ω) = -(w / 2) := by
    intro ω
    rw [Real.sq_sqrt (mul_pos hw (hv0 ω)).le]
    field_simp [(hv0 ω).ne']
  simp only [e]
  exact setLIntegral_const _ _

/-- The increments of `c + Mart + Dr`, with `Mart` an Itô integral and `Dr` bounded by `e`. -/
lemma increment_tail {m : Type} [Fintype m] [DecidableEq m] (hmax : QD.M2Maximal.Stmt) (hW : IsBrownianFamily P ℱ W)
    {B : κ → ℝ≥0 → Ω → Matrix m m ℂ} {Mart I Dr : ℝ≥0 → Ω → Matrix m m ℂ} (hI : IsItoIntegral P ℱ W B Mart)
    {sIn s' : ℝ≥0} (hs : sIn ≤ s') {σ' : Ω → ℝ≥0} (hσ : ∀ ω, σ' ω ≤ s') {v e : Ω → ℝ} (hv : Measurable[ℱ sIn] v)
    (hv0 : ∀ ω, 0 < v ω) {k : ℝ} (hk : k * ((s' : ℝ) - sIn) ≤ 1)
    (hvar : ∀ᵐ ω ∂P, ∀ s, sIn ≤ s → s ≤ s' → familyVariance (fun i => B i s ω) ≤ v ω * k) {c : Ω → Matrix m m ℂ}
    (hrep : ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ σ' ω → I t ω = c ω + Mart t ω + Dr t ω ∧ ‖Dr t ω‖ ≤ e ω) {w : ℝ}
    (hw : 0 < w) {bnd : Ω → ℝ} (hbnd : ∀ ω, 2 * √(w * v ω) + 2 * e ω ≤ bnd ω) (A : Set Ω)
    (hA : MeasurableSet[ℱ sIn] A) :
    P (A ∩ {ω | ∃ t₁ t₂ : ℝ≥0, sIn ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ σ' ω ∧ bnd ω < ‖I t₂ ω - I t₁ ω‖}) ≤
      ENNReal.ofReal ((Fintype.card m + Fintype.card m : ℝ) * Real.exp (-(w / 2))) * P A := by
  refine le_trans (measure_mono_ae ?_) (maximal_tail hmax hW hI hs hv hv0 hk hvar hw A hA)
  filter_upwards [hrep] with ω h hmem
  obtain ⟨hAω, t₁, t₂, h1, h2, h3, h4⟩ := hmem
  refine ⟨hAω, ?_⟩
  change ENNReal.ofReal √(w * v ω) ≤ ⨆ s ∈ Set.Icc sIn s', ‖Mart s ω - Mart sIn ω‖ₑ
  by_contra hcon
  have key : ∀ t, sIn ≤ t → t ≤ σ' ω → ‖Mart t ω - Mart sIn ω‖ < √(w * v ω) := by
    intro t ht ht'
    have h5 : ‖Mart t ω - Mart sIn ω‖ₑ < ENNReal.ofReal √(w * v ω) :=
      lt_of_le_of_lt (le_iSup₂_of_le t ⟨ht, ht'.trans (hσ ω)⟩ le_rfl) (not_le.1 hcon)
    rw [← ofReal_norm] at h5
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).1 h5
  have ht1 := h t₁ h1 (h2.trans h3)
  have ht2 := h t₂ (h1.trans h2) h3
  have e1 : I t₂ ω - I t₁ ω = (Mart t₂ ω - Mart sIn ω) - (Mart t₁ ω - Mart sIn ω) + (Dr t₂ ω - Dr t₁ ω) := by
    rw [ht1.1, ht2.1]
    abel
  have h6 : ‖I t₂ ω - I t₁ ω‖ ≤ √(w * v ω) + √(w * v ω) + (e ω + e ω) := by
    rw [e1]
    exact norm_add_le_of_le (norm_sub_le_of_le (key t₂ (h1.trans h2) h3).le (key t₁ h1 (h2.trans h3)).le)
      (norm_sub_le_of_le ht2.2 ht1.2)
  have h7 := hbnd ω
  linarith

/-- The bound for an entrywise time integral of a continuous matrix function. -/
lemma norm_matTimeIntegral_le {m : Type} [Fintype m] [DecidableEq m] {F D : ℝ≥0 → Matrix m m ℂ} {a t : ℝ≥0}
    (hat : a ≤ t) (hF : ∀ u, a ≤ u → u ≤ t → F u = D u) (hc : ContinuousOn D (Set.Icc a t)) {d : ℝ}
    (hd : ∀ u, a ≤ u → u ≤ t → ‖D u‖ ≤ d) : ‖M3.matTimeIntegral F a t‖ ≤ d * ((t : ℝ) - a) := by
  have hat' : (a : ℝ) ≤ t := NNReal.coe_le_coe.2 hat
  have hmem : ∀ x ∈ Set.Icc (a : ℝ) t, x.toNNReal ∈ Set.Icc a t := fun x hx =>
    ⟨NNReal.le_toNNReal_of_coe_le hx.1, Real.toNNReal_le_iff_le_coe.2 hx.2⟩
  have hfc : ContinuousOn (fun x : ℝ => D x.toNNReal) (Set.Icc (a : ℝ) t) :=
    hc.comp continuous_real_toNNReal.continuousOn hmem
  have hfi : IntervalIntegrable (fun x : ℝ => D x.toNNReal) volume a t :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hat'])
  have e : M3.matTimeIntegral F a t = ∫ x in (a : ℝ)..t, D x.toNNReal := by
    ext i j
    let L : Matrix m m ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
    have h1 : L (∫ x in (a : ℝ)..t, D x.toNNReal) = ∫ x in (a : ℝ)..t, L (D x.toNNReal) :=
      (L.intervalIntegral_comp_comm hfi).symm
    refine Eq.trans ?_ h1.symm
    change (∫ x in (a : ℝ)..t, F x.toNNReal i j) = ∫ x in (a : ℝ)..t, D x.toNNReal i j
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hat'] at hx
    simp only [hF _ (hmem x hx).1 (hmem x hx).2]
  rw [e]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := d) fun x hx => ?_).trans (le_of_eq ?_)
  · rw [Set.uIoc_of_le hat'] at hx
    have h := hmem x ⟨hx.1.le, hx.2⟩
    exact hd _ h.1 h.2
  · rw [abs_of_nonneg (sub_nonneg.2 hat')]

/-- The increments of a group of roots (`QD.M3.IsGroupIncrement`) from bounds for the variance and the drift on the stopped
interval. -/
lemma group_tail {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {W : CubeDirection Λ M → ℝ≥0 → Ω → ℝ}
    (hmax : QD.M2Maximal.Stmt) (hW : IsBrownianFamily P ℱ W) {𝒮 : Finset (Root Λ)} {sIn s' : ℝ≥0} (hs : sIn ≤ s')
    {σ' : Ω → ℝ≥0} (hσ : ∀ ω, σ' ω ≤ s') {N : CubeDirection Λ M → ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    {D I : ℝ≥0 → Ω → Matrix Λ Λ ℂ} (hI : M3.IsGroupIncrement P ℱ W 𝒮 sIn σ' N D I) {v : Ω → ℝ}
    (hv : Measurable[ℱ sIn] v) (hv0 : ∀ ω, 0 < v ω) {k : ℝ} (hk0 : 0 ≤ k) (hk : k * ((s' : ℝ) - sIn) ≤ 1)
    (hvar : ∀ t ω, sIn ≤ t → t ≤ σ' ω →
      familyVariance (fun ι => if ι.root ∈ 𝒮 then N ι t ω else 0) ≤ v ω * k)
    (hD : ∀ t ω, sIn ≤ t → t ≤ σ' ω → ‖D t ω‖ ≤ v ω * k)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t => D t ω) (Set.Icc sIn (σ' ω))) {w : ℝ} (hw : 0 < w) {bnd : Ω → ℝ}
    (hbnd : ∀ ω, 2 * √(w * v ω) + 2 * v ω ≤ bnd ω) (A : Set Ω) (hA : MeasurableSet[ℱ sIn] A) :
    P (A ∩ {ω | ∃ t₁ t₂ : ℝ≥0, sIn ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ σ' ω ∧ bnd ω < matOpNorm (I t₂ ω - I t₁ ω)}) ≤
      ENNReal.ofReal ((Fintype.card Λ + Fintype.card Λ : ℝ) * Real.exp (-(w / 2))) * P A := by
  obtain ⟨Mart, hM, hrep⟩ := hI
  refine increment_tail (c := fun _ => 0) (Dr := fun t ω => M3.matTimeIntegral
    (fun u => if u ≤ σ' ω then D u ω else 0) sIn t) (e := v) hmax hW hM hs hσ hv hv0 hk ?_ ?_ hw hbnd A hA
  · refine ae_of_all _ fun ω s _ _ => ?_
    by_cases h : sIn < s ∧ s ≤ σ' ω
    · have e : (fun ι : CubeDirection Λ M => if ι.root ∈ 𝒮 ∧ sIn < s ∧ s ≤ σ' ω then N ι s ω else 0) =
          fun ι => if ι.root ∈ 𝒮 then N ι s ω else 0 := by
        funext ι
        simp only [h.1, h.2, and_true]
      rw [e]
      exact hvar s ω h.1.le h.2
    · have e : (fun ι : CubeDirection Λ M => if ι.root ∈ 𝒮 ∧ sIn < s ∧ s ≤ σ' ω then N ι s ω else 0) =
          fun _ => 0 := by
        funext ι
        exact ite_eq_right fun h' => h h'.2
      rw [e]
      have h0 : familyVariance (fun _ : CubeDirection Λ M => (0 : Matrix Λ Λ ℂ)) = 0 := by
        simp [familyVariance, matOpNorm]
      rw [h0]
      exact mul_nonneg (hv0 ω).le hk0
  · filter_upwards [hc] with ω hω t ht ht'
    refine ⟨by rw [zero_add]; exact hrep t ω ht, ?_⟩
    have h1 := norm_matTimeIntegral_le (F := fun u => if u ≤ σ' ω then D u ω else 0) (D := fun u => D u ω)
      (d := v ω * k) ht (fun u _ hu => ite_eq_left (hu.trans ht'))
      (hω.mono (Set.Icc_subset_Icc_right ht')) (fun u hu hu' => hD u ω hu (hu'.trans ht'))
    refine h1.trans ?_
    have h2 : k * ((t : ℝ) - sIn) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) hk0) hk
      exact NNReal.coe_le_coe.2 (ht'.trans (hσ ω))
    rw [mul_assoc]
    exact mul_le_of_le_one_right (hv0 ω).le h2

/-- The norm from the values on unit vectors. -/
lemma norm_le_of_unit {M : ℕ} {Z : Matrix (Fin M) (Fin M) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u u' : EuclideanSpace ℂ (Fin M), ‖u‖ = 1 → ‖u'‖ = 1 →
      ‖star (u : Fin M → ℂ) ⬝ᵥ (Z *ᵥ (u' : Fin M → ℂ))‖ ≤ c) : ‖Z‖ ≤ c := by
  refine Lib.norm_le_of_dot hc fun f g => ?_
  set a := WithLp.toLp 2 f with ha
  set b := WithLp.toLp 2 g with hb
  change _ ≤ c * ‖a‖ * ‖b‖
  have hf : f = a.ofLp := rfl
  have hg : g = b.ofLp := rfl
  rcases eq_or_ne a 0 with h0 | h0
  · rw [hf, h0]
    simp
  rcases eq_or_ne b 0 with h1 | h1
  · rw [hg, h1]
    simp
  have hna : 0 < ‖a‖ := norm_pos_iff.2 h0
  have hnb : 0 < ‖b‖ := norm_pos_iff.2 h1
  have hunit : ∀ x : EuclideanSpace ℂ (Fin M), x ≠ 0 → ‖(‖x‖⁻¹ : ℂ) • x‖ = 1 := by
    intro x hx
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have h2 := h _ _ (hunit a h0) (hunit b h1)
  simp only [WithLp.ofLp_smul, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    norm_mul, norm_star, norm_inv, Complex.norm_real, norm_norm, ← hf, ← hg] at h2
  rw [← mul_assoc, ← mul_inv, inv_mul_le_iff₀ (mul_pos hnb hna)] at h2
  linear_combination h2

/-! ### The blocks of the resolvent -/

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The scalar `u^* Z_{xy} u'` of an orbital matrix `Z`, as a `1 × 1` matrix. -/
@[expose] def blockScalar (x y : Λ) (u u' : Fin M → ℂ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ →ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℂ where
  toFun Z := Matrix.of fun _ _ => star u ⬝ᵥ (block Z x y *ᵥ u')
  map_add' Z Z' := by
    ext i j
    change star u ⬝ᵥ (block (Z + Z') x y *ᵥ u') = star u ⬝ᵥ (block Z x y *ᵥ u') + star u ⬝ᵥ (block Z' x y *ᵥ u')
    have e : block (Z + Z') x y = block Z x y + block Z' x y := rfl
    rw [e, Matrix.add_mulVec, dotProduct_add]
  map_smul' r Z := by
    ext i j
    change star u ⬝ᵥ (block (r • Z) x y *ᵥ u') = r • (star u ⬝ᵥ (block Z x y *ᵥ u'))
    have e : block (r • Z) x y = r • block Z x y := rfl
    rw [e, Matrix.smul_mulVec, dotProduct_smul]

lemma blockScalar_apply (x y : Λ) (u u' : Fin M → ℂ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (i j : Fin 1) :
    blockScalar x y u u' Z i j = star u ⬝ᵥ (block Z x y *ᵥ u') := by rfl

lemma blockScalar_eq_diagonal (x y : Λ) (u u' : Fin M → ℂ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    blockScalar x y u u' Z = Matrix.diagonal fun _ => star u ⬝ᵥ (block Z x y *ᵥ u') := by
  ext a b
  rw [Subsingleton.elim a b, Matrix.diagonal_apply_eq, blockScalar_apply]

lemma norm_blockScalar_le (x y : Λ) (u u' : Fin M → ℂ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ‖blockScalar x y u u' Z‖ ≤ ‖block Z x y‖ * Lib.nv u * Lib.nv u' := by
  rw [blockScalar_eq_diagonal]
  exact Lib.norm_diagonal_le ((norm_nonneg _).trans (Lib.dot_le _ _ _)) fun _ => Lib.dot_le _ _ _

lemma norm_entry_le_fin_one (Z : Matrix (Fin 1) (Fin 1) ℂ) : ‖Z 0 0‖ ≤ ‖Z‖ := by
  have h := Lib.dot_le Z (fun _ => 1) (fun _ => 1)
  have e : star (fun _ : Fin 1 => (1 : ℂ)) ⬝ᵥ (Z *ᵥ fun _ => 1) = Z 0 0 := by
    simp [dotProduct, Matrix.mulVec]
  have e1 : Lib.nv (fun _ : Fin 1 => (1 : ℂ)) = 1 := by
    simp [Lib.nv, EuclideanSpace.norm_eq]
  rwa [e, e1, mul_one, mul_one] at h

/-- The variance of a family of `1 × 1` diagonal matrices. -/
lemma familyVariance_diagonal_le {ι : Type*} [Fintype ι] {z : ι → ℂ} {c : ℝ} (h : ∑ i, ‖z i‖ ^ 2 ≤ c) :
    familyVariance (fun i => Matrix.diagonal fun _ : Fin 1 => z i) ≤ c := by
  have key : ∀ A : Matrix (Fin 1) (Fin 1) ℂ, matOpNorm A = ‖A‖ := fun A => (Matrix.cstar_norm_def A).symm
  have hsum : ‖∑ i, Matrix.diagonal (fun _ : Fin 1 => ((‖z i‖ ^ 2 : ℝ) : ℂ))‖ ≤ c := by
    have e : ∑ i, Matrix.diagonal (fun _ : Fin 1 => ((‖z i‖ ^ 2 : ℝ) : ℂ)) =
        Matrix.diagonal fun _ : Fin 1 => ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
      ext a b
      rw [Subsingleton.elim a b, Matrix.diagonal_apply_eq, Matrix.sum_apply, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => Matrix.diagonal_apply_eq _ _
    rw [e]
    have h0 : 0 ≤ ∑ i, ‖z i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    refine Lib.norm_diagonal_le (h0.trans h) fun _ => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg h0]
    exact h
  have h1 : ∀ i, Matrix.diagonal (fun _ : Fin 1 => z i) * (Matrix.diagonal fun _ : Fin 1 => z i)ᴴ =
      Matrix.diagonal (fun _ : Fin 1 => ((‖z i‖ ^ 2 : ℝ) : ℂ)) := by
    intro i
    ext a b
    rw [Subsingleton.elim a b, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_eq, Complex.ofReal_pow]
    exact Complex.mul_conj' (z i)
  have h2 : ∀ i, (Matrix.diagonal fun _ : Fin 1 => z i)ᴴ * Matrix.diagonal (fun _ : Fin 1 => z i) =
      Matrix.diagonal (fun _ : Fin 1 => ((‖z i‖ ^ 2 : ℝ) : ℂ)) := by
    intro i
    ext a b
    rw [Subsingleton.elim a b, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_eq, Complex.ofReal_pow]
    exact Complex.conj_mul' (z i)
  unfold familyVariance
  rw [key, key]
  simp only [h1, h2]
  exact max_le hsum hsum

/-- The time integral of the drift, read through one block. -/
lemma norm_blockScalar_timeIntegral_le (x y : Λ) (u u' : Fin M → ℂ) (hu : Lib.nv u = 1) (hu' : Lib.nv u' = 1)
    {D : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {a t : ℝ≥0} (hat : a ≤ t)
    (hint : IntervalIntegrable (fun s : ℝ => Matrix.of.symm (D s.toNNReal)) volume a t) {c : ℝ}
    (hD : ∀ s, a ≤ s → s ≤ t → ‖block (D s) x y‖ ≤ c) :
    ‖blockScalar x y u u' (Matrix.of (timeIntegral (fun s => Matrix.of.symm (D s)) a t))‖ ≤ c * ((t : ℝ) - a) := by
  set F : (Λ × Fin M → Λ × Fin M → ℂ) →L[ℝ] Matrix (Fin 1) (Fin 1) ℂ :=
    LinearMap.toContinuousLinearMap ((blockScalar x y u u').comp (Matrix.ofLinearEquiv ℝ).toLinearMap) with hF
  have e : blockScalar x y u u' (Matrix.of (timeIntegral (fun s => Matrix.of.symm (D s)) a t)) =
      ∫ s in (a : ℝ)..t, F (Matrix.of.symm (D s.toNNReal)) :=
    (F.intervalIntegral_comp_comm hint).symm
  rw [e]
  have hat' : (a : ℝ) ≤ t := NNReal.coe_le_coe.2 hat
  have hbound : ∀ s ∈ Set.uIoc (a : ℝ) t, ‖F (Matrix.of.symm (D s.toNNReal))‖ ≤ c := by
    intro s hs
    rw [Set.uIoc_of_le hat'] at hs
    have h1 := hD s.toNNReal (NNReal.le_toNNReal_of_coe_le hs.1.le) (Real.toNNReal_le_iff_le_coe.2 hs.2)
    have e1 : F (Matrix.of.symm (D s.toNNReal)) = blockScalar x y u u' (D s.toNNReal) := rfl
    rw [e1]
    refine (norm_blockScalar_le x y u u' _).trans ?_
    rw [hu, hu', mul_one, mul_one]
    exact h1
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans (le_of_eq ?_)
  rw [abs_of_nonneg (sub_nonneg.2 hat')]

/-- The increments of `u^* G_{xy} u'` for `G = c + NG + ∫ Gd`. -/
lemma scalar_tail {W : κ → ℝ≥0 → Ω → ℝ} (hmax : QD.M2Maximal.Stmt) (hW : IsBrownianFamily P ℱ W)
    {B : κ → ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {NG G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hI : IsItoIntegral P ℱ W B NG)
    {sIn s' : ℝ≥0} (hs : sIn ≤ s') {σ' : Ω → ℝ≥0} (hσ : ∀ ω, σ' ω ≤ s') {v d : Ω → ℝ} (hv : Measurable[ℱ sIn] v)
    (hv0 : ∀ ω, 0 < v ω) (hd0 : ∀ ω, 0 ≤ d ω) {k : ℝ} (hk0 : 0 ≤ k) (hk : k * ((s' : ℝ) - sIn) ≤ 1) (x y : Λ)
    (u u' : Fin M → ℂ) (hu : Lib.nv u = 1) (hu' : Lib.nv u' = 1)
    (hvar : ∀ᵐ ω ∂P, ∀ s, sIn ≤ s → s ≤ s' → ∑ i, ‖star u ⬝ᵥ (block (B i s ω) x y *ᵥ u')‖ ^ 2 ≤ v ω * k)
    (Gd : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hrep : ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ σ' ω →
      IntervalIntegrable (fun s : ℝ => Matrix.of.symm (Gd s.toNNReal ω)) volume sIn t ∧
      G t ω = G sIn ω + (NG t ω - NG sIn ω) + Matrix.of (timeIntegral (fun s => Matrix.of.symm (Gd s ω)) sIn t))
    (hGd : ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ σ' ω → ‖block (Gd t ω) x y‖ ≤ d ω * k) {w : ℝ} (hw : 0 < w)
    {bnd : Ω → ℝ} (hbnd : ∀ ω, 2 * √(w * v ω) + 2 * d ω ≤ bnd ω) (A : Set Ω) (hA : MeasurableSet[ℱ sIn] A) :
    P (A ∩ {ω | ∃ t₁ t₂ : ℝ≥0, sIn ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ σ' ω ∧
        bnd ω < ‖blockScalar x y u u' (G t₂ ω) - blockScalar x y u u' (G t₁ ω)‖}) ≤
      ENNReal.ofReal (2 * Real.exp (-(w / 2))) * P A := by
  have h := increment_tail (m := Fin 1) (I := fun t ω => blockScalar x y u u' (G t ω))
    (Dr := fun t ω => blockScalar x y u u' (Matrix.of (timeIntegral (fun s => Matrix.of.symm (Gd s ω)) sIn t)))
    (e := d) (c := fun ω => blockScalar x y u u' (G sIn ω) - blockScalar x y u u' (NG sIn ω)) (bnd := bnd)
    hmax hW (Lib.Ito.isItoIntegral_linearMap hI (blockScalar x y u u')) hs hσ hv hv0 hk
    (by
      filter_upwards [hvar] with ω hω s hs1 hs2
      simp only [blockScalar_eq_diagonal]
      exact familyVariance_diagonal_le (hω s hs1 hs2))
    (by
      filter_upwards [hrep, hGd] with ω h1 h2 t ht ht'
      refine ⟨?_, ?_⟩
      · rw [(h1 t ht ht').2, map_add, map_add, map_sub]
        abel
      · refine (norm_blockScalar_timeIntegral_le x y u u' hu hu' ht (h1 t ht ht').1
          (fun s hs1 hs2 => h2 s hs1 (hs2.trans ht'))).trans ?_
        rw [mul_assoc]
        refine mul_le_of_le_one_right (hd0 ω) (le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) hk0) hk)
        exact NNReal.coe_le_coe.2 (ht'.trans (hσ ω))) hw hbnd A hA
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_fin]
  norm_num

/-- The norm of a block from a `1/4`-net of the unit sphere (`QD.M2NetsClaim`). -/
lemma norm_block_le_of_net (hnets : QD.M2NetsClaim.Stmt) {Net : Finset (EuclideanSpace ℂ (Fin M))}
    (hNet : IsSphereNet M (1 / 4) Net) {Z : Matrix (Fin M) (Fin M) ℂ} {c : ℝ} (hc0 : 0 ≤ c)
    (h : ∀ a ∈ Net, ∀ b ∈ Net, ‖star (a : Fin M → ℂ) ⬝ᵥ (Z *ᵥ (b : Fin M → ℂ))‖ ≤ c) : ‖Z‖ ≤ 2 * c := by
  have hc := ((hnets M (1 / 4) (by norm_num) (by norm_num)).2 Net hNet).2.1 (by norm_num)
  refine norm_le_of_unit (by linarith) fun u u' hu hu' => ?_
  refine (hc _ u u' hu hu').trans ?_
  have h6 : (⨆ a : Net, ⨆ b : Net, ‖star (a.1 : Fin M → ℂ) ⬝ᵥ (Z *ᵥ (b.1 : Fin M → ℂ))‖) ≤ c :=
    Real.iSup_le (fun a => Real.iSup_le (fun b => h _ a.2 _ b.2) hc0) hc0
  have e : (1 - 2 * (1 / 4 : ℝ))⁻¹ = 2 := by norm_num
  rw [e]
  linarith

/-- The number of pairs of points of the net. -/
lemma card_net_pairs {Net : Finset (EuclideanSpace ℂ (Fin M))} (hcard : (Net.card : ℝ) ≤ (1 + 2 / (1 / 4)) ^ (2 * M))
    {e : ℝ} (p : ℝ≥0∞) :
    ∑ _q ∈ Net ×ˢ Net, ENNReal.ofReal e * p ≤ ENNReal.ofReal ((9 : ℝ) ^ (4 * M) * e) * p := by
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 9 ^ (4 * M))]
  refine mul_le_mul_left (mul_le_mul_left ?_ _) _
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have h9 : (1 + 2 / (1 / 4 : ℝ)) = 9 := by norm_num
  rw [h9] at hcard
  have h10 : (9 : ℝ) ^ (4 * M) = 9 ^ (2 * M) * 9 ^ (2 * M) := by
    rw [← pow_add]
    ring_nf
  rw [Finset.card_product, Nat.cast_mul, h10]
  exact mul_le_mul hcard hcard (Nat.cast_nonneg _) (by positivity)

/-- The increments of one block of `G = c + NG + ∫ Gd`, from the nets of the unit sphere of `ℂ^M`
(proof of Proposition 7.1). -/
lemma block_tail {W : κ → ℝ≥0 → Ω → ℝ} (hmax : QD.M2Maximal.Stmt)
    (hnets : QD.M2NetsClaim.Stmt) (hW : IsBrownianFamily P ℱ W)
    {B : κ → ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {NG G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hI : IsItoIntegral P ℱ W B NG)
    {sIn s' : ℝ≥0} (hs : sIn ≤ s') {σ' : Ω → ℝ≥0} (hσ : ∀ ω, σ' ω ≤ s') {v d : Ω → ℝ} (hv : Measurable[ℱ sIn] v)
    (hv0 : ∀ ω, 0 < v ω) (hd0 : ∀ ω, 0 ≤ d ω) {k : ℝ} (hk0 : 0 ≤ k) (hk : k * ((s' : ℝ) - sIn) ≤ 1) (x y : Λ)
    (hvar : ∀ᵐ ω ∂P, ∀ s, sIn ≤ s → s ≤ s' → ∀ u u' : Fin M → ℂ, M3.IsUnitVec u → M3.IsUnitVec u' →
      ∑ i, ‖star u ⬝ᵥ (block (B i s ω) x y *ᵥ u')‖ ^ 2 ≤ v ω * k)
    (Gd : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hrep : ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ σ' ω →
      IntervalIntegrable (fun s : ℝ => Matrix.of.symm (Gd s.toNNReal ω)) volume sIn t ∧
      G t ω = G sIn ω + (NG t ω - NG sIn ω) + Matrix.of (timeIntegral (fun s => Matrix.of.symm (Gd s ω)) sIn t))
    (hGd : ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ σ' ω → ‖block (Gd t ω) x y‖ ≤ d ω * k) {w : ℝ} (hw : 0 < w)
    {bnd : Ω → ℝ} (hbnd : ∀ ω, 4 * √(w * v ω) + 4 * d ω ≤ bnd ω) (A : Set Ω) (hA : MeasurableSet[ℱ sIn] A) :
    P (A ∩ {ω | ∃ t₁ t₂ : ℝ≥0, sIn ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ σ' ω ∧ bnd ω < matOpNorm (block (G t₂ ω - G t₁ ω) x y)}) ≤
      ENNReal.ofReal ((9 : ℝ) ^ (4 * M) * (2 * Real.exp (-(w / 2)))) * P A := by
  obtain ⟨⟨Net, hNet, hcard⟩, _⟩ := hnets M (1 / 4) (by norm_num) (by norm_num)
  set bad : EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M) → Set Ω := fun q =>
    A ∩ {ω | ∃ t₁ t₂ : ℝ≥0, sIn ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ σ' ω ∧
      bnd ω / 2 < ‖blockScalar x y q.1.ofLp q.2.ofLp (G t₂ ω) - blockScalar x y q.1.ofLp q.2.ofLp (G t₁ ω)‖} with hbad
  have hrow : ∀ q ∈ Net ×ˢ Net, P (bad q) ≤ ENNReal.ofReal (2 * Real.exp (-(w / 2))) * P A := by
    intro q hq
    rw [Finset.mem_product] at hq
    have hu : Lib.nv q.1.ofLp = 1 := hNet.1 _ hq.1
    have hu' : Lib.nv q.2.ofLp = 1 := hNet.1 _ hq.2
    have hU : ∀ z : EuclideanSpace ℂ (Fin M), ‖z‖ = 1 → M3.IsUnitVec z.ofLp := by
      intro z hz
      unfold M3.IsUnitVec M3.euclidNormSq
      rw [← EuclideanSpace.norm_sq_eq, hz, one_pow]
    refine scalar_tail (bnd := fun ω => bnd ω / 2) hmax hW hI hs hσ hv hv0 hd0 hk0 hk x y _ _ hu hu' ?_ Gd hrep hGd
      hw (fun ω => ?_) A hA
    · filter_upwards [hvar] with ω hω s hs1 hs2
      exact hω s hs1 hs2 _ _ (hU _ (hNet.1 _ hq.1)) (hU _ (hNet.1 _ hq.2))
    · have h := hbnd ω
      linear_combination (1 / 2 : ℝ) * h
  have hsub : A ∩ {ω | ∃ t₁ t₂ : ℝ≥0, sIn ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ σ' ω ∧
      bnd ω < matOpNorm (block (G t₂ ω - G t₁ ω) x y)} ⊆ ⋃ q ∈ Net ×ˢ Net, bad q := by
    rintro ω ⟨hAω, t₁, t₂, h1, h2, h3, h4⟩
    by_contra hcon
    simp only [Set.mem_iUnion, not_exists] at hcon
    have hbnd0 : 0 ≤ bnd ω :=
      le_trans (add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (mul_nonneg (by norm_num) (hd0 ω))) (hbnd ω)
    have key : ∀ a ∈ Net, ∀ b ∈ Net,
        ‖star a.ofLp ⬝ᵥ (block (G t₂ ω - G t₁ ω) x y *ᵥ b.ofLp)‖ ≤ bnd ω / 2 := by
      intro a ha b hb
      by_contra hlt
      refine hcon (a, b) (Finset.mem_product.2 ⟨ha, hb⟩) ⟨hAω, t₁, t₂, h1, h2, h3, ?_⟩
      refine lt_of_lt_of_le (not_le.1 hlt) ?_
      rw [← map_sub]
      exact norm_entry_le_fin_one (blockScalar x y a.ofLp b.ofLp (G t₂ ω - G t₁ ω))
    have h5 : ‖block (G t₂ ω - G t₁ ω) x y‖ ≤ 2 * (bnd ω / 2) :=
      norm_block_le_of_net hnets hNet (by linarith) key
    exact absurd h4 (not_lt.2 (h5.trans (le_of_eq (by ring))))
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  exact (Finset.sum_le_sum hrow).trans (card_net_pairs hcard _)

end QD.Increments
