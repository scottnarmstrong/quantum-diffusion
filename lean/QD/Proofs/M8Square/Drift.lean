module

public import QD.Proofs.M8Square.Ward
public import QD.Lib.MatrixBasics

/-!
# Lemma 13.10: the deterministic estimates of Step 1 and of the operator bound

§13.6 (operator bound for `h ≤ n_obs`), proof of Lemma 13.10 (the drifts of `b` and of `Q_f`).
* `boxdataMass_le_of_norm`, `boxdataQf_le_of_norm`: `‖X⁺‖ ≤ c` gives `b ≤ c |Λ_obs|` and `Q_f ≤ 2 c² h⁻² |Λ_obs|`;
* `norm_trace_drift_le`: the second term of the drift of `b`, `M⁻¹ |Tr (PGP)ᴴ (P G Υ G P)| ≤ ‖Υ‖ δ⁻¹ b`;
* `sum_norm_boxdataQ₁_le`: `‖q₁‖₁ ≤ δ⁻¹ ∑_{y ∈ Λ_obs} Im g_y`;
* `l2_walk_le`: `‖X⁺ S q‖₂ ≤ ‖X⁺ - K⁺‖ ‖q‖₂ + κ ‖q‖₁`, with `κ` a bound for the columns of `K⁺`;
* `young_walk`, `drift_Qf_le`, `drift_total_le`: the scalar arithmetic of the drift of `b + C_f Q_f`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M8Square

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The operator bound -/

lemma l2S_indicator_sq_le (Q : Finset (Fin 3 → ℤ)) : QD.Lib.Approx.l2S (QD.indicator Q : Λ → ℂ) ^ 2 ≤ Q.card := by
  rw [QD.Lib.Approx.l2S_sq]
  have e : ∀ x : Λ, ‖(QD.indicator Q : Λ → ℂ) x‖ ^ 2 = if x.1 ∈ Q then 1 else 0 := fun x => by
    unfold QD.indicator
    split_ifs <;> simp
  simp only [e]
  rw [Finset.sum_boole]
  refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun x : Λ => x.1) (fun x hx => ?_) Subtype.val_injective.injOn)
  exact (Finset.mem_filter.1 hx).2

lemma l2S_mulVec_le (A : Matrix Λ Λ ℂ) (v : Λ → ℂ) : QD.Lib.Approx.l2S (A *ᵥ v) ≤ ‖A‖ * QD.Lib.Approx.l2S v :=
  Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)

lemma l2S_mulVec_indicator_sq_le {c : ℝ} (A : Matrix Λ Λ ℂ) (hA : ‖A‖ ≤ c) (Q : Finset (Fin 3 → ℤ)) :
    QD.Lib.Approx.l2S (A *ᵥ (QD.indicator Q : Λ → ℂ)) ^ 2 ≤ c ^ 2 * Q.card := by
  have hc : 0 ≤ c := (norm_nonneg _).trans hA
  have h := (l2S_mulVec_le A (QD.indicator Q)).trans (mul_le_mul_of_nonneg_right hA (apply_nonneg _ _))
  refine (pow_le_pow_left₀ (apply_nonneg _ _) h 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (l2S_indicator_sq_le Q) (sq_nonneg _)

lemma boxdataMass_le_of_norm {c : ℝ} (Q : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (h : ‖twoRes G Gᴴ‖ ≤ c) : M8.boxdataMass Q G ≤ c * Q.card := by
  have hc : 0 ≤ c := (norm_nonneg _).trans h
  set f : Λ → ℂ := QD.indicator Q with hf
  have hcs : M8.boxdataMass Q G ≤ QD.Lib.Approx.l2S f * QD.Lib.Approx.l2S (twoRes G Gᴴ *ᵥ f) := by
    have hstar : star f = f := by
      funext x
      rw [Pi.star_apply, hf]
      unfold QD.indicator
      split_ifs <;> simp
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 f : EuclideanSpace ℂ Λ) (WithLp.toLp 2 (twoRes G Gᴴ *ᵥ f))
    rw [EuclideanSpace.inner_toLp_toLp, hstar, dotProduct_comm] at h1
    exact (Complex.re_le_norm _).trans h1
  have h2 : QD.Lib.Approx.l2S (twoRes G Gᴴ *ᵥ f) ≤ c * QD.Lib.Approx.l2S f :=
    (l2S_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right h (apply_nonneg _ _))
  refine hcs.trans ((mul_le_mul_of_nonneg_left h2 (apply_nonneg _ _)).trans ?_)
  rw [mul_left_comm, ← sq]
  exact mul_le_mul_of_nonneg_left (l2S_indicator_sq_le Q) hc

lemma euclidNormSq_eq_l2S_sq (v : Λ → ℂ) : M3.euclidNormSq v = QD.Lib.Approx.l2S v ^ 2 := by
  rw [QD.Lib.Approx.l2S_sq]
  rfl

lemma boxdataQf_eq (h : ℝ) (Q : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    M8.boxdataQf h Q G = (h ^ 2)⁻¹ *
      (QD.Lib.Approx.l2S (M8.boxdataQ₁ Q G) ^ 2 + QD.Lib.Approx.l2S (M8.boxdataQ₂ Q G) ^ 2) := by
  rw [← euclidNormSq_eq_l2S_sq, ← euclidNormSq_eq_l2S_sq]
  rfl

lemma boxdataQf_le_of_norm {c : ℝ} (h : ℝ) (Q : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hn : ‖twoRes G Gᴴ‖ ≤ c) : M8.boxdataQf h Q G ≤ (h ^ 2)⁻¹ * (2 * c ^ 2 * Q.card) := by
  rw [boxdataQf_eq]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg _))
  have h1 := l2S_mulVec_indicator_sq_le (twoRes G Gᴴ) hn Q
  have h2 := l2S_mulVec_indicator_sq_le (twoRes G Gᴴ)ᵀ ((QD.Lib.MatrixBasics.norm_transpose_le_self _).trans hn) Q
  unfold M8.boxdataQ₁ M8.boxdataQ₂
  linarith

/-- For `‖X⁺‖ ≤ 4h²` and `h ≤ n`, with `|Λ_obs| ≤ n³`: `b + Q_f ≤ 36 n⁵` (§13.6). -/
lemma boxdata_le_of_height_le {h n : ℝ} (hh : 0 < h) (hhn : h ≤ n) (Q : Finset (Fin 3 → ℤ)) (hQ : (Q.card : ℝ) ≤ n ^ 3)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hX : ‖twoRes G Gᴴ‖ ≤ 4 * h ^ 2) :
    M8.boxdataMass Q G + M8.boxdataQf h Q G ≤ 36 * n ^ 5 := by
  have hn : 0 ≤ n := hh.le.trans hhn
  have h1 := boxdataMass_le_of_norm Q G hX
  have h2 := boxdataQf_le_of_norm h Q G hX
  have e : (h ^ 2)⁻¹ * (2 * (4 * h ^ 2) ^ 2 * Q.card) = 32 * h ^ 2 * Q.card := by
    field_simp
    ring
  have h3 : h ^ 2 * Q.card ≤ n ^ 2 * n ^ 3 :=
    mul_le_mul (pow_le_pow_left₀ hh.le hhn 2) hQ (Nat.cast_nonneg _) (sq_nonneg _)
  have h4 : n ^ 2 * n ^ 3 = n ^ 5 := by ring
  linarith [h2.trans_eq e]

/-! ### The drift of `b` -/

/-- The second term of the drift of `b` (proof of Lemma 13.10):
`M⁻¹ |Tr (PGP)ᴴ (P G Υ G P)| ≤ ‖Υ‖ δ⁻¹ b`. -/
lemma norm_trace_drift_le {D : Λ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hD : ∀ x, δ ≤ D x) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hw₁ : matImPart G = Gᴴ * orbDiag (fun x => (D x : ℂ)) * G)
    (hw₂ : matImPart G = G * orbDiag (fun x => (D x : ℂ)) * Gᴴ) (Q : Finset (Fin 3 → ℤ))
    (Υ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    (M : ℝ)⁻¹ * ‖((orbProjSet M Q * G * orbProjSet M Q)ᴴ * (orbProjSet M Q * G * Υ * G * orbProjSet M Q)).trace‖ ≤
      ‖Υ‖ * δ⁻¹ * M8.boxdataMass Q G := by
  set P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbProjSet M Q with hP
  have hPH : Pᴴ = P := QD.Lib.orbProjSet_conjTranspose Q
  have hPP : P * P = P := QD.Lib.OrbProfileTools.orbProjSet_mul_self Q
  have hb := boxdataMass_nonneg Q G
  have hMb : 0 ≤ (M : ℝ) * M8.boxdataMass Q G := mul_nonneg (Nat.cast_nonneg _) hb
  have h0 : hsNorm (P * G * P) = √((M : ℝ) * M8.boxdataMass Q G) := by
    rw [boxdataMass_eq_hs]
    exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
  have hc := hs_compress_le hδ hD hw₁ hw₂ Q
  have hA : hsNorm ((P * G)ᴴ * (P * G)) ≤ δ⁻¹ * √((M : ℝ) * M8.boxdataMass Q G) := by
    have e : (P * G) * (P * G)ᴴ = P * (G * Gᴴ) * P := by
      rw [Matrix.conjTranspose_mul, hPH]
      simp only [Matrix.mul_assoc]
    rw [hs_gram_comm, e]
    exact hc.1
  have hB : hsNorm ((G * P) * (G * P)ᴴ) ≤ δ⁻¹ * √((M : ℝ) * M8.boxdataMass Q G) := by
    have e : (G * P)ᴴ * (G * P) = P * (Gᴴ * G) * P := by
      rw [Matrix.conjTranspose_mul, hPH]
      simp only [Matrix.mul_assoc]
    rw [← hs_gram_comm, e]
    exact hc.2
  have hY : hsNorm (P * G * Υ * G * P) ≤ ‖Υ‖ * (δ⁻¹ * √((M : ℝ) * M8.boxdataMass Q G)) := by
    have hbound : 0 ≤ δ⁻¹ * √((M : ℝ) * M8.boxdataMass Q G) := mul_nonneg (inv_nonneg.2 hδ.le) (Real.sqrt_nonneg _)
    refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) hbound)
    have e : P * G * Υ * G * P = (P * G) * Υ * (G * P) := by simp only [Matrix.mul_assoc]
    rw [e]
    refine (hs_sandwich_sq _ _ _).trans ?_
    have h := mul_le_mul_of_nonneg_left (mul_le_mul hA hB (Real.sqrt_nonneg _) hbound) (sq_nonneg ‖Υ‖)
    rw [← mul_assoc] at h
    exact h.trans_eq (by ring)
  have htr := (norm_trace_mul_le_hs (P * G * P)ᴴ (P * G * Υ * G * P)).trans
    (mul_le_mul_of_nonneg_left hY (Real.sqrt_nonneg _))
  rw [hs_conjTranspose, h0] at htr
  refine (mul_le_mul_of_nonneg_left htr (inv_nonneg.2 (Nat.cast_nonneg _))).trans ?_
  have e : √((M : ℝ) * M8.boxdataMass Q G) * (‖Υ‖ * (δ⁻¹ * √((M : ℝ) * M8.boxdataMass Q G))) =
      ‖Υ‖ * δ⁻¹ * ((M : ℝ) * M8.boxdataMass Q G) := by
    rw [show ∀ r a d : ℝ, r * (a * (d * r)) = a * d * (r * r) from fun _ _ _ => by ring, Real.mul_self_sqrt hMb]
  rw [e]
  rcases eq_or_ne (M : ℝ) 0 with hM | hM
  · rw [hM, inv_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.2 hδ.le)) hb
  · exact le_of_eq (by field_simp)

/-! ### The walk bound for `q_i` -/

/-- `‖q₁‖₁ ≤ δ⁻¹ ∑_{y ∈ Λ_obs} Im g_y` (proof of Lemma 13.10), from the column sums of `X⁺`. -/
lemma sum_norm_boxdataQ₁_le {D : Λ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hD : ∀ x, δ ≤ D x) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hw₁ : matImPart G = Gᴴ * orbDiag (fun x => (D x : ℂ)) * G) (Q : Finset (Fin 3 → ℤ)) :
    ∑ x, ‖M8.boxdataQ₁ Q G x‖ ≤ δ⁻¹ * ∑ y ∈ Finset.univ.filter (fun y : Λ => y.1 ∈ Q), (siteTrace G y).im := by
  have h1 : ∀ x : Λ, ‖M8.boxdataQ₁ Q G x‖ ≤ ∑ y ∈ Finset.univ.filter (fun y : Λ => y.1 ∈ Q), (twoRes G Gᴴ x y).re := by
    intro x
    rw [Finset.sum_filter]
    unfold M8.boxdataQ₁ Matrix.mulVec dotProduct
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    unfold QD.indicator
    split_ifs
    · rw [mul_one]
      change ‖twoRes G Gᴴ x y‖ ≤ (twoRes G Gᴴ x y).re
      rw [QD.Lib.Resolvent.twoRes_conjTranspose, Complex.ofReal_re, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    · rw [mul_zero, norm_zero]
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => sum_twoRes_col_le hδ hD hw₁ y

/-- `‖K v‖₂ ≤ κ ‖v‖₁` when the columns of `K` have Euclidean norm at most `κ`. -/
lemma l2S_mulVec_le_of_col (K : Matrix Λ Λ ℂ) {κ : ℝ} (hK : ∀ y, √(∑ x, ‖K x y‖ ^ 2) ≤ κ) (v : Λ → ℂ) :
    QD.Lib.Approx.l2S (K *ᵥ v) ≤ κ * ∑ y, ‖v y‖ := by
  have e : K *ᵥ v = ∑ y, v y • fun x => K x y := by
    funext x
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun y _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [e, Finset.mul_sum]
  refine (Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  have h : QD.Lib.Approx.l2S (v y • fun x => K x y) = ‖v y‖ * QD.Lib.Approx.l2S (fun x => K x y) := by
    change ‖v y • (WithLp.toLp 2 fun x => K x y : EuclideanSpace ℂ Λ)‖ = _
    exact norm_smul _ _
  rw [h, mul_comm κ, QD.Lib.Approx.l2S_eq]
  exact mul_le_mul_of_nonneg_left (hK y) (norm_nonneg _)

/-- A nonnegative matrix with column sums at most one does not increase the `ℓ¹` norm. -/
lemma sum_norm_cplx_mulVec_le (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hcol : ∀ y, ∑ x, S x y ≤ 1) (v : Λ → ℂ) :
    ∑ x, ‖(cplx S *ᵥ v) x‖ ≤ ∑ y, ‖v y‖ := by
  have h1 : ∀ x, ‖(cplx S *ᵥ v) x‖ ≤ ∑ y, S x y * ‖v y‖ := fun x => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg _)
    change ‖((S x y : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (hS x y)]
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hcol y)

/-- `‖X S q‖₂ ≤ ‖X - K‖ ‖q‖₂ + κ ‖q‖₁` (the walk bound of the proof of Lemma 13.10). -/
lemma l2_walk_le (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hcol : ∀ y, ∑ x, S x y ≤ 1) (hSn : ‖cplx S‖ ≤ 1)
    (X K : Matrix Λ Λ ℂ) {ε κ : ℝ} (hXK : ‖X - K‖ ≤ ε) (hκ : 0 ≤ κ) (hK : ∀ y, √(∑ x, ‖K x y‖ ^ 2) ≤ κ) (q : Λ → ℂ) :
    QD.Lib.Approx.l2S (X *ᵥ (cplx S *ᵥ q)) ≤ ε * QD.Lib.Approx.l2S q + κ * ∑ y, ‖q y‖ := by
  have e : X *ᵥ (cplx S *ᵥ q) = (X - K) *ᵥ (cplx S *ᵥ q) + K *ᵥ (cplx S *ᵥ q) := by
    rw [Matrix.sub_mulVec, sub_add_cancel]
  rw [e]
  refine (map_add_le_add _ _ _).trans (add_le_add ?_ ?_)
  · have hSq : QD.Lib.Approx.l2S (cplx S *ᵥ q) ≤ QD.Lib.Approx.l2S q :=
      (l2S_mulVec_le _ _).trans (mul_le_of_le_one_left (apply_nonneg _ _) hSn)
    exact (l2S_mulVec_le _ _).trans (mul_le_mul hXK hSq (apply_nonneg _ _) ((norm_nonneg _).trans hXK))
  · exact (l2S_mulVec_le_of_col K hK _).trans (mul_le_mul_of_nonneg_left (sum_norm_cplx_mulVec_le S hS hcol q) hκ)

/-! ### The scalar arithmetic of the drift -/

/-- Young's inequality for the walk term (proof of Lemma 13.10). -/
lemma young_walk {h μ a E P : ℝ} (hh : 0 < h) (hP : P ≤ a * (μ * h ^ 2 * a + E)) :
    2 / h ^ 2 * P ≤ (2 * μ + 1 / 16) * a ^ 2 + 16 * E ^ 2 / h ^ 4 := by
  have h2 : (0 : ℝ) < h ^ 2 := pow_pos hh 2
  refine (mul_le_mul_of_nonneg_left hP (div_nonneg zero_le_two h2.le)).trans ?_
  have e : (2 * μ + 1 / 16) * a ^ 2 + 16 * E ^ 2 / h ^ 4 - 2 / h ^ 2 * (a * (μ * h ^ 2 * a + E)) =
      (a / 4 - 4 * E / h ^ 2) ^ 2 := by
    field_simp
    ring
  have := sq_nonneg (a / 4 - 4 * E / h ^ 2)
  linarith

/-- The drift of `Q_f` (proof of Lemma 13.10). `a_i = ‖q_i‖`, `W_i = Re⟨q_i, X⁺ S q_i⟩` (with the transposes for `i = 2`),
`R_i = Re⟨q_i, Y_i⟩` the remaining drift, `B` the sum of the bracket rates, `β = C R^1000 υ` and `E` the reference error. The
term `-(a₁² + a₂²)` is the derivative of `h⁻²`. -/
lemma drift_Qf_le {h μ β E b Q a₁ a₂ W₁ W₂ R₁ R₂ B : ℝ} (hh : 0 < h) (hμ : μ ≤ 1 / 16) (hβ : 0 ≤ β)
    (hβ' : 5 * β ≤ 5 / 16) (hb : 0 ≤ b) (hQ : 0 ≤ Q) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (haQ : a₁ ^ 2 + a₂ ^ 2 = h ^ 2 * Q) (hW₁ : W₁ ≤ a₁ * (μ * h ^ 2 * a₁ + E)) (hW₂ : W₂ ≤ a₂ * (μ * h ^ 2 * a₂ + E))
    (hR₁ : R₁ ≤ a₁ * (β * h ^ 3 * √(b + Q))) (hR₂ : R₂ ≤ a₂ * (β * h ^ 3 * √(b + Q))) (hB : B ≤ β * h ^ 4 * (b + Q)) :
    -(a₁ ^ 2 + a₂ ^ 2) + (h ^ 2)⁻¹ * (2 * (W₁ + R₁) + 2 * (W₂ + R₂) + B) ≤
      -(1 / 2) * h ^ 2 * Q + 32 * E ^ 2 / h ^ 4 + 5 * β * h ^ 2 * b := by
  have h2 : (0 : ℝ) < h ^ 2 := pow_pos hh 2
  have hbQ : 0 ≤ b + Q := add_nonneg hb hQ
  have ha : ∀ a : ℝ, 0 ≤ a → a ^ 2 ≤ h ^ 2 * Q → a ≤ h * √(b + Q) := fun a ha0 ha2 => by
    refine le_of_sq_le_sq ?_ (mul_nonneg hh.le (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt hbQ]
    exact ha2.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hb) h2.le)
  have hs : h * √(b + Q) * (β * h ^ 3 * √(b + Q)) = β * h ^ 4 * (b + Q) := by
    rw [show h * √(b + Q) * (β * h ^ 3 * √(b + Q)) = β * h ^ 4 * (√(b + Q) * √(b + Q)) by ring,
      Real.mul_self_sqrt hbQ]
  have hr : ∀ a R : ℝ, 0 ≤ a → a ^ 2 ≤ h ^ 2 * Q → R ≤ a * (β * h ^ 3 * √(b + Q)) → R ≤ β * h ^ 4 * (b + Q) :=
    fun a R ha0 ha2 hR => by
      refine hR.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right (ha a ha0 ha2) ?_) hs)
      exact mul_nonneg (mul_nonneg hβ (pow_nonneg hh.le _)) (Real.sqrt_nonneg _)
  have r1 := hr a₁ R₁ ha₁ (by have := sq_nonneg a₂; linarith) hR₁
  have r2 := hr a₂ R₂ ha₂ (by have := sq_nonneg a₁; linarith) hR₂
  have y1 := young_walk hh hW₁
  have y2 := young_walk hh hW₂
  have hrest : (h ^ 2)⁻¹ * (2 * R₁ + 2 * R₂ + B) ≤ 5 * β * h ^ 2 * (b + Q) := by
    refine (mul_le_mul_of_nonneg_left (show 2 * R₁ + 2 * R₂ + B ≤ 5 * (β * h ^ 4 * (b + Q)) by linarith)
      (inv_nonneg.2 h2.le)).trans_eq ?_
    field_simp
  have hsplit : (h ^ 2)⁻¹ * (2 * (W₁ + R₁) + 2 * (W₂ + R₂) + B) =
      2 / h ^ 2 * W₁ + 2 / h ^ 2 * W₂ + (h ^ 2)⁻¹ * (2 * R₁ + 2 * R₂ + B) := by ring
  have hQ' : 0 ≤ h ^ 2 * Q := mul_nonneg h2.le hQ
  have k1 : (2 * μ + 1 / 16) * (h ^ 2 * Q) ≤ 3 / 16 * (h ^ 2 * Q) := mul_le_mul_of_nonneg_right (by linarith) hQ'
  have k2 : 5 * β * (h ^ 2 * Q) ≤ 5 / 16 * (h ^ 2 * Q) := mul_le_mul_of_nonneg_right hβ' hQ'
  have k3 : (2 * μ + 1 / 16) * a₁ ^ 2 + (2 * μ + 1 / 16) * a₂ ^ 2 = (2 * μ + 1 / 16) * (h ^ 2 * Q) := by
    rw [← haQ, mul_add]
  have k4 : 16 * E ^ 2 / h ^ 4 + 16 * E ^ 2 / h ^ 4 = 32 * E ^ 2 / h ^ 4 := by ring
  rw [hsplit, haQ]
  linarith

/-- The drift of `b + C_f Q_f` with `C_f = 2 A` (proof of Lemma 13.10): the term `A h² Q_f` of (13.28) is absorbed.
-/
lemma drift_total_le {h A β F b Q db dQ : ℝ} (hA : 0 ≤ A) (hdb : db ≤ A * h ^ 2 * Q + β * h ^ 2 * b)
    (hdQ : dQ ≤ -(1 / 2) * h ^ 2 * Q + F + 5 * β * h ^ 2 * b) :
    db + 2 * A * dQ ≤ 2 * A * F + (1 + 10 * A) * β * h ^ 2 * b := by
  have h1 := mul_le_mul_of_nonneg_left hdQ (show 0 ≤ 2 * A by linarith)
  have e : A * h ^ 2 * Q + β * h ^ 2 * b + 2 * A * (-(1 / 2) * h ^ 2 * Q + F + 5 * β * h ^ 2 * b) =
      2 * A * F + (1 + 10 * A) * β * h ^ 2 * b := by ring
  linarith

end QD.M8Square
