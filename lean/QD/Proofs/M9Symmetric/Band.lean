module

public import QD.Lib.NeumannBands
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The walk form on edges and the choice of the length `a` (§14.10, proof of Lemma 14.14)

`⟨v, (1 - S)v⟩ = ∑ c_e (∇_e v)²`, the decomposition `w = w₁ + w₀ + w₂`, the disjointness of the middle bands at lengths of ratio
`q³`, and the gradient energy of the trial potentials.
-/

@[expose] public section

open scoped Matrix

namespace QD.M9Symmetric

open Finset QD.Lib.AltSlopes

variable {Λ : Finset (Fin 3 → ℤ)}

/-- `⟨v, (1 - S)v⟩` as a sum over the forward edges. -/
noncomputable def edgeForm (c : Cond) (v : Λ → ℝ) : ℝ :=
  ∑ x : Λ, ∑ j, c x.1 j * edgeGrad v x j ^ 2

lemma walk_form_eq (c : Cond) (v : Λ → ℝ) : v ⬝ᵥ ((1 - walkMatrix c Λ) *ᵥ v) = edgeForm c v := by
  set S := walkMatrix c Λ with hS
  have hD := Lib.DirichletForms.dirichlet_eq S (Lib.Walk.walkMatrix_symm) (Lib.Walk.walkMatrix_row_sum)
    (fun x => (v x : ℂ))
  have hstar : star (fun x => (v x : ℂ)) = fun x => (v x : ℂ) := by
    funext x
    exact Complex.conj_ofReal _
  have hsub : (1 : Matrix Λ Λ ℂ) - cplx S = cplx (1 - S) := by
    rw [Lib.Cplx.cplx_sub, Lib.Cplx.cplx_one]
  rw [hstar, hsub, Lib.Cplx.cplx_form, Complex.ofReal_re] at hD
  have hterm : ∀ x y : Λ, S x y * ‖(v x : ℂ) - (v y : ℂ)‖ ^ 2 =
      ∑ j, ((if y.1 = x.1 + coordVec j then c x.1 j * (v x - v y) ^ 2 else 0) +
        (if x.1 = y.1 + coordVec j then c y.1 j * (v y - v x) ^ 2 else 0)) := by
    intro x y
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hb : S x y * (v x - v y) ^ 2 = c.bond x.1 y.1 * (v x - v y) ^ 2 := by
      by_cases h : x = y
      · subst h
        rw [sub_self, zero_pow two_ne_zero, mul_zero, mul_zero]
      · rw [hS]
        unfold walkMatrix
        rw [ite_eq_right h]
    rw [hb]
    unfold Cond.bond
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have h1 : ∑ x : Λ, ∑ y : Λ, ∑ j, (if y.1 = x.1 + coordVec j then c x.1 j * (v x - v y) ^ 2 else 0) =
      edgeForm c v := by
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have h := sum_ite_site (Λ := Λ) (x.1 + coordVec j) (fun z => c x.1 j * (v x - M7.extendZero v z) ^ 2)
    simp only [extendZero_val] at h
    rw [h]
    unfold edgeGrad
    split_ifs <;> ring
  have h2 : ∑ x : Λ, ∑ y : Λ, ∑ j, (if x.1 = y.1 + coordVec j then c y.1 j * (v y - v x) ^ 2 else 0) =
      edgeForm c v := by
    rw [sum_comm]
    exact h1
  simp_rw [hterm, sum_add_distrib] at hD
  rw [h1, h2] at hD
  linarith

/-- The Minkowski inequality for a weighted sum of squares. -/
lemma sqrt_weighted_add_le {α : Type*} (s : Finset α) (w a b : α → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    √(∑ i ∈ s, w i * (a i + b i) ^ 2) ≤ √(∑ i ∈ s, w i * a i ^ 2) + √(∑ i ∈ s, w i * b i ^ 2) := by
  set A := ∑ i ∈ s, w i * a i ^ 2 with hA
  set B := ∑ i ∈ s, w i * b i ^ 2 with hB
  have hA0 : 0 ≤ A := sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hB0 : 0 ≤ B := sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hsq : ∀ d : α → ℝ, ∑ i ∈ s, (√(w i) * d i) ^ 2 = ∑ i ∈ s, w i * d i ^ 2 := fun d =>
    sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have hcs : ∑ i ∈ s, w i * (a i * b i) ≤ √A * √B := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => √(w i) * a i) (fun i => √(w i) * b i)
    rw [hsq, hsq] at h
    refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) h
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw i hi)]
  have e : ∑ i ∈ s, w i * (a i + b i) ^ 2 = A + 2 * ∑ i ∈ s, w i * (a i * b i) + B := by
    rw [hA, hB, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), e, add_sq, Real.sq_sqrt hA0,
    Real.sq_sqrt hB0]
  linarith

/-- The gradient energy of the trial potentials `w̃ᵢ` against that of `w`, with the middle band `w₀` removed. -/
lemma sum_edgeForm_le {ι : Type*} [Fintype ι] {c : Cond} (hc0 : ∀ x j, 0 ≤ c x j) (hc2 : ∀ x j, c x j ≤ 1 / 2)
    (w w₀ v : Λ → ℝ) (hv : v = w - w₀) (wt : ι → Λ → ℝ) (t : ι → (Fin 3 → ℤ) → ℝ)
    (ht : ∀ x : Λ, ∑ i, t i x.1 ^ 2 ≤ 1) {J ρ σ : ℝ} (hJ : 0 ≤ J) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hρσ : ρ + σ ≤ 1)
    (hw : J ^ 2 * edgeForm c w ≤ 1) (h0 : J ^ 2 * gradSq w₀ ≤ ρ ^ 2)
    (hE : J ^ 2 * ∑ i, ∑ x : Λ, ∑ k, (edgeGrad (wt i) x k - t i x.1 * edgeGrad v x k) ^ 2 ≤ σ ^ 2) :
    J ^ 2 * ∑ i, edgeForm c (wt i) ≤ J ^ 2 * edgeForm c w + 3 * (ρ + σ) := by
  set wc : Λ × Fin 3 → ℝ := fun p => c p.1.1 p.2 with hwc
  set g : (Λ → ℝ) → Λ × Fin 3 → ℝ := fun u p => edgeGrad u p.1 p.2 with hg
  have hform : ∀ u : Λ → ℝ, edgeForm c u = ∑ p, wc p * g u p ^ 2 := fun u => by
    rw [edgeForm, Fintype.sum_prod_type]
  have hhalf : ∀ d : Λ → Fin 3 → ℝ, ∑ x : Λ, ∑ k, c x.1 k * d x k ^ 2 ≤ (∑ x : Λ, ∑ k, d x k ^ 2) / 2 := by
    intro d
    rw [sum_div]
    refine sum_le_sum fun x _ => ?_
    rw [sum_div]
    refine sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_right (hc2 x.1 k) (sq_nonneg (d x k))
    linarith
  have hsqJ : ∀ X : ℝ, √(J ^ 2 * X) = J * √X := fun X => by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hJ]
  -- remove the middle band
  have h1 : J * √(edgeForm c v) ≤ J * √(edgeForm c w) + ρ := by
    have hm := sqrt_weighted_add_le univ wc (g w) (fun p => -g w₀ p) (fun p _ => hc0 _ _)
    have e1 : ∀ p, g w p + -g w₀ p = g v p := fun p => by
      have h := edgeGrad_sub_smul w w₀ 1 p.1 p.2
      rw [one_smul, one_mul] at h
      rw [hg, hv]
      simp only
      rw [h, sub_eq_add_neg]
    simp only [e1, neg_sq] at hm
    rw [← hform, ← hform, ← hform] at hm
    have h2 : J * √(edgeForm c w₀) ≤ ρ := by
      rw [← hsqJ]
      refine (Real.sqrt_le_left hρ).2 ?_
      have h3 := mul_le_mul_of_nonneg_left (hhalf fun x k => edgeGrad w₀ x k) (sq_nonneg J)
      have h4 : 0 ≤ J ^ 2 * gradSq w₀ := mul_nonneg (sq_nonneg _) (gradSq_nonneg _)
      change J ^ 2 * edgeForm c w₀ ≤ J ^ 2 * (gradSq w₀ / 2) at h3
      linarith
    have h5 := mul_le_mul_of_nonneg_left hm hJ
    rw [mul_add] at h5
    linarith
  -- insert the multipliers
  have h6 : J * √(∑ i, edgeForm c (wt i)) ≤ J * √(edgeForm c v) + σ := by
    set W : ι × (Λ × Fin 3) → ℝ := fun p => wc p.2 with hW
    have hm := sqrt_weighted_add_le univ W (fun p => t p.1 p.2.1.1 * g v p.2)
      (fun p => g (wt p.1) p.2 - t p.1 p.2.1.1 * g v p.2) (fun p _ => hc0 _ _)
    have e1 : ∑ p, W p * (t p.1 p.2.1.1 * g v p.2 + (g (wt p.1) p.2 - t p.1 p.2.1.1 * g v p.2)) ^ 2 =
        ∑ i, edgeForm c (wt i) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      rw [hform]
      refine sum_congr rfl fun p _ => ?_
      rw [add_sub_cancel]
    have e2 : ∑ p, W p * (t p.1 p.2.1.1 * g v p.2) ^ 2 ≤ edgeForm c v := by
      rw [Fintype.sum_prod_type_right, hform]
      refine sum_le_sum fun p _ => ?_
      have e : ∑ i, W (i, p) * (t i p.1.1 * g v p) ^ 2 = (wc p * g v p ^ 2) * ∑ i, t i p.1.1 ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by
          rw [hW]
          ring
      rw [e]
      exact mul_le_of_le_one_right (mul_nonneg (hc0 _ _) (sq_nonneg _)) (ht p.1)
    have e3 : J * √(∑ p, W p * (g (wt p.1) p.2 - t p.1 p.2.1.1 * g v p.2) ^ 2) ≤ σ := by
      rw [← hsqJ]
      refine (Real.sqrt_le_left hσ).2 ?_
      have h3 : ∑ p, W p * (g (wt p.1) p.2 - t p.1 p.2.1.1 * g v p.2) ^ 2 ≤
          (∑ i, ∑ x : Λ, ∑ k, (edgeGrad (wt i) x k - t i x.1 * edgeGrad v x k) ^ 2) / 2 := by
        rw [Fintype.sum_prod_type, sum_div]
        refine sum_le_sum fun i _ => ?_
        rw [Fintype.sum_prod_type]
        exact hhalf fun x k => edgeGrad (wt i) x k - t i x.1 * edgeGrad v x k
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg J)
      have h5 : 0 ≤ J ^ 2 * ∑ i, ∑ x : Λ, ∑ k, (edgeGrad (wt i) x k - t i x.1 * edgeGrad v x k) ^ 2 :=
        mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      linarith
    rw [e1] at hm
    have h7 := mul_le_mul_of_nonneg_left (hm.trans (add_le_add (Real.sqrt_le_sqrt e2) le_rfl)) hJ
    rw [mul_add] at h7
    linarith
  have hX0 : ∀ u : Λ → ℝ, 0 ≤ edgeForm c u := fun u =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hc0 _ _) (sq_nonneg _)
  have hsum0 : 0 ≤ ∑ i, edgeForm c (wt i) := sum_nonneg fun i _ => hX0 _
  set a := J * √(edgeForm c w) with ha
  have ha0 : 0 ≤ a := mul_nonneg hJ (Real.sqrt_nonneg _)
  have ha2 : a ^ 2 = J ^ 2 * edgeForm c w := by
    rw [ha, mul_pow, Real.sq_sqrt (hX0 _)]
  have ha1 : a ≤ 1 := (sq_le_one_iff₀ ha0).1 (ha2 ▸ hw)
  have h8 : J * √(∑ i, edgeForm c (wt i)) ≤ a + (ρ + σ) := by linarith
  have h9 := pow_le_pow_left₀ (mul_nonneg hJ (Real.sqrt_nonneg _)) h8 2
  rw [mul_pow, Real.sq_sqrt hsum0] at h9
  have h10 : (ρ + σ) ^ 2 ≤ ρ + σ := by
    rw [sq]
    exact mul_le_of_le_one_left (add_nonneg hρ hσ) hρσ
  have h11 : a * (ρ + σ) ≤ ρ + σ := mul_le_of_le_one_left (add_nonneg hρ hσ) ha1
  rw [← ha2]
  nlinarith

/-! ### The bands -/

lemma band_split {a q : ℝ} (ha : 0 < a) (hq : 1 ≤ q) (w : Λ → ℝ) :
    w = bandLow a q w + bandMid a q w + bandHigh a q w := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have h12 : (a * q) ^ (-2 : ℝ) ≤ (q / a) ^ 2 := by
    rw [Real.rpow_neg (mul_pos ha hq0).le, Real.rpow_two, ← inv_pow]
    refine pow_le_pow_left₀ (inv_nonneg.2 (mul_pos ha hq0).le) ?_ 2
    rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos ha hq0) ha, one_mul]
    exact (le_mul_of_one_le_right ha.le hq).trans (le_mul_of_one_le_left (mul_pos ha hq0).le hq)
  unfold bandLow bandMid bandHigh spectralProj
  generalize (a * q) ^ (-2 : ℝ) = c₁ at h12 ⊢
  generalize (q / a) ^ 2 = c₂ at h12 ⊢
  rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, ← cfc_add _ _ _ (continuousOn_spec _ _) (continuousOn_spec _ _),
    ← cfc_add _ _ _ (continuousOn_spec _ _) (continuousOn_spec _ _)]
  have h : cfc (fun x => (Set.Iio c₁).indicator (fun _ => (1 : ℝ)) x +
      (Set.Ico c₁ c₂).indicator (fun _ => (1 : ℝ)) x +
      (Set.Ici c₂).indicator (fun _ => (1 : ℝ)) x) (neumannLaplacian Λ) = 1 := by
    rw [← cfc_const_one ℝ (neumannLaplacian Λ) neumann_isHermitian]
    refine cfc_congr fun x _ => ?_
    by_cases h1 : x < c₁
    · have h2 : x < c₂ := h1.trans_le h12
      simp [h1, h1.not_ge, h2.not_ge]
    by_cases h2 : x < c₂
    · simp [h1, h2, not_lt.1 h1, h2.not_ge]
    · simp [h1, h2, not_lt.1 h2]
  rw [h, Matrix.one_mulVec]

/-- Among the lengths `a q^{3m}` the middle bands are disjoint. -/
lemma sum_gradSq_bandMid_le {a q : ℝ} (ha : 0 < a) (hq : 1 ≤ q) (N : ℕ) (w : Λ → ℝ) :
    ∑ m ∈ range N, gradSq (bandMid (a * (q ^ 3) ^ m) q w) ≤ gradSq w := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  set L := neumannLaplacian Λ with hL
  set B : ℕ → Set ℝ := fun m => Set.Ico ((a * (q ^ 3) ^ m * q) ^ (-2 : ℝ)) ((q / (a * (q ^ 3) ^ m)) ^ 2) with hB
  set χ : ℕ → ℝ → ℝ := fun m => (B m).indicator fun _ => (1 : ℝ) with hχ
  set h : ℕ → ℝ → ℝ := fun m x => χ m x * (x * χ m x) with hh
  have h1 : ∀ m, gradSq (bandMid (a * (q ^ 3) ^ m) q w) = w ⬝ᵥ (cfc (h m) L *ᵥ w) := fun m => by
    have e : bandMid (a * (q ^ 3) ^ m) q w = cfc (χ m) L *ᵥ w := rfl
    rw [e, ← neumann_form, hL, neumann_mulVec_cfc, cfc_dot]
  have h2 : ∑ m ∈ range N, w ⬝ᵥ (cfc (h m) L *ᵥ w) = w ⬝ᵥ (cfc (∑ m ∈ range N, h m) L *ᵥ w) := by
    rw [cfc_sum h L (range N) fun m _ => continuousOn_spec _ _, Matrix.sum_mulVec, dotProduct_sum]
  have hdis : ∀ x : ℝ, ∀ m m', x ∈ B m → x ∈ B m' → m = m' := by
    intro x
    have key : ∀ m m', m < m' → x ∈ B m → x ∈ B m' → False := by
      intro m m' hmm hx hx'
      have hpos : ∀ k : ℕ, 0 < a * (q ^ 3) ^ k := fun k => mul_pos ha (pow_pos (pow_pos hq0 _) _)
      have h3 : a * (q ^ 3) ^ m * q ^ 3 ≤ a * (q ^ 3) ^ m' := by
        rw [mul_assoc, ← pow_succ]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ hq) hmm) ha.le
      have h4 : (q / (a * (q ^ 3) ^ m')) ^ 2 ≤ (a * (q ^ 3) ^ m * q) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg (mul_pos (hpos m) hq0).le, Real.rpow_two, ← inv_pow]
        refine pow_le_pow_left₀ (div_nonneg hq0.le (hpos m').le) ?_ 2
        rw [inv_eq_one_div, div_le_div_iff₀ (hpos m') (mul_pos (hpos m) hq0), one_mul]
        have h5 : q * (a * (q ^ 3) ^ m * q) ≤ a * (q ^ 3) ^ m * q ^ 3 := by
          have e : q * (a * (q ^ 3) ^ m * q) = a * (q ^ 3) ^ m * q ^ 2 := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by norm_num)) (hpos m).le
        exact h5.trans h3
      exact absurd (hx'.2.trans_le (h4.trans hx.1)) (lt_irrefl _)
    intro m m' hx hx'
    rcases lt_trichotomy m m' with h | h | h
    · exact (key m m' h hx hx').elim
    · exact h
    · exact (key m' m h hx' hx).elim
  have h3 : w ⬝ᵥ (cfc (∑ m ∈ range N, h m) L *ᵥ w) ≤ w ⬝ᵥ (cfc (fun x : ℝ => x) L *ᵥ w) := by
    refine cfc_form_le _ _ (fun x hx => ?_) w
    have hx0 : 0 ≤ x := spec_nonneg hx
    rw [Finset.sum_apply]
    by_cases hex : ∃ m ∈ range N, x ∈ B m
    · obtain ⟨m, hm, hxm⟩ := hex
      rw [sum_eq_single_of_mem m hm]
      · simp [hh, hχ, hxm]
      · intro m' _ hne
        have : x ∉ B m' := fun hx' => hne (hdis x m' m hx' hxm)
        simp [hh, hχ, this]
    · push Not at hex
      rw [sum_eq_zero fun m hm => by simp [hh, hχ, hex m hm]]
      exact hx0
  simp_rw [h1]
  rw [h2, gradSq_eq_cfc w]
  exact h3

/-- One of the lengths in `[J^{1.02}, J^{1.04}]` has a small middle band. -/
lemma exists_band {J q : ℝ} (hJ : 1 ≤ J) (hlog : 0 < Real.log J) (hq : 1 < q) (w : Λ → ℝ) :
    ∃ A : ℝ, J ^ (1.02 : ℝ) ≤ A ∧ A ≤ J ^ (1.04 : ℝ) ∧
      gradSq (bandMid A q w) ≤ 150 * Real.log q / Real.log J * gradSq w := by
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlq : 0 < Real.log q := Real.log_pos hq
  set z := 0.02 * Real.log J / (3 * Real.log q) with hz
  have hz0 : 0 ≤ z := div_nonneg (mul_nonneg (by norm_num) hlog.le) (mul_nonneg (by norm_num) hlq.le)
  set K := ⌊z⌋₊ with hK
  set a := J ^ (1.02 : ℝ) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hJ0 _
  have hsum := sum_gradSq_bandMid_le ha0 hq.le (K + 1) w
  have hne : (range (K + 1)).Nonempty := nonempty_range_add_one
  obtain ⟨m, hm, hmin⟩ := exists_min_image (range (K + 1)) (fun m => gradSq (bandMid (a * (q ^ 3) ^ m) q w)) hne
  have h1 := card_nsmul_le_sum (range (K + 1)) _ _ hmin
  rw [card_range, nsmul_eq_mul] at h1
  have hmK : (m : ℝ) ≤ z :=
    (Nat.cast_le.2 (Nat.lt_succ_iff.1 (mem_range.1 hm))).trans (Nat.floor_le hz0)
  refine ⟨a * (q ^ 3) ^ m, le_mul_of_one_le_right ha0.le (one_le_pow₀ (one_le_pow₀ hq.le)), ?_, ?_⟩
  · have h2 : (q ^ 3) ^ m ≤ J ^ (0.02 : ℝ) := by
      rw [← Real.log_le_log_iff (pow_pos (pow_pos hq0 _) _) (Real.rpow_pos_of_pos hJ0 _), Real.log_pow,
        Real.log_pow, Real.log_rpow hJ0]
      have h3 := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hlq)).1 hmK
      push_cast
      exact h3
    have e : J ^ (1.04 : ℝ) = a * J ^ (0.02 : ℝ) := by
      rw [ha, ← Real.rpow_add hJ0]
      norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_left h2 ha0.le
  · have h2 : z < (K : ℝ) + 1 := Nat.lt_floor_add_one z
    have h3 : Real.log J / (150 * Real.log q) = z := by
      rw [hz]
      field_simp
      ring
    have h4 : Real.log J ≤ 150 * Real.log q * ((K : ℝ) + 1) := by
      rw [← h3] at h2
      have := (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 150) hlq)).1 h2
      linarith
    have h5 : gradSq (bandMid (a * (q ^ 3) ^ m) q w) * ((K : ℝ) + 1) ≤ gradSq w := by
      rw [mul_comm]
      exact_mod_cast h1.trans hsum
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
    refine (mul_le_mul_of_nonneg_left h4 (gradSq_nonneg _)).trans ?_
    have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 150) hlq.le)
    linarith

end QD.M9Symmetric
