module

public import QD.Statements.M7.M7aExpConjClaim
public import QD.Lib.BlockNorm
public import Mathlib.Analysis.Complex.Exponential

/-!
# Library: exponential conjugation of a range-one inverse

Claim `M7aExpConjClaim` (proof of Lemma 11.2), moved from `Proofs/M7aExpConjClaim.lean`; also used for
Lemma 14.10 (the conjugation in case (i)).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.ExpConj

variable {n α : Type*} [Fintype n] [DecidableEq n] [DecidableEq α]

/-- Keeping the entries where a row label equals a column label does not increase the operator norm. -/
lemma norm_labelled_le (O : Matrix n n ℂ) (a b : n → α) :
    ‖Matrix.of fun p q => if a p = b q then O p q else 0‖ ≤ ‖O‖ := by
  rw [Matrix.cstar_norm_def (A := Matrix.of fun p q => if a p = b q then O p q else 0)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let w : α → EuclideanSpace ℂ n := fun k => WithLp.toLp 2 fun q => if k = b q then v.ofLp q else 0
  let K : Finset α := Finset.univ.image a
  have h1 : ∀ p, (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Matrix.of fun p q => if a p = b q then O p q else 0) v).ofLp p =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) O (w (a p))).ofLp p := fun p => by
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.of_apply, w]
    exact Finset.sum_congr rfl fun q _ => by split <;> simp
  have h2 : ∀ k, ∑ p ∈ Finset.univ.filter (fun p => a p = k),
      ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) O (w k)).ofLp p‖ ^ 2 ≤ ‖O‖ ^ 2 * ‖w k‖ ^ 2 := fun k => by
    refine (Finset.sum_le_univ_sum_of_nonneg fun p => sq_nonneg _).trans ?_
    rw [← EuclideanSpace.norm_sq_eq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
  have h3 : ∑ k ∈ K, ‖w k‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, w]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun q _ => ?_
    have : ∀ k, ‖if k = b q then v.ofLp q else 0‖ ^ 2 = if k = b q then ‖v.ofLp q‖ ^ 2 else 0 :=
      fun k => by split <;> simp
    simp only [this, Finset.sum_ite_eq']
    split
    · exact le_rfl
    · exact sq_nonneg _
  rw [EuclideanSpace.norm_sq_eq, mul_pow,
    ← Finset.sum_fiberwise_of_maps_to (g := a) (t := K) (fun p _ => Finset.mem_image_of_mem a (Finset.mem_univ p))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => le_trans (le_of_eq ?_) (h2 k)
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [h1 p, (Finset.mem_filter.mp hp).2]

/-- Conjugation by `exp (t g)` moves a matrix whose off-diagonal part joins only neighbouring levels of `g` by a little. -/
lemma norm_conj_sub_le (Z O : Matrix n n ℂ) (g : n → ℕ) (t : ℝ)
    (hO : ∀ p q, (Real.exp (t * g p) : ℂ) * Z p q * (Real.exp (-(t * g q)) : ℂ) - Z p q =
      ((Real.exp (t * ((g p : ℝ) - g q)) - 1 : ℝ) : ℂ) * O p q)
    (hg : ∀ p q, O p q ≠ 0 → g p ≤ g q + 1 ∧ g q ≤ g p + 1) (ht : |t| ≤ 1) :
    ‖Matrix.diagonal (fun p => (Real.exp (t * g p) : ℂ)) * Z *
        Matrix.diagonal (fun p => (Real.exp (-(t * g p)) : ℂ)) - Z‖ ≤ 4 * |t| * ‖O‖ := by
  set U : Matrix n n ℂ := Matrix.of fun p q => if g p = g q + 1 then O p q else 0 with hU
  set L : Matrix n n ℂ := Matrix.of fun p q => if g p + 1 = g q then O p q else 0 with hL
  have key : Matrix.diagonal (fun p => (Real.exp (t * g p) : ℂ)) * Z *
        Matrix.diagonal (fun p => (Real.exp (-(t * g p)) : ℂ)) - Z =
      ((Real.exp t - 1 : ℝ) : ℂ) • U + ((Real.exp (-t) - 1 : ℝ) : ℂ) • L := by
    ext p q
    rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hO, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, hU, hL, Matrix.of_apply, Matrix.of_apply, smul_eq_mul, smul_eq_mul]
    by_cases h0 : O p q = 0
    · simp [h0]
    obtain ⟨h1, h2⟩ := hg p q h0
    rcases (by omega : g p = g q + 1 ∨ g p + 1 = g q ∨ g p = g q) with h | h | h
    · have h' : ¬ g p + 1 = g q := by omega
      have e : (g p : ℝ) - g q = 1 := by rw [h]; push_cast; ring
      rw [ite_eq_left h, ite_eq_right h', e, mul_one, mul_zero, add_zero]
    · have h' : ¬ g p = g q + 1 := by omega
      have e : (g p : ℝ) - g q = -1 := by rw [← h]; push_cast; ring
      rw [ite_eq_right h', ite_eq_left h, e, mul_neg_one, mul_zero, zero_add]
    · have h' : ¬ g p = g q + 1 := by omega
      have h'' : ¬ g p + 1 = g q := by omega
      rw [ite_eq_right h', ite_eq_right h'', h]
      simp
  have hUn : ‖U‖ ≤ ‖O‖ := norm_labelled_le O g (fun q => g q + 1)
  have hLn : ‖L‖ ≤ ‖O‖ := norm_labelled_le O (fun p => g p + 1) g
  have he : ∀ s : ℝ, |s| ≤ 1 → ‖((Real.exp s - 1 : ℝ) : ℂ)‖ ≤ 2 * |s| := fun s hs => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_exp_sub_one_le hs
  rw [key]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h1 := mul_le_mul (he t ht) hUn (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul (he (-t) (by rwa [abs_neg])) hLn (norm_nonneg _) (by positivity)
  rw [abs_neg] at h2
  linarith

/-- Neumann-series bound for a small perturbation of an invertible matrix, applied to a conjugate. -/
lemma norm_conj_inv_le (Z D D' : Matrix n n ℂ) (b₂ : ℝ) (hZ : IsUnit Z) (hD : D * D' = 1) (hb : 0 < b₂)
    (hE : ‖D * Z * D' - Z‖ ≤ 1 / (2 * b₂)) (hinv : ‖Z⁻¹‖ ≤ b₂) : ‖D * Z⁻¹ * D'‖ ≤ 2 * b₂ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  have hD' : D' * D = 1 := mul_eq_one_comm.mp hD
  set Y := D * Z⁻¹ * D' with hY
  set E := D * Z * D' - Z with hEdef
  have h1 : (D * Z * D') * Y = 1 := by
    rw [hY]
    calc D * Z * D' * (D * Z⁻¹ * D') = D * Z * (D' * D) * Z⁻¹ * D' := by simp only [Matrix.mul_assoc]
      _ = D * (Z * Z⁻¹) * D' := by rw [hD', Matrix.mul_one, Matrix.mul_assoc D Z]
      _ = 1 := by rw [Matrix.mul_nonsing_inv Z hdet, Matrix.mul_one, hD]
  have h2 : Y = Z⁻¹ - Z⁻¹ * (E * Y) := by
    have : E * Y = 1 - Z * Y := by rw [hEdef, Matrix.sub_mul, h1]
    rw [this, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Z hdet, Matrix.one_mul,
      sub_sub_cancel]
  have h3 : ‖Y‖ ≤ b₂ + b₂ * (1 / (2 * b₂) * ‖Y‖) := by
    calc ‖Y‖ = ‖Z⁻¹ - Z⁻¹ * (E * Y)‖ := congrArg _ h2
      _ ≤ ‖Z⁻¹‖ + ‖Z⁻¹‖ * (‖E‖ * ‖Y‖) := (norm_sub_le _ _).trans (by
          gcongr
          exact (Matrix.l2_opNorm_mul _ _).trans (by gcongr; exact Matrix.l2_opNorm_mul _ _))
      _ ≤ _ := by gcongr
  have h4 : b₂ * (1 / (2 * b₂) * ‖Y‖) = ‖Y‖ / 2 := by field_simp
  linarith

theorem proof : QD.M7aExpConjClaim.Stmt := by
  refine ⟨1 / 8, by norm_num, ?_⟩
  intro Λ M Z b₁ b₂ hZ hR hb₁ hb₂ hoff hinv y₀ ℓ D D'
  change ‖Z - Matrix.of fun p q => if p.1 = q.1 then Z p q else 0‖ ≤ b₁ at hoff
  change ‖Z⁻¹‖ ≤ b₂ at hinv
  set O := Z - Matrix.of fun p q => if p.1 = q.1 then Z p q else 0 with hOdef
  have hden : 0 < 1 + b₁ * b₂ := by have := mul_nonneg hb₁ hb₂.le; linarith
  have hℓ0 : 0 ≤ ℓ := div_nonneg (by norm_num) hden.le
  have hℓ1 : ℓ ≤ 1 := by
    change 1 / 8 / (1 + b₁ * b₂) ≤ 1
    rw [div_le_one hden]; have := mul_nonneg hb₁ hb₂.le; linarith
  have hsmall : 4 * ℓ * b₁ ≤ 1 / (2 * b₂) := by
    have e : 4 * ℓ * b₁ = b₁ / (2 * (1 + b₁ * b₂)) := by
      change 4 * (1 / 8 / (1 + b₁ * b₂)) * b₁ = _
      field_simp
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  let g : Λ × Fin M → ℕ := fun p => supDist p.1.1 y₀.1
  have main : ∀ t : ℝ, |t| = ℓ →
      ‖Matrix.diagonal (fun p => (Real.exp (t * g p) : ℂ)) * Z *
          Matrix.diagonal (fun p => (Real.exp (-(t * g p)) : ℂ)) - Z‖ ≤ 1 / (2 * b₂) := by
    intro t ht
    refine (norm_conj_sub_le Z O g t (fun p q => ?_) (fun p q h => ?_) (ht.le.trans hℓ1)).trans ?_
    · have e : (Real.exp (t * g p) : ℂ) * Z p q * (Real.exp (-(t * g q)) : ℂ) =
          (Real.exp (t * ((g p : ℝ) - g q)) : ℂ) * Z p q := by
        rw [mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add]
        ring_nf
      rw [e, hOdef, Matrix.sub_apply, Matrix.of_apply]
      split
      · rename_i h
        have : g p = g q := by simp only [g, h]
        simp [this]
      · push_cast
        ring
    · rw [hOdef, Matrix.sub_apply, Matrix.of_apply] at h
      split at h
      · simp at h
      rename_i hne
      rw [sub_zero] at h
      have hnn : IsNNBond p.1.1 q.1.1 := by
        by_contra hc
        exact h (congrFun (congrFun (hR p.1 q.1 hne hc) p.2) q.2)
      have hi : ∀ i, (p.1.1 i - q.1.1 i).natAbs ≤ 1 := fun i =>
        hnn ▸ Finset.single_le_sum (f := fun j => (p.1.1 j - q.1.1 j).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have step : ∀ u v : Fin 3 → ℤ, (∀ i, (u i - v i).natAbs ≤ 1) → supDist u y₀.1 ≤ supDist v y₀.1 + 1 := by
        intro u v huv
        refine Finset.sup_le fun i hi' => ?_
        have h1 : (v i - y₀.1 i).natAbs ≤ supDist v y₀.1 :=
          Finset.le_sup (f := fun i => (v i - y₀.1 i).natAbs) hi'
        have h2 := huv i
        omega
      exact ⟨step _ _ hi, step _ _ fun i => by have := hi i; omega⟩
    · rw [ht]
      exact (mul_le_mul_of_nonneg_left hoff (by positivity)).trans hsmall
  refine ⟨main ℓ (abs_of_nonneg hℓ0), fun x => ?_⟩
  have inv : ∀ t : ℝ, |t| = ℓ →
      ‖Matrix.diagonal (fun p => (Real.exp (t * g p) : ℂ)) * Z⁻¹ *
          Matrix.diagonal (fun p => (Real.exp (-(t * g p)) : ℂ))‖ ≤ 2 * b₂ := by
    intro t ht
    refine norm_conj_inv_le Z _ _ b₂ hZ ?_ hb₂ (main t ht) hinv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext p
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hexp : -(1 / 8 * (supDist x.1 y₀.1 : ℝ)) / (1 + b₁ * b₂) = -(ℓ * supDist x.1 y₀.1) := by
    change _ = -(1 / 8 / (1 + b₁ * b₂) * _)
    ring
  have hy : supDist y₀.1 y₀.1 = 0 := by simp [supDist]
  have fin : ∀ (t : ℝ), |t| = ℓ → ∀ u v : Λ,
      (∀ a b, Real.exp (t * g (u, a)) * Real.exp (-(t * g (v, b))) = Real.exp (ℓ * supDist x.1 y₀.1)) →
      matOpNorm (block Z⁻¹ u v) ≤ 2 * b₂ * Real.exp (-(ℓ * supDist x.1 y₀.1)) := by
    intro t ht u v h
    have e : block (Matrix.diagonal (fun p => (Real.exp (t * g p) : ℂ)) * Z⁻¹ *
          Matrix.diagonal (fun p => (Real.exp (-(t * g p)) : ℂ))) u v =
        (Real.exp (ℓ * supDist x.1 y₀.1) : ℂ) • block Z⁻¹ u v := by
      ext a b
      simp only [block, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
      rw [mul_right_comm, ← Complex.ofReal_mul, h a b]
    have h1 := (QD.Lib.norm_block_le _ u v).trans (inv t ht)
    rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    change ‖block Z⁻¹ u v‖ ≤ _
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _)]
    exact h1
  rw [hexp]
  refine ⟨fin ℓ (abs_of_nonneg hℓ0) x y₀ fun a b => ?_,
    fin (-ℓ) (by rw [abs_neg, abs_of_nonneg hℓ0]) y₀ x fun a b => ?_⟩
  · simp [g, hy]
  · simp [g, hy]

end QD.Lib.ExpConj
