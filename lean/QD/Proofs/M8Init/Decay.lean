module

public import QD.Lib.BlockDecay
public import QD.Lib.BlockSchur
public import QD.Lib.BlockNorm
public import QD.Lib.Shells
public import Mathlib.Analysis.Complex.Exponential

/-!
# Lemma 13.4: exponential decay of the initial resolvent

Conjugation of the pre-inverse by the exponential of a coordinate with a small slope.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Init

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A site of `Λ` has at most `27` sites of `Λ` within `ℓ^∞` distance one. -/
lemma card_near (u : Λ) : (Finset.univ.filter fun v : Λ => supDist v.1 u.1 ≤ 1).card ≤ 27 := by
  have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun v : Λ => supDist v.1 u.1 ≤ 1)
    (t := box (u.1 - fun _ => ((1 : ℕ) : ℤ)) (u.1 + fun _ => ((1 : ℕ) : ℤ))) (fun v => v.1)
    (fun v hv => (QD.Lib.Shells.mem_box_radius v.1 u.1 1).2 (Finset.mem_filter.1 hv).2)
    Subtype.val_injective.injOn
  rw [QD.Lib.Shells.card_box_radius] at h
  exact h

/-- A nearest-neighbour bond changes each coordinate by at most one, so the distance is at most one. -/
lemma coord_le_of_nn {x y : Fin 3 → ℤ} (h : IsNNBond x y) (i : Fin 3) : (x i - y i).natAbs ≤ 1 :=
  h ▸ Finset.single_le_sum (f := fun j => (x j - y j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- The conjugation changes a range-one pre-inverse by at most `54 t R`. -/
lemma norm_conj_change {H Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH1 : IsRangeOne H) {R t : ℝ} (hR : 0 ≤ R)
    (hH : ‖H‖ ≤ R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hZ : ∀ p q : Λ × Fin M, p.1 ≠ q.1 → Z p q = H p q) (f : Λ → ℝ)
    (hf : ∀ u v : Λ, IsNNBond u.1 v.1 → |f u - f v| ≤ 1) :
    ‖Matrix.diagonal (fun p : Λ × Fin M => (Real.exp (t * f p.1) : ℂ)) * Z *
        Matrix.diagonal (fun p : Λ × Fin M => (Real.exp (-(t * f p.1)) : ℂ)) - Z‖ ≤ 54 * t * R := by
  set E := Matrix.diagonal (fun p : Λ × Fin M => (Real.exp (t * f p.1) : ℂ)) * Z *
    Matrix.diagonal (fun p : Λ × Fin M => (Real.exp (-(t * f p.1)) : ℂ)) - Z with hE
  have htR : 0 ≤ 2 * t * R := by positivity
  have hblock : ∀ u v : Λ, block E u v = ((Real.exp (t * (f u - f v)) - 1 : ℝ) : ℂ) • block Z u v := by
    intro u v
    ext a b
    have e : Real.exp (t * (f u - f v)) = Real.exp (t * f u) * Real.exp (-(t * f v)) := by
      rw [← Real.exp_add]
      ring_nf
    simp only [hE, block, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, e]
    push_cast
    ring
  refine QD.Lib.BlockSchur.norm_le_of_block_le E (fun u v => if supDist v.1 u.1 ≤ 1 then 2 * t * R else 0)
    (54 * t * R) (by positivity) (fun u v => ?_) (fun u v => ?_) (fun u => ?_) (fun u v => ?_)
  · split_ifs
    exacts [htR, le_rfl]
  · have : supDist v.1 u.1 = supDist u.1 v.1 := by
      unfold supDist
      exact Finset.sup_congr rfl fun i _ => by omega
    rw [this]
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h27 : (((Finset.univ.filter fun v : Λ => supDist v.1 u.1 ≤ 1).card : ℕ) : ℝ) ≤ 27 := by
      exact_mod_cast card_near u
    exact (mul_le_mul_of_nonneg_right h27 htR).trans_eq (by ring)
  · have hK : 0 ≤ (if supDist v.1 u.1 ≤ 1 then 2 * t * R else 0) := by
      split_ifs
      exacts [htR, le_rfl]
    rw [hblock]
    by_cases huv : u = v
    · subst huv
      simpa using hK
    by_cases hnn : IsNNBond u.1 v.1
    swap
    · have h0 : block Z u v = 0 := by
        have h1 : block Z u v = block H u v := by
          ext a b
          exact hZ (u, a) (v, b) huv
        rw [h1]
        exact hH1 u v huv hnn
      simpa [h0] using hK
    have hnear : supDist v.1 u.1 ≤ 1 := by
      refine Finset.sup_le fun i _ => ?_
      have := coord_le_of_nn hnn i
      omega
    rw [ite_eq_left hnear, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hd : |t * (f u - f v)| ≤ t := by
      rw [abs_mul, abs_of_nonneg ht0]
      exact mul_le_of_le_one_right ht0 (hf u v hnn)
    have he : |Real.exp (t * (f u - f v)) - 1| ≤ 2 * t :=
      (Real.abs_exp_sub_one_le (hd.trans ht1)).trans (by linarith)
    have h1 : block Z u v = block H u v := by
      ext a b
      exact hZ (u, a) (v, b) huv
    refine mul_le_mul he ?_ (norm_nonneg _) (by positivity)
    rw [h1]
    exact (QD.Lib.norm_block_le H u v).trans hH

/-- The imaginary part of the quadratic form of a shifted pre-inverse, for a Hermitian input. -/
lemma im_form_shifted {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ)
    (g : Λ → ℂ) {δ : ℝ} (hw : ∀ x, δ ≤ z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x) (v : Λ × Fin M → ℂ) :
    (star v ⬝ᵥ (shiftedArg H S s z g *ᵥ v)).im ≤ -(δ * ∑ p, ‖v p‖ ^ 2) := by
  set d : Λ → ℂ := fun x => z + ((1 - s : ℝ) : ℂ) * (cplx S *ᵥ g) x with hd
  have hA : shiftedArg H S s z g = H - Matrix.diagonal fun p : Λ × Fin M => d p.1 := by
    have : (Matrix.diagonal fun p : Λ × Fin M => d p.1) =
        z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) + ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ g) := by
      ext p q
      rcases eq_or_ne p q with rfl | h
      · simp [hd, orbDiag]
      · simp [orbDiag, h]
    rw [this, shiftedArg, sub_sub]
  have hdim : ∀ x, δ ≤ (d x).im := by
    intro x
    have h1 : ((cplx S *ᵥ g) x).im = (S *ᵥ fun y => (g y).im) x := by
      simp [cplx, Matrix.mulVec, dotProduct, Complex.im_sum]
    simp only [hd, Complex.add_im, Complex.im_ofReal_mul, h1]
    exact hw x
  have hterm : ∀ p : Λ × Fin M, (star v p * ((Matrix.diagonal fun p : Λ × Fin M => d p.1) *ᵥ v) p).im =
      (d p.1).im * ‖v p‖ ^ 2 := by
    intro p
    rw [Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.im_mul_ofReal]
  have hH0 : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := hH.im_star_dotProduct_mulVec_self v
  have hD : δ * ∑ p, ‖v p‖ ^ 2 ≤ (star v ⬝ᵥ ((Matrix.diagonal fun p : Λ × Fin M => d p.1) *ᵥ v)).im := by
    rw [dotProduct, Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [hterm]
    exact mul_le_mul_of_nonneg_right (hdim p.1) (sq_nonneg _)
  rw [hA, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_im, hH0, zero_sub]
  exact neg_le_neg hD

/-- The blocks of the resolvent of a range-one Hermitian input decay exponentially, when the imaginary part of the shift
is at least `δ ≥ 108 t R`. -/
lemma block_decay {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (hH1 : IsRangeOne H) {R t δ : ℝ}
    (hR : 0 ≤ R) (hHR : ‖H‖ ≤ R) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (g : Λ → ℂ) (hu : IsUnit (shiftedArg H S s z g))
    (hδ : 0 < δ) (hw : ∀ x, δ ≤ z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (htR : 108 * t * R ≤ δ) (x y : Λ) :
    ‖block (shiftedResolvent H S s z g) x y‖ ≤ 2 / δ * Real.exp (-(t * supDist x.1 y.1)) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty
    (fun i => (x.1 i - y.1 i).natAbs)
  change supDist x.1 y.1 = (x.1 i - y.1 i).natAbs at hi
  obtain ⟨σ, hσ, hσx⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * ((x.1 i : ℝ) - y.1 i) = (supDist x.1 y.1 : ℝ) := by
    have h1 : (supDist x.1 y.1 : ℝ) = |(x.1 i : ℝ) - y.1 i| := by
      rw [hi, Nat.cast_natAbs]
      push_cast
      rfl
    rcases le_total 0 ((x.1 i : ℝ) - y.1 i) with h | h
    · exact ⟨1, abs_one, by rw [h1, abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [h1, abs_of_nonpos h, neg_one_mul]⟩
  set f : Λ → ℝ := fun u => σ * ((u.1 i : ℝ) - y.1 i) with hf
  set D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := Matrix.diagonal fun p => (Real.exp (t * f p.1) : ℂ) with hDd
  set D' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := Matrix.diagonal fun p => (Real.exp (-(t * f p.1)) : ℂ) with hD'd
  set Z := shiftedArg H S s z g with hZ
  have hDD : D * D' = 1 := by
    rw [hDd, hD'd, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext p
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hD'D : D' * D = 1 := mul_eq_one_comm.1 hDD
  have hent : ∀ p q : Λ × Fin M, p.1 ≠ q.1 → Z p q = H p q := by
    intro p q h
    have hpq : p ≠ q := fun e => h (congrArg Prod.fst e)
    simp [hZ, shiftedArg, orbDiag, hpq]
  have hchange : ‖D * Z * D' - Z‖ ≤ δ / 2 := by
    refine (norm_conj_change hH1 hR hHR ht0 ht1 hent f fun u v huv => ?_).trans (by linarith)
    have h1 := coord_le_of_nn huv i
    have h2 : |(u.1 i : ℝ) - v.1 i| ≤ 1 := by
      have : |u.1 i - v.1 i| ≤ 1 := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast h1
      exact_mod_cast this
    have e : f u - f v = σ * ((u.1 i : ℝ) - v.1 i) := by
      simp only [hf]
      ring
    rw [e, abs_mul, hσ, one_mul]
    exact h2
  have hZdet := (Matrix.isUnit_iff_isUnit_det Z).1 hu
  have hright : (D * Z * D') * (D * Z⁻¹ * D') = 1 := by
    calc D * Z * D' * (D * Z⁻¹ * D') = D * Z * (D' * D) * Z⁻¹ * D' := by simp only [Matrix.mul_assoc]
      _ = D * (Z * Z⁻¹) * D' := by rw [hD'D, Matrix.mul_one, Matrix.mul_assoc D Z]
      _ = 1 := by rw [Matrix.mul_nonsing_inv Z hZdet, Matrix.mul_one, hDD]
  have hunit : IsUnit (D * Z * D') := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact Matrix.isUnit_det_of_right_inverse hright
  have hnorm : ‖(D * Z * D')⁻¹‖ ≤ (δ / 2)⁻¹ := by
    refine QD.Lib.BlockDecay.norm_inv_le_of_neg_im _ hunit (half_pos hδ) fun v => ?_
    have h1 := im_form_shifted hH S s z g hw v
    rw [← hZ] at h1
    set E := D * Z * D' - Z with hE
    have h2 : (star v ⬝ᵥ (E *ᵥ v)).im ≤ δ / 2 * ∑ p, ‖v p‖ ^ 2 := by
      have h3 : ‖star v ⬝ᵥ (E *ᵥ v)‖ ≤ ‖E‖ * ‖WithLp.toLp 2 v‖ ^ 2 := by
        have e : star v ⬝ᵥ (E *ᵥ v) =
            inner ℂ (WithLp.toLp 2 v) (Matrix.toEuclideanCLM (𝕜 := ℂ) E (WithLp.toLp 2 v)) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, dotProduct_comm]
        rw [e, sq, mul_left_comm]
        refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [Matrix.cstar_norm_def])
      rw [EuclideanSpace.norm_sq_eq] at h3
      exact (Complex.im_le_norm _).trans
        (h3.trans (mul_le_mul_of_nonneg_right hchange (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    have e : D * Z * D' = Z + E := by
      rw [hE, add_sub_cancel]
    rw [e, Matrix.add_mulVec, dotProduct_add, Complex.add_im]
    linarith
  have hinv : (D * Z * D')⁻¹ = D * Z⁻¹ * D' := Matrix.inv_eq_right_inv hright
  rw [hinv, inv_div] at hnorm
  have hb : block (D * Z⁻¹ * D') x y = (Real.exp (t * supDist x.1 y.1) : ℂ) • block Z⁻¹ x y := by
    ext a b
    have e : Real.exp (t * f x) * Real.exp (-(t * f y)) = Real.exp (t * supDist x.1 y.1) := by
      have h0 : f y = 0 := by simp [hf]
      have h1 : f x = (supDist x.1 y.1 : ℝ) := hσx
      rw [h0, h1, mul_zero, neg_zero, Real.exp_zero, mul_one]
    simp only [hDd, hD'd, block, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, ← e]
    push_cast
    ring
  have h1 := (QD.Lib.norm_block_le _ x y).trans hnorm
  rw [hb, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  change ‖block Z⁻¹ x y‖ ≤ _
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _)]
  exact h1

end QD.M8Init
