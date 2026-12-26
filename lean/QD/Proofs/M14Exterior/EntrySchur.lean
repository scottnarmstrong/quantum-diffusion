module

public import QD.Defs.M5.Linear
public import QD.Lib.ImaginaryTools
public import QD.Lib.SchurComplement

/-!
# Lemma 19.6, Step 4: a large entry of the resolvent makes a column nearly degenerate

proof of Lemma 19.6. Delete the coordinates `D ∋ b` of a Hermitian `H`, let `G'` be the resolvent of the
remaining matrix and `w = H_{·D} G_{Db}` the coupling of the column `b` of `G = (H - z)⁻¹`. The equation on the remaining
coordinates gives `G_{·b} = -G' w` there, and taking imaginary parts, `⟨w, Im G' w⟩ ≤ Im G_{bb} ≤ |G_{bb}|`. If an entry
`G_{ab}` is large, one column of `H_{·D}`, plus a multiple of the other, has a small `Im G'` form (`qf_col_lt`, `qf_diag_lt`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M14Exterior

/-- The real quadratic form `Re(w^* A w)`. -/
noncomputable def qf {κ : Type*} [Fintype κ] (A : Matrix κ κ ℂ) (w : κ → ℂ) : ℝ :=
  (star w ⬝ᵥ (A *ᵥ w)).re

lemma qf_smul {κ : Type*} [Fintype κ] (A : Matrix κ κ ℂ) (s : ℂ) (w : κ → ℂ) :
    qf A (s • w) = ‖s‖ ^ 2 * qf A w := by
  unfold qf
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {z : ℂ}

/-- The form of `(Im z) X^* X` is `(Im z) ‖X w‖²`. -/
lemma qf_imz_mul {κ : Type*} [Fintype κ] (X : Matrix κ κ ℂ) (w : κ → ℂ) :
    qf ((z.im : ℂ) • (Xᴴ * X)) w = z.im * ∑ i, ‖(X *ᵥ w) i‖ ^ 2 := by
  unfold qf
  rw [Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
    smul_eq_mul, Complex.re_ofReal_mul]
  congr 1
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- On the remaining coordinates the column `b ∈ D` of the resolvent is `-G' w`, `w = H_{·D} G_{Db}`. -/
lemma col_eq (hH : H.IsHermitian) (hz : 0 < z.im) (D : Finset ι) {b : ι} (hb : b ∈ D) :
    (fun r : (Dᶜ : Finset ι) => matResolvent H z r b) =
      -(matResolvent (compress H Dᶜ) z *ᵥ fun r => ∑ d ∈ D, H r d * matResolvent H z d b) := by
  set A := H - z • (1 : Matrix ι ι ℂ) with hA
  set G := matResolvent H z with hG
  have hu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 (QD.Lib.SchurComplement.isUnit_sub_smul hH hz)
  have h1 : A * G = 1 := Matrix.mul_nonsing_inv A hu
  set A' := compress H Dᶜ - z • (1 : Matrix (Dᶜ : Finset ι) (Dᶜ : Finset ι) ℂ) with hA'
  have hu' : IsUnit A'.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.SchurComplement.isUnit_sub_smul (hH.submatrix _) hz)
  set gR : (Dᶜ : Finset ι) → ℂ := fun r => G r b with hgR
  set w : (Dᶜ : Finset ι) → ℂ := fun r => ∑ d ∈ D, H r d * G d b with hw
  have key : A' *ᵥ gR = -w := by
    funext r
    have hr : (r : ι) ∉ D := Finset.mem_compl.1 r.2
    have hrb : (r : ι) ≠ b := fun e => hr (e ▸ hb)
    have h2 := congrFun (congrFun h1 r) b
    rw [Matrix.mul_apply, Matrix.one_apply_ne hrb, ← Finset.sum_compl_add_sum D] at h2
    have h3 : ∑ j ∈ D, A r j * G j b = w r := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hrj : (r : ι) ≠ j := fun e => hr (e ▸ hj)
      simp [hA, Matrix.sub_apply, Matrix.one_apply_ne hrj]
    have h4 : (A' *ᵥ gR) r = ∑ j ∈ Dᶜ, A r j * G j b := by
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_coe_sort Dᶜ]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hA', hA, compress, rectBlock, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply,
        Matrix.one_apply, Subtype.ext_iff, hgR]
    rw [h4, Pi.neg_apply]
    rw [h3] at h2
    linear_combination h2
  have : gR = matResolvent (compress H Dᶜ) z *ᵥ (A' *ᵥ gR) := by
    rw [Matrix.mulVec_mulVec, matResolvent, ← hA', Matrix.nonsing_inv_mul _ hu', Matrix.one_mulVec]
  rw [this, key, Matrix.mulVec_neg]

/-- **The coupling form is at most `|G_{bb}|`**: `⟨w, Im G' w⟩ ≤ Im G_{bb} ≤ |G_{bb}|`. -/
lemma qf_coupling_le (hH : H.IsHermitian) (hz : 0 < z.im) (D : Finset ι) {b : ι} (hb : b ∈ D) :
    qf (matImPart (matResolvent (compress H Dᶜ) z)) (fun r => ∑ d ∈ D, H r d * matResolvent H z d b) ≤
      ‖matResolvent H z b b‖ := by
  set G := matResolvent H z with hG
  set G' := matResolvent (compress H Dᶜ) z with hG'
  set w : (Dᶜ : Finset ι) → ℂ := fun r => ∑ d ∈ D, H r d * G d b with hw
  have hIm' : matImPart G' = (z.im : ℂ) • (G'ᴴ * G') :=
    (QD.Lib.ImaginaryTools.matImPart_resolvent (hH.submatrix _) hz).1
  have hIm : matImPart G = (z.im : ℂ) • (Gᴴ * G) := (QD.Lib.ImaginaryTools.matImPart_resolvent hH hz).1
  have hcol := col_eq hH hz D hb
  rw [← hG, ← hG', ← hw] at hcol
  have e1 : qf (matImPart G') w = z.im * ∑ r : (Dᶜ : Finset ι), ‖G r b‖ ^ 2 := by
    rw [hIm', qf_imz_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have := congrFun hcol r
    simp only [Pi.neg_apply] at this
    rw [this, norm_neg]
  -- the diagonal entry of `Im G`
  have e2 : ((matImPart G) b b).re = z.im * ∑ i, ‖G i b‖ ^ 2 := by
    rw [hIm, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have e3 : ((matImPart G) b b).re ≤ ‖G b b‖ := by
    have : (matImPart G) b b = (2 * Complex.I)⁻¹ * (G b b - star (G b b)) := by
      simp [matImPart, Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply]
    rw [this, QD.Lib.ImaginaryTools.two_I_inv_mul, Complex.ofReal_re]
    exact Complex.abs_im_le_norm _ |>.trans' (le_abs_self _)
  have e4 : ∑ r : (Dᶜ : Finset ι), ‖G r b‖ ^ 2 ≤ ∑ i, ‖G i b‖ ^ 2 := by
    rw [Finset.sum_coe_sort Dᶜ (fun i => ‖G i b‖ ^ 2)]
    exact Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
  rw [e1]
  calc z.im * ∑ r : (Dᶜ : Finset ι), ‖G r b‖ ^ 2 ≤ z.im * ∑ i, ‖G i b‖ ^ 2 :=
        mul_le_mul_of_nonneg_left e4 hz.le
    _ = ((matImPart G) b b).re := e2.symm
    _ ≤ ‖G b b‖ := e3

/-- **A large off-diagonal entry** `|G_{ab}| > L`, `a ≠ b`: for one ordering `(c, d)` of `{a, b}` and some `t`, the column `c`
of `H` plus `t` times the column `d`, on the remaining coordinates, has `Im G'` form below `1/L`. -/
lemma qf_col_lt (hH : H.IsHermitian) (hz : 0 < z.im) {a b : ι} (hab : a ≠ b) {L : ℝ} (hL : 0 < L)
    (hG : L < ‖matResolvent H z a b‖) :
    ∃ c d : ι, ((c = a ∧ d = b) ∨ (c = b ∧ d = a)) ∧ ∃ t : ℂ,
      qf (matImPart (matResolvent (compress H ({a, b} : Finset ι)ᶜ) z))
        (fun r => H r c + t * H r d) < 1 / L := by
  set G := matResolvent H z with hGdef
  set D : Finset ι := {a, b} with hD
  set A' := matImPart (matResolvent (compress H Dᶜ) z) with hA'
  have hq := qf_coupling_le hH hz D (b := b) (by simp [hD])
  rw [← hGdef, ← hA'] at hq
  have hw : (fun r : (Dᶜ : Finset ι) => ∑ d ∈ D, H r d * G d b) =
      fun r : (Dᶜ : Finset ι) => H r a * G a b + H r b * G b b := by
    funext r
    exact Finset.sum_pair hab
  rw [hw] at hq
  -- choose the larger coefficient
  have key : ∀ c d : ι, ∀ gc gd : ℂ, L < ‖gc‖ → ‖G b b‖ ≤ ‖gc‖ →
      qf A' (fun r => H r c * gc + H r d * gd) ≤ ‖G b b‖ →
      ∃ t : ℂ, qf A' (fun r => H r c + t * H r d) < 1 / L := by
    intro c d gc gd hc hcb hle
    have hc0 : 0 < ‖gc‖ := hL.trans hc
    refine ⟨gd / gc, ?_⟩
    have hgc : gc ≠ 0 := norm_pos_iff.1 hc0
    have e : (fun r : (Dᶜ : Finset ι) => H r c * gc + H r d * gd) =
        gc • fun r : (Dᶜ : Finset ι) => H r c + gd / gc * H r d := by
      funext r
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [e, qf_smul] at hle
    have h1 : qf A' (fun r => H r c + gd / gc * H r d) ≤ 1 / ‖gc‖ := by
      rw [le_div_iff₀ hc0]
      have h2 : ‖gc‖ ^ 2 * qf A' (fun r => H r c + gd / gc * H r d) ≤ ‖gc‖ := hle.trans hcb
      nlinarith
    exact h1.trans_lt (one_div_lt_one_div_of_lt hL hc)
  by_cases hcase : ‖G b b‖ ≤ ‖G a b‖
  · obtain ⟨t, ht⟩ := key a b (G a b) (G b b) hG hcase hq
    exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, t, ht⟩
  · push Not at hcase
    have hq' : qf A' (fun r => H r b * G b b + H r a * G a b) ≤ ‖G b b‖ := by
      have e : (fun r : (Dᶜ : Finset ι) => H r b * G b b + H r a * G a b) =
          fun r : (Dᶜ : Finset ι) => H r a * G a b + H r b * G b b := by
        funext r
        ring
      rw [e]
      exact hq
    obtain ⟨t, ht⟩ := key b a (G b b) (G a b) (hG.trans hcase) le_rfl hq'
    exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, t, ht⟩

/-- **A large diagonal entry** `|G_{aa}| > L`: the column `a` of `H` on the remaining coordinates has `Im G'` form below
`1/L`. -/
lemma qf_diag_lt (hH : H.IsHermitian) (hz : 0 < z.im) (a : ι) {L : ℝ} (hL : 0 < L)
    (hG : L < ‖matResolvent H z a a‖) :
    qf (matImPart (matResolvent (compress H ({a} : Finset ι)ᶜ) z)) (fun r => H r a) < 1 / L := by
  set G := matResolvent H z with hGdef
  have hq := qf_coupling_le hH hz {a} (b := a) (Finset.mem_singleton_self a)
  rw [← hGdef] at hq
  have hw : (fun r : (({a} : Finset ι)ᶜ : Finset ι) => ∑ d ∈ ({a} : Finset ι), H r d * G d a) =
      G a a • fun r : (({a} : Finset ι)ᶜ : Finset ι) => H r a := by
    funext r
    simp [mul_comm]
  rw [hw, qf_smul] at hq
  have hc0 : 0 < ‖G a a‖ := hL.trans hG
  have h1 : qf (matImPart (matResolvent (compress H ({a} : Finset ι)ᶜ) z)) (fun r => H r a) ≤ 1 / ‖G a a‖ := by
    rw [le_div_iff₀ hc0]
    nlinarith
  exact h1.trans_lt (one_div_lt_one_div_of_lt hL hG)

end QD.M14Exterior
