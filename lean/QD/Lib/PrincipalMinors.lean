module

public import QD.Lib.MeasurableFrame
public import QD.Lib.MinorTools
public import QD.Lib.PosProducts
public import QD.Lib.ImaginaryTools
public import QD.Statements.Background.CauchyInterlacing
public import QD.Statements.Background.ExteriorPowerFormula
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Library: principal minors and ordered eigenvalues

 A positive matrix with `q` large eigenvalues has a large principal minor of order `q` (through a leading
eigenframe and a large maximal minor of it), principal minors are bounded by products of eigenvalues (interlacing), and a
compression with few large eigenvalues has a small determinant.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.Lib.PrincipalMinors

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- An isometry has at most as many columns as rows. -/
lemma card_le_of_isometry {κ : Type*} [Fintype κ] [DecidableEq κ] (V : Matrix ι κ ℂ) (h : Vᴴ * V = 1) :
    Fintype.card κ ≤ Fintype.card ι := by
  have h1 := Matrix.rank_mul_le_right Vᴴ V
  rw [h, Matrix.rank_one] at h1
  exact h1.trans (Matrix.rank_le_card_height V)

/-- A leading eigenframe exists. -/
lemma exists_leadingFrame {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {q : ℕ} (hq : q ≤ Fintype.card ι) :
    ∃ U : Matrix ι (Fin q) ℂ, IsLeadingEigenframe A U := by
  obtain ⟨U, -, h⟩ := QD.Lib.MeasurableFrame.exists_leading (X := Unit) (A := fun _ => A) measurable_const
    (fun _ => hA) hq
  exact ⟨U (), h ()⟩

/-- Some maximal minor of an isometry with `q` columns has modulus at least `binom(n, q)^{-1/2}`. -/
lemma exists_large_minor (hE : QD.ExteriorPowerFormula.Stmt) {q : ℕ} (U : Matrix ι (Fin q) ℂ) (hU : Uᴴ * U = 1) :
    ∃ f : Fin q ↪ ι, (((Fintype.card ι).choose q : ℕ) : ℝ)⁻¹ ≤ ‖(U.submatrix f id).det‖ ^ 2 := by
  obtain ⟨-, h2, h3, -⟩ := hE ι ι (Fin q)
  have hq : q ≤ Fintype.card ι := by simpa using card_le_of_isometry U hU
  set P := ∏ j ∈ Finset.range q, (Matrix.toEuclideanLin U).singularValues j with hP
  have hP1 : (1 : ℝ) ≤ P := by
    have := h2 q U U 1 hU (by rw [Matrix.conjTranspose_one, Matrix.one_mul])
    rwa [hU, Matrix.one_mul, Matrix.det_one, norm_one] at this
  have hperm : ∀ (f : Fin q ↪ ι) (g : Fin q ↪ Fin q), ‖(U.submatrix f g).det‖ = ‖(U.submatrix f id).det‖ := by
    intro f g
    set σ : Equiv.Perm (Fin q) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 g.injective) with hσ
    have e : U.submatrix f g = (U.submatrix f id).submatrix id σ := rfl
    rw [e, Matrix.det_permute', norm_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hsum : (q.factorial : ℝ) ≤ ∑ f : Fin q ↪ ι, ‖(U.submatrix f id).det‖ ^ 2 := by
    have h := h3 q U
    simp only [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
      Nat.descFactorial_self, nsmul_eq_mul, ← Finset.mul_sum] at h
    have h0 : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
    refine le_of_mul_le_mul_left (le_trans ?_ h) h0
    rw [← sq]
    exact pow_le_pow_left₀ h0.le (le_mul_of_one_le_right h0.le hP1) 2
  have hch : 0 < (Fintype.card ι).choose q := Nat.choose_pos hq
  have hne : Nonempty (Fin q ↪ ι) := Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  obtain ⟨f, -, hf⟩ : ∃ f ∈ (Finset.univ : Finset (Fin q ↪ ι)),
      (((Fintype.card ι).choose q : ℝ))⁻¹ ≤ ‖(U.submatrix f id).det‖ ^ 2 := by
    refine Finset.exists_le_of_sum_le Finset.univ_nonempty (le_trans (le_of_eq ?_) hsum)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
      Nat.descFactorial_eq_factorial_mul_choose, nsmul_eq_mul, Nat.cast_mul,
      mul_inv_cancel_right₀ (by exact_mod_cast hch.ne')]
  exact ⟨f, hf⟩

/-- The rows of (9.25): a set of `q` rows of an isometry with a large minor. -/
lemma exists_rows (hE : QD.ExteriorPowerFormula.Stmt) {q : ℕ} (U : Matrix ι (Fin q) ℂ) (hU : Uᴴ * U = 1) :
    ∃ J₀ : Finset ι, J₀.card = q ∧ ∃ e : Fin q ≃ J₀,
      (((Fintype.card ι).choose q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖(U.submatrix (fun j => (e j : ι)) id).det‖ := by
  obtain ⟨f, hf⟩ := exists_large_minor hE U hU
  have hJ : (Finset.univ.map f).card = q := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let e : Fin q ≃ (Finset.univ.map f : Finset ι) := Equiv.ofBijective
    (fun k => ⟨f k, Finset.mem_map_of_mem f (Finset.mem_univ k)⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun a b h => f.injective (congrArg Subtype.val h), by rw [Fintype.card_coe, hJ, Fintype.card_fin]⟩)
  refine ⟨Finset.univ.map f, hJ, e, ?_⟩
  change _ ≤ ‖(U.submatrix f id).det‖
  have h0 : (0 : ℝ) ≤ ((Fintype.card ι).choose q : ℝ) := Nat.cast_nonneg _
  rw [Real.rpow_neg h0, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
  exact (Real.sqrt_le_sqrt hf).trans_eq (Real.sqrt_sq (norm_nonneg _))

/-- The eigenvalues of `B ⪰ t` are at least `t`. -/
lemma le_eigDesc_of_posSemidef_sub {B : Matrix ι ι ℂ} (hB : B.IsHermitian) {t : ℝ}
    (h : (B - (t : ℂ) • 1).PosSemidef) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ Fintype.card ι) : t ≤ eigDesc B j := by
  have hev : ∀ i, t ≤ hB.eigenvalues i := by
    intro i
    set v : ι → ℂ := ⇑(hB.eigenvectorBasis i) with hv
    have hvv : star v ⬝ᵥ v = 1 := by
      have h1 : inner ℂ (hB.eigenvectorBasis i) (hB.eigenvectorBasis i) = 1 :=
        inner_self_eq_one_of_norm_eq_one (hB.eigenvectorBasis.orthonormal.1 i)
      rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    have h1 := h.dotProduct_mulVec_nonneg v
    have e : (B - (t : ℂ) • 1) *ᵥ v = ((hB.eigenvalues i - t : ℝ) : ℂ) • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, hB.mulVec_eigenvectorBasis i,
        Complex.ofReal_sub, sub_smul]
      rfl
    rw [e, dotProduct_smul, hvv, smul_eq_mul, mul_one] at h1
    have h2 : (0 : ℝ) ≤ hB.eigenvalues i - t := by exact_mod_cast h1
    linarith
  have h0 := hev (Fintype.equivOfCardEq (Fintype.card_fin _) ⟨j - 1, by omega⟩)
  rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] at h0
  rw [eigDesc, dite_eq_left ⟨hB, hj, hj'⟩]
  exact h0

/-- A positive matrix with `λ_q ≥ t` dominates `t` times the projection onto a leading frame. -/
lemma posSemidef_sub_smul_frame {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {q : ℕ}
    {U : Matrix ι (Fin q) ℂ} (hU : IsLeadingEigenframe A U) {t : ℝ} (ht : ∀ j : Fin q, t ≤ eigDesc A (j.1 + 1)) :
    (A - (t : ℂ) • (U * Uᴴ)).PosSemidef := by
  have h1 := QD.Lib.MinorTools.posSemidef_sub_frame hA U (fun j => eigDesc A (j.1 + 1)) hU.1 hU.2
  have h2 : (U * Matrix.diagonal (fun j : Fin q => ((eigDesc A (j.1 + 1) - t : ℝ) : ℂ)) * Uᴴ).PosSemidef := by
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same (Matrix.PosSemidef.diagonal fun j => ?_) U
    change (0 : ℂ) ≤ ((eigDesc A (j.1 + 1) - t : ℝ) : ℂ)
    exact_mod_cast sub_nonneg.2 (ht j)
  have e : A - (t : ℂ) • (U * Uᴴ) =
      (A - U * Matrix.diagonal (fun j : Fin q => ((eigDesc A (j.1 + 1) : ℝ) : ℂ)) * Uᴴ) +
        U * Matrix.diagonal (fun j : Fin q => ((eigDesc A (j.1 + 1) - t : ℝ) : ℂ)) * Uᴴ := by
    have d : Matrix.diagonal (fun j : Fin q => ((eigDesc A (j.1 + 1) - t : ℝ) : ℂ)) =
        Matrix.diagonal (fun j : Fin q => ((eigDesc A (j.1 + 1) : ℝ) : ℂ)) - (t : ℂ) • 1 := by
      rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
      congr 1
      funext j
      push_cast
      ring
    rw [d, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    abel
  rw [e]
  exact h1.add h2

/-- A positive matrix with `q` eigenvalues at least `t`, in the min-max form, has a principal minor of order `q` at least
`t^q / binom(n, q)` (proof of Proposition 13.3). -/
lemma exists_large_principalMinor (hI : QD.CauchyInterlacing.Stmt) (hE : QD.ExteriorPowerFormula.Stmt)
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {q : ℕ} (hq1 : 1 ≤ q) (V : Matrix ι (Fin q) ℂ) (hV : Vᴴ * V = 1)
    {t : ℝ} (ht : 0 ≤ t) (h : (Vᴴ * A * V - (t : ℂ) • 1).PosSemidef) :
    ∃ E : Finset ι, E.card = q ∧ t ^ q * (((Fintype.card ι).choose q : ℕ) : ℝ)⁻¹ ≤ (principalMinor A E).re := by
  have hq : q ≤ Fintype.card ι := by simpa using card_le_of_isometry V hV
  have hB : (Vᴴ * A * V).IsHermitian := (hA.conjTranspose_mul_mul_same V).isHermitian
  have htq : t ≤ eigDesc A q := by
    refine (le_eigDesc_of_posSemidef_sub hB h hq1 (by simp)).trans ?_
    exact ((hI ι (Fin q) A hA.isHermitian).1 V hV q hq1 (by simp)).2
  obtain ⟨U, hU⟩ := exists_leadingFrame hA.isHermitian hq
  have hsub := posSemidef_sub_smul_frame hA hU (t := t) fun j =>
    htq.trans (QD.Lib.PosProducts.eigDesc_nonneg_antitone hA (Nat.le_add_left 1 j.1) j.2 hq).2
  obtain ⟨f, hf⟩ := exists_large_minor hE U hU.1
  have hJ : (Finset.univ.map f).card = q := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine ⟨Finset.univ.map f, hJ, ?_⟩
  let e : Fin q ≃ (Finset.univ.map f : Finset ι) := Equiv.ofBijective
    (fun k => ⟨f k, Finset.mem_map_of_mem f (Finset.mem_univ k)⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun a b h => f.injective (congrArg Subtype.val h), by rw [Fintype.card_coe, hJ, Fintype.card_fin]⟩)
  have hdet : principalMinor A (Finset.univ.map f) = (A.submatrix f f).det := by
    unfold principalMinor
    rw [← Matrix.det_submatrix_equiv_self e]
    rfl
  set Uf := U.submatrix f id with hUf
  have hsmall : ((t : ℂ) • (Uf * Ufᴴ)).PosSemidef :=
    (Matrix.posSemidef_self_mul_conjTranspose Uf).smul (by exact_mod_cast ht)
  have hdiff : (A.submatrix f f - (t : ℂ) • (Uf * Ufᴴ)).PosSemidef := by
    have e1 : A.submatrix f f - (t : ℂ) • (Uf * Ufᴴ) = (A - (t : ℂ) • (U * Uᴴ)).submatrix f f := by
      ext i j
      rfl
    rw [e1]
    exact hsub.submatrix f
  have hm := QD.Lib.MinorTools.det_mono hsmall hdiff
  have hval : ((t : ℂ) • (Uf * Ufᴴ)).det.re = t ^ q * ‖Uf.det‖ ^ 2 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def,
      Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hdet]
  refine le_trans ?_ (hval ▸ hm)
  exact mul_le_mul_of_nonneg_left hf (pow_nonneg ht q)

/-- A principal minor of a positive matrix is at most the product of the largest eigenvalues (interlacing). -/
lemma principalMinor_le_prod (hI : QD.CauchyInterlacing.Stmt) {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (E : Finset ι) : (principalMinor A E).re ≤ ∏ j ∈ Finset.Icc 1 E.card, eigDesc A j := by
  have hC : (compress A E).PosSemidef := hA.submatrix _
  have hdet : (principalMinor A E).re = ∏ k : Fin (Fintype.card E), hC.isHermitian.eigenvalues₀ k := by
    unfold principalMinor
    rw [hC.isHermitian.det_eq_prod_eigenvalues, ← Complex.ofReal_re (∏ k, hC.isHermitian.eigenvalues₀ k),
      Complex.ofReal_prod]
    congr 1
    exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card E))).symm _ _ fun _ => rfl
  have hprod : ∏ j ∈ Finset.Icc 1 E.card, eigDesc A j = ∏ k : Fin (Fintype.card E), eigDesc A (k.1 + 1) := by
    rw [Fin.prod_univ_eq_prod_range (fun k => eigDesc A (k + 1)), Fintype.card_coe,
      ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    exact Finset.prod_congr rfl fun k _ => by rw [add_comm]
  rw [hdet, hprod]
  refine Finset.prod_le_prod₀ (fun k _ => ?_) fun k _ => ?_
  · have := hC.eigenvalues_nonneg (Fintype.equivOfCardEq (Fintype.card_fin _) k)
    rwa [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] at this
  · have hk : k.1 + 1 ≤ E.card := by
      have := k.2.trans_eq (Fintype.card_coe E)
      omega
    have e : eigDesc (compress A E) (k.1 + 1) = hC.isHermitian.eigenvalues₀ k := by
      rw [eigDesc, dite_eq_left ⟨hC.isHermitian, Nat.le_add_left 1 k.1, k.2⟩]
      rfl
    rw [← e]
    exact ((hI ι ι A hA.isHermitian).2 E (k.1 + 1) (Nat.le_add_left 1 k.1) hk).2

/-- A compression with `λ_r < τ` of a positive matrix `W` has determinant at most `ς(W) τ^M`, when `M` of its eigenvalues have
index at least `r`. -/
lemma principalMinor_le_of_small (hI : QD.CauchyInterlacing.Stmt) {W : Matrix ι ι ℂ} (hW : W.PosSemidef)
    (I : Finset ι) {r M : ℕ} (hr : 1 ≤ r) (hrI : r + M ≤ I.card) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hsmall : eigDesc (compress W I) r < τ) : (principalMinor W I).re ≤ varsigma W * τ ^ M := by
  set C := compress W I with hCdef
  have hC : C.PosSemidef := hW.submatrix _
  have hcard : Fintype.card I = I.card := Fintype.card_coe I
  have hrc : r - 1 ≤ Fintype.card ι := by
    have := Finset.card_le_univ I
    omega
  have hmon : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ I.card → 0 ≤ eigDesc C j ∧ eigDesc C j ≤ eigDesc C i :=
    fun i j hi hij hj => QD.Lib.PosProducts.eigDesc_nonneg_antitone hC hi hij (hcard ▸ hj)
  have hfull : (principalMinor W I).re = (principalMinor C Finset.univ).re := by
    unfold principalMinor
    congr 1
    exact (Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv (α := I) (p := fun x => x ∈ Finset.univ)
      fun x => Finset.mem_univ x) C).symm
  have hle := principalMinor_le_prod hI hC Finset.univ
  rw [← hfull, Finset.card_univ, hcard] at hle
  have hsplit : ∏ j ∈ Finset.Icc 1 I.card, eigDesc C j =
      (∏ j ∈ Finset.Icc 1 (r - 1), eigDesc C j) * ∏ j ∈ Finset.Icc r I.card, eigDesc C j := by
    rw [← Finset.prod_union]
    · congr 1
      ext j
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    · rw [Finset.disjoint_left]
      intro j hj hj'
      rw [Finset.mem_Icc] at hj hj'
      omega
  have hhead : ∏ j ∈ Finset.Icc 1 (r - 1), eigDesc C j ≤ varsigma W := by
    refine le_trans (Finset.prod_le_prod₀ (fun j hj => ?_) fun j hj => ?_)
      (QD.Lib.PosProducts.prod_eigDesc_le_varsigma hW hrc)
    · rw [Finset.mem_Icc] at hj
      exact (hmon j j hj.1 le_rfl (by omega)).1
    · rw [Finset.mem_Icc] at hj
      exact ((hI ι ι W hW.isHermitian).2 I j hj.1 (by omega)).2
  have htail : ∏ j ∈ Finset.Icc r I.card, eigDesc C j ≤ τ ^ M := by
    refine le_trans (Finset.prod_le_prod₀ (g := fun _ => τ) (fun j hj => ?_) fun j hj => ?_) ?_
    · rw [Finset.mem_Icc] at hj
      exact (hmon j j (hr.trans hj.1) le_rfl hj.2).1
    · rw [Finset.mem_Icc] at hj
      exact (hmon r j hr hj.1 hj.2).2.trans hsmall.le
    · rw [Finset.prod_const, Nat.card_Icc]
      exact pow_le_pow_of_le_one hτ0 hτ1 (by omega)
  refine hle.trans (hsplit.le.trans (mul_le_mul hhead htail ?_ ?_))
  · refine Finset.prod_nonneg fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    exact (hmon j j (hr.trans hj.1) le_rfl hj.2).1
  · exact zero_le_one.trans (by
      have := QD.Lib.PosProducts.prod_eigDesc_le_varsigma hW (m := 0) (Nat.zero_le _)
      simpa using this)

/-- If `λ_r([A]_{II}) ≥ τ`, there are `r` orthonormal directions on the coordinates `I` on which `A ⪰ τ`. -/
lemma exists_isometry_of_le_eigDesc {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (I : Finset ι) {r : ℕ} (hr : r ≤ I.card)
    {τ : ℝ} (h : 1 ≤ r → τ ≤ eigDesc (compress A I) r) :
    ∃ V : Matrix ι (Fin r) ℂ, (Matrix.diagonal fun p => if p ∈ I then (1 : ℂ) else 0) * V = V ∧ Vᴴ * V = 1 ∧
      (Vᴴ * A * V - (τ : ℂ) • 1).PosSemidef := by
  set C := compress A I with hCdef
  have hC : C.PosSemidef := hA.submatrix _
  have hrc : r ≤ Fintype.card I := by rwa [Fintype.card_coe]
  obtain ⟨U, hU⟩ := exists_leadingFrame hC.isHermitian hrc
  set E := QD.Lib.ImaginaryTools.incl I with hEdef
  have hEE : Eᴴ * E = 1 := QD.Lib.ImaginaryTools.incl_conjTranspose_mul_incl I
  refine ⟨E * U, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc]
    congr 1
    ext p i
    rw [Matrix.diagonal_mul]
    by_cases hp : p ∈ I
    · rw [ite_eq_left hp, one_mul]
    · have : E p i = 0 := Matrix.one_apply_ne fun e => hp (by
        rw [show p = i.1 from e]
        exact i.2)
      rw [this, mul_zero]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hEE, Matrix.one_mul, hU.1]
  · have e : (E * U)ᴴ * A * (E * U) = Uᴴ * C * U := by
      rw [hCdef, QD.Lib.ImaginaryTools.compress_eq, ← hEdef, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have e2 : Uᴴ * C * U = Matrix.diagonal fun j : Fin r => ((eigDesc C (j.1 + 1) : ℝ) : ℂ) := by
      rw [Matrix.mul_assoc, hU.2, ← Matrix.mul_assoc, hU.1, Matrix.one_mul]
    rw [e, e2, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
    refine Matrix.PosSemidef.diagonal fun j => ?_
    have h1 : τ ≤ eigDesc C (j.1 + 1) :=
      (h (by have := j.2; omega)).trans
        (QD.Lib.PosProducts.eigDesc_nonneg_antitone hC (Nat.le_add_left 1 j.1) j.2 hrc).2
    change (0 : ℂ) ≤ (eigDesc C (j.1 + 1) : ℂ) - (τ : ℂ)
    exact_mod_cast sub_nonneg.2 h1

omit [Fintype ι] in
/-- A principal minor of a principal submatrix is a principal minor. -/
lemma principalMinor_compress (A : Matrix ι ι ℂ) (J : Finset ι) (E : Finset J) :
    principalMinor (compress A J) E = principalMinor A (E.map (Function.Embedding.subtype _)) := by
  let e : E ≃ (E.map (Function.Embedding.subtype fun x => x ∈ J)) := Equiv.ofBijective
    (fun x => ⟨x.1.1, Finset.mem_map_of_mem _ x.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun a b h => Subtype.ext (Subtype.ext (congrArg (fun y => y.1) h)), by
        rw [Fintype.card_coe, Fintype.card_coe, Finset.card_map]⟩)
  unfold principalMinor
  rw [← Matrix.det_submatrix_equiv_self e (compress A (E.map (Function.Embedding.subtype _)))]
  rfl

/-- An isometry supported on the coordinates `J` is an isometry into them. -/
lemma restrict_isometry {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℂ) (J : Finset ι)
    (V : Matrix ι κ ℂ) (h : ∀ p i, p ∉ J → V p i = 0) :
    (V.submatrix (Subtype.val : J → ι) id)ᴴ * V.submatrix Subtype.val id = Vᴴ * V ∧
      (V.submatrix (Subtype.val : J → ι) id)ᴴ * compress A J * V.submatrix Subtype.val id = Vᴴ * A * V := by
  have e : V = QD.Lib.ImaginaryTools.incl J * V.submatrix (Subtype.val : J → ι) id := by
    ext p i
    rw [Matrix.mul_apply]
    by_cases hp : p ∈ J
    · rw [Finset.sum_eq_single ⟨p, hp⟩]
      · have : QD.Lib.ImaginaryTools.incl J p ⟨p, hp⟩ = 1 := Matrix.one_apply_eq p
        rw [this, one_mul]
        rfl
      · intro q _ hq
        have : QD.Lib.ImaginaryTools.incl J p q = 0 := Matrix.one_apply_ne fun c => hq (Subtype.ext c.symm)
        rw [this, zero_mul]
      · exact fun c => absurd (Finset.mem_univ _) c
    · rw [h p i hp]
      refine (Finset.sum_eq_zero fun q _ => ?_).symm
      have : QD.Lib.ImaginaryTools.incl J p q = 0 := Matrix.one_apply_ne fun c => hp (by
        rw [show p = q.1 from c]
        exact q.2)
      rw [this, zero_mul]
  set V' := V.submatrix (Subtype.val : J → ι) id with hV'
  set E := QD.Lib.ImaginaryTools.incl J with hE
  have hEE : Eᴴ * E = 1 := QD.Lib.ImaginaryTools.incl_conjTranspose_mul_incl J
  constructor
  · rw [e, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hEE, Matrix.one_mul]
  · rw [e, QD.Lib.ImaginaryTools.compress_eq, ← hE, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

end QD.Lib.PrincipalMinors
