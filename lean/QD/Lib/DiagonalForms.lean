module

public import QD.Lib.WardIdentity
public import QD.Lib.Eigenbasis
public import QD.Lib.ImaginaryTools
public import QD.Lib.MatImPart
public import QD.Lib.ShiftedArg
public import QD.Lib.BlockDecay
public import QD.Lib.Resolvent

/-!
# Library: removing the random part of the spectral shift (proof of Lemma 10.11)

Two invertible orbital matrices `A` and `A⁰` whose skew-adjoint parts are `-2i diag(D)` and `-2i d₀`, with `D` within a
factor `5/4` of the constant `d₀ > 0` and `‖A⁻¹ (A⁰ - A)‖ ≤ 1/3`. Then, with `G = A⁻¹` and `G⁰ = A⁰⁻¹`:
* `forms_of_close`: `Im G⁰ ⪯ 3 Im G` and `Im G ⪯ 3 Im G⁰` ((10.46): "for each fixed input `ψ` this compares the norms
  of `G⁰ψ` and `Gψ`", since `G⁰ = (1 + G(A⁰ - A))⁻¹ G` has the inverse factor on the left);
* `block_sub_le_of_close`: `‖G_{xx} - G⁰_{xx}‖ ≤ 2 ‖A⁰ - A‖ K / d₀` when `‖G_{xx}‖ ≤ K` ((10.47), through
  `G - G⁰ = G (A⁰ - A) G⁰` and the Ward bounds for `‖G P_x‖` and `‖P_x G‖`).
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.Lib.DiagonalForms

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- The vector `f ∈ ℂ^M` placed at the site `x`. -/
def atSite (x : σ) (f : Fin M → ℂ) : σ × Fin M → ℂ :=
  fun p => if p.1 = x then f p.2 else 0

omit [DecidableEq σ] in
lemma nv_sq (f : σ × Fin M → ℂ) : nv f ^ 2 = ∑ p, ‖f p‖ ^ 2 := by
  rw [nv, EuclideanSpace.norm_sq_eq]

lemma nv_nonneg {n : Type*} [Fintype n] (f : n → ℂ) : 0 ≤ nv f :=
  norm_nonneg _

lemma dot_atSite (Y : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) (f v : Fin M → ℂ) :
    star (atSite x f) ⬝ᵥ (Y *ᵥ atSite x v) = star f ⬝ᵥ (block Y x x *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, atSite, Pi.star_apply, block]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · intro h
    exact absurd (Finset.mem_univ x) h

lemma nv_mulVec_le (Y : Matrix (σ × Fin M) (σ × Fin M) ℂ) (v : σ × Fin M → ℂ) : nv (Y *ᵥ v) ≤ ‖Y‖ * nv v := by
  have h := Matrix.l2_opNorm_mulVec Y (WithLp.toLp 2 v)
  exact h

/-- `v^* Bᴴ D B v = ∑ D |(B v)_p|²` for a real site function `D`. -/
lemma form_orbDiag (B : Matrix (σ × Fin M) (σ × Fin M) ℂ) (d : σ → ℝ) (v : σ × Fin M → ℂ) :
    star v ⬝ᵥ ((Bᴴ * orbDiag (fun x => ((d x : ℝ) : ℂ)) * B) *ᵥ v) = ((∑ p, d p.1 * ‖(B *ᵥ v) p‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, orbDiag, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_left_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- The two Ward forms: `v^* (Im A⁻¹) v = ∑ D |(A⁻¹ v)_p|² = ∑ D |(A⁻¹ᴴ v)_p|²`. -/
lemma form_ward {A : Matrix (σ × Fin M) (σ × Fin M) ℂ} {d : σ → ℝ} (hA : IsUnit A)
    (hd : A - Aᴴ = (-(2 * Complex.I)) • orbDiag (fun x => ((d x : ℝ) : ℂ))) (v : σ × Fin M → ℂ) :
    star v ⬝ᵥ (matImPart A⁻¹ *ᵥ v) = ((∑ p, d p.1 * ‖(A⁻¹ *ᵥ v) p‖ ^ 2 : ℝ) : ℂ) ∧
      star v ⬝ᵥ (matImPart A⁻¹ *ᵥ v) = ((∑ p, d p.1 * ‖(A⁻¹ᴴ *ᵥ v) p‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := QD.Lib.ward_matrix A d hA hd
  refine ⟨by rw [h1, form_orbDiag], ?_⟩
  rw [h2, ← form_orbDiag]
  rw [Matrix.conjTranspose_conjTranspose]

omit [DecidableEq σ] in
/-- The sum `∑ D |u_p|²` between `c nv(u)²` and `C nv(u)²`. -/
lemma sum_le_nv {d : σ → ℝ} {c : ℝ} (h : ∀ x, d x ≤ c) (u : σ × Fin M → ℂ) :
    ∑ p, d p.1 * ‖u p‖ ^ 2 ≤ c * nv u ^ 2 := by
  rw [nv_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (h p.1) (sq_nonneg _)

omit [DecidableEq σ] in
lemma nv_le_sum {d : σ → ℝ} {c : ℝ} (h : ∀ x, c ≤ d x) (u : σ × Fin M → ℂ) :
    c * nv u ^ 2 ≤ ∑ p, d p.1 * ‖u p‖ ^ 2 := by
  rw [nv_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (h p.1) (sq_nonneg _)

/-- The comparison of `G⁰ v` and `G v` from `G = G⁰ + G (A⁰ - A) G⁰`. -/
lemma nv_compare {A A₀ : Matrix (σ × Fin M) (σ × Fin M) ℂ} (hA : IsUnit A) (hA₀ : IsUnit A₀)
    (hW : ‖A⁻¹ * (A₀ - A)‖ ≤ 1 / 3) (v : σ × Fin M → ℂ) :
    nv (A₀⁻¹ *ᵥ v) ≤ 3 / 2 * nv (A⁻¹ *ᵥ v) ∧ nv (A⁻¹ *ᵥ v) ≤ 4 / 3 * nv (A₀⁻¹ *ᵥ v) := by
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  have hd₀ : IsUnit A₀.det := (Matrix.isUnit_iff_isUnit_det A₀).1 hA₀
  have key : A⁻¹ *ᵥ v = A₀⁻¹ *ᵥ v + (A⁻¹ * (A₀ - A)) *ᵥ (A₀⁻¹ *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_nonsing_inv A₀ hd₀, Matrix.mul_sub,
      Matrix.mul_one, Matrix.nonsing_inv_mul_cancel_left A A₀⁻¹ hd, Matrix.sub_mulVec]
    abel
  have hn := nv_mulVec_le (A⁻¹ * (A₀ - A)) (A₀⁻¹ *ᵥ v)
  have hn' : nv ((A⁻¹ * (A₀ - A)) *ᵥ (A₀⁻¹ *ᵥ v)) ≤ 1 / 3 * nv (A₀⁻¹ *ᵥ v) :=
    hn.trans (mul_le_mul_of_nonneg_right hW (nv_nonneg _))
  have tri : ∀ a b : σ × Fin M → ℂ, nv (a + b) ≤ nv a + nv b := fun a b => by
    unfold nv
    rw [WithLp.toLp_add]
    exact norm_add_le _ _
  have tri' : ∀ a b : σ × Fin M → ℂ, nv a ≤ nv (a + b) + nv b := fun a b => by
    have := tri (a + b) (-b)
    rwa [add_neg_cancel_right, show nv (-b) = nv b by unfold nv; rw [WithLp.toLp_neg, norm_neg]] at this
  constructor
  · have := tri' (A₀⁻¹ *ᵥ v) ((A⁻¹ * (A₀ - A)) *ᵥ (A₀⁻¹ *ᵥ v))
    rw [← key] at this
    linarith
  · have := tri (A₀⁻¹ *ᵥ v) ((A⁻¹ * (A₀ - A)) *ᵥ (A₀⁻¹ *ᵥ v))
    rw [← key] at this
    linarith

omit [DecidableEq σ] in
lemma form_smul_sub (X Y : Matrix (σ × Fin M) (σ × Fin M) ℂ) (v : σ × Fin M → ℂ) :
    star v ⬝ᵥ (((3 : ℂ) • X - Y) *ᵥ v) = 3 * (star v ⬝ᵥ (X *ᵥ v)) - star v ⬝ᵥ (Y *ᵥ v) := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]

omit [Fintype σ] [DecidableEq σ] in
lemma isHermitian_smul_sub (X Y : Matrix (σ × Fin M) (σ × Fin M) ℂ) :
    ((3 : ℂ) • matImPart X - matImPart Y).IsHermitian := by
  have hX := QD.Lib.ImaginaryTools.isHermitian_matImPart X
  have hY := QD.Lib.ImaginaryTools.isHermitian_matImPart Y
  unfold Matrix.IsHermitian at *
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hX, hY]
  congr 2
  rw [Complex.star_def, map_ofNat]

/-- **(10.46)** (proof of Lemma 10.11): `Im G⁰ ⪯ 3 Im G` and `Im G ⪯ 3 Im G⁰`. -/
lemma forms_of_close {A A₀ : Matrix (σ × Fin M) (σ × Fin M) ℂ} {D : σ → ℝ} {d₀ : ℝ} (hA : IsUnit A)
    (hA₀ : IsUnit A₀) (hD : A - Aᴴ = (-(2 * Complex.I)) • orbDiag (fun x => ((D x : ℝ) : ℂ)))
    (hD₀ : A₀ - A₀ᴴ = (-(2 * Complex.I)) • orbDiag (fun _ : σ => ((d₀ : ℝ) : ℂ))) (hd₀ : 0 < d₀)
    (hlo : ∀ x, 3 / 4 * d₀ ≤ D x) (hhi : ∀ x, D x ≤ 5 / 4 * d₀) (hW : ‖A⁻¹ * (A₀ - A)‖ ≤ 1 / 3) :
    ((3 : ℂ) • matImPart A⁻¹ - matImPart A₀⁻¹).PosSemidef ∧
      ((3 : ℂ) • matImPart A₀⁻¹ - matImPart A⁻¹).PosSemidef := by
  have key : ∀ v : σ × Fin M → ℂ,
      3 / 4 * d₀ * nv (A⁻¹ *ᵥ v) ^ 2 ≤ (star v ⬝ᵥ (matImPart A⁻¹ *ᵥ v)).re ∧
      (star v ⬝ᵥ (matImPart A⁻¹ *ᵥ v)).re ≤ 5 / 4 * d₀ * nv (A⁻¹ *ᵥ v) ^ 2 ∧
      (star v ⬝ᵥ (matImPart A₀⁻¹ *ᵥ v)).re = d₀ * nv (A₀⁻¹ *ᵥ v) ^ 2 ∧
      (star v ⬝ᵥ (matImPart A⁻¹ *ᵥ v)).im = 0 ∧ (star v ⬝ᵥ (matImPart A₀⁻¹ *ᵥ v)).im = 0 := by
    intro v
    rw [(form_ward hA hD v).1, (form_ward hA₀ hD₀ v).1, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_im]
    refine ⟨nv_le_sum hlo _, sum_le_nv hhi _, le_antisymm (sum_le_nv (fun _ => le_rfl) _)
      (nv_le_sum (fun _ => le_rfl) _), rfl, rfl⟩
  constructor
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_smul_sub _ _) fun v => ?_
    obtain ⟨h1, -, h3, h4, h5⟩ := key v
    obtain ⟨c1, -⟩ := nv_compare hA hA₀ hW v
    have c2 := pow_le_pow_left₀ (nv_nonneg _) c1 2
    rw [form_smul_sub, Complex.nonneg_iff]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, h4, h5]
    norm_num
    nlinarith
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_smul_sub _ _) fun v => ?_
    obtain ⟨-, h2, h3, h4, h5⟩ := key v
    obtain ⟨-, c1⟩ := nv_compare hA hA₀ hW v
    have c2 := pow_le_pow_left₀ (nv_nonneg _) c1 2
    rw [form_smul_sub, Complex.nonneg_iff]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, h4, h5]
    norm_num
    nlinarith

omit [Fintype σ] [DecidableEq σ] in
lemma block_matImPart (Y : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) :
    block (matImPart Y) x x = matImPart (block Y x x) := by
  ext a b
  simp [block, matImPart, Matrix.conjTranspose_apply]

/-- The Ward bound for `‖G P_x‖`: `nv(G v)² ≤ (4/(3d₀)) K nv(v)²` for `v` at the site `x`, and likewise for `Gᴴ`. -/
lemma nv_sq_le_of_block {A : Matrix (σ × Fin M) (σ × Fin M) ℂ} {D : σ → ℝ} {d₀ K : ℝ} (hA : IsUnit A)
    (hD : A - Aᴴ = (-(2 * Complex.I)) • orbDiag (fun x => ((D x : ℝ) : ℂ))) (hd₀ : 0 < d₀)
    (hlo : ∀ x, 3 / 4 * d₀ ≤ D x) (x : σ) (hK : ‖block A⁻¹ x x‖ ≤ K) (f : Fin M → ℂ) :
    3 / 4 * d₀ * nv (A⁻¹ *ᵥ atSite x f) ^ 2 ≤ K * nv f ^ 2 ∧
      3 / 4 * d₀ * nv (A⁻¹ᴴ *ᵥ atSite x f) ^ 2 ≤ K * nv f ^ 2 := by
  have hb : ‖star (atSite x f) ⬝ᵥ (matImPart A⁻¹ *ᵥ atSite x f)‖ ≤ K * nv f ^ 2 := by
    rw [dot_atSite, block_matImPart]
    refine (dot_le _ _ _).trans ?_
    have := (QD.Lib.MatImPart.norm_matImPart_le (block A⁻¹ x x)).trans hK
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hpos : ∀ p : σ × Fin M, 0 ≤ D p.1 := fun p => le_trans (by positivity) (hlo p.1)
  obtain ⟨e1, e2⟩ := form_ward hA hD (atSite x f)
  constructor
  · refine (nv_le_sum hlo _).trans (le_trans ?_ hb)
    rw [e1, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (hpos p) (sq_nonneg _))]
  · refine (nv_le_sum hlo _).trans (le_trans ?_ hb)
    rw [e2, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (hpos p) (sq_nonneg _))]

/-- **(10.47)** (proof of Lemma 10.11): `‖G_{xx} - G⁰_{xx}‖ ≤ 2 ‖A⁰ - A‖ K / d₀` when `‖G_{xx}‖ ≤ K`. -/
lemma block_sub_le_of_close {A A₀ : Matrix (σ × Fin M) (σ × Fin M) ℂ} {D : σ → ℝ} {d₀ K : ℝ} (hA : IsUnit A)
    (hA₀ : IsUnit A₀) (hD : A - Aᴴ = (-(2 * Complex.I)) • orbDiag (fun x => ((D x : ℝ) : ℂ))) (hd₀ : 0 < d₀)
    (hlo : ∀ x, 3 / 4 * d₀ ≤ D x) (hW : ‖A⁻¹ * (A₀ - A)‖ ≤ 1 / 3) (x : σ) (hK : ‖block A⁻¹ x x‖ ≤ K) :
    ‖block A⁻¹ x x - block A₀⁻¹ x x‖ ≤ 2 * ‖A₀ - A‖ * K / d₀ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  have hd₀' : IsUnit A₀.det := (Matrix.isUnit_iff_isUnit_det A₀).1 hA₀
  have hsub : A⁻¹ - A₀⁻¹ = A⁻¹ * (A₀ - A) * A₀⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc A⁻¹ A₀, Matrix.mul_nonsing_inv A₀ hd₀', Matrix.mul_one,
      Matrix.nonsing_inv_mul A hd, Matrix.one_mul]
  refine norm_le_of_dot (by positivity) fun f w => ?_
  set F := atSite x f
  set V := atSite x w
  have e : star f ⬝ᵥ ((block A⁻¹ x x - block A₀⁻¹ x x) *ᵥ w) =
      star (A⁻¹ᴴ *ᵥ F) ⬝ᵥ ((A₀ - A) *ᵥ (A₀⁻¹ *ᵥ V)) := by
    have hb : block A⁻¹ x x - block A₀⁻¹ x x = block (A⁻¹ - A₀⁻¹) x x := rfl
    rw [hb, ← dot_atSite, hsub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [e]
  refine (dot_le _ _ _).trans ?_
  obtain ⟨c1, -⟩ := nv_compare hA hA₀ hW V
  obtain ⟨-, b1⟩ := nv_sq_le_of_block hA hD hd₀ hlo x hK f
  obtain ⟨b2, -⟩ := nv_sq_le_of_block hA hD hd₀ hlo x hK w
  set a := nv (A⁻¹ᴴ *ᵥ F)
  set b := nv (A⁻¹ *ᵥ V)
  have ha0 : 0 ≤ a := nv_nonneg _
  have hb0 : 0 ≤ b := nv_nonneg _
  have hf0 := nv_nonneg f
  have hw0 := nv_nonneg w
  have hab : a * b ≤ 4 * K / (3 * d₀) * (nv f * nv w) := by
    refine (pow_le_pow_iff_left₀ (mul_nonneg ha0 hb0) (by positivity) two_ne_zero).1 ?_
    have h1 : a ^ 2 ≤ 4 * K / (3 * d₀) * nv f ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have h2 : b ^ 2 ≤ 4 * K / (3 * d₀) * nv w ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    calc (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
      _ ≤ (4 * K / (3 * d₀) * nv f ^ 2) * (4 * K / (3 * d₀) * nv w ^ 2) :=
          mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      _ = (4 * K / (3 * d₀) * (nv f * nv w)) ^ 2 := by ring
  have hW0 := norm_nonneg (A₀ - A)
  calc ‖A₀ - A‖ * a * nv (A₀⁻¹ *ᵥ V) ≤ ‖A₀ - A‖ * a * (3 / 2 * b) :=
        mul_le_mul_of_nonneg_left c1 (mul_nonneg hW0 ha0)
    _ = 3 / 2 * ‖A₀ - A‖ * (a * b) := by ring
    _ ≤ 3 / 2 * ‖A₀ - A‖ * (4 * K / (3 * d₀) * (nv f * nv w)) :=
        mul_le_mul_of_nonneg_left hab (by positivity)
    _ = 2 * ‖A₀ - A‖ * K / d₀ * nv f * nv w := by field_simp; ring

section Shifted

variable {Λ : Finset (Fin 3 → ℤ)}

omit [Fintype σ] [DecidableEq σ] in
/-- A stochastic average of a function within `ε` of `m` is within `ε` of `m`. -/
lemma norm_avg_sub_le {S : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hS1 : ∀ x, ∑ y, S x y = 1) {g : Λ → ℂ} {m : ℂ}
    {ε : ℝ} (hg : ∀ x, ‖g x - m‖ ≤ ε) (x : Λ) :
    ‖(cplx S *ᵥ g) x - m‖ ≤ ε ∧ |(S *ᵥ fun y => (g y).im) x - m.im| ≤ ε := by
  have e1 : (cplx S *ᵥ g) x - m = ∑ y, (S x y : ℂ) * (g y - m) := by
    have : m = ∑ y, (S x y : ℂ) * m := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hS1 x, Complex.ofReal_one, one_mul]
    conv_lhs => rw [this]
    simp only [Matrix.mulVec, dotProduct, cplx, Matrix.map_apply, mul_sub, Finset.sum_sub_distrib]
  have e2 : (S *ᵥ fun y => (g y).im) x - m.im = ∑ y, S x y * ((g y).im - m.im) := by
    have : m.im = ∑ y, S x y * m.im := by rw [← Finset.sum_mul, hS1 x, one_mul]
    conv_lhs => rw [this]
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  constructor
  · rw [e1]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ y, ‖(S x y : ℂ) * (g y - m)‖ ≤ ∑ y, S x y * ε := Finset.sum_le_sum fun y _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS0 x y)]
          exact mul_le_mul_of_nonneg_left (hg y) (hS0 x y)
      _ = ε := by rw [← Finset.sum_mul, hS1 x, one_mul]
  · rw [e2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ y, |S x y * ((g y).im - m.im)| ≤ ∑ y, S x y * ε := Finset.sum_le_sum fun y _ => by
          rw [abs_mul, abs_of_nonneg (hS0 x y)]
          refine mul_le_mul_of_nonneg_left ?_ (hS0 x y)
          rw [← Complex.sub_im]
          exact (Complex.abs_im_le_norm _).trans (hg y)
      _ = ε := by rw [← Finset.sum_mul, hS1 x, one_mul]

/-- The shifted argument `A = H - z - τ diag(S g)` and `A⁰ = H - z⁰`, `z⁰ = z + τ m`, satisfy the hypotheses of
`forms_of_close` and `block_sub_le_of_close` when `g` is within `ε ≤ κ/4` of `m` and `Im m ≥ κ` (proof of Lemma
10.11):
`A⁰ - A = τ diag(S g - m)` has norm at most `τ ε` and `d₀ = Im z⁰ ≥ τ κ`. -/
lemma shifted_close {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {S : Matrix Λ Λ ℝ}
    (hS0 : ∀ x y, 0 ≤ S x y) (hS1 : ∀ x, ∑ y, S x y = 1) {s : ℝ} (hs : s < 1) {z m : ℂ} (hz : 0 ≤ z.im) {κ ε : ℝ}
    (hκ : 0 < κ) (hm : κ ≤ m.im) (hε0 : 0 ≤ ε) (hε : ε ≤ κ / 4) {g : Λ → ℂ} (hg : ∀ x, ‖g x - m‖ ≤ ε) :
    IsUnit (shiftedArg H S s z g) ∧ IsUnit (H - (z + ((1 - s : ℝ) : ℂ) * m) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) ∧
      shiftedArg H S s z g - (shiftedArg H S s z g)ᴴ = (-(2 * Complex.I)) • orbDiag
        (fun x => ((z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x : ℝ) : ℂ)) ∧
      (H - (z + ((1 - s : ℝ) : ℂ) * m) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) -
          (H - (z + ((1 - s : ℝ) : ℂ) * m) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))ᴴ =
        (-(2 * Complex.I)) • orbDiag (fun _ : Λ => (((z + ((1 - s : ℝ) : ℂ) * m).im : ℝ) : ℂ)) ∧
      (1 - s) * κ ≤ (z + ((1 - s : ℝ) : ℂ) * m).im ∧
      (∀ x, 3 / 4 * (z + ((1 - s : ℝ) : ℂ) * m).im ≤ z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x) ∧
      (∀ x, z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x ≤ 5 / 4 * (z + ((1 - s : ℝ) : ℂ) * m).im) ∧
      ‖(H - (z + ((1 - s : ℝ) : ℂ) * m) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) - shiftedArg H S s z g‖ ≤
        (1 - s) * ε ∧
      ‖(shiftedArg H S s z g)⁻¹ *
          ((H - (z + ((1 - s : ℝ) : ℂ) * m) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) - shiftedArg H S s z g)‖ ≤
        1 / 3 := by
  set τ : ℝ := 1 - s with hτ
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  set c : ℂ := z + (τ : ℂ) * m with hc
  have hcim : c.im = z.im + τ * m.im := by
    rw [hc, Complex.add_im, Complex.im_ofReal_mul]
  have hτκ : τ * κ ≤ c.im := by rw [hcim]; nlinarith
  have hd0 : 0 < c.im := lt_of_lt_of_le (mul_pos hτ0 hκ) hτκ
  have hτε : τ * ε ≤ c.im / 4 := by
    have := mul_le_mul_of_nonneg_left hε hτ0.le
    linarith
  have hD : ∀ x, |z.im + τ * (S *ᵥ fun y => (g y).im) x - c.im| ≤ τ * ε := fun x => by
    have h := (norm_avg_sub_le hS0 hS1 hg x).2
    rw [hcim, show z.im + τ * (S *ᵥ fun y => (g y).im) x - (z.im + τ * m.im) =
      τ * ((S *ᵥ fun y => (g y).im) x - m.im) by ring, abs_mul, abs_of_pos hτ0]
    exact mul_le_mul_of_nonneg_left h hτ0.le
  have hlo : ∀ x, 3 / 4 * c.im ≤ z.im + τ * (S *ᵥ fun y => (g y).im) x := fun x => by
    have := (abs_le.1 (hD x)).1
    linarith
  have hhi : ∀ x, z.im + τ * (S *ᵥ fun y => (g y).im) x ≤ 5 / 4 * c.im := fun x => by
    have := (abs_le.1 (hD x)).2
    linarith
  have hpos : ∀ x, 0 < z.im + τ * (S *ᵥ fun y => (g y).im) x := fun x => lt_of_lt_of_le (by positivity) (hlo x)
  have hu : IsUnit (shiftedArg H S s z g) := QD.Lib.Resolvent.isUnit_arg hH s z g hpos
  have hu₀ : IsUnit (H - c • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) :=
    QD.Lib.SchurComplement.isUnit_sub_smul hH (hd0)
  have hW : (H - c • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) - shiftedArg H S s z g =
      Matrix.diagonal fun p : Λ × Fin M => (τ : ℂ) * ((cplx S *ᵥ g) p.1 - m) := by
    ext p q
    rcases eq_or_ne p q with rfl | hpq
    · simp [shiftedArg, orbDiag, hc, hτ]
      ring
    · simp [shiftedArg, orbDiag, hpq]
  have hWn : ‖(H - c • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) - shiftedArg H S s z g‖ ≤ τ * ε := by
    rw [hW]
    refine norm_diagonal_le (by positivity) fun p => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
    exact mul_le_mul_of_nonneg_left (norm_avg_sub_le hS0 hS1 hg p.1).1 hτ0.le
  have hGn : ‖(shiftedArg H S s z g)⁻¹‖ ≤ (3 / 4 * c.im)⁻¹ :=
    QD.Lib.BlockDecay.norm_shifted_le hH S s z g hu (by positivity) hlo
  refine ⟨hu, hu₀, QD.Lib.ShiftedArg.arg_sub_conj H hH S s z g, ?_, hτκ, hlo, hhi, hWn, ?_⟩
  · rw [QD.Lib.ImaginaryTools.conjTranspose_sub_smul hH]
    ext p q
    rcases eq_or_ne p q with rfl | hpq
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, orbDiag,
        Matrix.diagonal_apply_eq]
      rw [Complex.star_def]
      apply Complex.ext <;> simp
      ring
    · simp [orbDiag, hpq]
  · refine (norm_mul_le _ _).trans ?_
    calc ‖(shiftedArg H S s z g)⁻¹‖ * ‖(H - c • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) - shiftedArg H S s z g‖
        ≤ (3 / 4 * c.im)⁻¹ * (c.im / 4) :=
          mul_le_mul hGn (hWn.trans hτε) (norm_nonneg _) (by positivity)
      _ = 1 / 3 := by field_simp

end Shifted

end QD.Lib.DiagonalForms
