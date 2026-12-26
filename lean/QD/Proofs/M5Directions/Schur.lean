module

public import QD.Proofs.M5Directions.Frame
public import QD.Proofs.M5Directions.Tail
public import QD.Lib.CompressResolvent
public import QD.Lib.GaussMatrix

/-!
# Step 5: Schur complement on `x`

proof of Proposition 9.2. With `𝒦ₓ = 𝒴ₓₓ⁻¹ = H'ₓₓ - z - 𝒲ₓ^* 𝒴^{(x)} 𝒲ₓ` ((9.7) on the orbitals of `x`), the block
norms bound `|u^* 𝒦ₓ u| ≤ S ‖u‖²`, polarization gives `‖𝒦ₓ‖ ≤ 4S`, and the lower bound `-Im 𝒦ₓ ⪰ (𝒲ₓ u)^* (Im 𝒴^{(x)}) 𝒲ₓ u ⪰ τ`
gives `(Im 𝒴)ₓₓ = 𝒴ₓₓ^* (-Im 𝒦ₓ) 𝒴ₓₓ ⪰ τ/(16 S²)`. Also: `(Im 𝒴)ₓₓ` is invertible for every Hermitian `H'`, and the law is a
probability measure.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M5Directions

open QD.Lib.ImaginaryTools QD.Lib.CompressResolvent QD.Lib.GaussMatrix

variable {σ : Type} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- The hopping from `x`: the columns of the orbitals at `x`, off `x`. -/
def WX (H : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) : Matrix (σ × Fin M) (Fin M) ℂ :=
  Matrix.of fun c o => if c.1 = x then 0 else H c (x, o)

/-- The form `u ↦ (𝒲ₓ u)^* (Im 𝒴^{(x)}) 𝒲ₓ u` as a matrix. -/
noncomputable def Mx (H : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) (z : ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  (WX H x)ᴴ * matImPart (matResolvent (decouple H (orbitalsOf M {x})) z) * WX H x

/-- The orbitals at `x`, indexed by `Fin M`. -/
def siteEquiv (x : σ) : Fin M ≃ (orbitalsOf M ({x} : Finset σ)) where
  toFun o := ⟨(x, o), by simp [orbitalsOf]⟩
  invFun k := k.1.2
  left_inv _ := rfl
  right_inv k := by
    have hk : k.1.1 = x := by
      have := (Finset.mem_product.1 k.2).1
      simpa using this
    exact Subtype.ext (Prod.ext hk.symm rfl)

omit [Fintype σ] [DecidableEq σ] in
lemma compress_site (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) :
    compress Z (orbitalsOf M {x}) = (block Z x x).submatrix (siteEquiv x).symm (siteEquiv x).symm := by
  ext k l
  rcases k with ⟨⟨kx, ko⟩, hk⟩
  rcases l with ⟨⟨lx, lo⟩, hl⟩
  rw [orbitalsOf, Finset.mem_product, Finset.mem_singleton] at hk hl
  obtain ⟨rfl, -⟩ := hk
  obtain ⟨rfl, -⟩ := hl
  rfl

lemma form_reindex {m n : Type} [Fintype m] [Fintype n] (e : m ≃ n) (A : Matrix m m ℂ) (u : m → ℂ) :
    star (u ∘ e.symm) ⬝ᵥ (A.submatrix e.symm e.symm *ᵥ (u ∘ e.symm)) = star u ⬝ᵥ (A *ᵥ u) := by
  rw [Matrix.submatrix_mulVec_equiv]
  have h1 : (u ∘ e.symm) ∘ e.symm.symm = u := by funext i; simp
  rw [h1, show star (u ∘ e.symm) = star u ∘ e.symm from rfl, comp_equiv_symm_dotProduct]
  congr 1
  funext i
  simp

omit [Fintype σ] in
lemma colVec_site (H : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) (u : Fin M → ℂ) :
    colVec H (orbitalsOf M {x}) (u ∘ (siteEquiv x).symm) = WX H x *ᵥ u := by
  funext c
  have hc : c ∈ orbitalsOf M ({x} : Finset σ) ↔ c.1 = x := by
    rw [orbitalsOf, Finset.mem_product, Finset.mem_singleton]; simp
  simp only [colVec, hc, WX, Matrix.mulVec, dotProduct, Matrix.of_apply]
  split_ifs with h
  · simp
  · rw [← (siteEquiv x).sum_comp]
    rfl

/-- The Schur complement on `x`: invertibility of `𝒴ₓₓ`, the form of `𝒦ₓ`, and `-Im u^*𝒦ₓu ≥ u^* Mₓ u`. -/
lemma schur_site {H : Matrix (σ × Fin M) (σ × Fin M) ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) (x : σ) :
    IsUnit (block (matResolvent H z) x x) ∧ ∀ u : Fin M → ℂ,
      star u ⬝ᵥ ((block (matResolvent H z) x x)⁻¹ *ᵥ u) = star u ⬝ᵥ (block H x x *ᵥ u) - z * (star u ⬝ᵥ u) -
        star (WX H x *ᵥ u) ⬝ᵥ (matResolvent (decouple H (orbitalsOf M {x})) z *ᵥ (WX H x *ᵥ u)) ∧
      (star u ⬝ᵥ (Mx H x z *ᵥ u)).re ≤ -(star u ⬝ᵥ ((block (matResolvent H z) x x)⁻¹ *ᵥ u)).im := by
  set I := orbitalsOf M ({x} : Finset σ) with hI
  set e := siteEquiv (M := M) x with he
  have hY : compress (matResolvent H z) I = (block (matResolvent H z) x x).submatrix e.symm e.symm :=
    compress_site _ x
  have hU := isUnit_compress_resolvent (z := z) I hH hz
  rw [compressedResolvent, hY] at hU
  have hYb : block (matResolvent H z) x x = (compress (matResolvent H z) I).submatrix e e := by
    rw [hY, Matrix.submatrix_submatrix]
    ext i j
    simp
  have hK : compressionInverse H z I = (block (matResolvent H z) x x)⁻¹.submatrix e.symm e.symm := by
    rw [compressionInverse, compressedResolvent, hY, Matrix.inv_submatrix_equiv]
  refine ⟨?_, fun u => ⟨?_, ?_⟩⟩
  · rw [hYb, hY]
    have : ((block (matResolvent H z) x x).submatrix e.symm e.symm).submatrix e e =
        (block (matResolvent H z) x x).submatrix (e.symm ∘ e) (e.symm ∘ e) := Matrix.submatrix_submatrix _ _ _ _ _
    rw [this]
    simp only [Equiv.symm_comp_self, Matrix.submatrix_id_id]
    rw [← Matrix.isUnit_submatrix_equiv e.symm] at *
    exact hU
  · have h := form_compressionInverse hH hz I (u ∘ e.symm)
    rw [hK, form_reindex, colVec_site, compress_site, form_reindex] at h
    have hd : star (u ∘ e.symm) ⬝ᵥ (u ∘ e.symm) = star u ⬝ᵥ u := by
      rw [show star (u ∘ e.symm) = star u ∘ e.symm from rfl, comp_equiv_symm_dotProduct]
      rfl
    rw [h, hd]
  · have h := neg_im_form_compressionInverse hH hz I (u ∘ e.symm)
    rw [hK, form_reindex, colVec_site] at h
    rw [h, Mx, ← star_dot_mulVec]
    have h2 := form_matImPart_resolvent (isHermitian_decouple hH I) hz (WX H x *ᵥ u)
    rw [h2, Complex.ofReal_re]
    have : 0 ≤ z.im * ∑ b, ‖(u ∘ e.symm) b‖ ^ 2 := by positivity
    linarith

omit [DecidableEq σ] in
/-- A bilinear form of vectors supported on the sites `S`, by blocks. -/
lemma dot_sites (X : Matrix (σ × Fin M) (σ × Fin M) ℂ) (S : Finset σ) (f g : σ × Fin M → ℂ)
    (hf : ∀ c : σ × Fin M, c.1 ∉ S → f c = 0) (hg : ∀ c : σ × Fin M, c.1 ∉ S → g c = 0) :
    star f ⬝ᵥ (X *ᵥ g) = ∑ y ∈ S, ∑ y' ∈ S,
      star (fun o => f (y, o)) ⬝ᵥ (block X y y' *ᵥ fun o => g (y', o)) := by
  have hX : ∀ c, (X *ᵥ g) c = ∑ y' ∈ S, ∑ o', X c (y', o') * g (y', o') := fun c => by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    exact (Finset.sum_subset (Finset.subset_univ S) fun y' _ hy' =>
      Finset.sum_eq_zero fun o' _ => by rw [hg (y', o') hy', mul_zero]).symm
  simp only [dotProduct, Pi.star_apply, hX, Fintype.sum_prod_type]
  rw [← Finset.sum_subset (Finset.subset_univ S) fun y _ hy =>
    Finset.sum_eq_zero fun o _ => by rw [hf (y, o) hy, star_zero, zero_mul]]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.mulVec, dotProduct, block, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma nv_mulVec_le {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) (u : m → ℂ) :
    QD.Lib.nv (A *ᵥ u) ≤ ‖A‖ * QD.Lib.nv u :=
  Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 u)

omit [Fintype σ] in
lemma WX_site (H : Matrix (σ × Fin M) (σ × Fin M) ℂ) {x y : σ} (hy : y ≠ x) (u : Fin M → ℂ) :
    (fun o => (WX H x *ᵥ u) (y, o)) = block H y x *ᵥ u := by
  funext o
  simp [WX, Matrix.mulVec, dotProduct, block, hy]

/-- Polarization: a quadratic-form bound `|u^*Zu| ≤ S‖u‖²` gives `‖Z‖ ≤ 4S`. -/
lemma matOpNorm_le_of_quad {Z : Matrix (Fin M) (Fin M) ℂ} {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ u : Fin M → ℂ, ‖star u ⬝ᵥ (Z *ᵥ u)‖ ≤ S * QD.Lib.nv u ^ 2) : matOpNorm Z ≤ 4 * S := by
  refine QD.Lib.OpNormBilin.matOpNorm_le_of_bilin _ (by positivity) fun w w' hw hw' => ?_
  have hq : ∀ k : Fin 4, ‖qf Z (w' + cI k • w)‖ ≤ 4 * S := fun k => by
    have h1 := h (WithLp.ofLp (w' + cI k • w))
    have hn : QD.Lib.nv (WithLp.ofLp (w' + cI k • w)) ≤ 2 := by
      change ‖w' + cI k • w‖ ≤ 2
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_cI, one_mul, hw, hw']
      norm_num
    have hn0 : 0 ≤ QD.Lib.nv (WithLp.ofLp (w' + cI k • w)) := norm_nonneg _
    have hn2 : QD.Lib.nv (WithLp.ofLp (w' + cI k • w)) ^ 2 ≤ 4 := by nlinarith
    refine h1.trans ?_
    nlinarith
  have e := polarization Z w w'
  have hsum : ‖∑ k : Fin 4, cI k * qf Z (w' + cI k • w)‖ ≤ 4 * (4 * S) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k : Fin 4, ‖cI k * qf Z (w' + cI k • w)‖ ≤ ∑ _k : Fin 4, 4 * S :=
          Finset.sum_le_sum fun k _ => by rw [norm_mul, norm_cI, one_mul]; exact hq k
      _ = 4 * (4 * S) := by simp
  rw [← e, norm_mul] at hsum
  simp only [Complex.norm_ofNat] at hsum
  linarith

omit [Fintype σ] [DecidableEq σ] in
lemma block_matImPart (Y : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) :
    block (matImPart Y) x x = matImPart (block Y x x) := by
  ext i j
  simp [block, matImPart, Matrix.sub_apply, Matrix.conjTranspose_apply]

lemma star_dot_swap {m : Type} [Fintype m] (a b : m → ℂ) : star a ⬝ᵥ b = star (star b ⬝ᵥ a) := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Step 5** (proof of Proposition 9.2), deterministic: block bounds near `x` and the lower bound `Mₓ ⪰ τ` give
`‖((Im 𝒴)ₓₓ)⁻¹‖ ≤ 16 S² / τ` with `S = L + C_z + |𝒜ₓ|² L² T₀`. -/
theorem schur_bound {H : Matrix (σ × Fin M) (σ × Fin M) ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) (x : σ)
    (Nx : Finset σ) (hzero : ∀ c : σ × Fin M, c.1 ≠ x → c.1 ∉ Nx → ∀ o, H c (x, o) = 0)
    {L T₀ τ Cz : ℝ} (hL : 0 < L) (hT₀ : 0 ≤ T₀) (hτ : 0 < τ) (hzC : ‖z‖ ≤ Cz)
    (hHxx : matOpNorm (block H x x) ≤ L) (hW : ∀ y ∈ Nx, matOpNorm (block H y x) ≤ L)
    (hY : ∀ y ∈ Nx, ∀ y' ∈ Nx, matOpNorm (block (matResolvent (decouple H (orbitalsOf M {x})) z) y y') ≤ T₀)
    (hQ : ∀ u : Fin M → ℂ, τ * (star u ⬝ᵥ u).re ≤ (star u ⬝ᵥ (Mx H x z *ᵥ u)).re) :
    matOpNorm (block (matImPart (matResolvent H z)) x x)⁻¹ ≤
      16 * (L + Cz + (Nx.card : ℝ) ^ 2 * L ^ 2 * T₀) ^ 2 / τ := by
  obtain ⟨hU, hform⟩ := schur_site (M := M) hH hz x
  set Yb := block (matResolvent H z) x x with hYb
  set R := matResolvent (decouple H (orbitalsOf M {x})) z with hR
  set S := L + Cz + (Nx.card : ℝ) ^ 2 * L ^ 2 * T₀ with hS
  have hCz : 0 ≤ Cz := (norm_nonneg z).trans hzC
  have hSpos : 0 < S := by positivity
  -- the quadratic form of `𝒦ₓ`
  have hsupp : ∀ u : Fin M → ℂ, ∀ c : σ × Fin M, c.1 ∉ Nx → (WX H x *ᵥ u) c = 0 := by
    intro u c hc
    by_cases hcx : c.1 = x
    · simp [WX, Matrix.mulVec, dotProduct, hcx]
    · simp [WX, Matrix.mulVec, dotProduct, hcx, hzero c hcx hc]
  have hquad : ∀ u : Fin M → ℂ, ‖star u ⬝ᵥ (Yb⁻¹ *ᵥ u)‖ ≤ S * QD.Lib.nv u ^ 2 := by
    intro u
    rw [(hform u).1]
    have hu0 : 0 ≤ QD.Lib.nv u := norm_nonneg _
    have t1 : ‖star u ⬝ᵥ (block H x x *ᵥ u)‖ ≤ L * QD.Lib.nv u ^ 2 := by
      refine (QD.Lib.dot_le _ u u).trans ?_
      have : ‖block H x x‖ ≤ L := hHxx
      nlinarith
    have t2 : ‖z * (star u ⬝ᵥ u)‖ ≤ Cz * QD.Lib.nv u ^ 2 := by
      rw [norm_mul]
      refine mul_le_mul hzC ((norm_dot_le_nv u u).trans (le_of_eq (by ring))) (norm_nonneg _) hCz
    have t3 : ‖star (WX H x *ᵥ u) ⬝ᵥ (R *ᵥ (WX H x *ᵥ u))‖ ≤ (Nx.card : ℝ) ^ 2 * L ^ 2 * T₀ * QD.Lib.nv u ^ 2 := by
      rw [dot_sites R Nx _ _ (hsupp u) (hsupp u)]
      have hb : ∀ y ∈ Nx, ∀ y' ∈ Nx, ‖star (fun o => (WX H x *ᵥ u) (y, o)) ⬝ᵥ
          (block R y y' *ᵥ fun o => (WX H x *ᵥ u) (y', o))‖ ≤ L ^ 2 * T₀ * QD.Lib.nv u ^ 2 := by
        intro y hy y' hy'
        by_cases hyx : y = x
        · have : (fun o => (WX H x *ᵥ u) (y, o)) = 0 := by
            funext o; simp [WX, Matrix.mulVec, dotProduct, hyx]
          rw [this, star_zero, zero_dotProduct, norm_zero]
          positivity
        by_cases hyx' : y' = x
        · have : (fun o => (WX H x *ᵥ u) (y', o)) = 0 := by
            funext o; simp [WX, Matrix.mulVec, dotProduct, hyx']
          rw [this, Matrix.mulVec_zero, dotProduct_zero, norm_zero]
          positivity
        rw [WX_site H hyx, WX_site H hyx']
        refine (QD.Lib.dot_le _ _ _).trans ?_
        have h1 := (nv_mulVec_le (block H y x) u).trans (mul_le_mul_of_nonneg_right (hW y hy) hu0)
        have h2 := (nv_mulVec_le (block H y' x) u).trans (mul_le_mul_of_nonneg_right (hW y' hy') hu0)
        have h3 : ‖block R y y'‖ ≤ T₀ := hY y hy y' hy'
        have n1 : 0 ≤ QD.Lib.nv (block H y x *ᵥ u) := norm_nonneg _
        have n2 : 0 ≤ QD.Lib.nv (block H y' x *ᵥ u) := norm_nonneg _
        calc ‖block R y y'‖ * QD.Lib.nv (block H y x *ᵥ u) * QD.Lib.nv (block H y' x *ᵥ u) ≤
              T₀ * (L * QD.Lib.nv u) * (L * QD.Lib.nv u) := by gcongr
          _ = L ^ 2 * T₀ * QD.Lib.nv u ^ 2 := by ring
      refine (norm_sum_le _ _).trans ?_
      calc ∑ y ∈ Nx, ‖∑ y' ∈ Nx, star (fun o => (WX H x *ᵥ u) (y, o)) ⬝ᵥ
            (block R y y' *ᵥ fun o => (WX H x *ᵥ u) (y', o))‖ ≤
            ∑ _y ∈ Nx, ∑ _y' ∈ Nx, L ^ 2 * T₀ * QD.Lib.nv u ^ 2 :=
            Finset.sum_le_sum fun y hy => (norm_sum_le _ _).trans (Finset.sum_le_sum fun y' hy' => hb y hy y' hy')
        _ = (Nx.card : ℝ) ^ 2 * L ^ 2 * T₀ * QD.Lib.nv u ^ 2 := by simp; ring
    calc ‖star u ⬝ᵥ (block H x x *ᵥ u) - z * (star u ⬝ᵥ u) - star (WX H x *ᵥ u) ⬝ᵥ (R *ᵥ (WX H x *ᵥ u))‖ ≤
          ‖star u ⬝ᵥ (block H x x *ᵥ u)‖ + ‖z * (star u ⬝ᵥ u)‖ +
            ‖star (WX H x *ᵥ u) ⬝ᵥ (R *ᵥ (WX H x *ᵥ u))‖ := norm_sub_le_of_le (norm_sub_le _ _) le_rfl
      _ ≤ S * QD.Lib.nv u ^ 2 := by rw [hS]; nlinarith
  have hK : matOpNorm Yb⁻¹ ≤ 4 * S := matOpNorm_le_of_quad hSpos.le hquad
  -- the lower bound on `(Im 𝒴)ₓₓ`
  have hc : 0 < τ / (16 * S ^ 2) := by positivity
  have hlow : ∀ v : Fin M → ℂ, τ / (16 * S ^ 2) * (star v ⬝ᵥ v).re ≤
      (star v ⬝ᵥ (block (matImPart (matResolvent H z)) x x *ᵥ v)).re := by
    intro v
    set w := Yb *ᵥ v with hw
    have hKw : Yb⁻¹ *ᵥ w = v := by
      rw [hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hU),
        Matrix.one_mulVec]
    have e1 : (star v ⬝ᵥ (block (matImPart (matResolvent H z)) x x *ᵥ v)).re = (star v ⬝ᵥ (Yb *ᵥ v)).im := by
      rw [block_matImPart, ← im_form_eq, Complex.ofReal_re]
    have e2 : (star v ⬝ᵥ (Yb *ᵥ v)).im = -(star w ⬝ᵥ (Yb⁻¹ *ᵥ w)).im := by
      rw [← hw]
      conv_lhs => rw [← hKw]
      rw [star_dot_swap, Complex.star_def, Complex.conj_im]
    have hQw := (hQ w).trans (hform w).2
    have hvw : QD.Lib.nv v ≤ 4 * S * QD.Lib.nv w := by
      rw [← hKw]
      exact (nv_mulVec_le _ w).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
    have hv2 : (star v ⬝ᵥ v).re ≤ 16 * S ^ 2 * (star w ⬝ᵥ w).re := by
      rw [← nv_sq, ← nv_sq]
      have := norm_nonneg (WithLp.toLp 2 v)
      change 0 ≤ QD.Lib.nv v at this
      nlinarith
    rw [e1, e2]
    calc τ / (16 * S ^ 2) * (star v ⬝ᵥ v).re ≤ τ / (16 * S ^ 2) * (16 * S ^ 2 * (star w ⬝ᵥ w).re) :=
          mul_le_mul_of_nonneg_left hv2 hc.le
      _ = τ * (star w ⬝ᵥ w).re := by field_simp
      _ ≤ _ := hQw
  have := (inv_norm_le_of_form hc hlow).2
  rw [one_div_div] at this
  refine this.trans (le_of_eq ?_)
  ring

/-- `(Im 𝒴)ₓₓ` is invertible for every Hermitian `H'`: its form is `Im z ‖𝒴 v‖² > 0`. -/
lemma isUnit_imBlock {H : Matrix (σ × Fin M) (σ × Fin M) ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) (x : σ) :
    IsUnit (block (matImPart (matResolvent H z)) x x) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  rw [← sub_eq_zero]
  have h0 : block (matImPart (matResolvent H z)) x x *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
  generalize v - w = u at h0 ⊢
  have h1 := form_matImPart_resolvent hH hz (extSite x u)
  rw [← dot_block, h0, dotProduct_zero] at h1
  have h2 : ∑ c, ‖(matResolvent H z *ᵥ extSite x u) c‖ ^ 2 = 0 := by
    have := congrArg Complex.re h1
    simp only [Complex.zero_re, Complex.ofReal_re] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · exact absurd h hz.ne'
    · exact h
  have h3 : matResolvent H z *ᵥ extSite x u = 0 := by
    funext c
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg ‖(matResolvent H z *ᵥ extSite x u) c‖)).1 h2 c
      (Finset.mem_univ _)
    simpa using this
  have hR : IsUnit (matResolvent H z) := by
    rw [matResolvent]
    exact Matrix.isUnit_nonsing_inv_iff.2 (QD.Lib.SchurComplement.isUnit_sub_smul hH hz)
  have h4 : extSite x u = 0 := by
    have := (Matrix.mulVec_injective_iff_isUnit.2 hR) (h3.trans (Matrix.mulVec_zero _).symm)
    exact this
  funext o
  have := congrFun h4 (x, o)
  simpa [extSite] using this

/-- `(Im 𝒴)ₓₓ` is invertible almost surely. -/
theorem ae_isUnit' {cg Cg : ℝ} {Λ : Finset (Fin 3 → ℤ)} {μ : Measure (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)}
    (hμ : M5.IsBlockGaussianLaw (nnGraph Λ) cg Cg M μ) {z : ℂ} (hz : 0 < z.im) (x : Λ) :
    ∀ᵐ H ∂μ, IsUnit (block (matImPart (matResolvent H z)) x x) := by
  obtain ⟨v, hsym, -, -, -, rfl⟩ := hμ
  have hmeas : MeasurableSet {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | H.IsHermitian} := by
    have : Continuous fun H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => Hᴴ := by fun_prop
    exact (isClosed_eq this continuous_id).measurableSet
  have hae : ∀ᵐ H ∂(gaussMatLaw fun a b : Λ × Fin M => √(v a.1 b.1)), H.IsHermitian := by
    rw [gaussMatLaw, ae_map_iff (continuous_gauss _).measurable.aemeasurable hmeas]
    exact Filter.Eventually.of_forall fun g => gauss_isHermitian (fun a b => by rw [hsym]) g
  exact hae.mono fun H hH => isUnit_imBlock hH hz x

/-- The law is a probability measure. -/
lemma isProb_of_law' {cg Cg : ℝ} {Λ : Finset (Fin 3 → ℤ)} {μ : Measure (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)}
    (hμ : M5.IsBlockGaussianLaw (nnGraph Λ) cg Cg M μ) : IsProbabilityMeasure μ := by
  obtain ⟨v, -, -, -, -, rfl⟩ := hμ
  rw [gaussMatLaw]
  exact (Measure.isProbabilityMeasure_map_iff (continuous_gauss _).measurable.aemeasurable).2 inferInstance

end QD.M5Directions
