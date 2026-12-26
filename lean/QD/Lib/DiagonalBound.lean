module

public import QD.Lib.DiagonalForms
public import QD.Lib.DiagonalCount
public import QD.Lib.CrudeMono
public import QD.Lib.Resolvent
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Library: the diagonal argument at a prescribed time, deterministic part (proof of Lemma 10.11)

For one Hermitian input `H` at a time `s < 1`, a solution `g` of the shifted equation within `ε ≤ κ/4` of `m` (`Im m ≥ κ`),
with `G = G_s(z)` and `G⁰ = (H - z⁰)⁻¹`, `z⁰ = z + τ m`:
* `eigDesc_of_bounds` (the count ): if `X⁺_{xy} ≤ C₂ (1 + |x - y|_∞)⁻¹` and `Ω ⊆ Λ` is large enough, then
  `λ_{3M}((Im G⁰)_{ΩΩ}) ≥ κ/8`;
* `diag_of_bounds`: if moreover `‖G_{xx}‖ ≤ K` with `Kε ≤ κ/4`, and `‖G⁰_{xx}‖ ≤ B`, `‖((Im G⁰)_{xx})⁻¹‖ ≤ B`,
  then `Im G_{xx} ⪰ (3B)⁻¹`, `Im G_{xx} ⪯ B + 1` and `‖G_{xx}‖ ≤ B + 1`.
`posSemidef_sub_of_norm_inv_le` is moved unchanged from `QD.Proofs.M9Directions.Linear`.
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.Lib.DiagonalBound

open QD.Lib.DiagonalForms QD.Lib.DiagonalCount

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- A positive semidefinite invertible matrix with `‖P⁻¹‖ ≤ K` satisfies `P ⪰ K⁻¹`. -/
lemma posSemidef_sub_of_norm_inv_le {m : Type*} [Fintype m] [DecidableEq m] {P : Matrix m m ℂ} (hP : P.PosSemidef)
    (hu : IsUnit P) {K : ℝ} (hK : 0 < K) (h : matOpNorm P⁻¹ ≤ K) : (P - ((K⁻¹ : ℝ) : ℂ) • 1).PosSemidef := by
  have key : algebraMap ℝ (Matrix m m ℂ) K⁻¹ ≤ P := by
    refine (algebraMap_le_iff_le_spectrum (R := ℝ) (a := P) hP.isHermitian.isSelfAdjoint).2 fun l hl => ?_
    rw [hP.isHermitian.spectrum_real_eq_range_eigenvalues] at hl
    obtain ⟨i, rfl⟩ := hl
    set l := hP.isHermitian.eigenvalues i with hl
    set v := hP.isHermitian.eigenvectorBasis i with hv
    have hPv : P *ᵥ ⇑v = l • ⇑v := hP.isHermitian.mulVec_eigenvectorBasis i
    have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hu
    have h1 : ⇑v = l • (P⁻¹ *ᵥ ⇑v) := by
      rw [← Matrix.mulVec_smul, ← hPv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec]
    have hv1 : ‖v‖ = 1 := hP.isHermitian.eigenvectorBasis.orthonormal.1 i
    have h2 : ‖WithLp.toLp 2 (P⁻¹ *ᵥ ⇑v)‖ ≤ K := by
      refine (Matrix.l2_opNorm_mulVec P⁻¹ v).trans ?_
      rw [hv1, mul_one]
      exact h
    have h3 : (1 : ℝ) = |l| * ‖WithLp.toLp 2 (P⁻¹ *ᵥ ⇑v)‖ := by
      have e : v = l • WithLp.toLp 2 (P⁻¹ *ᵥ ⇑v) := by
        rw [← WithLp.toLp_smul, ← h1]
      rw [← hv1]
      conv_lhs => rw [e]
      rw [norm_smul, Real.norm_eq_abs]
    have hl0 : 0 ≤ l := hP.eigenvalues_nonneg i
    rw [abs_of_nonneg hl0] at h3
    rw [inv_le_iff_one_le_mul₀ hK]
    exact h3.le.trans (mul_le_mul_of_nonneg_left h2 hl0)
  rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one] at key
  rwa [Complex.coe_smul]

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma nv_pos {n : Type*} [Fintype n] [DecidableEq n] {u : n → ℂ} (hu : u ≠ 0) : 0 < nv u := by
  unfold nv
  refine norm_pos_iff.2 fun h => hu ?_
  have := congrArg WithLp.ofLp h
  simpa using this

/-- The diagonal blocks of `Im (H - z⁰)⁻¹` are positive definite. -/
lemma block_imPart_pos {A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {d₀ : ℝ} (hA₀ : IsUnit A₀)
    (hD₀ : A₀ - A₀ᴴ = (-(2 * Complex.I)) • orbDiag (fun _ : Λ => ((d₀ : ℝ) : ℂ))) (hd₀ : 0 < d₀) (x : Λ) :
    (block (matImPart A₀⁻¹) x x).PosSemidef ∧ IsUnit (block (matImPart A₀⁻¹) x x) := by
  have hH : (block (matImPart A₀⁻¹) x x).IsHermitian := by
    rw [block_matImPart]
    exact QD.Lib.ImaginaryTools.isHermitian_matImPart _
  have hform : ∀ v : Fin M → ℂ, star v ⬝ᵥ (block (matImPart A₀⁻¹) x x *ᵥ v) =
      ((d₀ * nv (A₀⁻¹ *ᵥ atSite x v) ^ 2 : ℝ) : ℂ) := by
    intro v
    rw [← dot_atSite, (form_ward hA₀ hD₀ _).1]
    congr 1
    exact le_antisymm (sum_le_nv (fun _ => le_rfl) _) (nv_le_sum (fun _ => le_rfl) _)
  have hdet : IsUnit A₀.det := (Matrix.isUnit_iff_isUnit_det A₀).1 hA₀
  have hpd : (block (matImPart A₀⁻¹) x x).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv => ?_
    rw [hform]
    have hne : A₀⁻¹ *ᵥ atSite x v ≠ 0 := by
      intro h0
      have h1 : atSite x v = A₀ *ᵥ (A₀⁻¹ *ᵥ atSite x v) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A₀ hdet, Matrix.one_mulVec]
      rw [h0, Matrix.mulVec_zero] at h1
      refine hv (funext fun a => ?_)
      have := congrFun h1 (x, a)
      simpa [atSite] using this
    exact_mod_cast mul_pos hd₀ (pow_pos (nv_pos hne) 2)
  exact ⟨hpd.posSemidef, hpd.isUnit⟩

/-- **The diagonal bounds from the Gaussian bound on `G⁰`** (proof of Lemma 10.11). -/
lemma diag_of_bounds {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {S : Matrix Λ Λ ℝ}
    (hS0 : ∀ x y, 0 ≤ S x y) (hS1 : ∀ x, ∑ y, S x y = 1) {s : ℝ} (hs : s < 1) {z m : ℂ} (hz : 0 ≤ z.im)
    {κ ε K B : ℝ} (hκ : 0 < κ) (hm : κ ≤ m.im) (hε0 : 0 ≤ ε) (hε : ε ≤ κ / 4) (hKε : K * ε ≤ κ / 4) (hB : 0 < B)
    {g : Λ → ℂ} (hgm : ∀ x, ‖g x - m‖ ≤ ε) (x : Λ) (hK : ‖block (shiftedResolvent H S s z g) x x‖ ≤ K)
    (hB1 : ‖block (matResolvent H (z + ((1 - s : ℝ) : ℂ) * m)) x x‖ ≤ B)
    (hB2 : ‖(block (matImPart (matResolvent H (z + ((1 - s : ℝ) : ℂ) * m))) x x)⁻¹‖ ≤ B) :
    (matImPart (block (shiftedResolvent H S s z g) x x) - (((3 * B)⁻¹ : ℝ) : ℂ) • 1).PosSemidef ∧
      (((B + 1 : ℝ) : ℂ) • 1 - matImPart (block (shiftedResolvent H S s z g) x x)).PosSemidef ∧
      ‖block (shiftedResolvent H S s z g) x x‖ ≤ B + 1 := by
  obtain ⟨hu, hu₀, hD, hD₀, hτκ, hlo, hhi, hWn, hW⟩ := shifted_close hH hS0 hS1 hs hz hκ hm hε0 hε hgm
  set c : ℂ := z + ((1 - s : ℝ) : ℂ) * m with hc
  have hτ0 : 0 < 1 - s := by linarith
  have hd0 : 0 < c.im := lt_of_lt_of_le (mul_pos hτ0 hκ) hτκ
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  obtain ⟨hF1, -⟩ := forms_of_close hu hu₀ hD hD₀ hd0 hlo hhi hW
  obtain ⟨hP0, hU0⟩ := block_imPart_pos hu₀ hD₀ hd0 x
  have hlow := posSemidef_sub_of_norm_inv_le hP0 hU0 hB hB2
  have hblk : ((3 : ℂ) • matImPart (block (shiftedResolvent H S s z g) x x) -
      block (matImPart (matResolvent H c)) x x).PosSemidef := by
    have h := hF1.submatrix (fun a : Fin M => (x, a))
    rw [← block_matImPart]
    exact h
  have hsum := hblk.add hlow
  have e : matImPart (block (shiftedResolvent H S s z g) x x) - (((3 * B)⁻¹ : ℝ) : ℂ) • 1 =
      ((1 / 3 : ℝ) : ℂ) • (((3 : ℂ) • matImPart (block (shiftedResolvent H S s z g) x x) -
        block (matImPart (matResolvent H c)) x x) +
        (block (matImPart (matResolvent H c)) x x - ((B⁻¹ : ℝ) : ℂ) • 1)) := by
    rw [sub_add_sub_cancel, smul_sub, smul_smul, smul_smul]
    congr 2
    · push_cast; norm_num
    · push_cast; field_simp
  have hdiff : ‖block (shiftedResolvent H S s z g) x x - block (matResolvent H c) x x‖ ≤ 1 := by
    refine (block_sub_le_of_close hu hu₀ hD hd0 hlo hW x hK).trans ?_
    rw [div_le_one hd0]
    calc 2 * ‖H - c • 1 - shiftedArg H S s z g‖ * K ≤ 2 * ((1 - s) * ε) * K :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWn (by norm_num)) hK0
      _ = (1 - s) * (2 * (K * ε)) := by ring
      _ ≤ (1 - s) * κ := mul_le_mul_of_nonneg_left (by linarith) hτ0.le
      _ ≤ c.im := hτκ
  have hn : ‖block (shiftedResolvent H S s z g) x x‖ ≤ B + 1 :=
    (norm_le_norm_add_norm_sub' _ (block (matResolvent H c) x x)).trans (add_le_add hB1 hdiff)
  refine ⟨?_, ?_, hn⟩
  · rw [e]
    exact hsum.smul (Complex.zero_le_real.2 (by norm_num))
  · exact (QD.Lib.CrudeMono.posSemidef_of_norm_le (QD.Lib.ImaginaryTools.isHermitian_matImPart _) (by linarith)
      ((QD.Lib.MatImPart.norm_matImPart_le _).trans hn)).1

lemma re_matImPart_diag {ι : Type*} (Y : Matrix ι ι ℂ) (p : ι) : (matImPart Y p p).re = (Y p p).im := by
  rw [matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul,
    QD.Lib.ImaginaryTools.two_I_inv_mul, Complex.ofReal_re]

lemma compress_matImPart {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Matrix ι ι ℂ) (I : Finset ι) :
    compress (matImPart Y) I = matImPart (compress Y I) := by
  ext p q
  simp [compress, rectBlock, matImPart, Matrix.conjTranspose_apply]

/-- The Hilbert–Schmidt norm of a compression to the orbitals of `Ω` through `𝒳(G, G^*)`. -/
lemma hs_compress_eq (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hM : 0 < M) (Ω : Finset Λ) :
    ∑ p : orbitalsOf M Ω, ∑ q : orbitalsOf M Ω, ‖compress G (orbitalsOf M Ω) p q‖ ^ 2 =
      ∑ x ∈ Ω, ∑ y ∈ Ω, M * (twoRes G Gᴴ x y).re := by
  have e1 : ∀ p : orbitalsOf M Ω, ∑ q : orbitalsOf M Ω, ‖compress G (orbitalsOf M Ω) p q‖ ^ 2 =
      ∑ y ∈ Ω, ∑ b, ‖G p.1 (y, b)‖ ^ 2 := fun p => by
    change ∑ q : orbitalsOf M Ω, ‖G p.1 q.1‖ ^ 2 = _
    rw [Finset.sum_coe_sort (orbitalsOf M Ω) (fun q => ‖G p.1 q‖ ^ 2)]
    exact Finset.sum_product Ω Finset.univ (fun q => ‖G p.1 q‖ ^ 2)
  simp only [e1]
  rw [Finset.sum_coe_sort (orbitalsOf M Ω) (fun p => ∑ y ∈ Ω, ∑ b, ‖G p (y, b)‖ ^ 2),
    show orbitalsOf M Ω = Ω ×ˢ Finset.univ from rfl, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [QD.Lib.Resolvent.twoRes_conjTranspose, Complex.ofReal_re, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast hM.ne'), one_mul]

/-- **The count of large eigenvalues of `Im G⁰` on `Ω`** (proof of Lemma 10.11). -/
lemma eigDesc_of_bounds {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {S : Matrix Λ Λ ℝ}
    (hS0 : ∀ x y, 0 ≤ S x y) (hS1 : ∀ x, ∑ y, S x y = 1) {s : ℝ} (hs : s < 1) {z m : ℂ} (hz : 0 ≤ z.im)
    {κ ε C₂ : ℝ} (hκ : 0 < κ) (hm : κ ≤ m.im) (hε0 : 0 ≤ ε) (hε : ε ≤ κ / 4) (hC₂ : 0 ≤ C₂) (hM : 1 ≤ M)
    {g : Λ → ℂ} (hg : SolvesShifted H S s z g) (hgm : ∀ x, ‖g x - m‖ ≤ ε)
    (hX : ∀ x y, (twoRes (shiftedResolvent H S s z g) (shiftedResolvent H S s z g)ᴴ x y).re ≤
      C₂ * (1 + (supDist x.1 y.1 : ℝ))⁻¹)
    {Ω : Finset (Fin 3 → ℤ)} (hΩ : Ω ⊆ Λ) (hΩ0 : Ω.Nonempty) {R : ℕ} (hR : 6912 * C₂ ≤ (R + 1) * κ ^ 2)
    (hN : 6912 * C₂ * (2 * R + 1) ^ 3 ≤ Ω.card * κ ^ 2) :
    κ / 8 ≤ eigDesc (compress (matImPart (matResolvent H (z + ((1 - s : ℝ) : ℂ) * m)))
      (orbitalsOf M (Ω.subtype (· ∈ Λ)))) (3 * M) := by
  obtain ⟨hu, hu₀, hD, hD₀, hτκ, hlo, hhi, hWn, hW⟩ := shifted_close hH hS0 hS1 hs hz hκ hm hε0 hε hgm
  set c : ℂ := z + ((1 - s : ℝ) : ℂ) * m with hc
  have hτ0 : 0 < 1 - s := by linarith
  have hd0 : 0 < c.im := lt_of_lt_of_le (mul_pos hτ0 hκ) hτκ
  obtain ⟨hF1, hF2⟩ := forms_of_close hu hu₀ hD hD₀ hd0 hlo hhi hW
  rw [matResolvent]
  set G := (shiftedArg H S s z g)⁻¹ with hG
  set G₀ := (H - c • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ with hG₀
  have hX' : ∀ x y, (twoRes G Gᴴ x y).re ≤ C₂ * (1 + (supDist x.1 y.1 : ℝ))⁻¹ := hX
  have hM0 : 0 < M := hM
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set Ωs := Ω.subtype (· ∈ Λ) with hΩs
  set I := orbitalsOf M Ωs with hI
  set N : ℝ := (Ω.card : ℝ) with hNdef
  have hcardΩs : Ωs.card = Ω.card := by
    rw [hΩs, Finset.card_subtype, Finset.filter_true_of_mem fun x hx => hΩ hx]
  have hcardI : (Fintype.card I : ℝ) = N * M := by
    rw [Fintype.card_coe, hI, orbitalsOf, Finset.card_product, hcardΩs, Finset.card_univ, Fintype.card_fin]
    push_cast
    rfl
  have hN1 : (1 : ℝ) ≤ N := by
    rw [hNdef]
    exact_mod_cast Finset.card_pos.2 hΩ0
  have hP : (matImPart G₀).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (QD.Lib.ImaginaryTools.isHermitian_matImPart _) fun v => ?_
    rw [(form_ward hu₀ hD₀ v).1]
    exact_mod_cast Finset.sum_nonneg fun p _ => mul_nonneg hd0.le (sq_nonneg _)
  set A := compress (matImPart G₀) I with hAdef
  have hA : A.PosSemidef := hP.submatrix _
  -- the trace
  have hgx : ∀ x, 3 * κ / 4 ≤ (g x).im := fun x => by
    have h1 : |(g x).im - m.im| ≤ ε := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (hgm x)
    have := (abs_le.1 h1).1
    linarith
  have hsite : ∀ x, ∑ a, (G (x, a) (x, a)).im = M * (g x).im := fun x => by
    have h := hg.2 x
    rw [siteTrace] at h
    have h2 : ∑ a, G (x, a) (x, a) = (M : ℂ) * g x := by
      rw [h, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hM0.ne'), one_mul]
      rfl
    rw [← Complex.im_sum, h2, show (M : ℂ) = ((M : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]
  have hdiag : ∀ p, (matImPart G p p).re ≤ 3 * (matImPart G₀ p p).re := fun p => by
    have h := hF2.diag_nonneg (i := p)
    rw [Complex.nonneg_iff] at h
    have h1 := h.1
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re, Complex.mul_re] at h1
    norm_num at h1
    linarith
  have hT : N * M * κ / 4 ≤ A.trace.re := by
    have e : A.trace.re = ∑ p : I, (matImPart G₀ p.1 p.1).re := by
      rw [Matrix.trace, Complex.re_sum]
      rfl
    rw [e]
    calc N * M * κ / 4 = 1 / 3 * ∑ x ∈ Ωs, (M : ℝ) * (3 * κ / 4) := by
          rw [Finset.sum_const, hcardΩs, nsmul_eq_mul, hNdef]
          ring
      _ ≤ 1 / 3 * ∑ x ∈ Ωs, (M : ℝ) * (g x).im := by
          gcongr with x
          exact hgx x
      _ = 1 / 3 * ∑ p : I, (G p.1 p.1).im := by
          rw [Finset.sum_coe_sort I (fun p => (G p p).im), hI, show orbitalsOf M Ωs = Ωs ×ˢ Finset.univ from rfl,
            Finset.sum_product]
          simp only [hsite]
      _ ≤ ∑ p : I, (matImPart G₀ p.1 p.1).re := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun p _ => ?_
          have := hdiag p.1
          rw [re_matImPart_diag] at this
          linarith
  -- the Hilbert–Schmidt norm
  set Q : ℝ := 9 * (M * C₂ * (N * ((2 * R + 1) ^ 3 + N / (R + 1)))) with hQdef
  have hQ : ∑ p, ∑ q, ‖A p q‖ ^ 2 ≤ Q := by
    have h1 := hs_le_of_loewner hA (B := compress (matImPart G) I) (hF1.submatrix _)
    rw [compress_matImPart] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine (hs_imPart_le _).trans ?_
    rw [hs_compress_eq G hM0 Ωs]
    have hin : ∀ x ∈ Ωs, ∑ y ∈ Ωs, (1 + (supDist x.1 y.1 : ℝ))⁻¹ ≤ (2 * R + 1) ^ 3 + N / (R + 1) := by
      intro x _
      have e : ∑ y ∈ Ωs, (1 + (supDist x.1 y.1 : ℝ))⁻¹ =
          ∑ y ∈ Ωs.map (Function.Embedding.subtype _), (1 + (supDist x.1 y : ℝ))⁻¹ := by
        rw [Finset.sum_map]
        rfl
      rw [e]
      refine (sum_inv_supDist_le _ x.1 R).trans (le_of_eq ?_)
      rw [Finset.card_map, hcardΩs]
    calc ∑ x ∈ Ωs, ∑ y ∈ Ωs, (M : ℝ) * (twoRes G Gᴴ x y).re
        ≤ ∑ x ∈ Ωs, ∑ y ∈ Ωs, (M : ℝ) * (C₂ * (1 + (supDist x.1 y.1 : ℝ))⁻¹) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hX' x y) (Nat.cast_nonneg _)
      _ = M * C₂ * ∑ x ∈ Ωs, ∑ y ∈ Ωs, (1 + (supDist x.1 y.1 : ℝ))⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ M * C₂ * ∑ x ∈ Ωs, ((2 * R + 1) ^ 3 + N / (R + 1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hin) (mul_nonneg (Nat.cast_nonneg _) hC₂)
      _ = M * C₂ * (N * ((2 * R + 1) ^ 3 + N / (R + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardΩs]
  -- the count
  have hδ : κ / 8 * Fintype.card I ≤ N * M * κ / 4 / 2 := by
    rw [hcardI]
    linarith
  have hcnt := count_of_trace hA (by positivity) hT hQ hδ
  have hR1 : C₂ / (R + 1) ≤ κ ^ 2 / 6912 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hkey : 4 * Q * (3 * M) ≤ (N * M * κ / 4) ^ 2 / 2 := by
    have e : 4 * Q * (3 * M) = 108 * M ^ 2 * N * (C₂ * (2 * R + 1) ^ 3) + 108 * M ^ 2 * N ^ 2 * (C₂ / (R + 1)) := by
      rw [hQdef]
      field_simp
      ring
    rw [e]
    have h1 : 108 * M ^ 2 * N * (C₂ * (2 * R + 1) ^ 3) ≤ 108 * M ^ 2 * N * (N * κ ^ 2 / 6912) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [le_div_iff₀ (by norm_num)]
      linarith
    have h2 : 108 * M ^ 2 * N ^ 2 * (C₂ / (R + 1)) ≤ 108 * M ^ 2 * N ^ 2 * (κ ^ 2 / 6912) :=
      mul_le_mul_of_nonneg_left hR1 (by positivity)
    nlinarith
  have hQ0 : 0 ≤ Q := by positivity
  have hT0 : 0 < N * M * κ / 4 := by positivity
  have h3M : 3 * M ≤ eigCountAtLeast A (κ / 8) := by
    by_contra hlt
    have hle : (eigCountAtLeast A (κ / 8) : ℝ) ≤ 3 * M := by exact_mod_cast (not_le.1 hlt).le
    have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 4 * Q)
    nlinarith
  exact (le_eigDesc_of_count hA.1 (by omega) h3M).2

end QD.Lib.DiagonalBound
