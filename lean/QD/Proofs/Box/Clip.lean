module

public import QD.Proofs.Box.Final
public import QD.Lib.OrbProfileTools

/-!
# Proposition 13.2: the trace bounds and the clipping

With `Y₀` the compression of `Im G` to the observation cube, the trace field bounds and the bound of `b(0)` give the three
trace bounds of `Y₀`; the positive clipping Lemma 9.12 then gives `Y ⪯ ℓ_in [Im G₁]` below `Y₀`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace QD.Box

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The indicator of the orbitals on the sites of `Q`. -/
def chi (Q : Finset (Fin 3 → ℤ)) (x : Λ) : ℝ :=
  if x.1 ∈ Q then 1 else 0

lemma orbProj_eq (Q : Finset (Fin 3 → ℤ)) :
    (orbProjSet M Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = Matrix.diagonal fun p => ((chi Q p.1 : ℝ) : ℂ) := by
  unfold orbProjSet chi
  congr 1
  funext p
  split_ifs <;> simp

lemma orbProj_conj_apply (Q : Finset (Fin 3 → ℤ)) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (p q : Λ × Fin M) :
    ((orbProjSet M Q * A * orbProjSet M Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) p q =
      ((chi Q p.1 : ℝ) : ℂ) * A p q * ((chi Q q.1 : ℝ) : ℂ) := by
  rw [orbProj_eq, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- A sum weighted by the indicator is a sum over the sites of `Q`. -/
lemma sum_chi (Q : Finset (Fin 3 → ℤ)) (f : Λ → ℝ) :
    ∑ x : Λ, chi Q x * f x = ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), f x := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by
    unfold chi
    split_ifs <;> simp

lemma sum_diag_eq (hM : 0 < M) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    ∑ a : Fin M, (matImPart G (x, a) (x, a)).re = M * (siteTrace G x).im := by
  have h1 : ∀ p, (matImPart G p p).re = (G p p).im := by
    intro p
    have e : matImPart G p p = (((G p p).im : ℝ) : ℂ) := by
      change (2 * Complex.I)⁻¹ * (G p p - (starRingEnd ℂ) (G p p)) = _
      have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      rw [Complex.sub_conj, inv_mul_eq_iff_eq_mul₀ hI]
      push_cast
      ring
    rw [e, Complex.ofReal_re]
  have hM' : (M : ℝ) ≠ 0 := by positivity
  have h2 : (siteTrace G x).im = (M : ℝ)⁻¹ * ∑ a : Fin M, (G (x, a) (x, a)).im := by
    unfold siteTrace
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum]
  rw [h2, mul_inv_cancel_left₀ hM']
  exact Finset.sum_congr rfl fun a _ => h1 _

/-- `b = M⁻¹ ∑_{x, y ∈ Q} ‖G_{xy}‖²_HS`. -/
lemma boxdataMass_eq (Q : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    M8.boxdataMass Q G =
      (M : ℝ)⁻¹ * ∑ p : Λ × Fin M, ∑ q : Λ × Fin M, chi Q p.1 * chi Q q.1 * ‖G p q‖ ^ 2 := by
  have h1 : ∀ x y : Λ, twoRes G Gᴴ x y =
      (((M : ℝ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, ‖G (x, a) (y, b)‖ ^ 2 : ℝ) : ℂ) := by
    intro x y
    unfold twoRes
    push_cast
    refine congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj']
  have h2 : ∀ x : Λ, (indicator Q : Λ → ℂ) x = ((chi Q x : ℝ) : ℂ) := by
    intro x
    unfold indicator chi
    split_ifs <;> simp
  have h3 : M8.boxdataMass Q G =
      ∑ x : Λ, ∑ y : Λ, chi Q x * (((M : ℝ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, ‖G (x, a) (y, b)‖ ^ 2) * chi Q y) := by
    unfold M8.boxdataMass QD.M3.boxMass
    simp only [dotProduct, Matrix.mulVec, h1, h2, Finset.mul_sum]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h3, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- `Tr (P (Im G) P)² ≤ M b`. -/
lemma trace_sq_compress_le (hM : 0 < M) (Q : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ((orbProjSet M Q * matImPart G * orbProjSet M Q) *
        (orbProjSet M Q * matImPart G * orbProjSet M Q)).trace.re ≤ M * M8.boxdataMass Q G := by
  set Y := orbProjSet M Q * matImPart G * orbProjSet M Q with hY
  have hchi : ∀ x : Λ, 0 ≤ chi Q x ∧ chi Q x * chi Q x = chi Q x := by
    intro x
    unfold chi
    split_ifs <;> norm_num
  have hH : Y.IsHermitian := by
    have h := Matrix.isHermitian_conjTranspose_mul_mul (orbProjSet M Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
      (QD.Lib.ImaginaryTools.isHermitian_matImPart G)
    rwa [QD.Lib.orbProjSet_conjTranspose] at h
  have h1 : (Y * Y).trace.re = ∑ p, ∑ q, ‖Y p q‖ ^ 2 := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← hH.apply q p, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h2 : ∀ p q, ‖Y p q‖ ^ 2 ≤
      chi Q p.1 * chi Q q.1 * ((‖G p q‖ ^ 2 + ‖G q p‖ ^ 2) / 2) := by
    intro p q
    have h3 : ‖matImPart G p q‖ ≤ (‖G p q‖ + ‖G q p‖) / 2 := by
      have e : matImPart G p q = (2 * Complex.I)⁻¹ * (G p q - (starRingEnd ℂ) (G q p)) := rfl
      rw [e, norm_mul, norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_two, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ zero_le_two
      exact (norm_sub_le _ _).trans_eq (by rw [Complex.norm_conj])
    have h4 : ‖matImPart G p q‖ ^ 2 ≤ (‖G p q‖ ^ 2 + ‖G q p‖ ^ 2) / 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
      have := sq_nonneg (‖G p q‖ - ‖G q p‖)
      linarith
    have e : ‖Y p q‖ ^ 2 = chi Q p.1 * chi Q q.1 * ‖matImPart G p q‖ ^ 2 := by
      rw [hY, orbProj_conj_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hchi _).1, Real.norm_of_nonneg (hchi _).1]
      linear_combination (‖matImPart G p q‖ ^ 2 * chi Q q.1 ^ 2) * (hchi p.1).2 +
        (‖matImPart G p q‖ ^ 2 * chi Q p.1) * (hchi q.1).2
    rw [e]
    exact mul_le_mul_of_nonneg_left h4 (mul_nonneg (hchi _).1 (hchi _).1)
  have hM' : (M : ℝ) ≠ 0 := by positivity
  rw [h1, boxdataMass_eq, mul_inv_cancel_left₀ hM']
  refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => h2 p q).trans_eq ?_
  have hsw : ∑ p : Λ × Fin M, ∑ q : Λ × Fin M, chi Q p.1 * chi Q q.1 * ‖G q p‖ ^ 2 =
      ∑ p : Λ × Fin M, ∑ q : Λ × Fin M, chi Q p.1 * chi Q q.1 * ‖G p q‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have e : ∀ p q : Λ × Fin M, chi Q p.1 * chi Q q.1 * ((‖G p q‖ ^ 2 + ‖G q p‖ ^ 2) / 2) =
      (chi Q p.1 * chi Q q.1 * ‖G p q‖ ^ 2 + chi Q p.1 * chi Q q.1 * ‖G q p‖ ^ 2) / 2 := fun p q => by ring
  simp_rw [e, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [hsw, add_self_div_two]

/-- The arithmetic of the trace bounds: the trace field `g` near `g₀`, which is near `m` in root mean square. -/
lemma trace_field_bounds (T : Finset Λ) (g g₀ : Λ → ℂ) (m : ℂ) {κ d N : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hN : (T.card : ℝ) = N) (hm : ‖m‖ ≤ 1) (hmκ : κ ≤ m.im)
    (hrms : ∑ x ∈ T, ‖g₀ x - m‖ ^ 2 ≤ (κ / 4) ^ 2 * N) (hd : ∀ x, ‖g x - g₀ x‖ ≤ d) (hd4 : d ≤ κ / 4)
    (hg : ∀ x, 0 ≤ (g x).im) :
    κ / 2 * N ≤ ∑ x ∈ T, (g x).im ∧ ∑ x ∈ T, (g x).im ^ 2 ≤ 10 * N := by
  have hN0 : 0 ≤ N := hN ▸ Nat.cast_nonneg _
  constructor
  · have h1 : ∀ x ∈ T, 3 * κ / 4 - (2 / κ * ‖g₀ x - m‖ ^ 2 + κ / 8) ≤ (g x).im := by
      intro x _
      have h2 : m.im - (g x).im ≤ ‖g₀ x - m‖ + d := by
        have h3 : (m - g x).im ≤ ‖m - g x‖ := Complex.im_le_norm _
        have h4 : ‖m - g x‖ ≤ ‖g₀ x - m‖ + d := by
          have e : m - g x = -(g₀ x - m) - (g x - g₀ x) := by ring
          rw [e]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_neg]
          exact add_le_add le_rfl (hd x)
        rw [Complex.sub_im] at h3
        exact h3.trans h4
      have h5 : ‖g₀ x - m‖ ≤ 2 / κ * ‖g₀ x - m‖ ^ 2 + κ / 8 := by
        set t := ‖g₀ x - m‖
        have e : 2 / κ * t ^ 2 + κ / 8 - t = 2 / κ * (t - κ / 4) ^ 2 := by
          field_simp
          ring
        have : 0 ≤ 2 / κ * (t - κ / 4) ^ 2 := by positivity
        linarith
      linarith
    refine le_trans ?_ (Finset.sum_le_sum h1)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, ← Finset.mul_sum,
      nsmul_eq_mul, nsmul_eq_mul, hN]
    have h6 := mul_le_mul_of_nonneg_left hrms (show 0 ≤ 2 / κ by positivity)
    have e : 2 / κ * ((κ / 4) ^ 2 * N) = κ / 8 * N := by
      field_simp
      ring
    rw [e] at h6
    linarith
  · have h1 : ∀ x ∈ T, (g x).im ^ 2 ≤ 8 + 2 * ‖g₀ x - m‖ ^ 2 := by
      intro x _
      have h2 : (g x).im ≤ 2 + ‖g₀ x - m‖ := by
        have h3 : ‖g x‖ ≤ ‖m‖ + ‖g₀ x - m‖ + d := by
          have e : g x = m + (g₀ x - m) + (g x - g₀ x) := by ring
          conv_lhs => rw [e]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (hd x))
        have h4 := (Complex.im_le_norm (g x)).trans h3
        linarith
      refine (pow_le_pow_left₀ (hg x) h2 2).trans ?_
      have := sq_nonneg (‖g₀ x - m‖ - 2)
      linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, nsmul_eq_mul, hN]
    have h5 : (κ / 4) ^ 2 * N ≤ N := by
      refine mul_le_of_le_one_left hN0 ?_
      exact pow_le_one₀ (by linarith) (by linarith)
    linarith

/-- **The matrix of (13.3)** from the comparison at `s_fin` (proof of Proposition 13.2). -/
lemma box_final (hclip : QD.M5Clipping.Stmt) (hM : 0 < M) {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y)
    (hrow : ∀ x, ∑ y, S x y = 1) {H H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian)
    (hH' : H'.IsHermitian) {s E K ℓ ℓin : ℝ} (hs : 1 / 2 ≤ s) (hs1 : s < 1) (hsℓ : 1 - s = ℓ ^ (-2 : ℝ))
    {z : ℂ} (hz : z = ((√s * E : ℝ) : ℂ) + Complex.I * ((1 - s : ℝ) : ℂ)) {g : Λ → ℂ}
    (hg : IsUpperSolution H' S s z g) (hK : 0 ≤ K) (hgK : ∀ x, ‖g x‖ ≤ K) (hℓin : 1 ≤ ℓin)
    (hKℓ : 2 * (K + 3) ^ 3 ≤ ℓin) {Λobs : Finset (Fin 3 → ℤ)} {n : ℕ}
    (hcard : (Finset.univ.filter fun x : Λ => x.1 ∈ Λobs).card = n ^ 3) {m : ℂ} {κ d r : ℝ} {g₀ : Λ → ℂ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hm : ‖m‖ ≤ 1) (hmκ : κ ≤ m.im)
    (hrms : ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Λobs), ‖g₀ x - m‖ ^ 2 ≤ (κ / 4) ^ 2 * (n : ℝ) ^ 3)
    (hd : ∀ x, ‖g x - g₀ x‖ ≤ d) (hd4 : d ≤ κ / 4)
    (hmass : M8.boxdataMass Λobs (shiftedResolvent H' S s z g) ≤ ℓin ^ (10 : ℕ) * (n : ℝ) ^ 5)
    (hr : ((H - H').rank : ℝ) ≤ r) (hsmall : 2 * r * ℓin ^ (10 : ℕ) ≤ (κ / 4) ^ 2 * M * n) :
    ∃ Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      M8.BoxBounds (κ / 4) 10 E ℓ ℓin n Λobs (((√s)⁻¹ : ℝ) • H) Y ∧
      ∀ D : ℝ, (∀ x : Λ, x.1 ∈ Λobs → ‖block (shiftedResolvent H' S s z g) x x‖ ≤ D) →
        M8.BoxDiagBound D Λobs Y := by
  have hℓin0 : 0 ≤ ℓin := zero_le_one.trans hℓin
  obtain ⟨Υ, hΥH, hΥr, hG1, hcmp⟩ := im_le_of_shift hS hrow hH hH' hs hs1 hz hg hK hgK hKℓ
  set G := shiftedResolvent H' S s z g with hG
  set G1 := matResolvent (((√s)⁻¹ : ℝ) • H) ((E : ℂ) + Complex.I * ((1 - s : ℝ) : ℂ)) with hG1e
  set P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbProjSet M Λobs with hP
  have hPH : Pᴴ = P := QD.Lib.orbProjSet_conjTranspose Λobs
  have hPP : P * P = P := QD.Lib.OrbProfileTools.orbProjSet_mul_self Λobs
  have hGim : (matImPart G).PosSemidef := by
    have hw := ward_orbDiag hH' (fun x => z + ((1 - s : ℝ) : ℂ) * (cplx S *ᵥ g) x)
    have e : H' - orbDiag (fun x => z + ((1 - s : ℝ) : ℂ) * (cplx S *ᵥ g) x) =
        (shiftedArg H' S s z g : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
      have e1 : (orbDiag (fun x => z + ((1 - s : ℝ) : ℂ) * (cplx S *ᵥ g) x) :
          Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = z • 1 + ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ g) := by
        ext p q
        rcases eq_or_ne p q with rfl | h
        · simp [orbDiag]
        · simp [orbDiag, h]
      rw [e1, shiftedArg, sub_sub]
    rw [e] at hw
    have h1 := hw hg.2.1.1
    rw [hG, shiftedResolvent, h1]
    refine Matrix.PosSemidef.conjTranspose_mul_mul_same ?_ _
    refine Matrix.posSemidef_diagonal_iff.2 fun p => Complex.zero_le_real.2 ?_
    have h2 : ((cplx S *ᵥ g) p.1).im = ∑ y, S p.1 y * (g y).im := by
      simp [cplx, Matrix.mulVec, dotProduct, Complex.im_sum]
    rw [Complex.add_im, Complex.im_ofReal_mul, h2]
    have h3 : z.im = 1 - s := by rw [hz]; simp
    rw [h3]
    exact add_nonneg (by linarith) (mul_nonneg (by linarith)
      (Finset.sum_nonneg fun y _ => mul_nonneg (hS _ _) (hg.2.2 y)))
  set Y0 := P * matImPart G * P with hY0
  set Φ := (ℓin : ℂ) • (P * matImPart G1 * P) with hΦ
  set Υ' := P * Υ * P with hΥ'
  have hconj : ∀ {A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}, A.PosSemidef → (P * A * P).PosSemidef := by
    intro A hA
    have := hA.conjTranspose_mul_mul_same P
    rwa [hPH] at this
  have hY0P : Y0.PosSemidef := hconj hGim
  have hΦP : Φ.PosSemidef := (hconj hG1).smul (Complex.zero_le_real.2 hℓin0)
  have hΥ'H : Υ'.IsHermitian := by
    have := Matrix.isHermitian_conjTranspose_mul_mul P hΥH
    rwa [hPH] at this
  have hsum : (Φ + Υ' - Y0).PosSemidef := by
    have e : Φ + Υ' - Y0 = P * ((ℓin : ℂ) • matImPart G1 + Υ - matImPart G) * P := by
      rw [hΦ, hΥ', hY0, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul]
    rw [e]
    exact hconj hcmp
  have hrank : Υ'.rank ≤ 2 * (H - H').rank :=
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans hΥr
  obtain ⟨Y, hY, hΦY, hYY, -, htr⟩ := hclip (Λ × Fin M) Φ Y0 Υ' (2 * (H - H').rank) hΦP.isHermitian
    hY0P.isHermitian hΥ'H hΦP hY0P hsum hrank
  have hPΦ : P * Φ * P = Φ := by
    rw [hΦ, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [← Matrix.mul_assoc, hPP]
    rw [Matrix.mul_assoc (P * matImPart G1), hPP]
  have hPY : P * Y * P = Y := proj_of_le hPH hPP hY hΦY hPΦ
  -- the traces of `Y₀`
  set T : Finset Λ := Finset.univ.filter fun x : Λ => x.1 ∈ Λobs with hT
  have hN : (T.card : ℝ) = (n : ℝ) ^ 3 := by rw [hcard]; push_cast; ring
  have hgim : ∀ x, 0 ≤ (g x).im := hg.2.2
  obtain ⟨hlow, hsq⟩ := trace_field_bounds T g g₀ m hκ hκ1 hN hm hmκ hrms hd hd4 hgim
  have htrg : ∀ x, g x = siteTrace G x := hg.2.1.2
  have hY0diag : ∀ x : Λ, (block Y0 x x).trace.re = chi Λobs x * (M * (g x).im) := by
    intro x
    have e : ∀ a : Fin M, (Y0 (x, a) (x, a)).re = chi Λobs x * (matImPart G (x, a) (x, a)).re := by
      intro a
      rw [hY0, hP, orbProj_conj_apply, mul_comm (((chi Λobs x : ℝ) : ℂ) * _), ← mul_assoc, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul]
      congr 1
      unfold chi
      split_ifs <;> norm_num
    rw [Matrix.trace, Complex.re_sum]
    change ∑ a : Fin M, (Y0 (x, a) (x, a)).re = _
    rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.mul_sum, sum_diag_eq hM, htrg x]
  have htrace : ∀ A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, A.trace.re = ∑ x : Λ, (block A x x).trace.re := by
    intro A
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, block]
    rw [Fintype.sum_prod_type]
  have htrY0 : Y0.trace.re = M * ∑ x ∈ T, (g x).im := by
    rw [htrace, Finset.sum_congr rfl fun x _ => hY0diag x, sum_chi, Finset.mul_sum]
  have hsqY0 : (Y0 * Y0).trace.re ≤ M * (ℓin ^ (10 : ℕ) * (n : ℝ) ^ 5) :=
    (trace_sq_compress_le hM Λobs G).trans (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _))
  have hr0 : 0 ≤ r := (Nat.cast_nonneg _).trans hr
  have hMr : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hdiff : (Y0 - Y).trace.re ≤ κ / 4 * M * (n : ℝ) ^ 3 := by
    refine htr.trans ?_
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    have h0 : 0 ≤ (Y0 * Y0).trace.re := by
      have := trace_mul_nonneg hY0P hY0P
      exact this
    have h1 : ((2 * (H - H').rank : ℕ) : ℝ) ≤ 2 * r := by
      push_cast
      linarith
    refine (mul_le_mul h1 hsqY0 h0 (by positivity)).trans ?_
    have h2 := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ (M : ℝ) * (n : ℝ) ^ 5 by positivity)
    refine le_trans (le_of_eq (by ring)) (h2.trans_eq (by ring))
  refine ⟨Y, ⟨hPY, hY, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← hsℓ]
    exact hΦY
  · rw [Matrix.trace_sub, Complex.sub_re, htrY0] at hdiff
    have h1 := mul_le_mul_of_nonneg_left hlow hMr
    have e : (M : ℝ) * (κ / 2 * (n : ℝ) ^ 3) = 2 * (κ / 4 * M * (n : ℝ) ^ 3) := by ring
    rw [e] at h1
    linarith
  · have h1 : ∀ x ∈ T, ((block Y x x).trace.re) ^ 2 ≤ (M : ℝ) ^ 2 * (g x).im ^ 2 := by
      intro x hx
      have hx' : x.1 ∈ Λobs := (Finset.mem_filter.1 hx).2
      have h2 : 0 ≤ (block Y x x).trace.re :=
        (Complex.nonneg_iff.1 (hY.submatrix fun a => (x, a)).trace_nonneg).1
      have h3 : 0 ≤ (block (Y0 - Y) x x).trace.re :=
        (Complex.nonneg_iff.1 (hYY.submatrix fun a => (x, a)).trace_nonneg).1
      have h4 : block (Y0 - Y) x x = block Y0 x x - block Y x x := rfl
      rw [h4, Matrix.trace_sub, Complex.sub_re, hY0diag x] at h3
      have h5 : chi Λobs x = 1 := ite_eq_left hx'
      rw [h5, one_mul] at h3
      rw [← mul_pow]
      exact pow_le_pow_left₀ h2 (by linarith) 2
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hsq (sq_nonneg (M : ℝ))).trans_eq ?_
    ring
  · refine (trace_sq_mono hY hY0P hYY).trans (hsqY0.trans ?_)
    have h1 : ℓin ^ (10 : ℕ) ≤ ℓin ^ (100 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hℓin (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (M : ℝ) * (n : ℝ) ^ 5 by positivity)
    exact le_trans (le_of_eq (by ring)) (h2.trans_eq (by ring))
  · intro D hD x hx
    have h1 : (block Y x x).PosSemidef := hY.submatrix fun a => (x, a)
    have h2 : (block Y0 x x - block Y x x).PosSemidef := hYY.submatrix fun a => (x, a)
    have h3 : block Y0 x x = matImPart (block G x x) := by
      ext a b
      have h5 : chi Λobs x = 1 := ite_eq_left hx
      change Y0 (x, a) (x, b) = _
      rw [hY0, hP, orbProj_conj_apply]
      simp only [h5, Complex.ofReal_one, one_mul, mul_one]
      rfl
    change ‖block Y x x‖ ≤ D
    refine (norm_le_of_psd_le h1 h2).trans ?_
    rw [h3]
    exact (QD.Lib.MatImPart.norm_matImPart_le _).trans (hD x hx)

end QD.Box
