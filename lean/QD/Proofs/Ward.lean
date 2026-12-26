module

public import QD.Statements.M4.Ward
public import QD.Statements.M3.M3HdruleClaim
public import QD.Statements.M4.M4BasicconsClaim
public import QD.Lib.Walk
public import QD.Lib.WardIdentity
public import QD.Lib.FourthTools
public import QD.Lib.HeightLength

/-!
# Lemma 8.12: Ward bounds at order zero

Proof.
-/

public section

open scoped Matrix ComplexOrder

namespace QD.Ward

open QD.M3 QD.M4 QD.Lib.HeightLength

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The Ward identity -/

private lemma quad_block (K : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (d : Λ → ℝ) (x₀ : Λ) (ψ : Fin M → ℂ) :
    (star ψ ⬝ᵥ (block (Kᴴ * orbDiag (fun x => ((d x : ℝ) : ℂ)) * K) x₀ x₀ *ᵥ ψ)).re =
      ∑ x, d x * columnWeight K x₀ ψ x := by
  have hentry : ∀ a b, block (Kᴴ * orbDiag (fun x => ((d x : ℝ) : ℂ)) * K) x₀ x₀ a b =
      ∑ x, ∑ c, star (K (x, c) (x₀, a)) * (d x : ℂ) * K (x, c) (x₀, b) := by
    intro a b
    simp only [block, orbDiag, Matrix.mul_apply (N := K), Matrix.mul_diagonal, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
  have hkey : star ψ ⬝ᵥ (block (Kᴴ * orbDiag (fun x => ((d x : ℝ) : ℂ)) * K) x₀ x₀ *ᵥ ψ) =
      ∑ x, (d x : ℂ) * ∑ c, star ((block K x x₀ *ᵥ ψ) c) * (block K x x₀ *ᵥ ψ) c := by
    have hR : ∀ x, (d x : ℂ) * ∑ c, star ((block K x x₀ *ᵥ ψ) c) * (block K x x₀ *ᵥ ψ) c =
        ∑ a, ∑ b, ∑ c, star (ψ a) * (star (K (x, c) (x₀, a)) * (d x : ℂ) * K (x, c) (x₀, b) * ψ b) := by
      intro x
      simp only [Matrix.mulVec, dotProduct, block, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
    simp only [hR]
    simp only [dotProduct, Matrix.mulVec, hentry, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [Finset.sum_comm]
  rw [hkey, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.re_ofReal_mul, columnWeight, euclidNormSq, Complex.re_sum]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private lemma re_quad_matImPart (B : Matrix (Fin M) (Fin M) ℂ) (ψ : Fin M → ℂ) :
    (star ψ ⬝ᵥ (matImPart B *ᵥ ψ)).re = (star ψ ⬝ᵥ (B *ᵥ ψ)).im := by
  have h : star ψ ⬝ᵥ (Bᴴ *ᵥ ψ) = star (star ψ ⬝ᵥ (B *ᵥ ψ)) := by
    rw [Matrix.star_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [matImPart, Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec, dotProduct_sub, h, Complex.star_def,
    Complex.sub_conj, smul_eq_mul]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have e : ((2 * (star ψ ⬝ᵥ (B *ᵥ ψ)).im : ℝ) : ℂ) * Complex.I =
      (2 * Complex.I) * ((star ψ ⬝ᵥ (B *ᵥ ψ)).im : ℂ) := by
    push_cast
    ring
  rw [e, inv_mul_cancel_left₀ hI, Complex.ofReal_re]

private lemma norm_quad_le (B : Matrix (Fin M) (Fin M) ℂ) (ψ : Fin M → ℂ) (hψ : IsUnitVec ψ) :
    ‖star ψ ⬝ᵥ (B *ᵥ ψ)‖ ≤ matOpNorm B := by
  set v : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 ψ with hv
  have hn : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have : ∑ i, ‖v i‖ ^ 2 = 1 := hψ
    rw [this, Real.sqrt_one]
  have h : star ψ ⬝ᵥ (B *ᵥ ψ) = inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) B v) := by
    rw [hv, Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [h]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hn, one_mul]
  refine ((Matrix.toEuclideanCLM (𝕜 := ℂ) B).le_opNorm v).trans ?_
  rw [hn, mul_one, matOpNorm]

/-! ### Displaced columns -/

private lemma columnWeight_displace (γ : ℕ → ℝ) (i : Fin 3) (q : ℕ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (x₀ : Λ) (ψ : Fin M → ℂ) (x : Λ) :
    columnWeight (orbDisplaceNorm γ (Pi.single i q) G) x₀ ψ x =
      (((x.1 i - x₀.1 i : ℤ) : ℝ) ^ q / γ q) ^ 2 * columnWeight G x₀ ψ x := by
  have habs : multiIndexAbs (Pi.single i q) = q := by
    simp [multiIndexAbs, Finset.sum_pi_single']
  have hmono : displacementMonomial (Pi.single i q) (x.1 - x₀.1) = (x.1 i - x₀.1 i) ^ q := by
    rw [displacementMonomial, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hv : block (orbDisplaceNorm γ (Pi.single i q) G) x x₀ *ᵥ ψ =
      ((((x.1 i - x₀.1 i : ℤ) : ℝ) ^ q / γ q : ℝ) : ℂ) • (block G x x₀ *ᵥ ψ) := by
    rw [← Matrix.smul_mulVec]
    congr 1
    ext a b
    simp only [block, orbDisplaceNorm, orbDisplace, Matrix.smul_apply, smul_eq_mul, habs, hmono]
    push_cast
    ring
  simp only [columnWeight, hv, euclidNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- At a site far from `x₀` in the coordinate `i`, the column weight is controlled by the displaced one. -/
private lemma far_le {hd a p d : ℝ} {q : ℕ} (hhd : 0 < hd) (ha : 1 ≤ a) (hq : 1 ≤ q) (hp : 0 ≤ p)
    (h : a * hd ≤ |d|) : a ^ 2 * p ≤ (d ^ q / hd ^ q) ^ 2 * p := by
  refine mul_le_mul_of_nonneg_right ?_ hp
  have h1 : a ≤ |d / hd| := by
    rw [abs_div, abs_of_pos hhd, le_div_iff₀ hhd]
    exact h
  have h2 : a ≤ |d / hd| ^ q := h1.trans (le_self_pow₀ (ha.trans h1) (by omega))
  rw [← div_pow, ← sq_abs ((d / hd) ^ q), abs_pow]
  exact pow_le_pow_left₀ (by linarith) h2 2

private lemma exists_coord {x y : Fin 3 → ℤ} {r : ℝ} {N : ℕ} (hN : r ≤ N) (h : ¬ supDist x y ≤ N) :
    ∃ i : Fin 3, r ≤ |((x i - y i : ℤ) : ℝ)| := by
  rw [not_le, supDist, Finset.lt_sup_iff] at h
  obtain ⟨i, _, hi⟩ := h
  refine ⟨i, hN.trans ?_⟩
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast hi.le

/-! ### Boxes around a site -/

private lemma exists_box {n : ℕ} (hΛ : IsCubeOfSide Λ n) (x₀ : Λ) (N : ℕ) {J : ℝ} (hJ : J ≤ 2 * (N : ℝ) + 1) :
    ∃ Q ⊆ Λ, IsBoxWithSidesAtLeast (min (n : ℝ) J) Q ∧ 0 < Q.card ∧ Q.card ≤ (2 * N + 1) ^ 3 ∧
      ∀ x : Λ, supDist x.1 x₀.1 ≤ N → x.1 ∈ Q := by
  obtain ⟨a, ha⟩ := hΛ
  have haQ : Λ = box (fun i => a i + 1) (fun i => a i + n) := ha
  have hmem : ∀ x : Λ, x.1 ∈ box (fun i => a i + 1) (fun i => a i + n) := fun x =>
    (Finset.ext_iff.1 haQ x.1).1 x.2
  have hx₀ := hmem x₀
  rw [box, Finset.mem_Icc] at hx₀
  have hn : 1 ≤ n := by
    have h1 := hx₀.1 0
    have h2 := hx₀.2 0
    simp only at h1 h2
    omega
  set m : ℕ := min n (2 * N + 1) with hm
  set lo : Fin 3 → ℤ := fun i => max (a i + 1) (min (x₀.1 i - N) (a i + n - m + 1)) with hlo
  set hi : Fin 3 → ℤ := fun i => lo i + m - 1 with hhi
  have hlohi : lo ≤ hi := fun i => by
    simp only [hhi]
    omega
  have hside : ∀ i, boxSide lo hi i = (m : ℤ) := fun i => by
    simp only [boxSide, hhi]
    ring
  have hcard : (box lo hi).card = m ^ 3 := by
    rw [box, Pi.card_Icc]
    have : ∀ i, (Finset.Icc (lo i) (hi i)).card = m := fun i => by
      rw [Int.card_Icc]
      simp only [hhi]
      omega
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨box lo hi, ?_, ⟨lo, hi, hlohi, rfl, fun i => ?_⟩, ?_, ?_, ?_⟩
  · refine Finset.Subset.trans ?_ (le_of_eq haQ.symm)
    refine Finset.Icc_subset_Icc (fun i => le_max_left _ _) fun i => ?_
    simp only [hhi, hlo]
    omega
  · rw [hside]
    push_cast [hm]
    exact min_le_min le_rfl hJ
  · rw [hcard]
    exact pow_pos (by omega) 3
  · rw [hcard]
    exact Nat.pow_le_pow_left (by omega) 3
  · intro x hx
    have hxm := hmem x
    rw [box, Finset.mem_Icc] at hxm
    have hd : ∀ i, (x.1 i - x₀.1 i).natAbs ≤ N := fun i =>
      (Finset.le_sup (f := fun i => (x.1 i - x₀.1 i).natAbs) (Finset.mem_univ i)).trans hx
    rw [box, Finset.mem_Icc]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h1 := hxm.1 i
      have h3 := hd i
      simp only [hlo] at h1 ⊢
      omega
    · have h1 := hxm.1 i
      have h2 := hxm.2 i
      have h3 := hd i
      simp only [hhi, hlo] at h1 h2 ⊢
      omega

private lemma sum_box_le {Q : Finset (Fin 3 → ℤ)} (f : Λ → ℝ) {C : ℝ} (hQ : 0 < Q.card) (h : boxMean Q f ≤ C) :
    ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), f x ≤ C * Q.card := by
  rwa [boxMean, div_le_iff₀ (by exact_mod_cast hQ)] at h

/-- The sites of small weight in a box carry little of the column: Chebyshev and Cauchy-Schwarz. -/
private lemma low_sum_le (W p : Λ → ℝ) (hW : ∀ x, 0 < W x) {Q : Finset (Fin 3 → ℤ)} (hQ : 0 < Q.card) {Cw t F B : ℝ}
    (hmean : boxMean Q (fun x => (W x)⁻¹ ^ 1000) ≤ Cw) (ht : 0 < t) (hF : ∑ x, p x ^ 2 ≤ F) (hB : 0 ≤ B)
    (hBB : t ^ 1000 * Cw * Q.card * F ≤ B ^ 2) :
    ∑ x, (if x.1 ∈ Q ∧ W x < t then p x else 0) ≤ B := by
  rw [← Finset.sum_filter]
  set T := Finset.univ.filter (fun x : Λ => x.1 ∈ Q ∧ W x < t) with hT
  have hcount : (T.card : ℝ) ≤ t ^ 1000 * (Cw * Q.card) := by
    have h1 : (T.card : ℝ) * t⁻¹ ^ 1000 ≤ ∑ x ∈ T, (W x)⁻¹ ^ 1000 := by
      rw [← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun x hx => ?_
      have hx' := (Finset.mem_filter.1 hx).2.2
      exact pow_le_pow_left₀ (inv_nonneg.2 ht.le) (inv_anti₀ (hW x) hx'.le) _
    have h2 : ∑ x ∈ T, (W x)⁻¹ ^ 1000 ≤ Cw * Q.card := by
      refine le_trans ?_ (sum_box_le _ hQ hmean)
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ =>
        pow_nonneg (inv_nonneg.2 (hW x).le) _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2.1⟩
    have h3 := h1.trans h2
    rwa [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos ht _), mul_comm (Cw * _)] at h3
  have hCS : (∑ x ∈ T, p x) ^ 2 ≤ (T.card : ℝ) * ∑ x ∈ T, p x ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) p
  have hsub : ∑ x ∈ T, p x ^ 2 ≤ F :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans hF
  have h4 : (∑ x ∈ T, p x) ^ 2 ≤ B ^ 2 := by
    refine hCS.trans (le_trans ?_ hBB)
    have h5 := mul_le_mul hcount hsub (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (le_trans (Nat.cast_nonneg _) hcount)
    refine h5.trans_eq ?_
    ring
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 hB)

/-! ### The sharp weighted bound in the case (c) -/

private lemma weighted_c {n : ℕ} (hΛ : IsCubeOfSide Λ n) (x₀ : Λ) (W p : Λ → ℝ) (pk : Fin 3 → Λ → ℝ)
    {Cd h J U Cw cw : ℝ} {q : ℕ} (hW : ∀ x, 0 ≤ W x) (hp : ∀ x, 0 ≤ p x) (hpk : ∀ i x, 0 ≤ pk i x)
    (hdisp : ∀ i x, pk i x = ((((x.1 i - x₀.1 i : ℤ) : ℝ)) ^ q / (h * Cd) ^ q) ^ 2 * p x) (hq : 1 ≤ q)
    (hCd : 100 ≤ Cd) (hJ : 2 ≤ J) (hh : J ≤ h) (hU : 0 ≤ U) (hCw : 1 ≤ Cw) (hcw0 : 0 < cw)
    (hcw : cw * Cd ^ 4 ≤ 1)
    (hemp : ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (min (n : ℝ) J) Q → 0 < Q.card →
      boxMean Q (fun x => max (W x - Cw) 0 ^ 2) ≤ cw ^ 2)
    (hsum : ∑ x, p x ≤ 11 / 5 * h ^ 2 * U) (hfour : ∑ x, p x ^ 2 ≤ h * Cd * U ^ 2)
    (hcol : ∀ i, ∑ x, W x * pk i x ≤ h ^ 2 * U) :
    ∑ x, W x * p x ≤ 4 * (1 + Cw) * h ^ 2 * U := by
  have hh0 : 0 < h := by linarith
  have hCd0 : 0 < Cd := by linarith
  set r : ℝ := Cd * (h * Cd) with hr
  set N : ℕ := ⌈r⌉₊ with hN
  have hrN : r ≤ N := Nat.le_ceil r
  have hr0 : 0 ≤ r := by positivity
  have hrh : h * 10000 ≤ r := by
    have : (10000 : ℝ) ≤ Cd * Cd := by nlinarith only [hCd]
    calc h * 10000 ≤ h * (Cd * Cd) := mul_le_mul_of_nonneg_left this hh0.le
      _ = r := by rw [hr]; ring
  obtain ⟨Q, hQΛ, hQbox, hQ0, hQcard, hQmem⟩ := exists_box hΛ x₀ N (J := J) (by linarith)
  have hN3 : 2 * (N : ℝ) + 1 ≤ 3 * r := by
    have := Nat.ceil_lt_add_one hr0
    rw [← hN] at this
    linarith
  have hQr : (Q.card : ℝ) ≤ 27 * r ^ 3 := by
    have h1 : (Q.card : ℝ) ≤ (2 * (N : ℝ) + 1) ^ 3 := by exact_mod_cast hQcard
    refine h1.trans ((pow_le_pow_left₀ (by positivity) hN3 3).trans_eq ?_)
    ring
  have hsplit : ∀ x, W x * p x ≤ Cw * p x + (if x.1 ∈ Q then max (W x - Cw) 0 * p x else 0) +
      (Cd ^ 2)⁻¹ * ∑ i, W x * pk i x := by
    intro x
    have h3 : 0 ≤ (Cd ^ 2)⁻¹ * ∑ i, W x * pk i x :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_nonneg (hW x) (hpk i x))
    by_cases hx : x.1 ∈ Q
    · rw [ite_eq_left hx]
      have : W x ≤ Cw + max (W x - Cw) 0 := by
        have := le_max_left (W x - Cw) 0
        linarith
      have := mul_le_mul_of_nonneg_right this (hp x)
      rw [add_mul] at this
      linarith
    · rw [ite_eq_right hx, add_zero]
      obtain ⟨i, hi⟩ := exists_coord hrN fun hc => hx (hQmem x hc)
      have h1 : Cd ^ 2 * p x ≤ pk i x := by
        rw [hdisp]
        exact far_le (mul_pos hh0 hCd0) (by linarith) hq (hp x) hi
      have h2 : W x * p x ≤ (Cd ^ 2)⁻¹ * ∑ i, W x * pk i x := by
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc W x * p x * Cd ^ 2 = W x * (Cd ^ 2 * p x) := by ring
          _ ≤ W x * pk i x := mul_le_mul_of_nonneg_left h1 (hW x)
          _ ≤ ∑ i, W x * pk i x := Finset.single_le_sum (f := fun i => W x * pk i x)
              (fun i _ => mul_nonneg (hW x) (hpk i x)) (Finset.mem_univ i)
      have := mul_nonneg (le_trans zero_le_one hCw) (hp x)
      linarith
  have hfar : (Cd ^ 2)⁻¹ * ∑ x, ∑ i, W x * pk i x ≤ h ^ 2 * U := by
    rw [Finset.sum_comm, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    refine (Finset.sum_le_sum fun i _ => hcol i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (h ^ 2 * U)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    push_cast
    nlinarith only [hCd]
  have hex : ∑ x, (if x.1 ∈ Q then max (W x - Cw) 0 * p x else 0) ≤ h ^ 2 * U := by
    rw [← Finset.sum_filter]
    set T := Finset.univ.filter (fun x : Λ => x.1 ∈ Q) with hT
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq T (fun x => max (W x - Cw) 0) p
    have h1 : ∑ x ∈ T, max (W x - Cw) 0 ^ 2 ≤ cw ^ 2 * (27 * r ^ 3) :=
      (sum_box_le _ hQ0 (hemp Q hQΛ hQbox hQ0)).trans (mul_le_mul_of_nonneg_left hQr (sq_nonneg _))
    have h2 : ∑ x ∈ T, p x ^ 2 ≤ h * Cd * U ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans hfour
    have h3 := mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have h4 : cw ^ 2 * (27 * r ^ 3) * (h * Cd * U ^ 2) = (cw * Cd ^ 4) ^ 2 * (27 / Cd) * (h ^ 2 * U) ^ 2 := by
      rw [hr]
      field_simp
    have h5 : (cw * Cd ^ 4) ^ 2 * (27 / Cd) ≤ 1 := by
      have h6 : (cw * Cd ^ 4) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hcw
      have h7 : 27 / Cd ≤ 1 := by
        rw [div_le_one hCd0]
        linarith
      exact (mul_le_mul h6 h7 (by positivity) zero_le_one).trans_eq (one_mul 1)
    have h8 : (∑ x ∈ T, max (W x - Cw) 0 * p x) ^ 2 ≤ (h ^ 2 * U) ^ 2 := by
      refine hCS.trans (h3.trans ?_)
      rw [h4]
      exact mul_le_of_le_one_left (sq_nonneg _) h5
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h8 (by positivity))
  have htot := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hsplit x
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at htot
  have hfirst := mul_le_mul_of_nonneg_left hsum (le_trans zero_le_one hCw)
  have hnn : 0 ≤ h ^ 2 * U := by positivity
  have hnn' : 0 ≤ Cw * (h ^ 2 * U) := mul_nonneg (by linarith) hnn
  linarith

/-! ### The unweighted bound: dyadic shells -/

private lemma sum_half_pow_le (K : ℕ) : ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
  have h : ∀ K : ℕ, ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2) ^ K := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have := pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) K
  linarith

private lemma unweighted {n : ℕ} (hΛ : IsCubeOfSide Λ n) (x₀ : Λ) (W p : Λ → ℝ) (pk : Fin 3 → Λ → ℝ)
    {h J U Cw σ : ℝ} {q : ℕ} (hW : ∀ x, 0 < W x) (hp : ∀ x, 0 ≤ p x) (hpk : ∀ i x, 0 ≤ pk i x)
    (hdisp : ∀ i x, pk i x = ((((x.1 i - x₀.1 i : ℤ) : ℝ)) ^ q / (h * σ ^ 10) ^ q) ^ 2 * p x) (hq : 1 ≤ q)
    (hσ : 1 ≤ σ) (hJ : 2 ≤ J) (hh : J ≤ 2 * h) (hU : 0 ≤ U) (hCw : 1 ≤ Cw)
    (hemp : ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (min (n : ℝ) J) Q → boxMean Q (fun x => (W x)⁻¹ ^ 1000) ≤ Cw)
    (hsum : ∑ x, W x * p x ≤ 4 * h ^ 2 * U) (hfour : ∑ x, p x ^ 2 ≤ h * σ ^ 10 * U ^ 2)
    (hcol : ∀ i, ∑ x, W x * pk i x ≤ h ^ 2 * U) :
    ∑ x, p x ≤ 40 * (1 + Cw) * σ * h ^ 2 * U := by
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hσ0 : 0 < σ := by linarith
  set ρ : ℝ := σ ^ 10 with hρ
  have hρ1 : 1 ≤ ρ := one_le_pow₀ hσ
  have hρ0 : 0 < ρ := by linarith
  set r₀ : ℝ := ρ ^ 2 * h with hr₀
  have hr₀h : h ≤ r₀ := le_mul_of_one_le_left hh0.le (one_le_pow₀ hρ1)
  have hbox : ∀ m : ℕ, ∃ Q ⊆ Λ, IsBoxWithSidesAtLeast (min (n : ℝ) J) Q ∧ 0 < Q.card ∧
      (Q.card : ℝ) ≤ 125 * (2 ^ m * r₀) ^ 3 ∧ ∀ x : Λ, supDist x.1 x₀.1 ≤ ⌈2 ^ m * r₀⌉₊ → x.1 ∈ Q := by
    intro m
    have hr : r₀ ≤ 2 ^ m * r₀ := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
    have hN := Nat.le_ceil (2 ^ m * r₀)
    obtain ⟨Q, hQΛ, hQbox, hQ0, hQcard, hQmem⟩ := exists_box hΛ x₀ ⌈2 ^ m * r₀⌉₊ (J := J) (by linarith)
    refine ⟨Q, hQΛ, hQbox, hQ0, ?_, hQmem⟩
    have h1 : (Q.card : ℝ) ≤ (2 * (⌈2 ^ m * r₀⌉₊ : ℝ) + 1) ^ 3 := by exact_mod_cast hQcard
    have h2 : 2 * (⌈2 ^ m * r₀⌉₊ : ℝ) + 1 ≤ 5 * (2 ^ m * r₀) := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 2 ^ m * r₀ by positivity)
      linarith
    refine h1.trans ((pow_le_pow_left₀ (by positivity) h2 3).trans_eq ?_)
    ring
  choose Q hQΛ hQbox hQ0 hQcard hQmem using hbox
  -- the sites of small weight
  have hcard : ∀ m : ℕ, ((Q m).card : ℝ) * (h * ρ * U ^ 2) ≤ 125 * 8 ^ m * ρ ^ 7 * h ^ 4 * U ^ 2 := by
    intro m
    refine (mul_le_mul_of_nonneg_right (hQcard m) (by positivity)).trans_eq ?_
    rw [hr₀, show (8 : ℝ) ^ m = (2 ^ m) ^ 3 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    ring
  have hlow : ∀ (m : ℕ) (t e : ℝ), 0 < t → 0 ≤ e → t ^ 1000 * (8 ^ m * ρ ^ 7) ≤ e ^ 2 →
      ∑ x, (if x.1 ∈ Q m ∧ W x < t then p x else 0) ≤ 12 * Cw * h ^ 2 * U * e := by
    intro m t e ht he hte
    have hCw0 : 0 ≤ Cw := by linarith
    refine low_sum_le W p hW (hQ0 m) (hemp _ (hQΛ m) (hQbox m)) ht hfour (by positivity) ?_
    have hCC : Cw ≤ Cw ^ 2 := le_self_pow₀ hCw two_ne_zero
    calc t ^ 1000 * Cw * (Q m).card * (h * ρ * U ^ 2)
        = t ^ 1000 * Cw * ((Q m).card * (h * ρ * U ^ 2)) := by ring
      _ ≤ t ^ 1000 * Cw * (125 * 8 ^ m * ρ ^ 7 * h ^ 4 * U ^ 2) :=
          mul_le_mul_of_nonneg_left (hcard m) (by positivity)
      _ = (t ^ 1000 * (8 ^ m * ρ ^ 7)) * (125 * Cw * h ^ 4 * U ^ 2) := by ring
      _ ≤ e ^ 2 * (144 * Cw ^ 2 * h ^ 4 * U ^ 2) := by
          refine mul_le_mul hte ?_ (by positivity) (sq_nonneg _)
          gcongr
          norm_num
      _ = (12 * Cw * h ^ 2 * U * e) ^ 2 := by ring
  have hlow0 : ∑ x, (if x.1 ∈ Q 0 ∧ W x < σ⁻¹ then p x else 0) ≤ 12 * Cw * h ^ 2 * U := by
    have := hlow 0 σ⁻¹ 1 (inv_pos.2 hσ0) zero_le_one (by
      rw [pow_zero, one_mul, one_pow, inv_pow, inv_mul_le_iff₀ (pow_pos hσ0 _), mul_one, hρ, ← pow_mul]
      exact pow_le_pow_right₀ hσ (by norm_num))
    rwa [mul_one] at this
  have hlowm : ∀ m : ℕ, ∑ x, (if x.1 ∈ Q m ∧ W x < (2 ^ m * ρ ^ 2)⁻¹ then p x else 0) ≤
      12 * Cw * h ^ 2 * U * (1 / 2) ^ m := by
    intro m
    refine hlow m _ _ (by positivity) (by positivity) ?_
    have h1 : (8 : ℝ) ^ m * 4 ^ m ≤ (2 ^ m) ^ 1000 := by
      rw [← mul_pow, ← pow_mul, mul_comm m, pow_mul]
      refine pow_le_pow_left₀ (by norm_num) ?_ _
      calc (8 : ℝ) * 4 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ 1000 := pow_le_pow_right₀ one_le_two (by norm_num)
    have h2 : ρ ^ 7 ≤ (ρ ^ 2) ^ 1000 := by
      rw [← pow_mul ρ 2 1000]
      exact pow_le_pow_right₀ hρ1 (by norm_num)
    have h3 : ((1 / 2 : ℝ) ^ m) ^ 2 = (4 ^ m)⁻¹ := by
      rw [← pow_mul, mul_comm, pow_mul, ← inv_pow]
      norm_num
    rw [h3, inv_pow, inv_mul_le_iff₀ (by positivity), mul_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (8 : ℝ) ^ m * ρ ^ 7 * 4 ^ m = (8 ^ m * 4 ^ m) * ρ ^ 7 := by ring
      _ ≤ (2 ^ m) ^ 1000 * (ρ ^ 2) ^ 1000 := mul_le_mul h1 h2 (by positivity) (by positivity)
  set K : ℕ := Finset.univ.sup (fun x : Λ => supDist x.1 x₀.1) with hK
  set F : ℕ → Λ → ℝ := fun j x =>
    (2 ^ (j + 1) * ρ ^ 2) * (((2 ^ j * ρ) ^ 2)⁻¹ * ∑ i, W x * pk i x) +
      (if x.1 ∈ Q (j + 1) ∧ W x < (2 ^ (j + 1) * ρ ^ 2)⁻¹ then p x else 0) with hF
  have hite : ∀ (P : Prop) [Decidable P] (x : Λ), 0 ≤ (if P then p x else 0) := by
    intro P _ x
    split_ifs
    exacts [hp x, le_rfl]
  have hsumpk : ∀ x, 0 ≤ ∑ i, W x * pk i x := fun x =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hW x).le (hpk i x)
  have hF0 : ∀ j x, 0 ≤ F j x := fun j x =>
    add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hsumpk x))) (hite _ x)
  -- every site is in the first box or in one of the shells
  have hpoint : ∀ x, p x ≤ σ * (W x * p x) + (if x.1 ∈ Q 0 ∧ W x < σ⁻¹ then p x else 0) +
      ∑ j ∈ Finset.range K, F j x := by
    intro x
    have hmain : 0 ≤ σ * (W x * p x) := mul_nonneg hσ0.le (mul_nonneg (hW x).le (hp x))
    have hshell : 0 ≤ ∑ j ∈ Finset.range K, F j x := Finset.sum_nonneg fun j _ => hF0 j x
    have hthr : ∀ t : ℝ, 0 < t → ¬ W x < t → p x ≤ t⁻¹ * (W x * p x) := by
      intro t ht hc
      rw [inv_mul_eq_div, le_div_iff₀ ht, mul_comm]
      exact mul_le_mul_of_nonneg_right (not_lt.1 hc) (hp x)
    have hex : ∃ m : ℕ, supDist x.1 x₀.1 ≤ ⌈2 ^ m * r₀⌉₊ := by
      refine ⟨K, ?_⟩
      have h1 : supDist x.1 x₀.1 ≤ K := Finset.le_sup (f := fun x : Λ => supDist x.1 x₀.1) (Finset.mem_univ x)
      have h2 : (K : ℝ) ≤ 2 ^ K * r₀ := by
        have h3 : (K : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
        exact h3.trans (le_mul_of_one_le_right (by positivity) (by linarith))
      exact h1.trans (by exact_mod_cast h2.trans (Nat.le_ceil _))
    have hspec := Nat.find_spec hex
    have hmin := fun k (hk : k < Nat.find hex) => Nat.find_min hex hk
    rcases hm : Nat.find hex with _ | j
    · rw [hm] at hspec
      have hxQ := hQmem 0 x hspec
      by_cases hc : W x < σ⁻¹
      · rw [ite_eq_left ⟨hxQ, hc⟩]
        linarith
      · have := hthr _ (inv_pos.2 hσ0) hc
        rw [inv_inv] at this
        have := hite (x.1 ∈ Q 0 ∧ W x < σ⁻¹) x
        linarith
    · rw [hm] at hspec hmin
      have hxQ := hQmem (j + 1) x hspec
      have hfar := hmin j (Nat.lt_succ_self j)
      have hjK : j < K := by
        have h1 : supDist x.1 x₀.1 ≤ K := Finset.le_sup (f := fun x : Λ => supDist x.1 x₀.1) (Finset.mem_univ x)
        have h2 : (j : ℝ) ≤ 2 ^ j * r₀ := by
          have h3 : (j : ℝ) ≤ 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self.le
          exact h3.trans (le_mul_of_one_le_right (by positivity) (by linarith))
        have h4 : j ≤ ⌈2 ^ j * r₀⌉₊ := by exact_mod_cast h2.trans (Nat.le_ceil _)
        omega
      have hFj : p x ≤ F j x := by
        by_cases hc : W x < (2 ^ (j + 1) * ρ ^ 2)⁻¹
        · simp only [hF]
          rw [ite_eq_left ⟨hxQ, hc⟩]
          exact le_add_of_nonneg_left (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hsumpk x)))
        · have h1 := hthr _ (by positivity) hc
          rw [inv_inv] at h1
          obtain ⟨i, hi⟩ := exists_coord (Nat.le_ceil (2 ^ j * r₀)) hfar
          have h2 : (2 ^ j * ρ) ^ 2 * p x ≤ pk i x := by
            rw [hdisp]
            refine far_le (mul_pos hh0 hρ0) ?_ hq (hp x) (le_trans (le_of_eq ?_) hi)
            · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hρ1
            · rw [hr₀]
              ring
          have h3 : W x * p x ≤ ((2 ^ j * ρ) ^ 2)⁻¹ * ∑ i, W x * pk i x := by
            rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
            calc W x * p x * (2 ^ j * ρ) ^ 2 = W x * ((2 ^ j * ρ) ^ 2 * p x) := by ring
              _ ≤ W x * pk i x := mul_le_mul_of_nonneg_left h2 (hW x).le
              _ ≤ ∑ i, W x * pk i x := Finset.single_le_sum (f := fun i => W x * pk i x)
                  (fun i _ => mul_nonneg (hW x).le (hpk i x)) (Finset.mem_univ i)
          refine h1.trans (le_add_of_le_of_nonneg ?_ (hite _ x))
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
      have := Finset.single_le_sum (f := fun j => F j x) (fun j _ => hF0 j x) (Finset.mem_range.2 hjK)
      have := hite (x.1 ∈ Q 0 ∧ W x < σ⁻¹) x
      linarith
  have hshells : ∀ j, ∑ x, F j x ≤ (12 + 12 * Cw) * (h ^ 2 * U) * (1 / 2) ^ (j + 1) := by
    intro j
    simp only [hF]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h3 : ∑ x, ∑ i, W x * pk i x ≤ 3 * (h ^ 2 * U) := by
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun i _ => hcol i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have hcoef : (2 ^ (j + 1) * ρ ^ 2) * ((2 ^ j * ρ) ^ 2)⁻¹ = 4 * (1 / 2 : ℝ) ^ (j + 1) := by
      rw [one_div, inv_pow, pow_succ]
      field_simp
      ring
    have h4 : (2 ^ (j + 1) * ρ ^ 2) * (((2 ^ j * ρ) ^ 2)⁻¹ * ∑ x, ∑ i, W x * pk i x) ≤
        12 * (h ^ 2 * U) * (1 / 2) ^ (j + 1) := by
      rw [← mul_assoc, hcoef]
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
      ring
    have h5 := hlowm (j + 1)
    linarith
  have htot := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpoint x
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_comm (s := Finset.univ) (t := Finset.range K)] at htot
  have hnn : 0 ≤ h ^ 2 * U := by positivity
  have hall : ∑ j ∈ Finset.range K, ∑ x, F j x ≤ (12 + 12 * Cw) * (h ^ 2 * U) := by
    refine (Finset.sum_le_sum fun j _ => hshells j).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (mul_nonneg (by linarith) hnn) (sum_half_pow_le K)
  have hfirst := mul_le_mul_of_nonneg_left hsum hσ0.le
  have hCwσ : Cw * (h ^ 2 * U) ≤ Cw * σ * (h ^ 2 * U) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) hσ) hnn
  have hσh : h ^ 2 * U ≤ σ * (h ^ 2 * U) := le_mul_of_one_le_left hnn hσ
  have hnn1 : 0 ≤ Cw * σ * (h ^ 2 * U) := mul_nonneg (mul_nonneg (by linarith) hσ0.le) hnn
  have hnn2 : 0 ≤ σ * (h ^ 2 * U) := mul_nonneg hσ0.le hnn
  linarith

/-! ### The lemma -/

private lemma heightLength_pos {τ η : ℝ} (h : 0 < τ + η) : 0 < heightLength τ η :=
  Real.rpow_pos_of_pos h _

/-- **Lemma 8.12**. -/
theorem proof : QD.M3HdruleClaim.Stmt → QD.M4BasicconsClaim.Stmt → QD.Ward.Stmt := by
  intro _ hbc cstar hcs hcs' a b ha hab hb
  refine ⟨40, by norm_num, ?_⟩
  intro qpol qstar Cd fo ν₀ hν hν' L hL n Λ hΛ c hc hdeg M hM E η hE hη hη1 s₀ sIn sFin s hs₀ hsIn hsF hsF1 hη0 hs1 hs2
    H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax further hfc hcont hjump S z R G₀ G hf htf h ht hJ hdf hd wf γf W U p tests
    basic D hbasic
  have hcons := hbc cstar hcs hcs' a b ha hab hb qpol qstar Cd fo ν₀ hν hν' L hL n Λ hΛ c hc hdeg M hM E η hE hη hη1
    s₀ sIn sFin s hs₀ hsIn hsF hsF1 hη0 hs1 hs2 H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax hfc hcont hjump hbasic.1
  have hR1 : 1 ≤ R := Real.one_le_rpow (by linarith) hν.le
  have hR0 : 0 < R := by linarith
  have hS : ∀ x y, 0 ≤ S x y := fun x y =>
    QD.Lib.Walk.walkMatrix_nonneg (fun x j => hcs.le.trans (hc x j)) hdeg x y
  set τ : ℝ := 1 - s with hτ
  have hτ0 : 0 ≤ τ := by linarith
  have hτη : 0 < τ + η := by
    rcases hη.eq_or_lt with h0 | h0
    · have := hη0 h0.symm
      linarith
    · linarith
  have hhdef : h = heightLength τ η := rfl
  have hh0 : 0 < h := heightLength_pos hτη
  have hh2 : h ^ 2 = (τ + η)⁻¹ := heightLength_sq hτη
  have hWR : ∀ x, R⁻¹ ≤ W x := fun x => (hcons x).2.2.1
  have hW0 : ∀ x, 0 < W x := fun x => lt_of_lt_of_le (inv_pos.2 hR0) (hWR x)
  have hbr := QD.Lib.shiftedArg_ward H' hH' S hS (show s ≤ 1 by linarith) (show 0 ≤ z.im from hη) g₀ g hg hR1 hWR
    (fun x => (hcons x).2.2.2.2.2)
  have hunit : IsUnit (shiftedArg H' S s z g) := hbr.1
  have hdiff : shiftedArg H' S s z g - (shiftedArg H' S s z g)ᴴ =
      (-(2 * Complex.I)) • orbDiag (fun x => ((D x : ℝ) : ℂ)) := hbr.2.1
  have hDτ : ∀ x, η + τ * (9 / 10 * W x) ≤ D x := hbr.2.2.1
  have hDlow : ∀ x, 9 / 10 * R⁻¹ * (h ^ 2)⁻¹ ≤ D x := hbr.2.2.2
  have hDη : ∀ x, η ≤ D x := fun x =>
    le_trans (le_add_of_nonneg_right (mul_nonneg hτ0 (mul_nonneg (by norm_num) (hW0 x).le))) (hDτ x)
  have hward := QD.Lib.ward_matrix _ D hunit hdiff
  refine ⟨⟨hward.1, hward.2, hDlow⟩, ?_⟩
  intro G' hG' x₀ ψ hψ
  have hUR : R⁻¹ ≤ U x₀ ψ := ((hcons x₀).2.2.2.2.1 ψ hψ).1
  have hU0 : 0 ≤ U x₀ ψ := le_trans (inv_nonneg.2 hR0.le) hUR
  have hp0 : ∀ x, 0 ≤ p G' x₀ ψ x := fun x => QD.Lib.columnWeight_nonneg _ _ _ _
  have hid : ∑ x, D x * p G' x₀ ψ x = (star ψ ⬝ᵥ (matImPart (block G x₀ x₀) *ᵥ ψ)).re := by
    have hbl : matImPart (block G x₀ x₀) = block (matImPart G) x₀ x₀ := rfl
    have hGG : G = (shiftedArg H' S s z g)⁻¹ := rfl
    rcases hG' with h1 | h1
    · have e : matImPart G = G'ᴴ * orbDiag (fun x => ((D x : ℝ) : ℂ)) * G' := by
        rw [h1, hGG]
        exact hward.1
      rw [hbl, e, quad_block]
    · have h1' : G' = Gᴴ := h1
      have e : matImPart G = G'ᴴ * orbDiag (fun x => ((D x : ℝ) : ℂ)) * G' := by
        rw [h1', Matrix.conjTranspose_conjTranspose, hGG]
        exact hward.2
      rw [hbl, e, quad_block]
  have hIm : (star ψ ⬝ᵥ (matImPart (block G x₀ x₀) *ᵥ ψ)).re ≤ 11 / 10 * U x₀ ψ := by
    have h1 : matOpNorm (block G x₀ x₀ - block G₀ x₀ x₀) ≤ (R ^ 2)⁻¹ / 10 := (hbasic.1.2.2 x₀).2.2
    have h2 : (star ψ ⬝ᵥ ((block G x₀ x₀ - block G₀ x₀ x₀) *ᵥ ψ)).im ≤ (R ^ 2)⁻¹ / 10 :=
      (Complex.im_le_norm _).trans ((norm_quad_le _ _ hψ).trans h1)
    have h3 : (R ^ 2)⁻¹ ≤ U x₀ ψ :=
      (inv_anti₀ hR0 (le_self_pow₀ hR1 two_ne_zero)).trans hUR
    have h4 : U x₀ ψ = (star ψ ⬝ᵥ (block G₀ x₀ x₀ *ᵥ ψ)).im := re_quad_matImPart _ _
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_im, ← h4] at h2
    rw [re_quad_matImPart]
    linarith
  have hDp : ∑ x, D x * p G' x₀ ψ x ≤ 11 / 10 * U x₀ ψ := hid ▸ hIm
  have hunw : ∑ x, p G' x₀ ψ x ≤ 2 * R * h ^ 2 * U x₀ ψ := by
    have h1 : 9 / 10 * R⁻¹ * (h ^ 2)⁻¹ * ∑ x, p G' x₀ ψ x ≤ 11 / 10 * U x₀ ψ := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hDlow x) (hp0 x)).trans hDp
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 10 / 9 * R * h ^ 2 by positivity)
    have e : 10 / 9 * R * h ^ 2 * (9 / 10 * R⁻¹ * (h ^ 2)⁻¹ * ∑ x, p G' x₀ ψ x) = ∑ x, p G' x₀ ψ x := by
      field_simp
    rw [e] at h2
    have : 0 ≤ R * h ^ 2 * U x₀ ψ := by positivity
    linarith
  -- the bound with the weight when `τ > 0`
  have hτW : τ * ∑ x, W x * p G' x₀ ψ x ≤ 11 / 9 * U x₀ ψ := by
    have h1 : 9 / 10 * (τ * ∑ x, W x * p G' x₀ ψ x) ≤ 11 / 10 * U x₀ ψ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun x _ => ?_) hDp
      have h2 : τ * (9 / 10 * W x) ≤ D x := le_trans (le_add_of_nonneg_left hη) (hDτ x)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h2 (hp0 x))
      ring
    linarith
  have hb : η ≤ τ → ∑ x, W x * p G' x₀ ψ x ≤ 4 * h ^ 2 * U x₀ ψ := by
    intro hητ
    have hτp : 0 < τ := by linarith
    have h1 : τ⁻¹ ≤ 2 * h ^ 2 := by
      rw [hh2, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hτp hτη]
      linarith
    have h2 : ∑ x, W x * p G' x₀ ψ x ≤ τ⁻¹ * (11 / 9 * U x₀ ψ) := by
      rw [inv_mul_eq_div, le_div_iff₀ hτp, mul_comm]
      exact hτW
    have h3 := h2.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
    have : 0 ≤ h ^ 2 * U x₀ ψ := by positivity
    linarith
  have hsmall : τ < η → ∑ x, p G' x₀ ψ x ≤ 11 / 5 * h ^ 2 * U x₀ ψ := by
    intro hτlt
    have hη0' : 0 < η := by linarith
    have h1 : η * ∑ x, p G' x₀ ψ x ≤ 11 / 10 * U x₀ ψ := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hDη x) (hp0 x)).trans hDp
    have h2 : η⁻¹ ≤ 2 * h ^ 2 := by
      rw [hh2, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hη0' hτη]
      linarith
    have h3 : ∑ x, p G' x₀ ψ x ≤ η⁻¹ * (11 / 10 * U x₀ ψ) := by
      rw [inv_mul_eq_div, le_div_iff₀ hη0', mul_comm]
      exact h1
    have h4 := h3.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    linarith
  -- facts on the continuation
  have hJ2 : cont = true → 2 ≤ J := fun hc1 => (hcont hc1).1 ▸ hL
  have hdisp : ∀ (hd' : ℝ) (i : Fin 3) (x : Λ),
      columnWeight (orbDisplaceNorm (familyDenominators hd') (Pi.single i qstar) G') x₀ ψ x =
        (((x.1 i - x₀.1 i : ℤ) : ℝ) ^ qstar / hd' ^ qstar) ^ 2 * p G' x₀ ψ x := fun hd' i x =>
    columnWeight_displace _ i qstar G' x₀ ψ x
  have habs : ∀ i : Fin 3, multiIndexAbs (Pi.single i qstar) = qstar := fun i => by
    simp [multiIndexAbs, Finset.sum_pi_single']
  refine ⟨⟨hid, hIm, hunw⟩, ?_, ?_⟩
  · -- (8.16)
    intro Cw hcase htest
    have hUh : 0 ≤ h ^ 2 * U x₀ ψ := by positivity
    cases hcb : cont
    · have hCw : Cw = 0 := by simpa [hcb] using hcase
      have hτp : 0 < τ := by
        have := (hjump hcb).2.1
        linarith
      have htt : ht = heightLength τ 0 := by simp [ht, htf, hcb, τ]
      have ht2 : ht ^ 2 = τ⁻¹ := by
        rw [htt, heightLength_sq (by rwa [add_zero]), add_zero]
      have h2 : ∑ x, W x * p G' x₀ ψ x ≤ τ⁻¹ * (11 / 9 * U x₀ ψ) := by
        rw [inv_mul_eq_div, le_div_iff₀ hτp, mul_comm]
        exact hτW
      rw [hCw, ht2]
      have : 0 ≤ τ⁻¹ * U x₀ ψ := mul_nonneg (inv_nonneg.2 hτ0) hU0
      linarith
    · have htt : ht = h := by simp [ht, htf, h, hcb]
      rw [htt]
      have hC : SharpCaseCont s η J Cd Cw n S g₀ := by simpa [hcb] using hcase
      rcases le_or_gt η τ with hητ | hτlt
      · have hCw : Cw = 0 := by
          rcases hC with h1 | h1
          · exact h1.2
          · exact absurd h1.1 (not_lt.2 hητ)
        rw [hCw]
        have := hb hητ
        linarith
      · rcases hC with h1 | ⟨_, hηJ, hCd, cw, hcw, hemp⟩
        · exact absurd h1.1 (not_le.2 hτlt)
        have hJ2' := hJ2 hcb
        have hJ0 : 0 < J := by linarith
        obtain ⟨hcols, hfour⟩ := htest hcb hτlt
        have hη0' : 0 < η := by linarith
        -- `h ≥ J⁴`
        have hηJ' : η ≤ (J ^ 10)⁻¹ := by
          refine hηJ.trans_eq ?_
          rw [Real.rpow_neg hJ0.le]
          norm_num
        have hJh : J ^ 4 ≤ h := by
          have h1 : (J ^ 4) ^ 2 ≤ h ^ 2 := by
            rw [hh2, le_inv_comm₀ (by positivity) hτη]
            have h2 : τ + η ≤ 2 * (J ^ 10)⁻¹ := by linarith
            refine h2.trans ?_
            rw [← pow_mul, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have h3 : (2 : ℝ) ≤ J ^ 2 := by nlinarith only [hJ2']
            have h4 : 2 * (J ^ 4) ^ 2 ≤ J ^ 10 :=
              calc 2 * (J ^ 4) ^ 2 = 2 * J ^ 8 := by ring
                _ ≤ J ^ 2 * J ^ 8 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hJ0.le 8)
                _ = J ^ 10 := by ring
            rw [← pow_mul J 4 2] at h4
            linarith
          exact (pow_le_pow_iff_left₀ (by positivity) hh0.le two_ne_zero).1 h1
        have hJh' : J ≤ h := (le_self_pow₀ (by linarith) (by norm_num : (4 : ℕ) ≠ 0)).trans hJh
        have hhJ : hJ ≤ J := by
          have h1 : 1 - timeOf J = (J ^ 2)⁻¹ := by
            rw [timeOf, Real.rpow_neg hJ0.le, Real.rpow_two]
            ring
          have h2 : 0 < (J ^ 2)⁻¹ := by positivity
          have h3 : hJ ^ 2 ≤ J ^ 2 := by
            have e : hJ = heightLength (J ^ 2)⁻¹ η := by
              change heightLength (1 - timeOf J) η = _
              rw [h1]
            rw [e, heightLength_sq (by linarith), inv_le_comm₀ (by linarith) (by positivity)]
            linarith
          have h4 : 0 ≤ hJ := Real.rpow_nonneg (by rw [h1]; linarith) _
          exact (pow_le_pow_iff_left₀ h4 hJ0.le two_ne_zero).1 h3
        have hhd : hd = h * Cd := by
          have hJ0' : 0 ≤ hJ := by
            refine Real.rpow_nonneg ?_ _
            have : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
            simp only [timeOf]
            linarith
          have h1 : hJ / h ≤ J ^ (-3 : ℝ) := by
            rw [Real.rpow_neg hJ0.le, div_le_iff₀ hh0, inv_mul_eq_div, le_div_iff₀ (by positivity)]
            norm_num
            calc hJ * J ^ 3 ≤ J * J ^ 3 := mul_le_mul_of_nonneg_right hhJ (by positivity)
              _ = J ^ 4 := by ring
              _ ≤ h := hJh
          have h2 : J ^ baseLengthExp * (hJ / h) ^ (1 / 4 : ℝ) ≤ 1 := by
            have h3 : (hJ / h) ^ (1 / 4 : ℝ) ≤ (J ^ (-3 : ℝ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (div_nonneg hJ0' hh0.le) h1 (by norm_num)
            refine (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hJ0.le _)).trans ?_
            rw [← Real.rpow_mul hJ0.le, ← Real.rpow_add hJ0]
            refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith) ?_
            norm_num [baseLengthExp]
          change familyLength Cd baseLengthExp J h hJ = h * Cd
          rw [familyLength, max_eq_left (h2.trans (by linarith))]
        have hwf : wf s (U x₀ ψ) = h * Cd * U x₀ ψ ^ 2 := by
          have e : wf s (U x₀ ψ) = wCont hd (U x₀ ψ) := by simp [wf, hd, hcb]
          rw [e, wCont, hhd]
        have hγ : γf none s = familyDenominators (h * Cd) := by
          have e : γf none s = familyDenominators hd := by simp [γf, hd, hcb]
          rw [e, hhd]
        obtain ⟨hCw1, hcw0, _, hemp'⟩ := hemp
        refine weighted_c hΛ x₀ W (p G' x₀ ψ)
          (fun i => columnWeight (orbDisplaceNorm (familyDenominators (h * Cd)) (Pi.single i qstar) G') x₀ ψ)
          (q := qstar) (cw := cw) (J := J) (fun x => (hW0 x).le) hp0 (fun i x => QD.Lib.columnWeight_nonneg _ _ _ _)
          (fun i x => hdisp _ i x) (hcont hcb).2.2.2.2.2.1 hCd hJ2' hJh' hU0 hCw1 hcw0 ?_ ?_ (hsmall hτlt) ?_ ?_
        · have h1 : Cd ^ (-4 : ℝ) = (Cd ^ 4)⁻¹ := by
            rw [Real.rpow_neg (by linarith)]
            norm_num
          rw [h1] at hcw
          have h2 := mul_le_mul_of_nonneg_right hcw (pow_nonneg (show (0 : ℝ) ≤ Cd by linarith) 4)
          rwa [inv_mul_cancel₀ (pow_ne_zero 4 (by linarith))] at h2
        · intro Q hQ hbox _
          exact (Real.sqrt_le_left hcw0.le).1 (hemp' Q hQ hbox).2
        · have := hfour
          rw [FourthPowerTest, one_mul, hwf] at this
          exact this
        · intro i
          have := hcols (Pi.single i qstar) (habs i)
          rw [ColumnTest, one_mul, hγ] at this
          exact this
  · -- (8.17)
    intro hcb Cw hCw htests hmean
    have hCd1 : 1 ≤ Cd := (hcont hcb).2.2.2.2.2.2.1
    set ρ : ℝ := hd / h with hρ
    have hρ1 : 1 ≤ ρ := by
      rw [hρ, one_le_div hh0]
      change h ≤ familyLength Cd baseLengthExp J h hJ
      exact le_mul_of_one_le_right hh0.le (hCd1.trans (le_max_left _ _))
    set σ : ℝ := ρ ^ (1 / 10 : ℝ) with hσ
    have hσ1 : 1 ≤ σ := Real.one_le_rpow hρ1 (by norm_num)
    have hσρ : σ ^ 10 = ρ := by
      rw [hσ, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have hhd : hd = h * σ ^ 10 := by
      rw [hσρ, hρ, mul_div_cancel₀ _ hh0.ne']
    have hUh : 0 ≤ h ^ 2 * U x₀ ψ := by positivity
    rcases lt_or_ge τ η with hτlt | hητ
    · refine (hsmall hτlt).trans ?_
      have h1 : 11 / 5 ≤ 40 * (1 + Cw) * σ := by
        have := one_le_mul_of_one_le_of_one_le (show (1 : ℝ) ≤ 1 + Cw by linarith) hσ1
        linarith
      have := mul_le_mul_of_nonneg_right h1 hUh
      linarith
    · have hJ2' := hJ2 hcb
      have hJ0 : 0 < J := by linarith
      have hτJ : τ ≤ (J ^ 2)⁻¹ := by
        have h1 : timeOf J ≤ sIn := (hcont hcb).2.1
        rw [timeOf, Real.rpow_neg hJ0.le, Real.rpow_two] at h1
        linarith
      have hJh : J ≤ 2 * h := by
        have h1 : J ^ 2 ≤ (2 * h) ^ 2 := by
          rw [mul_pow, hh2, ← div_eq_mul_inv, le_div_iff₀ hτη]
          have h2 : τ + η ≤ 2 * (J ^ 2)⁻¹ := by linarith
          have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg J)
          have h4 : J ^ 2 * (2 * (J ^ 2)⁻¹) = 2 := by field_simp
          linarith
        exact (pow_le_pow_iff_left₀ hJ0.le (by positivity) two_ne_zero).1 h1
      have hT : ContinuationTests 1 S g₀ G₀ G n J η s sIn sFin qstar Cd further := by
        simpa only [tests, hcb, ite_true] using htests
      have htG := hT G' hG'
      obtain ⟨hfour, hcols⟩ := htG.1 x₀ ψ hψ
      refine unweighted hΛ x₀ W (p G' x₀ ψ)
        (fun i => columnWeight (orbDisplaceNorm (familyDenominators (h * σ ^ 10)) (Pi.single i qstar) G') x₀ ψ)
        (q := qstar) (J := J) hW0 hp0 (fun i x => QD.Lib.columnWeight_nonneg _ _ _ _) (fun i x => hdisp _ i x)
        (hcont hcb).2.2.2.2.2.1 hσ1 hJ2' hJh hU0 hCw hmean (hb hητ) ?_ ?_
      · have := hfour
        rw [FourthPowerTest, one_mul] at this
        rw [← hhd]
        exact this
      · intro i
        have := hcols (familyDenominators hd, Pi.single i qstar) (Or.inl ⟨rfl, habs i⟩)
        rw [ColumnTest, one_mul, hhd] at this
        exact this

end QD.Ward
