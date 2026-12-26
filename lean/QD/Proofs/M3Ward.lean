module

public import QD.Statements.M3.M3Ward
public import QD.Statements.M1.M1Inverse
public import QD.Statements.M1.M1Ward
public import QD.Statements.M1.Stability
public import QD.Statements.M1.WalkScalarClaim
public import QD.Lib.Walk
public import QD.Lib.Resolvent
public import QD.Lib.MatrixNorms
public import QD.Lib.MatImPart
public import QD.Lib.SqNormMul
public import QD.Lib.SiteRows
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proof of Lemma 7.2

The Ward identity of Lemma 5.2 gives `GG^*, G^*G ⪯ R²h² Im G`. The norm bounds follow by taking norms and compressing to a
site. The equal-sign walk resolvent is bounded by coercivity, and the inverse `𝓘` by a Neumann series and Lemma 5.4.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

namespace QD.M3Ward

open QD.Lib.SqNormMul QD.Lib.MatImPart QD.Lib.SiteRows

section general

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Coercivity bound for `(1 - μ S)⁻¹` with `0 ⪯ S ⪯ 1` and `Re μ ≤ 1 - c`. -/
private lemma norm_inv_one_sub_smul_le {S : Matrix n n ℂ} (hS : S.PosSemidef) (hS1 : (1 - S).PosSemidef) {μ : ℂ} {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hμ : μ.re ≤ 1 - c) (hu : IsUnit (1 - μ • S)) : ‖(1 - μ • S)⁻¹‖ ≤ c⁻¹ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hc.le) fun u => ?_
  set v := Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - μ • S)⁻¹ u with hv
  have hAv : (1 - μ • S) *ᵥ v.ofLp = u.ofLp := by
    rw [hv, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu), Matrix.one_mulVec]
  have hN : (star v.ofLp ⬝ᵥ v.ofLp).re = ‖v‖ ^ 2 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) v
  have hq := hS.dotProduct_mulVec_nonneg v.ofLp
  have hq1 := hS1.dotProduct_mulVec_nonneg v.ofLp
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg] at hq1
  obtain ⟨hq0, hqim⟩ := Complex.nonneg_iff.1 hq
  have hqN : (star v.ofLp ⬝ᵥ (S *ᵥ v.ofLp)).re ≤ ‖v‖ ^ 2 := hN ▸ (Complex.le_def.1 hq1).1
  have hre : (star v.ofLp ⬝ᵥ u.ofLp).re = ‖v‖ ^ 2 - μ.re * (star v.ofLp ⬝ᵥ (S *ᵥ v.ofLp)).re := by
    rw [← hAv, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      Complex.sub_re, hN, smul_eq_mul, Complex.mul_re, ← hqim, mul_zero, sub_zero]
  have hle : (star v.ofLp ⬝ᵥ u.ofLp).re ≤ ‖v‖ * ‖u‖ := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact re_inner_le_norm (𝕜 := ℂ) v u
  have hco : c * ‖v‖ ^ 2 ≤ ‖v‖ * ‖u‖ := by
    have h1 : μ.re * (star v.ofLp ⬝ᵥ (S *ᵥ v.ofLp)).re ≤ (1 - c) * ‖v‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right hμ hq0).trans (mul_le_mul_of_nonneg_left hqN (by linarith))
    linarith
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · rw [inv_mul_eq_div, le_div_iff₀ hc]
    refine le_of_mul_le_mul_left ?_ h0
    linarith

end general

section site

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

omit [Fintype σ] in
private lemma conjTranspose_siteProj (x : σ) : (siteProj M x)ᴴ = siteProj M x := by
  rw [siteProj, Matrix.diagonal_conjTranspose]
  congr 1
  funext p
  simp [apply_ite (starRingEnd ℂ)]

omit [Fintype σ] [DecidableEq σ] in
private lemma twoRes_swap (G G' : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) : twoRes G G' x y = twoRes G' G y x := by
  unfold twoRes
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _

omit [Fintype σ] [DecidableEq σ] in
private lemma twoRes_conj_conj (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) :
    twoRes Gᴴ Gᴴ x y = conj (twoRes G G x y) := by
  unfold twoRes
  simp only [map_mul, map_inv₀, map_natCast, map_sum, Matrix.conjTranspose_apply, Complex.star_def]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm]

/-- The first three bounds of (7.6) and (7.8), from the Ward identity. -/
private lemma ward_bounds {S : Matrix σ σ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1)
    {G : Matrix (σ × Fin M) (σ × Fin M) ℂ} {g : σ → ℂ} {η τ h R : ℝ} (hη : 0 ≤ η) (hτ : 0 ≤ τ)
    (hh : 0 < h) (hh2 : h ^ 2 = (τ + η)⁻¹) (hR : 1 ≤ R)
    (hward : (∀ x, 0 < η + τ * (S *ᵥ fun y => (g y).im) x) →
      let w : σ → ℂ := fun x => ((η + τ * (S *ᵥ fun y => (g y).im) x : ℝ) : ℂ)
      matImPart G = G * orbDiag w * Gᴴ ∧ matImPart G = Gᴴ * orbDiag w * G ∧
        (∀ x, (((g x).im : ℝ) : ℂ) = ∑ y, twoRes G Gᴴ x y * w y) ∧
        (∀ x, (((g x).im : ℝ) : ℂ) = ∑ y, twoRes G Gᴴ y x * w y))
    (hblock : ∀ x, ‖block G x x‖ ≤ R ^ 2) (hg : ∀ x, (R ^ 2)⁻¹ ≤ (g x).im ∧ (g x).im ≤ R ^ 2) :
    ((((R ^ 2 * h ^ 2 : ℝ) : ℂ) • matImPart G - G * Gᴴ).PosSemidef ∧
        (((R ^ 2 * h ^ 2 : ℝ) : ℂ) • matImPart G - Gᴴ * G).PosSemidef) ∧
      ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (σ × Fin M) (σ × Fin M) ℂ)),
        ‖G'‖ ≤ R ^ 2 * h ^ 2 ∧
        (∀ x, ‖siteProj M x * G'‖ ≤ R ^ 2 * h ∧ ‖G' * siteProj M x‖ ≤ R ^ 2 * h) ∧
        (∀ x, ∑ y, ‖twoRes G' G'ᴴ x y‖ ≤ R ^ 4 * h ^ 2) ∧ (∀ y, ∑ x, ‖twoRes G' G'ᴴ x y‖ ≤ R ^ 4 * h ^ 2) := by
  have hR0 : 0 < R := by linarith
  set k : ℝ := R ^ 2 * h ^ 2 with hk
  have hk0 : 0 < k := by positivity
  have hkinv : k⁻¹ = (R ^ 2)⁻¹ * (τ + η) := by rw [hk, mul_inv, hh2, inv_inv]
  set wr : σ → ℝ := fun x => η + τ * (S *ᵥ fun y => (g y).im) x with hwr
  have hwk : ∀ x, k⁻¹ ≤ wr x := by
    intro x
    have hR2 : (R ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hR)
    have h1 : (R ^ 2)⁻¹ ≤ (S *ᵥ fun y => (g y).im) x := by
      calc (R ^ 2)⁻¹ = ∑ y, S x y * (R ^ 2)⁻¹ := by rw [← Finset.sum_mul, hrow, one_mul]
        _ ≤ ∑ y, S x y * (g y).im :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg y).1 (hS x y)
    have h2 := mul_le_mul_of_nonneg_left h1 hτ
    have h3 := mul_le_mul_of_nonneg_right hR2 hη
    rw [hkinv, hwr]
    linarith
  have hw0 : ∀ x, 0 < wr x := fun x => (inv_pos.2 hk0).trans_le (hwk x)
  obtain ⟨hI1, hI2, hW1, hW2⟩ := hward hw0
  set w : σ → ℂ := fun x => ((wr x : ℝ) : ℂ) with hw
  have hdiag : (orbDiag w - ((k⁻¹ : ℝ) : ℂ) • (1 : Matrix (σ × Fin M) (σ × Fin M) ℂ)).PosSemidef := by
    have : orbDiag w - ((k⁻¹ : ℝ) : ℂ) • (1 : Matrix (σ × Fin M) (σ × Fin M) ℂ) =
        Matrix.diagonal fun p => ((wr p.1 - k⁻¹ : ℝ) : ℂ) := by
      rw [orbDiag, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
      simp only [hw, Complex.ofReal_sub]
    rw [this]
    exact Matrix.PosSemidef.diagonal fun p => Complex.zero_le_real.2 (sub_nonneg.2 (hwk p.1))
  have hkk : (k : ℂ) * ((k⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hk0.ne', Complex.ofReal_one]
  have hpsd : ∀ B : Matrix (σ × Fin M) (σ × Fin M) ℂ, matImPart G = B * orbDiag w * Bᴴ →
      ((k : ℂ) • matImPart G - B * Bᴴ).PosSemidef := by
    intro B hB
    have h1 := (hdiag.mul_mul_conjTranspose_same B).smul (a := (k : ℂ)) (Complex.zero_le_real.2 hk0.le)
    have h2 : (k : ℂ) • (B * (orbDiag w - ((k⁻¹ : ℝ) : ℂ) • 1) * Bᴴ) = (k : ℂ) • matImPart G - B * Bᴴ := by
      rw [hB, Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul,
        hkk, one_smul]
    rwa [h2] at h1
  have hP1 := hpsd G hI1
  have hP2 : ((k : ℂ) • matImPart G - Gᴴ * G).PosSemidef := by
    have := hpsd Gᴴ (by rwa [Matrix.conjTranspose_conjTranspose])
    rwa [Matrix.conjTranspose_conjTranspose] at this
  refine ⟨⟨hP1, hP2⟩, ?_⟩
  have hstar : ‖Gᴴ‖ = ‖G‖ := Matrix.l2_opNorm_conjTranspose G
  have hXX : ∀ X ∈ ({G, Gᴴ} : Set (Matrix (σ × Fin M) (σ × Fin M) ℂ)),
      ‖X‖ = ‖G‖ ∧ ((k : ℂ) • matImPart G - X * Xᴴ).PosSemidef := by
    rintro X (rfl | rfl)
    · exact ⟨rfl, hP1⟩
    · exact ⟨hstar, by rwa [Matrix.conjTranspose_conjTranspose]⟩
  have hnorm : ‖G‖ ≤ k := by
    have h1 := sq_norm_mul_le (X := G) (1 : Matrix (σ × Fin M) (σ × Fin M) ℂ) hk0.le hP1
    rw [Matrix.one_mul, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (norm_matImPart_le G) hk0.le)
    nlinarith [norm_nonneg G]
  have hsite : ∀ X ∈ ({G, Gᴴ} : Set (Matrix (σ × Fin M) (σ × Fin M) ℂ)), ∀ x, ‖siteProj M x * X‖ ≤ R ^ 2 * h := by
    intro X hX x
    have h1 := sq_norm_mul_le (siteProj M x) hk0.le (hXX X hX).2
    rw [conjTranspose_siteProj] at h1
    have h2 : siteProj M x * matImPart G * siteProj M x = matImPart (siteProj M x * G * siteProj M x) := by
      simp only [matImPart, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.conjTranspose_mul, conjTranspose_siteProj, Matrix.mul_assoc]
    have h3 : ‖siteProj M x * matImPart G * siteProj M x‖ ≤ R ^ 2 := by
      rw [h2]
      exact (norm_matImPart_le _).trans ((norm_siteProj_compress_le x G).trans (hblock x))
    have h4 := h1.trans (mul_le_mul_of_nonneg_left h3 hk0.le)
    have h5 : k * R ^ 2 = (R ^ 2 * h) ^ 2 := by rw [hk]; ring
    rw [h5] at h4
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h4
  have hentry : ∀ x y, ‖twoRes G Gᴴ x y‖ = QD.Lib.Resolvent.blockSq G x y ∧
      twoRes G Gᴴ x y = ((QD.Lib.Resolvent.blockSq G x y : ℝ) : ℂ) := by
    intro x y
    have h1 : twoRes G Gᴴ x y = ((QD.Lib.Resolvent.blockSq G x y : ℝ) : ℂ) :=
      QD.Lib.Resolvent.twoRes_conjTranspose G x y
    refine ⟨?_, h1⟩
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (QD.Lib.Resolvent.blockSq_nonneg G x y)]
  have hsum : ∀ (f : σ → ℝ), (∀ y, 0 ≤ f y) → ∀ x, ((g x).im : ℂ) = ∑ y, (f y : ℂ) * w y →
      ∑ y, f y ≤ R ^ 4 * h ^ 2 := by
    intro f hf x hfx
    have h1 : (g x).im = ∑ y, f y * wr y := by
      apply Complex.ofReal_injective
      rw [hfx]
      push_cast
      rfl
    have h2 : (∑ y, f y) * k⁻¹ ≤ R ^ 2 := by
      rw [Finset.sum_mul]
      exact (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hwk y) (hf y)).trans (h1 ▸ (hg x).2)
    rw [mul_inv_le_iff₀ hk0] at h2
    calc ∑ y, f y ≤ R ^ 2 * k := h2
      _ = R ^ 4 * h ^ 2 := by rw [hk]; ring
  have hrows : ∀ x, ∑ y, ‖twoRes G Gᴴ x y‖ ≤ R ^ 4 * h ^ 2 := by
    intro x
    simp only [(hentry _ _).1]
    refine hsum _ (fun y => QD.Lib.Resolvent.blockSq_nonneg G x y) x ?_
    simpa only [(hentry _ _).2] using hW1 x
  have hcols : ∀ y, ∑ x, ‖twoRes G Gᴴ x y‖ ≤ R ^ 4 * h ^ 2 := by
    intro y
    simp only [(hentry _ _).1]
    refine hsum _ (fun x => QD.Lib.Resolvent.blockSq_nonneg G x y) y ?_
    simpa only [(hentry _ _).2] using hW2 y
  intro G' hG'
  refine ⟨(hXX G' hG').1.trans_le hnorm, fun x => ⟨hsite G' hG' x, ?_⟩, ?_⟩
  · have h1 : G'ᴴ ∈ ({G, Gᴴ} : Set (Matrix (σ × Fin M) (σ × Fin M) ℂ)) := by
      rcases hG' with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (Matrix.conjTranspose_conjTranspose G)
    have h2 := hsite _ h1 x
    rwa [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      conjTranspose_siteProj] at h2
  · rcases hG' with rfl | rfl
    · exact ⟨hrows, hcols⟩
    · rw [Matrix.conjTranspose_conjTranspose]
      refine ⟨fun x => ?_, fun y => ?_⟩
      · simp only [twoRes_swap Gᴴ G x]
        exact hcols x
      · simp only [fun x => twoRes_swap Gᴴ G x y]
        exact hrows y

omit [DecidableEq σ] in
/-- The Euclidean norm of a column of the matrix of squared block norms, under (7.1) for one orientation. -/
private lemma sqrt_sum_block_le {G : Matrix (σ × Fin M) (σ × Fin M) ℂ} {υ h : ℝ} (y : σ)
    (hG : ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ → √(∑ x, M3.columnWeight G y ψ x ^ 2) ≤ υ * h) :
    √(∑ x, ‖block G x y‖ ^ 4) ≤ M * υ * h := by
  set e : Fin M → Fin M → ℂ := fun o => Pi.single o 1 with he
  have hunit : ∀ o, M3.IsUnitVec (e o) := by
    intro o
    unfold M3.IsUnitVec M3.euclidNormSq
    rw [Finset.sum_eq_single o (fun b _ hb => by simp [he, hb]) (by simp)]
    simp [he]
  let v : Fin M → EuclideanSpace ℝ σ := fun o => WithLp.toLp 2 fun x => M3.columnWeight G y (e o) x
  have hv : ∀ o, ‖v o‖ ≤ υ * h := by
    intro o
    rw [EuclideanSpace.norm_eq]
    simpa only [v, Real.norm_eq_abs, sq_abs] using hG _ (hunit o)
  have hsum : ‖∑ o, v o‖ ≤ M * υ * h := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun o _ => hv o).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  refine le_trans ?_ hsum
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)
  have h1 : ‖block G x y‖ ^ 2 ≤ ∑ o, M3.columnWeight G y (e o) x := by
    refine (QD.Lib.MatrixNorms.norm_sq_le_sum _).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    unfold M3.columnWeight M3.euclidNormSq
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he, Matrix.mulVec_single_one]
    rfl
  have h2 : (∑ o, v o) x = ∑ o, M3.columnWeight G y (e o) x := by
    simp [v]
  rw [h2, Real.norm_eq_abs, sq_abs, show ‖block G x y‖ ^ 4 = (‖block G x y‖ ^ 2) ^ 2 by ring]
  exact pow_le_pow_left₀ (sq_nonneg _) h1 2

end site

/-- The numerics of the bound of Lemma 5.4 under `log(n + M) ≤ R`. -/
private lemma bound_le {n M : ℕ} (hM : 1 ≤ M) {R : ℝ} (hR : 1 ≤ R) (hlog : Real.log ((n : ℝ) + M) ≤ R) :
    (⌈Real.logb 2 (((n ^ 3 : ℕ) : ℝ) + 1)⌉ : ℝ) * R ^ 4 + 1 ≤ 7 * R ^ 10 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h1 : Real.log (((n ^ 3 : ℕ) : ℝ) + 1) ≤ 3 * R := by
    have h2 : (((n ^ 3 : ℕ) : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 3 := by
      push_cast
      have : (0 : ℝ) ≤ 3 * n ^ 2 + 3 * n := by positivity
      linear_combination this
    refine (Real.log_le_log (by positivity) h2).trans ?_
    rw [Real.log_pow]
    have h3 : Real.log ((n : ℝ) + 1) ≤ R := (Real.log_le_log (by positivity) (by linarith)).trans hlog
    push_cast
    linarith
  have h4 : Real.logb 2 (((n ^ 3 : ℕ) : ℝ) + 1) ≤ 5 * R := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
    have := Real.log_two_gt_d9
    nlinarith
  have h5 : (⌈Real.logb 2 (((n ^ 3 : ℕ) : ℝ) + 1)⌉ : ℝ) ≤ 6 * R := by
    have := Int.ceil_lt_add_one (Real.logb 2 (((n ^ 3 : ℕ) : ℝ) + 1))
    linarith
  have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ R ^ 4 by positivity)
  have h7 : R ^ 5 ≤ R ^ 10 := pow_le_pow_right₀ hR (by norm_num)
  have h8 : (1 : ℝ) ≤ R ^ 10 := one_le_pow₀ hR
  have h9 : 6 * R * R ^ 4 = 6 * R ^ 5 := by ring
  linarith

theorem proof : QD.M1Inverse.Stmt → QD.M1Ward.Stmt → QD.Stability.Stmt → QD.WalkScalarClaim.Stmt → QD.M3Ward.Stmt := by
  intro hInv hWard _ hWalk cstar hc0 hc1 a b ha hab hb
  obtain ⟨c₀, C₀, hc₀, _, hone, htwo⟩ := hWalk a b ha hab hb
  set c' : ℝ := min c₀ 1 with hc'
  have hc'0 : 0 < c' := lt_min hc₀ one_pos
  have h16 : 0 < 16 / c' := by positivity
  refine ⟨14, 16 / c' + 2, 1 / 4, by norm_num, by linarith, by norm_num, ?_⟩
  intro ν₀ hν _ L hL ε₂ hε hε' n Λ hcube c hlow hdeg M hM H' hH s hs0 hs1 E η hE hη0 hη1 g hbr S z G τ h m
  have hc : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hlow x j)
  have hS : ∀ x y : Λ, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg hc hdeg
  have hrow : ∀ x : Λ, ∑ y, S x y = 1 := QD.Lib.Walk.walkMatrix_row_sum
  rcases isEmpty_or_nonempty Λ with hΛ | hΛ
  · refine ⟨fun R _ _ _ => ⟨⟨?_, ?_⟩, fun G' _ => ⟨?_, fun x => hΛ.elim x, fun x => hΛ.elim x, fun x => hΛ.elim x⟩⟩,
      fun _ G' _ => ⟨?_, ?_, fun x => hΛ.elim x⟩, fun _ _ => ⟨fun x => hΛ.elim x, fun x => hΛ.elim x⟩⟩
    · rw [Subsingleton.elim (_ - _) 0]
      exact Matrix.PosSemidef.zero
    · rw [Subsingleton.elim (_ - _) 0]
      exact Matrix.PosSemidef.zero
    · change ‖G'‖ ≤ _
      rw [Subsingleton.elim G' 0, norm_zero]
      positivity
    · exact isUnit_of_subsingleton _
    · change ‖traceSolve S s G'‖ ≤ 2
      rw [Subsingleton.elim (traceSolve S s G') 0, norm_zero]
      norm_num
  have hbox : IsBox Λ := by
    obtain ⟨a₀, hΛa⟩ := hcube
    obtain ⟨⟨x, hx⟩⟩ := hΛ
    rw [hΛa, cube, box, Finset.mem_Icc] at hx
    exact ⟨_, _, hx.1.trans hx.2, hΛa⟩
  have hcard : Fintype.card Λ = n ^ 3 := by
    obtain ⟨a₀, hΛa⟩ := hcube
    rw [Fintype.card_coe, hΛa, cube, box, Pi.card_Icc]
    simp only [Int.card_Icc]
    have : ∀ i, (a₀ i + (n : ℤ) + 1 - (a₀ i + 1)).toNat = n := fun i => by omega
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- the branch
  have hτ0 : 0 ≤ τ := sub_nonneg.2 hs1
  have hbr' : (0 < η ∧ IsUpperSolution H' S s z g) ∨ (η = 0 ∧ IsPositiveBranch H' S s E g) := by
    rcases hbr with h1 | h1
    · exact Or.inl ⟨h1.1, h1⟩
    · exact Or.inr h1
  have hsol : SolvesShifted H' S s z g := by
    rcases hbr' with ⟨_, h1⟩ | ⟨h0, h1⟩
    · exact h1.2.1
    · have hz : z = (E : ℂ) := Complex.ext rfl h0
      rw [hz]
      exact h1.2.1
  have hητ : 0 < τ + η := by
    rcases hbr' with ⟨h1, _⟩ | ⟨_, h1⟩
    · linarith
    · have : 0 < τ := sub_pos.2 h1.1
      linarith
  have hh : 0 < h := Real.rpow_pos_of_pos hητ _
  have hh2 : h ^ 2 = (τ + η)⁻¹ := by
    change ((τ + η) ^ (-(1 / 2 : ℝ))) ^ 2 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hητ.le]
    norm_num [Real.rpow_neg_one]
  have hward : ∀ R : ℝ, 1 ≤ R → (∀ x, ‖block G x x‖ ≤ R ^ 2) →
      (∀ x, (R ^ 2)⁻¹ ≤ (g x).im ∧ (g x).im ≤ R ^ 2) → _ := fun R hR hblock hg =>
    ward_bounds (M := M) hS hrow (G := G) (g := g) hη0 hτ0 hh hh2 hR
      (fun hw => by
        obtain ⟨h1, h2, _, h3, h4⟩ := hWard cstar hc0 hc1 Λ hbox c hlow hdeg M (by omega) H' hH s hs0 hs1 z hη0 g hsol hw
        exact ⟨h1, h2, h3, h4⟩) hblock hg
  refine ⟨fun R hR hblock hg => hward R hR (fun x => hblock x x) hg, ?_,
    fun υ hfour => ⟨fun x => ?_, fun y => ?_⟩⟩
  rotate_left
  · have h1 := sqrt_sum_block_le (G := Gᴴ) (υ := υ) (h := h) x (fun ψ hψ => hfour Gᴴ (Or.inr rfl) x ψ hψ)
    have h2 : ∀ y, ‖block Gᴴ y x‖ = ‖block G x y‖ := by
      intro y
      have : block Gᴴ y x = (block G x y)ᴴ := rfl
      rw [this, Matrix.l2_opNorm_conjTranspose]
    simp only [h2] at h1
    exact h1
  · exact sqrt_sum_block_le (G := G) (υ := υ) (h := h) y (fun ψ hψ => hfour G (Or.inl rfl) y ψ hψ)
  -- the inverse
  intro hdata G' hG'
  obtain ⟨hlog, hL2, hblock, hg, _, hXK⟩ := hdata
  set R : ℝ := M3.lengthR L ν₀ with hRdef
  have hLpos : 0 < L := by linarith
  have hR : 1 ≤ R := Real.one_le_rpow (by linarith) hν.le
  set X : Matrix Λ Λ ℂ := twoRes G G with hX
  -- the walk resolvent of equal signs
  have hm : c₀ ≤ |m.im| ∧ ‖m‖ ≤ 1 := by
    obtain ⟨h1, _, _, h2⟩ := hone E η hE hη0 hη1 true
    exact ⟨h1, h2⟩
  have hm0 : m ≠ 0 := by
    intro h0
    have h1 := hm.1
    rw [h0, Complex.zero_im, abs_zero] at h1
    linarith
  have hK : ‖walkKernel S s m m‖ ≤ c'⁻¹ := by
    have h2 := htwo E E η hE hE hη0 hη1 true true s hs0 hs1
    obtain ⟨_, hbox2, _, hre⟩ := h2
    obtain ⟨hpsd, hpsd1, _, _, heq⟩ := hbox2 cstar hc0 hc1 Λ hbox c hlow hdeg
    have hunit : IsUnit (1 - ((s : ℂ) / walkLambda m m) • cplx S) := (heq rfl).1
    have hre' : ((s : ℂ) / walkLambda m m).re ≤ 1 - c₀ := hre rfl
    set μ : ℂ := (s : ℂ) / walkLambda m m with hμ
    have hlam : walkLambda m m ≠ 0 := inv_ne_zero (mul_ne_zero hm0 hm0)
    have hinv := norm_inv_one_sub_smul_le hpsd hpsd1 hc'0 (min_le_right _ _)
      (hre'.trans (sub_le_sub_left (min_le_left _ _) 1)) hunit
    have hfac : walkLambda m m • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S = walkLambda m m • (1 - μ • cplx S) := by
      rw [smul_sub, smul_smul, hμ, mul_div_cancel₀ _ hlam]
    have hinv' : walkKernel S s m m = (walkLambda m m)⁻¹ • (1 - μ • cplx S)⁻¹ := by
      rw [walkKernel, hfac]
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam, one_smul,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)]
    have hl1 : ‖(walkLambda m m)⁻¹‖ ≤ 1 := by
      rw [walkLambda, inv_inv, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hm.2).trans hm.2
    rw [hinv', norm_smul]
    exact (mul_le_mul hl1 hinv (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hSn : ‖cplx S‖ ≤ 1 := by
    obtain ⟨_, _, _, h1, _⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hc hdeg
    exact h1
  have hXn : ‖X‖ ≤ ε₂ * h ^ 2 + c'⁻¹ := by
    have h1 : ‖X - walkKernel S s m m‖ ≤ ε₂ * h ^ 2 := hXK
    have h2 := norm_le_norm_add_norm_sub' X (walkKernel S s m m)
    linarith
  have hsmall : τ * (ε₂ * h ^ 2 + c'⁻¹) ≤ 1 / 2 := by
    have h1 : τ * h ^ 2 ≤ 1 := by
      rw [hh2, ← div_eq_mul_inv, div_le_one hητ]
      linarith
    have h2 : τ * (ε₂ * h ^ 2) ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_left h1 hε.le
      linear_combination this + hε'
    have h3 : τ + η ≤ 4 / L ^ 2 := by
      have h4 : (L / 2) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (by positivity) hL2 2
      rw [hh2] at h4
      have h5 := inv_anti₀ (by positivity) h4
      rw [inv_inv] at h5
      refine h5.trans_eq ?_
      field_simp
      ring
    have h6 : 4 / L ^ 2 ≤ c' / 4 := by
      have h7 : 16 / c' ≤ L := by linarith
      rw [div_le_iff₀ hc'0] at h7
      have h8 : L * 1 ≤ L * L := mul_le_mul_of_nonneg_left (by linarith) hLpos.le
      have h9 := mul_le_mul_of_nonneg_right h8 hc'0.le
      rw [div_le_iff₀ (by positivity)]
      linear_combination (1 / 4) * h7 + (1 / 4) * h9
    have h10 : τ * c'⁻¹ ≤ 1 / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hc'0]
      linarith
    rw [mul_add]
    linarith
  have hY : ∀ X' : Matrix Λ Λ ℂ, ‖X'‖ = ‖X‖ → ‖(τ : ℂ) • (X' * cplx S)‖ ≤ 1 / 2 := by
    intro X' hX'
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hτ0) hsmall
    refine (norm_mul_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) hSn).trans (hX' ▸ hXn)
  have hneu : ∀ Y : Matrix Λ Λ ℂ, ‖Y‖ ≤ 1 / 2 → IsUnit (1 - Y) ∧ ‖(1 - Y)⁻¹‖ ≤ 2 := by
    intro Y hYn
    have := QD.Lib.Walk.isUnit_and_norm_inv_le (A := Y) (a := 1) (q := 1 / 2) hYn (by norm_num)
    rw [one_smul, norm_one] at this
    norm_num at this
    exact this
  have hconj : twoRes Gᴴ Gᴴ = Xᴴ := by
    ext x y
    rw [twoRes_conj_conj, Matrix.conjTranspose_apply, Complex.star_def, hX, twoRes_swap G G x y]
  have hX' : ‖twoRes G' G'‖ = ‖X‖ := by
    rcases hG' with rfl | rfl
    · rfl
    · rw [hconj, Matrix.l2_opNorm_conjTranspose]
  obtain ⟨hu, h2⟩ := hneu _ (hY _ hX')
  refine ⟨hu, h2, fun x y => ?_⟩
  -- row and column sums
  obtain ⟨_, _, hsums⟩ := hInv cstar hc0 hc1 Λ hbox c hlow hdeg M (by omega) H' hH s hs0 hs1 E η hη0 g hbr' (hY X rfl)
  have hratio : ∀ x y : Λ, (g x).im ≤ R ^ 4 * (g y).im := by
    intro x y
    refine (hg x).2.trans ?_
    have h1 := mul_le_mul_of_nonneg_left (hg y).1 (show 0 ≤ R ^ 4 by positivity)
    have h3 : R ^ 4 * (R ^ 2)⁻¹ = R ^ 2 := by
      have : R ≠ 0 := by positivity
      field_simp
    linarith
  obtain ⟨hr, hcol⟩ := hsums _ hratio
  have hentry : ∀ x y, ‖traceSolve S s G' x y‖ = ‖(1 - (τ : ℂ) • (X * cplx S))⁻¹ x y‖ := by
    rcases hG' with rfl | rfl
    · exact fun _ _ => rfl
    · intro x y
      have h1 : 1 - (τ : ℂ) • (twoRes Gᴴ Gᴴ * cplx S) = ((1 - (τ : ℂ) • (X * cplx S))ᵀ)ᴴ := by
        ext i j
        simp only [hconj, Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.mul_apply, Matrix.one_apply, smul_eq_mul, star_sub, star_mul', star_sum, apply_ite star, star_one,
          star_zero, cplx, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, hX, twoRes_swap G G i]
      change ‖(1 - (τ : ℂ) • (twoRes Gᴴ Gᴴ * cplx S))⁻¹ x y‖ = _
      rw [h1, ← Matrix.conjTranspose_nonsing_inv, ← Matrix.transpose_nonsing_inv, Matrix.conjTranspose_apply,
        Matrix.transpose_apply, norm_star]
  simp only [hentry]
  have hb' := bound_le (n := n) hM hR hlog
  rw [← hcard] at hb'
  have h1 := (hr x).trans hb'
  have h3 := (hcol y).trans hb'
  linarith

end QD.M3Ward
