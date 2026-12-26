module

public import QD.Proofs.ContinuationCoefficients.Feedback
public import QD.Lib.Eigenbasis

/-!
# Lemma 11.4, Step 3: the drift

 .
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.ContinuationCoefficients

open QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma dot_twoRes_mulVec (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (c g : Λ → ℂ) :
    c ⬝ᵥ (twoRes A B *ᵥ g) = (M : ℂ)⁻¹ * (orbDiag c * (A * orbDiag g * B)).trace := by
  have e : (orbDiag c * (A * orbDiag g * B)).trace = ∑ x, c x * ∑ a : Fin M, (A * orbDiag g * B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x, a) (x, a) := by
    unfold Matrix.trace
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, orbDiag, Matrix.diagonal_mul]
  rw [e, Finset.mul_sum]
  unfold dotProduct
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← QD.Lib.siteTrace_mul_orbDiag_mul]
  unfold siteTrace
  ring

lemma nv_sq (f : Λ → ℂ) : nv f ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
  unfold nv
  rw [EuclideanSpace.norm_sq_eq]

namespace Bulk

variable {S : Matrix Λ Λ ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s R h υ : ℝ} (D : Bulk S G s R h υ)

include D

/-- The bound for `T = ∑_ι D_ι Y V_ι`. -/
lemma hs2_T_le (hsum : ∑ b : Root Λ, rootMatrix S b = S) (w : CubeDirection Λ M → Λ → ℂ) {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hrows : ∀ x, ∑ ι, ‖w ι x‖ ^ 2 ≤ Φ)
    (hcols : ∀ y : Λ, ∀ [DecidablePred fun ι : CubeDirection Λ M => ι.root ∈ rootsAt y],
      ∑ ι : CubeDirection Λ M with ι.root ∈ rootsAt y, ∑ x, ‖w ι x‖ ^ 2 ≤ Φ) (g : Λ → ℂ) :
    hs2 (∑ ι : CubeDirection Λ M, orbDiag (w ι) * (G * orbDiag g * Gᴴ) * direction S ι) ≤
      128 * Φ * (M : ℝ) ^ 2 * h ^ 4 * ∑ x, ‖g x‖ ^ 2 := by
  classical
  set Y := G * orbDiag g * Gᴴ with hY
  set T := ∑ ι : CubeDirection Λ M, orbDiag (w ι) * Y * direction S ι with hT
  set Qa : Λ → Λ → ℝ := fun x y => ∑ ι : CubeDirection Λ M with ι.root ∈ rootsAt y, ‖w ι x‖ ^ 2 with hQa
  have hQa0 : ∀ x y, 0 ≤ Qa x y := fun x y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set Q : Λ → Λ → ℝ := fun x z => ∑ y, Qa x y * S z y with hQ
  have hQ0 : ∀ x z, 0 ≤ Q x z := fun x z => Finset.sum_nonneg fun y _ => mul_nonneg (hQa0 _ _) (D.Snonneg _ _)
  -- one entry block
  have hcon : ∀ (p : Λ × Fin M) (q : Λ × Fin M),
      ∑ ι : CubeDirection Λ M with ι.root ∈ rootsAt q.1, ‖∑ r, Y p r * direction S ι r q‖ ^ 2 ≤
        ∑ r : Λ × Fin M, S r.1 q.1 / M * ‖Y p r‖ ^ 2 := by
    intro p q
    set Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun q' r => if q' = q then Y p r else 0 with hZ
    have e : ∀ ι : CubeDirection Λ M, ∑ r, ∑ q', direction S ι r q' * Z q' r = ∑ r, Y p r * direction S ι r q := by
      intro ι
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [hZ, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact mul_comm _ _
    have h1 := sum_norm_sq_contraction D.Snonneg D.Ssymm (M := M) (rootsAt q.1) Z
    simp only [e] at h1
    refine le_trans (le_of_eq (Finset.sum_congr (by ext; simp) fun _ _ => rfl)) (h1.le.trans ?_)
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Finset.sum_eq_single q]
    · have e2 : Z q r = Y p r := by simp [hZ]
      rw [e2]
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (sq_nonneg _)
      have hall : ∑ b : Root Λ, rootMatrix S b r.1 q.1 = S r.1 q.1 := by
        conv_rhs => rw [← hsum]
        rw [Matrix.sum_apply]
      exact hall ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun b _ _ => rootMatrix_nonneg' D.Snonneg b _ _
    · intro q' _ hq'
      have : Z q' r = 0 := by simp [hZ, hq']
      simp [this]
    · simp
  have hentry : ∀ (x : Λ) (a : Fin M) (q : Λ × Fin M), ‖T (x, a) q‖ ^ 2 ≤
      Qa x q.1 * ∑ r : Λ × Fin M, S r.1 q.1 / M * ‖Y (x, a) r‖ ^ 2 := by
    intro x a q
    have e : T (x, a) q = ∑ ι : CubeDirection Λ M with ι.root ∈ rootsAt q.1,
        w ι x * ∑ r, Y (x, a) r * direction S ι r q := by
      have e1 : T (x, a) q = ∑ ι : CubeDirection Λ M, w ι x * ∑ r, Y (x, a) r * direction S ι r q := by
        rw [hT, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun ι _ => ?_
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [orbDiag, Matrix.diagonal_mul, mul_assoc]
      rw [e1]
      symm
      refine Finset.sum_filter_of_ne fun ι _ hne => ?_
      rw [mem_rootsAt]
      obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
      exact touches_of_direction_ne_zero ι r q (right_ne_zero_of_mul hr)
    have h1 : ‖T (x, a) q‖ ≤ ∑ ι : CubeDirection Λ M with ι.root ∈ rootsAt q.1,
        ‖w ι x‖ * ‖∑ r, Y (x, a) r * direction S ι r q‖ := by
      rw [e]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_mul _ _).le)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
    exact mul_le_mul_of_nonneg_left (hcon (x, a) q) (hQa0 _ _)
  have hM := D.M0
  have h1 : hs2 T ≤ ∑ x, ∑ z, Q x z * blk Y x z := by
    unfold hs2
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x _ => ?_
    have h2 : ∑ a : Fin M, ∑ q, ‖T (x, a) q‖ ^ 2 ≤
        ∑ a : Fin M, ∑ q : Λ × Fin M, Qa x q.1 * ∑ r : Λ × Fin M, S r.1 q.1 / M * ‖Y (x, a) r‖ ^ 2 :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun q _ => hentry x a q
    refine h2.trans (le_of_eq ?_)
    have hin : ∀ (a : Fin M) (y : Λ), ∑ r : Λ × Fin M, S r.1 y / M * ‖Y (x, a) r‖ ^ 2 =
        ∑ z, S z y / M * ∑ b, ‖Y (x, a) (z, b)‖ ^ 2 := by
      intro a y
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]
    have hq : ∀ a : Fin M, ∑ q : Λ × Fin M, Qa x q.1 * ∑ r : Λ × Fin M, S r.1 q.1 / M * ‖Y (x, a) r‖ ^ 2 =
        ∑ y, ∑ z, Qa x y * S z y * ∑ b, ‖Y (x, a) (z, b)‖ ^ 2 := by
      intro a
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hin, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have := hM.ne'
      field_simp
    simp only [hq]
    rw [Finset.sum_comm]
    simp only [hQ, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.mul_sum]
    rfl
  have hrowQ : ∀ x, ∑ z, Q x z ≤ 2 * Φ := by
    intro x
    have h2 : ∑ z, Q x z = ∑ y, Qa x y := by
      simp only [hQ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum]
      have : ∑ z, S z y = 1 := by
        rw [← D.Srow y]
        exact Finset.sum_congr rfl fun z _ => D.Ssymm _ _
      rw [this, mul_one]
    rw [h2]
    have h3 : ∑ y, Qa x y =
        ∑ ι : CubeDirection Λ M, ∑ _y ∈ Finset.univ.filter (fun y : Λ => ι.root ∈ rootsAt y), ‖w ι x‖ ^ 2 :=
      Finset.sum_comm' (by simp)
    have h4 : ∀ ι : CubeDirection Λ M,
        (∑ _y ∈ Finset.univ.filter (fun y : Λ => ι.root ∈ rootsAt y), ‖w ι x‖ ^ 2) ≤ 2 * ‖w ι x‖ ^ 2 := fun ι =>
      sum_rootsAt_sum_le ι.root (sq_nonneg _) _ fun y hy => mem_rootsAt.1 (Finset.mem_filter.1 hy).2
    rw [h3]
    refine (Finset.sum_le_sum fun ι _ => h4 ι).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrows x) zero_le_two
  have hcolQ : ∀ z, ∑ x, Q x z ≤ 2 * Φ := by
    intro z
    have h2 : ∑ x, Q x z = ∑ y, S z y * ∑ x, Qa x y := by
      simp only [hQ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    have h3 : ∀ y, ∑ x, Qa x y ≤ Φ := by
      intro y
      simp only [hQa]
      rw [Finset.sum_comm]
      exact hcols y
    rw [h2]
    refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h3 y) (D.Snonneg z y)).trans ?_
    rw [← Finset.sum_mul, D.Srow, one_mul]
    linarith
  have hblk : ∀ x z, blk Y x z ≤ (M : ℝ) ^ 2 * (wvec G g x * wvec G g z) := fun x z =>
    D.blk_product_wvec (fun a b => le_add_of_nonneg_right (blk_nonneg _ _ _)) g x z
  refine h1.trans ?_
  have h2 : ∑ x, ∑ z, Q x z * blk Y x z ≤ (M : ℝ) ^ 2 * ∑ x, ∑ z, Q x z * (wvec G g x * wvec G g z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    exact (mul_le_mul_of_nonneg_left (hblk x z) (hQ0 x z)).trans (le_of_eq (by ring))
  have h3 := sum_schur_le hQ0 hrowQ hcolQ (wvec G g)
  have h4 := D.sum_wvec_sq_le g
  refine h2.trans ?_
  have := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * Φ)))
    (sq_nonneg (M : ℝ))
  exact this.trans (le_of_eq (by ring))

omit D in
/-- `‖∑_ι D_ι Y D_ι^*‖_HS ≤ Φ ‖Y‖_HS`. -/
lemma hs2_diag_le (w : CubeDirection Λ M → Λ → ℂ) {Φ : ℝ} (hrows : ∀ x, ∑ ι, ‖w ι x‖ ^ 2 ≤ Φ)
    (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    hs2 (∑ ι : CubeDirection Λ M, orbDiag (w ι) * Y * (orbDiag (w ι))ᴴ) ≤ Φ ^ 2 * hs2 Y := by
  have hk : ∀ x y : Λ, ‖∑ ι : CubeDirection Λ M, w ι x * conj (w ι y)‖ ≤ Φ := by
    intro x y
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ ι : CubeDirection Λ M, ‖w ι x * conj (w ι y)‖ ≤ ‖w ι x‖ ^ 2 / 2 + ‖w ι y‖ ^ 2 / 2 := by
      intro ι
      rw [norm_mul, RCLike.norm_conj]
      have := two_mul_le_add_sq ‖w ι x‖ ‖w ι y‖
      linarith
    refine (Finset.sum_le_sum fun ι _ => h1 ι).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    have := hrows x
    have := hrows y
    linarith
  unfold hs2
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  have e : (∑ ι : CubeDirection Λ M, orbDiag (w ι) * Y * (orbDiag (w ι))ᴴ :
        Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p q =
      (∑ ι : CubeDirection Λ M, w ι p.1 * conj (w ι q.1)) * Y p q := by
    rw [Matrix.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [orbDiag, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply,
      starRingEnd_apply]
    ring
  rw [e, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hk _ _) 2) (sq_nonneg _)

/-- The drift of `X⁺`, from the bounds on `Υ` in the two orientations and on the coefficients `w_ι = S f_ι`. -/
lemma drift_le (hsum : ∑ b : Root Λ, rootMatrix S b = S) (w : CubeDirection Λ M → Λ → ℂ) {k : ℝ}
    (hk : 0 ≤ k) (hrows : ∀ x, ∑ ι, ‖w ι x‖ ^ 2 ≤ (k * R ^ 11 * (υ * h)) ^ 2)
    (hcols : ∀ y : Λ, ∀ [DecidablePred fun ι : CubeDirection Λ M => ι.root ∈ rootsAt y],
      ∑ ι : CubeDirection Λ M with ι.root ∈ rootsAt y, ∑ x, ‖w ι x‖ ^ 2 ≤ (k * R ^ 11 * (υ * h)) ^ 2)
    {U U' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {CA : ℝ} (hCA : 0 ≤ CA) (hU : ‖U‖ ≤ CA * R ^ 150 * υ)
    (hU' : ‖U'‖ ≤ CA * R ^ 150 * υ) :
    ‖twoRes (G * U * G) Gᴴ + twoRes G (Gᴴ * U' * Gᴴ) +
        ∑ ι : CubeDirection Λ M,
          (twoRes (G * (direction S ι - ((1 - s : ℝ) : ℂ) • orbDiag (w ι)) * G)
              (Gᴴ * (direction S ι - ((1 - s : ℝ) : ℂ) • orbDiag (w ι))ᴴ * Gᴴ) -
            twoRes (G * direction S ι * G) (Gᴴ * direction S ι * Gᴴ))‖ ≤
      (2 * CA + 24 * k + k ^ 2) * R ^ 156 * υ * h ^ 4 := by
  have hM := D.M0
  have hR0 : 0 ≤ R := zero_le_one.trans D.R1
  have hh : 0 ≤ h := zero_le_one.trans D.h1
  have hυ := D.υ0.le
  have hτ0 := D.τ0
  refine norm_le_of_dot (by positivity) fun f g => ?_
  set c : Λ → ℂ := star f with hc
  set τ : ℝ := 1 - s with hτ
  set Φ : ℝ := (k * R ^ 11 * (υ * h)) ^ 2 with hΦ
  have hΦ0 : 0 ≤ Φ := sq_nonneg _
  set F : ℝ := nv f with hF
  set E : ℝ := nv g with hE
  have hF0 : 0 ≤ F := norm_nonneg _
  have hE0 : 0 ≤ E := norm_nonneg _
  have hcn : ∑ x, ‖c x‖ ^ 2 = F ^ 2 := by
    rw [hF, nv_sq, hc]
    simp only [Pi.star_apply, norm_star]
  have hgn : ∑ x, ‖g x‖ ^ 2 = E ^ 2 := (nv_sq g).symm
  have hsgn : ∑ x, ‖(star g) x‖ ^ 2 = E ^ 2 := by
    rw [← hgn]
    simp only [Pi.star_apply, norm_star]
  set Y := G * orbDiag g * Gᴴ with hY
  set C : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbDiag c with hC
  set Z := Gᴴ * C * G with hZ
  set T := ∑ ι : CubeDirection Λ M, orbDiag (w ι) * Y * direction S ι with hT
  set T₁ := ∑ ι : CubeDirection Λ M, orbDiag (w ι) * (G * orbDiag (star g) * Gᴴ) * direction S ι with hT₁
  set Qd := ∑ ι : CubeDirection Λ M, orbDiag (w ι) * Y * (orbDiag (w ι))ᴴ with hQd
  -- Hilbert–Schmidt bounds
  set y0 : ℝ := √(M * R ^ 8 * h ^ 6) with hy0
  have hy00 : 0 ≤ y0 := Real.sqrt_nonneg _
  have hy02 : y0 ^ 2 = M * R ^ 8 * h ^ 6 := Real.sq_sqrt (by positivity)
  have hYs : hs2 Y ≤ (y0 * E) ^ 2 := by
    rw [mul_pow, hy02, ← hgn]
    exact hs2_product D.norm D.sum_blk_col g
  have hCG : ∀ c' : Λ → ℂ, hs2 (orbDiag c' * G) ≤ M * (R ^ 2 * h) ^ 2 * ∑ x, ‖c' x‖ ^ 2 := by
    intro c'
    rw [hs2_orbDiag_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_comm (M * (R ^ 2 * h) ^ 2)]
    exact mul_le_mul_of_nonneg_left (D.sum_blk_row x) (sq_nonneg _)
  have hCGs : hs2 (C * G) ≤ (√(M * (R ^ 2 * h) ^ 2) * F) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← hcn]
    exact hCG c
  have hGn : ‖Gᴴ‖ ≤ R ^ 2 * h ^ 2 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact D.norm
  have hZs : hs2 Z ≤ (y0 * F) ^ 2 := by
    rw [hZ, Matrix.mul_assoc]
    refine (hs2_mul_le _ _).trans ?_
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hGn 2) (hCG c) (hs2_nonneg _) (sq_nonneg _)).trans ?_
    rw [mul_pow y0, hy02, hcn]
    exact le_of_eq (by ring)
  have hGCs : hs2 (Gᴴ * C) ≤ (√(M * (R ^ 2 * h) ^ 2) * F) ^ 2 := by
    have e : Gᴴ * C = (orbDiag (star c) * G)ᴴ := by
      rw [Matrix.conjTranspose_mul, QD.Lib.orbDiag_star, Matrix.conjTranspose_conjTranspose]
    rw [e, hs2_conjTranspose, mul_pow, Real.sq_sqrt (by positivity), ← hcn]
    refine (hCG (star c)).trans (le_of_eq ?_)
    simp only [Pi.star_apply, norm_star]
  set t0 : ℝ := √(128 * Φ * (M : ℝ) ^ 2 * h ^ 4) with ht0
  have ht00 : 0 ≤ t0 := Real.sqrt_nonneg _
  have ht02 : t0 ^ 2 = 128 * Φ * (M : ℝ) ^ 2 * h ^ 4 := Real.sq_sqrt (by positivity)
  have hTs : hs2 T ≤ (t0 * E) ^ 2 := by
    rw [mul_pow, ht02, ← hgn]
    exact D.hs2_T_le hsum w hΦ0 hrows hcols g
  have hT₁s : hs2 T₁ ≤ (t0 * E) ^ 2 := by
    rw [mul_pow, ht02, ← hsgn]
    exact D.hs2_T_le hsum w hΦ0 hrows hcols (star g)
  have hQs : hs2 Qd ≤ (Φ * (y0 * E)) ^ 2 := by
    rw [mul_pow]
    exact (hs2_diag_le w hrows Y).trans (mul_le_mul_of_nonneg_left hYs (sq_nonneg _))
  have htr : ∀ (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (a b : ℝ), 0 ≤ a → 0 ≤ b → hs2 A ≤ a ^ 2 → hs2 B ≤ b ^ 2 →
      ‖(A * B).trace‖ ≤ a * b := by
    intro A B a b ha hb hA hB
    exact (norm_trace_mul_le A B).trans (mul_le_mul ((Real.sqrt_le_left ha).2 hA) ((Real.sqrt_le_left hb).2 hB)
      (Real.sqrt_nonneg _) ha)
  -- the identity
  have hV : ∀ ι : CubeDirection Λ M, (direction S ι)ᴴ = direction S ι := fun ι =>
    QD.Lib.Direction.isHermitian_direction S ι
  have hT' : ∑ ι : CubeDirection Λ M, direction S ι * Y * (orbDiag (w ι))ᴴ = T₁ᴴ := by
    rw [hT₁, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hV, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ← QD.Lib.orbDiag_star (star g), star_star, hY]
    simp only [Matrix.mul_assoc]
  have t1 : (C * (G * U * G * orbDiag g * Gᴴ)).trace = (U * Y * (C * G)).trace := by
    have e : C * (G * U * G * orbDiag g * Gᴴ) = (C * G) * (U * Y) := by
      simp only [hY, Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm]
  have t2 : (C * (G * orbDiag g * (Gᴴ * U' * Gᴴ))).trace = (U' * (Gᴴ * C) * Y).trace := by
    have e : C * (G * orbDiag g * (Gᴴ * U' * Gᴴ)) = (C * Y) * (U' * Gᴴ) := by
      simp only [hY, Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm]
    have e2 : U' * Gᴴ * (C * Y) = (U' * (Gᴴ * C)) * Y := by simp only [Matrix.mul_assoc]
    rw [e2]
  have quad : ∀ A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      (C * (G * A * G * orbDiag g * (Gᴴ * B * Gᴴ))).trace = (Z * (A * Y * B)).trace := by
    intro A B
    have e : C * (G * A * G * orbDiag g * (Gᴴ * B * Gᴴ)) = (C * G * A * Y * B) * Gᴴ := by
      simp only [hY, Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm]
    simp only [hZ, Matrix.mul_assoc]
  have hterm : ∀ ι : CubeDirection Λ M,
      (Z * ((direction S ι - (τ : ℂ) • orbDiag (w ι)) * Y * (direction S ι - (τ : ℂ) • orbDiag (w ι))ᴴ)).trace -
          (Z * (direction S ι * Y * direction S ι)).trace =
        -(τ : ℂ) * (Z * (orbDiag (w ι) * Y * direction S ι)).trace -
          (τ : ℂ) * (Z * (direction S ι * Y * (orbDiag (w ι))ᴴ)).trace +
          (τ : ℂ) ^ 2 * (Z * (orbDiag (w ι) * Y * (orbDiag (w ι))ᴴ)).trace := by
    intro ι
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hV, Complex.star_def, Complex.conj_ofReal]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul]
    ring
  have hquad : ∑ ι : CubeDirection Λ M,
      ((Z * ((direction S ι - (τ : ℂ) • orbDiag (w ι)) * Y * (direction S ι - (τ : ℂ) • orbDiag (w ι))ᴴ)).trace -
          (Z * (direction S ι * Y * direction S ι)).trace) =
      -(τ : ℂ) * (Z * T).trace - (τ : ℂ) * (Z * T₁ᴴ).trace + (τ : ℂ) ^ 2 * (Z * Qd).trace := by
    simp only [hterm]
    rw [← hT']
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Matrix.trace_sum, ← Matrix.trace_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, ← Matrix.mul_sum,
      ← Matrix.mul_sum]
  have key : c ⬝ᵥ ((twoRes (G * U * G) Gᴴ + twoRes G (Gᴴ * U' * Gᴴ) +
        ∑ ι : CubeDirection Λ M,
          (twoRes (G * (direction S ι - (τ : ℂ) • orbDiag (w ι)) * G)
              (Gᴴ * (direction S ι - (τ : ℂ) • orbDiag (w ι))ᴴ * Gᴴ) -
            twoRes (G * direction S ι * G) (Gᴴ * direction S ι * Gᴴ))) *ᵥ g) =
      (M : ℂ)⁻¹ * ((U * Y * (C * G)).trace + (U' * (Gᴴ * C) * Y).trace +
        (-(τ : ℂ) * (Z * T).trace - (τ : ℂ) * (Z * T₁ᴴ).trace + (τ : ℂ) ^ 2 * (Z * Qd).trace)) := by
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec, dotProduct_add, dotProduct_add, dotProduct_sum]
    simp only [Matrix.sub_mulVec, dotProduct_sub, dot_twoRes_mulVec, ← hC, ← mul_sub, ← Finset.mul_sum]
    rw [← mul_add, ← mul_add, t1, t2]
    simp only [quad, hquad]
  rw [key, norm_mul, norm_inv, Complex.norm_natCast]
  -- the four bounds
  have hu : 0 ≤ CA * R ^ 150 * υ := by positivity
  have b1 : ‖(U * Y * (C * G)).trace‖ ≤ CA * R ^ 150 * υ * (y0 * E) * (√(M * (R ^ 2 * h) ^ 2) * F) :=
    norm_trace_mul_mul_le _ _ _ hU (mul_nonneg hy00 hE0) (by positivity) hYs hCGs
  have b2 : ‖(U' * (Gᴴ * C) * Y).trace‖ ≤ CA * R ^ 150 * υ * (√(M * (R ^ 2 * h) ^ 2) * F) * (y0 * E) :=
    norm_trace_mul_mul_le _ _ _ hU' (by positivity) (mul_nonneg hy00 hE0) hGCs hYs
  have b3 : ‖(Z * T).trace‖ ≤ (y0 * F) * (t0 * E) :=
    htr _ _ _ _ (mul_nonneg hy00 hF0) (mul_nonneg ht00 hE0) hZs hTs
  have b4 : ‖(Z * T₁ᴴ).trace‖ ≤ (y0 * F) * (t0 * E) :=
    htr _ _ _ _ (mul_nonneg hy00 hF0) (mul_nonneg ht00 hE0) hZs (by rw [hs2_conjTranspose]; exact hT₁s)
  have b5 : ‖(Z * Qd).trace‖ ≤ (y0 * F) * (Φ * (y0 * E)) :=
    htr _ _ _ _ (mul_nonneg hy00 hF0) (mul_nonneg hΦ0 (mul_nonneg hy00 hE0)) hZs hQs
  have hsqrtM : √(M : ℝ) ≤ R := by
    rw [Real.sqrt_le_left hR0]
    exact D.MR.trans (le_self_pow₀ D.R1 two_ne_zero)
  have hsM : √(M : ℝ) ^ 2 = M := Real.sq_sqrt hM.le
  have hy0e : y0 = √(M : ℝ) * R ^ 4 * h ^ 3 := by
    rw [hy0, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, mul_pow, hsM]
    ring
  have hce : √(M * (R ^ 2 * h) ^ 2) = √(M : ℝ) * (R ^ 2 * h) := by
    rw [Real.sqrt_mul hM.le, Real.sqrt_sq (by positivity)]
  have ht0le : t0 ≤ 12 * (k * R ^ 11 * (υ * h)) * M * h ^ 2 := by
    rw [ht0, Real.sqrt_le_left (by positivity), hΦ]
    have : (0 : ℝ) ≤ (k * R ^ 11 * (υ * h)) ^ 2 * (M : ℝ) ^ 2 * h ^ 4 := by positivity
    nlinarith only [this]
  have hτn : ‖(τ : ℂ)‖ = τ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hτ0]
  have hq : ‖-(τ : ℂ) * (Z * T).trace - (τ : ℂ) * (Z * T₁ᴴ).trace + (τ : ℂ) ^ 2 * (Z * Qd).trace‖ ≤
      2 * τ * ((y0 * F) * (t0 * E)) + τ ^ 2 * ((y0 * F) * (Φ * (y0 * E))) := by
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_sub_le _ _).trans ?_) ?_
    · rw [norm_mul, norm_mul, norm_neg, hτn]
      have := mul_le_mul_of_nonneg_left b3 hτ0
      have := mul_le_mul_of_nonneg_left b4 hτ0
      linarith
    · rw [norm_mul, norm_pow, hτn]
      exact mul_le_mul_of_nonneg_left b5 (sq_nonneg _)
  have hlin1 : (M : ℝ)⁻¹ * (CA * R ^ 150 * υ * (y0 * E) * (√(M * (R ^ 2 * h) ^ 2) * F)) =
      CA * R ^ 156 * υ * h ^ 4 * (F * E) := by
    rw [hy0e, hce]
    have : (M : ℝ)⁻¹ * (√(M : ℝ) * √(M : ℝ)) = 1 := by
      rw [← sq, hsM, inv_mul_cancel₀ hM.ne']
    linear_combination (CA * R ^ 156 * υ * h ^ 4 * (F * E)) * this
  have hquad1 : (M : ℝ)⁻¹ * (2 * τ * ((y0 * F) * (t0 * E))) ≤ 24 * k * R ^ 156 * υ * h ^ 4 * (F * E) := by
    have h1 : (M : ℝ)⁻¹ * (2 * τ * ((y0 * F) * (t0 * E))) ≤
        (M : ℝ)⁻¹ * (2 * τ * ((y0 * F) * (12 * (k * R ^ 11 * (υ * h)) * M * h ^ 2 * E))) := by
      have : 0 ≤ y0 * F := mul_nonneg hy00 hF0
      gcongr
    have e : (M : ℝ)⁻¹ * (2 * τ * ((y0 * F) * (12 * (k * R ^ 11 * (υ * h)) * M * h ^ 2 * E))) =
        24 * k * (√(M : ℝ) * R ^ 15) * υ * h ^ 4 * (τ * h ^ 2) * (F * E) := by
      rw [hy0e]
      have := hM.ne'
      field_simp
      ring
    refine h1.trans (e.le.trans ?_)
    have h2 : √(M : ℝ) * R ^ 15 ≤ R ^ 156 :=
      calc √(M : ℝ) * R ^ 15 ≤ R * R ^ 15 := mul_le_mul_of_nonneg_right hsqrtM (by positivity)
        _ = R ^ 16 := by ring
        _ ≤ R ^ 156 := pow_le_pow_right₀ D.R1 (by norm_num)
    have h3 : 24 * k * (√(M : ℝ) * R ^ 15) * υ * h ^ 4 * (τ * h ^ 2) ≤ 24 * k * R ^ 156 * υ * h ^ 4 * 1 := by
      have : 0 ≤ τ * h ^ 2 := mul_nonneg hτ0 (sq_nonneg _)
      have := D.τh
      gcongr
    rw [mul_one] at h3
    exact mul_le_mul_of_nonneg_right h3 (mul_nonneg hF0 hE0)
  have hquad2 : (M : ℝ)⁻¹ * (τ ^ 2 * ((y0 * F) * (Φ * (y0 * E)))) ≤ k ^ 2 * R ^ 156 * υ * h ^ 4 * (F * E) := by
    have e : (M : ℝ)⁻¹ * (τ ^ 2 * ((y0 * F) * (Φ * (y0 * E)))) =
        k ^ 2 * R ^ 30 * υ ^ 2 * h ^ 4 * (τ * h ^ 2) ^ 2 * (F * E) := by
      have : (M : ℝ)⁻¹ * y0 ^ 2 = R ^ 8 * h ^ 6 := by
        rw [hy02]
        have := hM.ne'
        field_simp
      rw [hΦ]
      linear_combination (τ ^ 2 * (k * R ^ 11 * (υ * h)) ^ 2 * (F * E)) * this
    rw [e]
    have h2 : R ^ 30 ≤ R ^ 156 := pow_le_pow_right₀ D.R1 (by norm_num)
    have h3 : υ ^ 2 ≤ υ := by
      rw [sq]
      exact mul_le_of_le_one_left hυ D.υ1
    have h4 : (τ * h ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg hτ0 (sq_nonneg _)) D.τh
    have h5 : k ^ 2 * R ^ 30 * υ ^ 2 * h ^ 4 * (τ * h ^ 2) ^ 2 ≤ k ^ 2 * R ^ 156 * υ * h ^ 4 * 1 := by
      gcongr
    rw [mul_one] at h5
    exact mul_le_mul_of_nonneg_right h5 (mul_nonneg hF0 hE0)
  have hlin2 : (M : ℝ)⁻¹ * (CA * R ^ 150 * υ * (√(M * (R ^ 2 * h) ^ 2) * F) * (y0 * E)) =
      CA * R ^ 156 * υ * h ^ 4 * (F * E) := by
    rw [← hlin1]
    ring
  have hfin := add_le_add (add_le_add b1 b2) hq
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans hfin))
    (inv_nonneg.2 hM.le)).trans ?_
  rw [mul_add, mul_add, mul_add, hlin1, hlin2]
  refine (add_le_add le_rfl (add_le_add hquad1 hquad2)).trans (le_of_eq ?_)
  ring

end Bulk

end QD.ContinuationCoefficients
