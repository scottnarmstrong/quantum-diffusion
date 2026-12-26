module

public import QD.Lib.FourthTools
public import QD.Defs.M2.Ito
public import QD.Defs.M3.Drift
public import QD.Defs.M2.Displacement
public import QD.Lib.Eigenbasis
public import QD.Lib.Walk
public import QD.Proofs.Fourth.Calculus
public import QD.Proofs.Fourth.Linear

/-!
# The three terms of the fourth-power test

The rank-one bracket, the walk bound for `pᵗ X⁺ S p`, the linear term, the martingale, and the two cases of the middle term
(proof of Lemma 8.17, §8.5), as statements about the column `u₀` and the numbers `h`, `r = 𝗐^{1/2}`, `R`, `υ`.
-/

public section

open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace QD.Fourth

open QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma opNorm_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : matOpNorm A = ‖A‖ := rfl

lemma sum_upsilon (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ∑ b : Root Λ, upsilon S s G b = M3.upsilonOn S s G Finset.univ := by
  have htr : siteTraces (G * (∑ b : Root Λ, upsilonZero S s G b) * G) =
      ∑ b : Root Λ, siteTraces (G * upsilonZero S s G b * G) := by
    funext x
    rw [Finset.sum_apply]
    simp only [siteTraces, siteTrace, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    exact Finset.sum_comm
  have hdr : M3.traceDriftOn S s G Finset.univ = ∑ b : Root Λ, rootTraceDrift S s G b := by
    rw [M3.traceDriftOn, M3.upsilonZeroOn, htr, Matrix.mulVec_sum]
    rfl
  have hdiag : ∀ f : Root Λ → Λ → ℂ, ∑ b, (orbDiag (cplx S *ᵥ f b) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =
      orbDiag (cplx S *ᵥ ∑ b, f b) := by
    intro f
    rw [Matrix.mulVec_sum]
    ext i j
    rw [Matrix.sum_apply]
    by_cases h : i = j
    · subst h
      simp [orbDiag]
    · simp [orbDiag, h]
  rw [M3.upsilonOn, hdr, M3.upsilonZeroOn, ← hdiag, Finset.smul_sum, ← Finset.sum_add_distrib]
  rfl

/-- `‖∑ₓ 4 pₓ ⟨u₀ₓ, (N u)ₓ⟩‖` is `4 Re ⟨u₁, N u⟩`. -/
lemma sum_inner_eq (Z N : (Λ × Fin M) → (Λ × Fin M) → ℂ) (x₀ : Λ) (ψ : Fin M → ℂ) :
    ∑ x, 4 * ‖colMap x₀ x ψ Z‖ ^ 2 * ⟪colMap x₀ x ψ Z, colMap x₀ x ψ N⟫_ℝ =
      4 * (star (uOne (Matrix.of Z *ᵥ embed x₀ ψ)) ⬝ᵥ (Matrix.of N *ᵥ embed x₀ ψ)).re := by
  have hc : ∀ (Y : (Λ × Fin M) → (Λ × Fin M) → ℂ) (x : Λ),
      colMap x₀ x ψ Y = WithLp.toLp 2 (fun a => (Matrix.of Y *ᵥ embed x₀ ψ) (x, a)) := by
    intro Y x
    rw [← mulVec_embed]
    rfl
  have hi : ∀ a b : EuclideanSpace ℂ (Fin M), ⟪a, b⟫_ℝ = ∑ i, (star (a i) * b i).re := by
    intro a b
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.inner, mul_comm]
    rfl
  rw [dotProduct, Fintype.sum_prod_type, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hn : ‖colMap x₀ x ψ Z‖ ^ 2 = nsq x (Matrix.of Z *ᵥ embed x₀ ψ) := by
    rw [hc Z, EuclideanSpace.norm_sq_eq]
    rfl
  rw [hn, hc Z, hc N, hi, mul_assoc, Finset.mul_sum, Complex.re_sum]
  refine congrArg (4 * ·) (Finset.sum_congr rfl fun a _ => ?_)
  have h1 : star (uOne (Matrix.of Z *ᵥ embed x₀ ψ)) (x, a) =
      ((nsq x (Matrix.of Z *ᵥ embed x₀ ψ) : ℝ) : ℂ) * star ((Matrix.of Z *ᵥ embed x₀ ψ) (x, a)) := by
    rw [Pi.star_apply, uOne, star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [h1, mul_assoc, Complex.re_ofReal_mul]

lemma norm_colMap_sq (N : (Λ × Fin M) → (Λ × Fin M) → ℂ) (x₀ x : Λ) (ψ : Fin M → ℂ) :
    ‖colMap x₀ x ψ N‖ ^ 2 = nsq x (Matrix.of N *ᵥ embed x₀ ψ) := by
  rw [← columnWeight_eq_norm_sq, columnWeight_eq_nsq]

lemma sqrt_sum_eq (f : Λ × Fin M → ℂ) : QD.Lib.nv f = √(∑ j, ‖f j‖ ^ 2) := by
  rw [QD.Lib.nv, EuclideanSpace.norm_eq]

/-- `pᵗ X'⁺ S p ≤ C √h ‖p‖₁ r + ε h² r²`, for `X'⁺` the two-resolvent matrix of `G` or `G^*`. -/
lemma walk_term (S : Matrix Λ Λ ℝ) (hSsymm : ∀ x y, S x y = S y x) (hSnn : ∀ x y, 0 ≤ S x y)
    (hSrow : ∀ x, ∑ y, S x y = 1) (G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hG : G' = G ∨ G' = Gᴴ)
    (K : Matrix Λ Λ ℂ) (p : Λ → ℝ) (hp0 : ∀ x, 0 ≤ p x) {r h CI ε : ℝ} (hr0 : 0 ≤ r) (hCI : 0 ≤ CI) (hε : 0 ≤ ε)
    (htest : ∑ x, p x ^ 2 ≤ r ^ 2) (hcol : ∀ y, √(∑ x, ‖K x y‖ ^ 2) ≤ CI * √h)
    (hE : ‖twoRes G Gᴴ - K‖ ≤ ε * h ^ 2) :
    ∑ x, p x * ∑ y, (S *ᵥ p) y * ((M : ℝ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, ‖G' (x, a) (y, b)‖ ^ 2) ≤
      CI * √h * (∑ x, p x) * r + ε * h ^ 2 * r ^ 2 := by
  set q : Λ → ℝ := S *ᵥ p with hq
  set X' : Λ → Λ → ℝ := fun x y => (M : ℝ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, ‖G' (x, a) (y, b)‖ ^ 2 with hX'
  have hq0 : ∀ y, 0 ≤ q y := fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hSnn y x) (hp0 x)
  have hqsum : ∑ y, q y = ∑ x, p x := by
    simp only [hq, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul]
    simp only [hSsymm _ x, hSrow, one_mul]
  have hnorm : ∀ c' : Λ → ℝ, ‖WithLp.toLp 2 (fun x => (c' x : ℂ))‖ = √(∑ x, c' x ^ 2) := by
    intro c'
    rw [EuclideanSpace.norm_eq]
    simp [Complex.norm_real]
  have hq2 : √(∑ x, q x ^ 2) ≤ √(∑ x, p x ^ 2) := by
    have h8 := Matrix.l2_opNorm_mulVec (cplx S) (WithLp.toLp 2 (fun x => (p x : ℂ)))
    have h9 : cplx S *ᵥ (fun x => (p x : ℂ)) = fun x => (q x : ℂ) := by
      funext y
      simp only [hq, Matrix.mulVec, dotProduct, cplx, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    have h10 := h8.trans (mul_le_mul_of_nonneg_right
      (QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic S hSsymm hSnn hSrow) (norm_nonneg _))
    rw [one_mul] at h10
    change ‖WithLp.toLp 2 (cplx S *ᵥ fun x => (p x : ℂ))‖ ≤ _ at h10
    rwa [h9, hnorm, hnorm] at h10
  have hpr : √(∑ x, p x ^ 2) ≤ r := (Real.sqrt_le_sqrt htest).trans_eq (Real.sqrt_sq hr0)
  set X : Λ → Λ → ℝ := fun x y => (M : ℝ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, ‖G (x, a) (y, b)‖ ^ 2 with hX
  have hXtwo : twoRes G Gᴴ = fun x y => (X x y : ℂ) := by
    funext x y
    simp only [twoRes, hX, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum,
      Complex.ofReal_pow]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.conjTranspose_apply]
    exact Complex.mul_conj' _
  have hpair : ∀ a' b' : Λ → ℝ, (star (fun x => (a' x : ℂ)) ⬝ᵥ (twoRes G Gᴴ *ᵥ fun x => (b' x : ℂ))).re =
      ∑ x, a' x * ∑ y, X x y * b' y := by
    intro a' b'
    have h8 : star (fun x => (a' x : ℂ)) ⬝ᵥ (twoRes G Gᴴ *ᵥ fun x => (b' x : ℂ)) =
        ((∑ x, a' x * ∑ y, X x y * b' y : ℝ) : ℂ) := by
      rw [hXtwo]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sum,
        Complex.ofReal_mul]
    rw [h8, Complex.ofReal_re]
  have hB : 0 ≤ CI * √h := mul_nonneg hCI (Real.sqrt_nonneg _)
  have hsabs : ∀ c' : Λ → ℝ, (∀ x, 0 ≤ c' x) → ∑ x, |c' x| = ∑ x, c' x := fun c' hc' =>
    Finset.sum_congr rfl fun x _ => abs_of_nonneg (hc' x)
  have hsum0 : 0 ≤ ∑ x, p x := Finset.sum_nonneg fun x _ => hp0 x
  have hgen : ∀ α β : Λ → ℝ, √(∑ x, α x ^ 2) ≤ r → √(∑ x, β x ^ 2) ≤ r → (∀ x, 0 ≤ β x) →
      ∑ x, β x = ∑ x, p x →
      ∑ x, α x * ∑ y, X x y * β y ≤ CI * √h * (∑ x, p x) * r + ε * h ^ 2 * r ^ 2 := by
    intro α β hα hβ hβ0 hβs
    have h8 := pairing_walk_le (twoRes G Gᴴ) K α β hcol hE
    rw [hpair, hsabs β hβ0, hβs] at h8
    refine h8.trans (add_le_add ?_ ?_)
    · exact (mul_le_mul_of_nonneg_right hα (mul_nonneg hB hsum0)).trans_eq (by ring)
    · have h9 : 0 ≤ ε * h ^ 2 := by positivity
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hα h9) hβ (Real.sqrt_nonneg _)
        (mul_nonneg h9 hr0)).trans_eq (by ring)
  rcases hG with hG | hG
  · have h8 : ∑ x, p x * ∑ y, q y * X' x y = ∑ x, p x * ∑ y, X x y * q y := by
      refine Finset.sum_congr rfl fun x _ => congrArg (p x * ·) (Finset.sum_congr rfl fun y _ => ?_)
      rw [mul_comm]
      simp only [hX', hX, hG]
    rw [h8]
    exact hgen p q hpr (hq2.trans hpr) hq0 hqsum
  · have hXX : ∀ x y, X' x y = X y x := by
      intro x y
      simp only [hX', hX, hG, Matrix.conjTranspose_apply, norm_star]
      rw [Finset.sum_comm]
    have h8 : ∑ x, p x * ∑ y, q y * X' x y = ∑ y, q y * ∑ x, X y x * p x := by
      simp only [hXX, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    rw [h8]
    exact hgen q p (hq2.trans hpr) hpr hp0 rfl

/-- The linear term, `4 |⟨G^* u₁, Υ u₀⟩| ≤ 8 C R^{155} υ^{1/2} h² r²`. -/
lemma linear_term (Υ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (v u₀ : Λ × Fin M → ℂ) {R h r υ CD : ℝ} (hR1 : 1 ≤ R)
    (hh0 : 0 < h) (hr0 : 0 < r) (hυ0 : 0 < υ) (hCD : 0 < CD) (hΥ : ‖Υ‖ ≤ CD * R ^ 150 * υ) (hυr : υ * h ≤ R ^ 3 * r)
    (hvall : ∑ j, ‖v j‖ ^ 2 ≤ 2 * R ^ 2 * h ^ 3 * r ^ 3) (hu0 : ∑ j, ‖u₀ j‖ ^ 2 ≤ 2 * R ^ 2 * h ^ 2) :
    4 * (star v ⬝ᵥ (Υ *ᵥ u₀)).re ≤ 8 * CD * R ^ 155 * √υ * h ^ 2 * r ^ 2 := by
  have hR0 : 0 < R := by linarith
  have h8 := (Complex.re_le_norm _).trans (QD.Lib.dot_le (Υ) v u₀)
  rw [sqrt_sum_eq, sqrt_sum_eq] at h8
  set A := √(∑ j, ‖v j‖ ^ 2) with hA
  set B := √(∑ j, ‖u₀ j‖ ^ 2) with hB
  have hA2 : A ^ 2 ≤ 2 * R ^ 2 * h ^ 3 * r ^ 3 := by
    rw [hA, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hvall
  have hB2 : B ^ 2 ≤ 2 * R ^ 2 * h ^ 2 := by
    rw [hB, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hu0
  have hprod : CD * R ^ 150 * υ * A * B ≤ 2 * CD * R ^ 155 * √υ * h ^ 2 * r ^ 2 := by
    refine (pow_le_pow_iff_left₀ (n := 2) (by positivity) (by positivity) two_ne_zero).1 ?_
    have hυυ : υ * h ≤ R ^ 6 * r :=
      hυr.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR1 (by norm_num)) hr0.le)
    have hsq : √υ ^ 2 = υ := Real.sq_sqrt hυ0.le
    calc (CD * R ^ 150 * υ * A * B) ^ 2 = (CD * R ^ 150 * υ) ^ 2 * (A ^ 2 * B ^ 2) := by ring
      _ ≤ (CD * R ^ 150 * υ) ^ 2 * ((2 * R ^ 2 * h ^ 3 * r ^ 3) * (2 * R ^ 2 * h ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hA2 hB2 (sq_nonneg _) (by positivity)) (sq_nonneg _)
      _ = (4 * CD ^ 2 * R ^ 304 * υ * h ^ 4 * r ^ 3) * (υ * h) := by ring
      _ ≤ (4 * CD ^ 2 * R ^ 304 * υ * h ^ 4 * r ^ 3) * (R ^ 6 * r) :=
        mul_le_mul_of_nonneg_left hυυ (by positivity)
      _ = (2 * CD * R ^ 155 * h ^ 2 * r ^ 2) ^ 2 * υ := by ring
      _ = (2 * CD * R ^ 155 * √υ * h ^ 2 * r ^ 2) ^ 2 := by
        rw [show (2 * CD * R ^ 155 * √υ * h ^ 2 * r ^ 2) ^ 2 =
          (2 * CD * R ^ 155 * h ^ 2 * r ^ 2) ^ 2 * √υ ^ 2 by ring, hsq]
  have h9 : ‖Υ‖ * A * B ≤ CD * R ^ 150 * υ * A * B :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΥ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  linarith [h8.trans (h9.trans hprod)]

/-- `∑_y (S p)_y ‖P_y G^* u₁‖² ≤ 2 R υ^{1/2} h² r⁴`. -/
lemma mart_sum (q : Λ → ℝ) (hq0 : ∀ y, 0 ≤ q y) (v : Λ × Fin M → ℂ) {R h r υ : ℝ} (hR0 : 0 < R) (hh0 : 0 < h)
    (hr0 : 0 < r) (hυ0 : 0 < υ) (hq : √(∑ x, q x ^ 2) ≤ r)
    (hvall : ∑ j, ‖v j‖ ^ 2 ≤ 2 * R ^ 2 * h ^ 3 * r ^ 3) (hvfib : ∀ y, nsq y v ≤ υ * h * r ^ 3) :
    ∑ y, q y * nsq y v ≤ 2 * R * √υ * h ^ 2 * r ^ 4 := by
  set β := υ * h * r ^ 3 with hβ
  have hβ0 : 0 ≤ β := by positivity
  have h11 : ∑ y, q y * nsq y v ≤ √β * (√(∑ y, q y ^ 2) * √(∑ y, nsq y v)) := by
    have h12 : ∑ y, q y * nsq y v ≤ √β * ∑ y, q y * √(nsq y v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have h13 : nsq y v = √(nsq y v) * √(nsq y v) := (Real.mul_self_sqrt (nsq_nonneg _ _)).symm
      calc q y * nsq y v = q y * (√(nsq y v) * √(nsq y v)) := by rw [← h13]
        _ ≤ q y * (√β * √(nsq y v)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hvfib y)) (Real.sqrt_nonneg _)) (hq0 y)
        _ = _ := by ring
    refine h12.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
    congr 2
    exact Finset.sum_congr rfl fun y _ => Real.sq_sqrt (nsq_nonneg _ _)
  have hsv : ∑ y, nsq y v ≤ 2 * R ^ 2 * h ^ 3 * r ^ 3 := by
    rw [sum_nsq]
    exact hvall
  have h15 : √β * (r * √(∑ y, nsq y v)) ≤ 2 * R * √υ * h ^ 2 * r ^ 4 := by
    refine (pow_le_pow_iff_left₀ (n := 2) (by positivity) (by positivity) two_ne_zero).1 ?_
    have hsq : √υ ^ 2 = υ := Real.sq_sqrt hυ0.le
    rw [mul_pow, mul_pow, Real.sq_sqrt hβ0, Real.sq_sqrt (Finset.sum_nonneg fun y _ => nsq_nonneg _ _)]
    calc β * (r ^ 2 * ∑ y, nsq y v) ≤ β * (r ^ 2 * (2 * R ^ 2 * h ^ 3 * r ^ 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsv (sq_nonneg _)) hβ0
      _ = 2 * (υ * R ^ 2 * h ^ 4 * r ^ 8) := by rw [hβ]; ring
      _ ≤ 4 * (υ * R ^ 2 * h ^ 4 * r ^ 8) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 * R * √υ * h ^ 2 * r ^ 4) ^ 2 := by
        rw [show (2 * R * √υ * h ^ 2 * r ^ 4) ^ 2 = 4 * (√υ ^ 2 * R ^ 2 * h ^ 4 * r ^ 8) by ring, hsq]
  refine h11.trans (le_trans ?_ h15)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

/-- The middle term for the continuation: `√h ‖p‖₁ ≤ C (1 + C_w) (h_d/h)^{-2/5} h² 𝗐^{1/2}`. -/
lemma middle_cont {h hd U r A s₁ : ℝ} (hh0 : 0 < h) (hdpos : 0 < hd) (hrU : r = √hd * U)
    (h12 : s₁ ≤ A * (hd / h) ^ (1 / 10 : ℝ) * h ^ 2 * U) :
    √h * s₁ ≤ A * (hd / h) ^ (-(2 / 5 : ℝ)) * h ^ 2 * r := by
  set τ : ℝ := hd / h with hτ
  have hτ0 : 0 < τ := div_pos hdpos hh0
  refine (mul_le_mul_of_nonneg_left h12 (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
  have h15 : √hd = √τ * √h := by
    rw [← Real.sqrt_mul hτ0.le, hτ, div_mul_cancel₀ _ hh0.ne']
  have h16 : τ ^ (1 / 10 : ℝ) = τ ^ (-(2 / 5 : ℝ)) * √τ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hτ0]
    norm_num
  rw [hrU, h15, h16]
  ring

/-- The middle term with jumps: `√h ‖p‖₁ ≤ 4 R^{155} υ^{1/2} h² 𝗐^{1/2}`. -/
lemma middle_jump {L R h s₁ : ℝ} (hL1 : 1 ≤ L) (hR1 : 1 ≤ R) (hh0 : 0 < h) (hhL : L / 2 ≤ h)
    (hsum2 : s₁ ≤ 2 * R ^ 2 * h ^ 2) :
    √h * s₁ ≤ 4 * (R ^ 155 * L ^ (-(2 / 100 : ℝ)) * h ^ 2) * (L ^ (-(4 / 100 : ℝ)) * h) := by
  have hL0 : 0 < L := by linarith
  refine (mul_le_mul_of_nonneg_left hsum2 (Real.sqrt_nonneg _)).trans ?_
  set l := L ^ (-(2 / 100 : ℝ)) * L ^ (-(4 / 100 : ℝ)) with hl
  have h16 : 1 ≤ 2 * l * √h := by
    have h17 : L ^ (6 / 100 : ℝ) ≤ 2 * √h := by
      have h18 : L ^ (6 / 100 : ℝ) ≤ √L := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      have h19 : √L ≤ √(4 * h) := Real.sqrt_le_sqrt (by linarith)
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h19
      exact h18.trans h19
    have h20 : l * L ^ (6 / 100 : ℝ) = 1 := by
      rw [hl, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
      norm_num
    have h21 : 0 ≤ l := mul_nonneg (Real.rpow_pos_of_pos hL0 _).le (Real.rpow_pos_of_pos hL0 _).le
    have h22 := mul_le_mul_of_nonneg_left h17 h21
    rw [h20] at h22
    linarith
  have h23 : R ^ 2 ≤ R ^ 155 := pow_le_pow_right₀ hR1 (by norm_num)
  have h24 : √h * √h = h := Real.mul_self_sqrt hh0.le
  have h25 : 4 * (R ^ 155 * L ^ (-(2 / 100 : ℝ)) * h ^ 2) * (L ^ (-(4 / 100 : ℝ)) * h) = 4 * R ^ 155 * l * h ^ 3 := by
    rw [hl]
    ring
  rw [h25]
  have h26 : 0 ≤ 2 * R ^ 2 * √h * h ^ 2 := by positivity
  calc √h * (2 * R ^ 2 * h ^ 2) = 2 * R ^ 2 * √h * h ^ 2 * 1 := by ring
    _ ≤ 2 * R ^ 2 * √h * h ^ 2 * (2 * l * √h) := mul_le_mul_of_nonneg_left h16 h26
    _ = 4 * R ^ 2 * l * h ^ 2 * (√h * √h) := by ring
    _ = 4 * R ^ 2 * l * h ^ 3 := by rw [h24]; ring
    _ ≤ 4 * R ^ 155 * l * h ^ 3 := by
      have h27 : 0 ≤ l := mul_nonneg (Real.rpow_pos_of_pos hL0 _).le (Real.rpow_pos_of_pos hL0 _).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h23 (by norm_num)) h27)
        (pow_nonneg hh0.le 3)

/-- The quadratic terms, `½ ∑ D²Φ[N, N] ≤ 6 C (pᵗ X'⁺ q bound)`. -/
lemma quad_term (x₀ : Λ) (ψ : Fin M → ℂ) (Z : (Λ × Fin M) → (Λ × Fin M) → ℂ)
    (N : CubeDirection Λ M → (Λ × Fin M) → (Λ × Fin M) → ℂ) (p q : Λ → ℝ) (G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (W : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (u₀ : Λ × Fin M → ℂ) (CB B : ℝ) (hCB : 0 ≤ CB)
    (hp0 : ∀ x, 0 ≤ p x) (hp : ∀ x, nsq x (Matrix.of Z *ᵥ embed x₀ ψ) = p x)
    (hN : ∀ ι x, nsq x (Matrix.of (N ι) *ᵥ embed x₀ ψ) = nsq x (G' *ᵥ (W ι *ᵥ u₀)))
    (hbrk : ∀ f : Λ × Fin M → ℂ, ∑ ι, ‖f ⬝ᵥ (W ι *ᵥ u₀)‖ ^ 2 ≤ CB / M * ∑ j, q j.1 * ‖f j‖ ^ 2)
    (hwalk : ∑ x, p x * ∑ y, q y * ((M : ℝ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, ‖G' (x, a) (y, b)‖ ^ 2) ≤ B) :
    (1 / 2 : ℝ) * ∑ ι, fderiv ℝ (fderiv ℝ (sumQuartic (fun x => colMap x₀ x ψ))) Z (N ι) (N ι) ≤ 6 * CB * B := by
  have h8 : ∀ ι, fderiv ℝ (fderiv ℝ (sumQuartic (fun x => colMap x₀ x ψ))) Z (N ι) (N ι) ≤
      12 * ∑ x, p x * nsq x (G' *ᵥ (W ι *ᵥ u₀)) := by
    intro ι
    rw [fderiv_fderiv_sumQuartic, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have ha : ‖colMap x₀ x ψ Z‖ ^ 2 = p x := (norm_colMap_sq _ _ _ _).trans (hp x)
    have hb : ‖colMap x₀ x ψ (N ι)‖ ^ 2 = nsq x (G' *ᵥ (W ι *ᵥ u₀)) := (norm_colMap_sq _ _ _ _).trans (hN ι x)
    have hcs2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (colMap x₀ x ψ Z) (colMap x₀ x ψ (N ι))) 2
    rw [sq_abs, mul_pow, ha, hb] at hcs2
    rw [ha, hb]
    linarith only [hcs2]
  have h9 : ∑ ι, ∑ x, p x * nsq x (G' *ᵥ (W ι *ᵥ u₀)) ≤
      CB * ∑ x, p x * ∑ y, q y * ((M : ℝ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, ‖G' (x, a) (y, b)‖ ^ 2) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (sum_nsq_bracket G' W u₀ CB q hbrk x) (hp0 x)
  have h10 := Finset.sum_le_sum fun ι (_ : ι ∈ Finset.univ) => h8 ι
  rw [← Finset.mul_sum] at h10
  have h11 := mul_le_mul_of_nonneg_left (h9.trans (mul_le_mul_of_nonneg_left hwalk hCB))
    (by norm_num : (0 : ℝ) ≤ 6)
  linarith only [h10, h11]

/-- The martingale bracket, `∑ (DΦ[N])² ≤ 32 C R M⁻¹ υ^{1/2} h² r⁴`. -/
lemma mart_term (D : CubeDirection Λ M → ℝ) (W : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (u₀ v : Λ × Fin M → ℂ) (q : Λ → ℝ) (hq0 : ∀ y, 0 ≤ q y) {R h r υ CB : ℝ} (hR0 : 0 < R) (hh0 : 0 < h)
    (hr0 : 0 < r) (hυ0 : 0 < υ) (hCB : 0 ≤ CB) (hD : ∀ ι, D ι = 4 * -(star v ⬝ᵥ (W ι *ᵥ u₀)).re)
    (hbrk : ∀ f : Λ × Fin M → ℂ, ∑ ι, ‖f ⬝ᵥ (W ι *ᵥ u₀)‖ ^ 2 ≤ CB / M * ∑ j, q j.1 * ‖f j‖ ^ 2)
    (hq : √(∑ x, q x ^ 2) ≤ r) (hvall : ∑ j, ‖v j‖ ^ 2 ≤ 2 * R ^ 2 * h ^ 3 * r ^ 3)
    (hvfib : ∀ y, nsq y v ≤ υ * h * r ^ 3) :
    ∑ ι, D ι ^ 2 ≤ 32 * CB * R * (M : ℝ)⁻¹ * √υ * h ^ 2 * r ^ 4 := by
  have h8 : ∀ ι, D ι ^ 2 ≤ 16 * ‖star v ⬝ᵥ (W ι *ᵥ u₀)‖ ^ 2 := by
    intro ι
    rw [hD]
    have h9 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (star v ⬝ᵥ (W ι *ᵥ u₀))) 2
    rw [sq_abs] at h9
    rw [mul_pow, neg_sq]
    linarith only [h9]
  have h10 : ∑ ι, ‖star v ⬝ᵥ (W ι *ᵥ u₀)‖ ^ 2 ≤ CB / M * ∑ y, q y * nsq y v := by
    refine (hbrk (star v)).trans_eq (congrArg (CB / M * ·) ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [nsq, Finset.mul_sum]
    simp only [Pi.star_apply, norm_star]
  have h14 := mart_sum q hq0 v hR0 hh0 hr0 hυ0 hq hvall hvfib
  have h16 := Finset.sum_le_sum fun ι (_ : ι ∈ Finset.univ) => h8 ι
  rw [← Finset.mul_sum] at h16
  have h17 := h10.trans (mul_le_mul_of_nonneg_left h14 (div_nonneg hCB (Nat.cast_nonneg _)))
  refine h16.trans ((mul_le_mul_of_nonneg_left h17 (by norm_num)).trans_eq ?_)
  rw [div_eq_mul_inv]
  ring

/-- Linear plus quadratic terms, given `√h ‖p‖₁ ≤ T r`. -/
lemma mid_term {lin quad sP r h T Y CI CB CD ε : ℝ} (hr0 : 0 ≤ r) (hCI : 0 ≤ CI) (hCB : 0 ≤ CB)
    (hlin : lin ≤ 8 * CD * Y * r ^ 2) (hquad : quad ≤ 6 * CB * (CI * √h * sP * r + ε * h ^ 2 * r ^ 2))
    (hT : √h * sP ≤ T * r) : lin + quad ≤ (8 * CD * Y + 6 * CB * CI * T + 6 * CB * (ε * h ^ 2)) * r ^ 2 := by
  have h9 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hCI) hr0
  have h10 := mul_le_mul_of_nonneg_left h9 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hCB)
  linarith only [hlin, hquad, h10]

end QD.Fourth
