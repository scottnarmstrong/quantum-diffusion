module

public import QD.Proofs.ContinuationCoefficients.Data
public import QD.Lib.ModDirection
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Lemma 11.4, Step 2: the two noise bounds

 .
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.ContinuationCoefficients

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The rank-one bound of (6.18), summed against a product `K V Y`. -/
lemma sum_siteTrace_sq_le {S : Matrix Λ Λ ℝ} (V : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {CB : ℝ}
    (hCB : 0 ≤ CB)
    (hbr : ∀ u w : Λ × Fin M → ℂ, ∑ ι, ‖(Matrix.vecMulVec u w * V ι).trace‖ ^ 2 ≤
      CB * (M : ℝ)⁻¹ * ∑ x : Λ, ∑ y : Λ, S x y * hsNorm (block (Matrix.vecMulVec u w) y x) ^ 2)
    (hS : ∀ x y, 0 ≤ S x y) (K Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ∑ ι, ∑ x, ‖siteTrace (K * V ι * Y) x‖ ^ 2 ≤
      CB * ((M : ℝ)⁻¹) ^ 2 * ∑ x, ∑ y, ∑ z, S y z * (blk Y z x * blk K x y) := by
  set u : Λ → Fin M → Λ × Fin M → ℂ := fun x a q => Y q (x, a) with hu
  set w : Λ → Fin M → Λ × Fin M → ℂ := fun x a p => K (x, a) p with hw
  have htr : ∀ ι x, siteTrace (K * V ι * Y) x = (M : ℂ)⁻¹ * ∑ a, (Matrix.vecMulVec (u x a) (w x a) * V ι).trace := by
    intro ι x
    unfold siteTrace
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec]
    change (K * V ι * Y) (x, a) (x, a) = ∑ q, Y q (x, a) * ∑ p, K (x, a) p * V ι p q
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.mul_apply, mul_comm]
  have hsq : ∀ ι x, ‖siteTrace (K * V ι * Y) x‖ ^ 2 ≤
      (M : ℝ)⁻¹ * ∑ a, ‖(Matrix.vecMulVec (u x a) (w x a) * V ι).trace‖ ^ 2 := by
    intro ι x
    set t : Fin M → ℂ := fun a => (Matrix.vecMulVec (u x a) (w x a) * V ι).trace with ht
    have h1 : ‖∑ a, t a‖ ^ 2 ≤ (M : ℝ) * ∑ a, ‖t a‖ ^ 2 := by
      have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin M))) (f := fun a => ‖t a‖)
      rw [Finset.card_univ, Fintype.card_fin] at h2
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans h2
    rw [htr, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans (le_of_eq ?_)
    rcases eq_or_ne (M : ℝ) 0 with h | h
    · simp [h]
    · field_simp
      rfl
  have hblk : ∀ x a y z, hsNorm (block (Matrix.vecMulVec (u x a) (w x a)) z y) ^ 2 =
      (∑ b, ‖Y (z, b) (x, a)‖ ^ 2) * ∑ c, ‖K (x, a) (y, c)‖ ^ 2 := by
    intro x a y z
    unfold hsNorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [block, Matrix.vecMulVec_apply, hu, hw, norm_mul, mul_pow]
  have hfac : ∀ x y z, ∑ a, (∑ b, ‖Y (z, b) (x, a)‖ ^ 2) * ∑ c, ‖K (x, a) (y, c)‖ ^ 2 ≤ blk Y z x * blk K x y := by
    intro x y z
    have e1 : blk Y z x = ∑ a, ∑ b, ‖Y (z, b) (x, a)‖ ^ 2 := by
      unfold blk
      rw [Finset.sum_comm]
    rw [e1, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact Finset.single_le_sum (f := fun a => ∑ c, ‖K (x, a) (y, c)‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have hx : ∀ x, ∑ ι, ‖siteTrace (K * V ι * Y) x‖ ^ 2 ≤
      CB * ((M : ℝ)⁻¹) ^ 2 * ∑ y, ∑ z, S y z * (blk Y z x * blk K x y) := by
    intro x
    refine (Finset.sum_le_sum fun ι _ => hsq ι x).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∑ a, ∑ ι, ‖(Matrix.vecMulVec (u x a) (w x a) * V ι).trace‖ ^ 2 ≤
        CB * (M : ℝ)⁻¹ * ∑ y, ∑ z, S y z * (blk Y z x * blk K x y) := by
      refine (Finset.sum_le_sum fun a _ => hbr (u x a) (w x a)).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCB (inv_nonneg.2 (Nat.cast_nonneg _)))
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hS _ _)
      simp only [hblk]
      exact hfac x y z
    refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (Nat.cast_nonneg _))).trans (le_of_eq ?_)
    ring
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => hx x

/-- The site vector `w_f = (X⁺ + (X⁺)ᵗ) |f|` of (11.15). -/
noncomputable def wvec (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (f : Λ → ℂ) (x : Λ) : ℝ :=
  ∑ z, ‖f z‖ * ((blk G x z + blk G z x) / M)

namespace Bulk

variable {S : Matrix Λ Λ ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s R h υ : ℝ} (D : Bulk S G s R h υ)

include D

lemma M0 : (0 : ℝ) < M := by exact_mod_cast D.Mpos

/-- The third bound of (11.15). -/
lemma sum_wvec_sq_le (f : Λ → ℂ) : ∑ x, wvec G f x ^ 2 ≤ 64 * h ^ 4 * ∑ x, ‖f x‖ ^ 2 := by
  have hentry : ∀ x z, twoRes G Gᴴ x z = ((blk G x z / M : ℝ) : ℂ) := by
    intro x z
    rw [QD.Lib.Resolvent.twoRes_conjTranspose]
    congr 1
    unfold blk
    rw [div_eq_inv_mul]
  have hX : ∀ X : Matrix Λ Λ ℂ, ‖X‖ ≤ 4 * h ^ 2 →
      ∑ x, ‖(X *ᵥ fun z => (‖f z‖ : ℂ)) x‖ ^ 2 ≤ 16 * h ^ 4 * ∑ x, ‖f x‖ ^ 2 := by
    intro X hX
    refine (QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le X _).trans ?_
    simp only [Complex.norm_real, norm_norm]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hX 2).trans (le_of_eq (by ring))
  have h1 := hX _ D.plus
  have h2 := hX (twoRes G Gᴴ)ᵀ ((QD.Lib.MatrixBasics.norm_transpose_le_self _).trans D.plus)
  set a : Λ → ℝ := fun x => ∑ z, ‖f z‖ * (blk G x z / M) with ha
  set b : Λ → ℝ := fun x => ∑ z, ‖f z‖ * (blk G z x / M) with hb
  have ea : ∀ x, (twoRes G Gᴴ *ᵥ fun z => (‖f z‖ : ℂ)) x = (a x : ℂ) := by
    intro x
    simp only [Matrix.mulVec, dotProduct, hentry, ha]
    push_cast
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  have eb : ∀ x, ((twoRes G Gᴴ)ᵀ *ᵥ fun z => (‖f z‖ : ℂ)) x = (b x : ℂ) := by
    intro x
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hentry, hb]
    push_cast
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  simp only [ea, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  simp only [eb, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h2
  have hw : ∀ x, wvec G f x = a x + b x := by
    intro x
    unfold wvec
    rw [ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by rw [add_div, mul_add]
  have : ∑ x, wvec G f x ^ 2 ≤ 2 * ∑ x, a x ^ 2 + 2 * ∑ x, b x ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hw]
    nlinarith [sq_nonneg (a x - b x)]
  linarith

/-- The second bound of (11.15), for either end `G' ∈ {G, G^*}`. -/
lemma blk_product_wvec {G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hG' : ∀ x z, blk G' x z ≤ blk G x z + blk G z x)
    (f : Λ → ℂ) (x y : Λ) :
    blk (G' * orbDiag f * G'ᴴ) x y ≤ (M : ℝ) ^ 2 * (wvec G f x * wvec G f y) := by
  have h1 : ∀ u, ∑ z, ‖f z‖ * blk G' u z ≤ M * wvec G f u := by
    intro u
    unfold wvec
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have := mul_le_mul_of_nonneg_left (hG' u z) (norm_nonneg (f z))
    refine this.trans (le_of_eq ?_)
    have := D.M0.ne'
    field_simp
  have h0 : ∀ u, 0 ≤ ∑ z, ‖f z‖ * blk G' u z := fun u =>
    Finset.sum_nonneg fun z _ => mul_nonneg (norm_nonneg _) (blk_nonneg _ _ _)
  refine (blk_product_le G' f x y).trans ?_
  refine (mul_le_mul (h1 x) (h1 y) (h0 y) ((h0 x).trans (h1 x))).trans (le_of_eq (by ring))

omit D in
/-- The first bound of (11.15), for either end. -/
lemma hs2_product {G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hn : ‖G'‖ ≤ R ^ 2 * h ^ 2)
    (hc : ∀ x, ∑ y, blk G' y x ≤ M * (R ^ 2 * h) ^ 2) (f : Λ → ℂ) :
    hs2 (G' * orbDiag f * G'ᴴ) ≤ M * R ^ 8 * h ^ 6 * ∑ x, ‖f x‖ ^ 2 :=
  (hs2_product_le hn hc).trans (le_of_eq (by ring))

/-- The Schur sum of Step 2 (proof of Lemma 11.4). -/
lemma sum_noise_le (A B : Λ → Λ → ℝ) (hA : ∀ x y, 0 ≤ A x y) (hB : ∀ x y, 0 ≤ B x y)
    (hArow : ∀ x, ∑ y, A x y ^ 2 ≤ (M : ℝ) ^ 4 * υ ^ 2 * h ^ 2)
    (hAcol : ∀ y, ∑ x, A x y ^ 2 ≤ (M : ℝ) ^ 4 * υ ^ 2 * h ^ 2) (f : Λ → ℂ)
    (hBT : ∑ z, ∑ x, B z x ≤ M * R ^ 8 * h ^ 6 * ∑ x, ‖f x‖ ^ 2)
    (hBw : ∀ z x, B z x ≤ (M : ℝ) ^ 2 * (wvec G f z * wvec G f x)) :
    ((M : ℝ)⁻¹) ^ 2 * ∑ x, ∑ y, ∑ z, S y z * (B z x * A x y) ≤ 65 * R ^ 8 * υ * h ^ 6 * ∑ x, ‖f x‖ ^ 2 := by
  have hM := D.M0
  have hq : 0 < (M : ℝ) * υ := mul_pos hM D.υ0
  have key := sum_split_schur_le D.Snonneg D.Ssymm D.Srow hA hB hq (sq_nonneg (M : ℝ)) (by positivity) hArow hAcol
    hBT (wvec G f) hBw (D.sum_wvec_sq_le f)
  set F := ∑ x, ‖f x‖ ^ 2 with hF
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : (M : ℝ) * υ * (M * R ^ 8 * h ^ 6 * F) +
      (M : ℝ) ^ 4 * υ ^ 2 * h ^ 2 / (M * υ) * (M : ℝ) ^ 2 * (64 * h ^ 4 * F) =
      (M : ℝ) ^ 2 * ((R ^ 8 + 64 * (M : ℝ) ^ 3) * (υ * h ^ 6 * F)) := by
    have := D.υ0.ne'
    have := hM.ne'
    field_simp
  rw [e] at key
  have h3 : (M : ℝ) ^ 3 ≤ R ^ 8 :=
    (pow_le_pow_left₀ hM.le D.MR 3).trans (pow_le_pow_right₀ D.R1 (by norm_num))
  have hh : 0 ≤ h := zero_le_one.trans D.h1
  have h4 : 0 ≤ υ * h ^ 6 * F := mul_nonneg (mul_nonneg D.υ0.le (pow_nonneg hh _)) hF0
  refine (mul_le_mul_of_nonneg_left key (sq_nonneg _)).trans ?_
  have e2 : ((M : ℝ)⁻¹) ^ 2 * ((M : ℝ) ^ 2 * ((R ^ 8 + 64 * (M : ℝ) ^ 3) * (υ * h ^ 6 * F))) =
      (R ^ 8 + 64 * (M : ℝ) ^ 3) * (υ * h ^ 6 * F) := by
    have := hM.ne'
    field_simp
  rw [e2]
  have := mul_le_mul_of_nonneg_right (show R ^ 8 + 64 * (M : ℝ) ^ 3 ≤ 65 * R ^ 8 by linarith) h4
  linarith

/-- The noise along `f`, and its transpose along `f`. -/
lemma noise_vec {V : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {CB : ℝ} (hCB : 0 ≤ CB)
    (hbr : ∀ u w : Λ × Fin M → ℂ, ∑ ι, ‖(Matrix.vecMulVec u w * V ι).trace‖ ^ 2 ≤
      CB * (M : ℝ)⁻¹ * ∑ x : Λ, ∑ y : Λ, S x y * hsNorm (block (Matrix.vecMulVec u w) y x) ^ 2)
    (f : Λ → ℂ) :
    ∑ ι, ∑ x, ‖siteTrace (G * V ι * (G * orbDiag f * Gᴴ)) x‖ ^ 2 ≤ CB * (65 * R ^ 8 * υ * h ^ 6 * ∑ x, ‖f x‖ ^ 2) ∧
    ∑ ι, ∑ x, ‖siteTrace (Gᴴ * orbDiag f * G * V ι * G) x‖ ^ 2 ≤
      CB * (65 * R ^ 8 * υ * h ^ 6 * ∑ x, ‖f x‖ ^ 2) := by
  constructor
  · refine (sum_siteTrace_sq_le V hCB hbr D.Snonneg G _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCB
    refine D.sum_noise_le (blk G) (blk (G * orbDiag f * Gᴴ)) (blk_nonneg _) (blk_nonneg _) D.sum_blk_sq_row
      D.sum_blk_sq_col f ?_ ?_
    · rw [← hs2_eq_sum_blk]
      exact hs2_product D.norm D.sum_blk_col f
    · exact fun z x => D.blk_product_wvec (fun a b => le_add_of_nonneg_right (blk_nonneg _ _ _)) f z x
  · have e : Gᴴ * orbDiag f * G = Gᴴ * orbDiag f * Gᴴᴴ := by rw [Matrix.conjTranspose_conjTranspose]
    refine (sum_siteTrace_sq_le V hCB hbr D.Snonneg _ G).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCB
    set K := Gᴴ * orbDiag f * G with hK
    have e2 : ∑ x, ∑ y, ∑ z, S y z * (blk G z x * blk K x y) =
        ∑ x, ∑ y, ∑ z, S y z * ((fun a b => blk K b a) z x * (fun a b => blk G b a) x y) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      rw [D.Ssymm z y, mul_comm (blk G y x)]
    rw [e2]
    refine D.sum_noise_le (fun a b => blk G b a) (fun a b => blk K b a) (fun _ _ => blk_nonneg _ _ _)
      (fun _ _ => blk_nonneg _ _ _) D.sum_blk_sq_col D.sum_blk_sq_row f ?_ ?_
    · rw [Finset.sum_comm, ← hs2_eq_sum_blk, e]
      refine hs2_product ?_ ?_ f
      · rw [Matrix.l2_opNorm_conjTranspose]
        exact D.norm
      · intro x
        simp only [blk_conjTranspose]
        exact D.sum_blk_row x
    · intro z x
      rw [e, mul_comm (wvec G f z)]
      exact D.blk_product_wvec (fun a b => by rw [blk_conjTranspose]; exact le_add_of_nonneg_left (blk_nonneg _ _ _))
        f x z

end Bulk

/-- `star` of a site trace is the site trace of the adjoint. -/
lemma siteTrace_conjTranspose (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    siteTrace Aᴴ x = conj (siteTrace A x) := by
  unfold siteTrace
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  rfl

/-- The noise of `X⁺` applied to `f`, and its transpose applied to `f`. -/
lemma pairNoise_mulVec (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ι : CubeDirection Λ M)
    (f : Λ → ℂ) (x : Λ) :
    let V := modDirection S s G (direction S ι)
    (pairNoise S s G Gᴴ ι *ᵥ f) x = -(siteTrace (G * V * (G * orbDiag f * Gᴴ)) x +
        conj (siteTrace (G * V * (G * orbDiag (star f) * Gᴴ)) x)) ∧
    ((pairNoise S s G Gᴴ ι)ᵀ *ᵥ f) x = -(siteTrace (Gᴴ * orbDiag f * G * V * G) x +
        conj (siteTrace (Gᴴ * orbDiag (star f) * G * V * G) x)) := by
  intro V
  have hV : modDirection S s Gᴴ (direction S ι) = Vᴴ :=
    QD.Lib.modDirection_conjTranspose S s G _ (QD.Lib.Direction.isHermitian_direction S ι)
  have hA : resolventNoise S s G ι = -(G * V * G) := rfl
  have hB : resolventNoise S s Gᴴ ι = -(Gᴴ * Vᴴ * Gᴴ) := by
    unfold resolventNoise
    rw [hV]
  have hD : ∀ g : Λ → ℂ, (orbDiag g : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)ᴴ = orbDiag (star g) := fun g =>
    (QD.Lib.orbDiag_star g).symm
  have e1 : G * orbDiag f * (Gᴴ * Vᴴ * Gᴴ) = (G * V * (G * orbDiag (star f) * Gᴴ))ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD, star_star, Matrix.mul_assoc]
  have e2 : Gᴴ * Vᴴ * Gᴴ * orbDiag f * G = (Gᴴ * orbDiag (star f) * G * V * G)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD, star_star, Matrix.mul_assoc]
  constructor
  · unfold pairNoise
    rw [hA, hB, Matrix.add_mulVec, Pi.add_apply, ← QD.Lib.siteTrace_mul_orbDiag_mul,
      ← QD.Lib.siteTrace_mul_orbDiag_mul, ← siteTrace_conjTranspose, ← e1, neg_add]
    congr 1
    · rw [show -(G * V * G) * orbDiag f * Gᴴ = -(G * V * (G * orbDiag f * Gᴴ)) by
        simp only [Matrix.neg_mul, Matrix.mul_assoc]]
      simp [siteTrace]
    · rw [Matrix.mul_neg]
      simp [siteTrace]
  · unfold pairNoise
    rw [hA, hB, Matrix.transpose_add, ← QD.Lib.twoRes_swap, ← QD.Lib.twoRes_swap, Matrix.add_mulVec, Pi.add_apply,
      ← QD.Lib.siteTrace_mul_orbDiag_mul, ← QD.Lib.siteTrace_mul_orbDiag_mul, ← siteTrace_conjTranspose, ← e2, neg_add]
    congr 1
    · rw [show Gᴴ * orbDiag f * -(G * V * G) = -(Gᴴ * orbDiag f * G * V * G) by
        simp only [Matrix.mul_neg, Matrix.mul_assoc]]
      simp [siteTrace]
    · rw [Matrix.neg_mul, Matrix.neg_mul]
      simp [siteTrace]

/-- The two noise bounds of (11.12). -/
lemma Bulk.noise_le {S : Matrix Λ Λ ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s R h υ : ℝ} (D : Bulk S G s R h υ)
    {CB : ℝ} (hCB : 0 ≤ CB)
    (hbr : ∀ u w : Λ × Fin M → ℂ, ∑ ι, ‖(Matrix.vecMulVec u w * modDirection S s G (direction S ι)).trace‖ ^ 2 ≤
      CB * (M : ℝ)⁻¹ * ∑ x : Λ, ∑ y : Λ, S x y * hsNorm (block (Matrix.vecMulVec u w) y x) ^ 2) :
    ‖∑ ι : CubeDirection Λ M, (pairNoise S s G Gᴴ ι)ᴴ * pairNoise S s G Gᴴ ι‖ ≤ 260 * CB * R ^ 8 * υ * h ^ 6 ∧
    ‖∑ ι : CubeDirection Λ M, pairNoise S s G Gᴴ ι * (pairNoise S s G Gᴴ ι)ᴴ‖ ≤ 260 * CB * R ^ 8 * υ * h ^ 6 := by
  have hh : 0 ≤ h := zero_le_one.trans D.h1
  have hR : 0 ≤ R := zero_le_one.trans D.R1
  have hK : 0 ≤ 260 * CB * R ^ 8 * υ * h ^ 6 := by
    have := D.υ0.le
    positivity
  have two : ∀ a b : ℂ, ‖-(a + conj b)‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    intro a b
    have h1 : ‖-(a + conj b)‖ ≤ ‖a‖ + ‖b‖ := by
      rw [norm_neg]
      exact (norm_add_le _ _).trans_eq (by rw [RCLike.norm_conj])
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hstar : ∀ f : Λ → ℂ, ∑ x, ‖(star f) x‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := fun f => by
    simp only [Pi.star_apply, norm_star]
  have comb : ∀ a b : CubeDirection Λ M → Λ → ℂ, ∀ F : ℝ,
      ∑ ι, ∑ x, ‖a ι x‖ ^ 2 ≤ CB * (65 * R ^ 8 * υ * h ^ 6 * F) →
      ∑ ι, ∑ x, ‖b ι x‖ ^ 2 ≤ CB * (65 * R ^ 8 * υ * h ^ 6 * F) →
      ∑ ι, ∑ x, ‖-(a ι x + conj (b ι x))‖ ^ 2 ≤ 260 * CB * R ^ 8 * υ * h ^ 6 * F := by
    intro a b F ha hb
    have : ∑ ι, ∑ x, ‖-(a ι x + conj (b ι x))‖ ^ 2 ≤
        2 * ∑ ι, ∑ x, ‖a ι x‖ ^ 2 + 2 * ∑ ι, ∑ x, ‖b ι x‖ ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun ι _ => Finset.sum_le_sum fun x _ => two _ _
    linarith
  constructor
  · refine norm_sum_conjTranspose_mul_le _ hK fun f => ?_
    have h1 := (D.noise_vec hCB hbr f).1
    have h2 := (D.noise_vec hCB hbr (star f)).1
    rw [hstar] at h2
    refine le_trans (le_of_eq ?_) (comb _ _ _ h1 h2)
    exact Finset.sum_congr rfl fun ι _ => Finset.sum_congr rfl fun x _ => by rw [(pairNoise_mulVec S s G ι f x).1]
  · have e : ∑ ι : CubeDirection Λ M, pairNoise S s G Gᴴ ι * (pairNoise S s G Gᴴ ι)ᴴ =
        ∑ ι : CubeDirection Λ M, ((pairNoise S s G Gᴴ ι)ᴴ)ᴴ * (pairNoise S s G Gᴴ ι)ᴴ := by
      simp only [Matrix.conjTranspose_conjTranspose]
    rw [e]
    refine norm_sum_conjTranspose_mul_le _ hK fun f => ?_
    have h1 := (D.noise_vec hCB hbr (star f)).2
    have h2 := (D.noise_vec hCB hbr (star (star f))).2
    rw [hstar] at h1
    rw [star_star] at h2
    refine le_trans (le_of_eq ?_) (comb _ _ _ h1 h2)
    refine Finset.sum_congr rfl fun ι _ => Finset.sum_congr rfl fun x _ => ?_
    have hr : ∀ a b : Λ, conj (pairNoise S s G Gᴴ ι a b) = pairNoise S s G Gᴴ ι a b := by
      intro a b
      have hb1 : (pairNoise S s G Gᴴ ι *ᵥ Pi.single b 1) a = pairNoise S s G Gᴴ ι a b := by
        rw [Matrix.mulVec_single_one]
        rfl
      have hs : star (Pi.single b (1 : ℂ) : Λ → ℂ) = Pi.single b 1 := by
        rw [← Pi.single_star, star_one]
      rw [← hb1, (pairNoise_mulVec S s G ι _ a).1, hs]
      simp only [map_neg, map_add, Complex.conj_conj, add_comm]
    have hc : ((pairNoise S s G Gᴴ ι)ᴴ *ᵥ f) x = conj (((pairNoise S s G Gᴴ ι)ᵀ *ᵥ star f) x) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.transpose_apply, map_sum, map_mul,
        Pi.star_apply, starRingEnd_apply, star_star]
    rw [hc, RCLike.norm_conj, (pairNoise_mulVec S s G ι (star f) x).2, star_star]

end QD.ContinuationCoefficients
