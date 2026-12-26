module

public import QD.Lib.OrdersUpTo
public import QD.Statements.M8.M8AverageClaim
public import QD.Proofs.M8AverageClaim.Fejer
import QD.Lib.BlockTools
import QD.Lib.Split
import QD.Lib.MatrixBasics
import QD.Lib.MatrixNorms

/-!
# Proof of Claim `M8AverageClaim`, the Fejér average of the weight ((13.14))

Source: §13.3. The average multiplies an entry by the Fourier transform of the density. For the lower
bound the Sobolev inequality is applied to each component of `G^{(k')} 𝒮_u v`; a derivative in `u` raises the order by one and costs
the ratio of two test denominators, which is at most `ℓ_in^{35}`.
-/

public section

open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator
open MeasureTheory Complex

namespace QD.M8AverageClaim

open QD.Lib.OrdersUpTo
open QD.Lib.FejerPos (wt rot norm_fejerPhase continuous_fejerPhase fejerDensity_eq integrable_fejerDensity
  fejerDensity_nonneg dot_fejerAverage)

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The average -/

lemma conj_fejerPhase_mul (hTilde : ℝ) (u : Fin 3 → ℝ) (x y : Fin 3 → ℤ) :
    conj (M8.fejerPhase hTilde u x) * M8.fejerPhase hTilde u y =
      ∏ i, ch (u i * (((y i : ℝ) - x i) / hTilde)) := by
  simp only [M8.fejerPhase, ch, ← exp_conj, ← Complex.exp_add, ← Complex.exp_sum, map_mul, conj_I, conj_ofReal]
  congr 1
  simp only [Fin.sum_univ_three]
  push_cast
  ring

lemma integral_density_prod_ch (δ : Fin 3 → ℝ) :
    ∫ u : Fin 3 → ℝ, (M8.fejerDensity u : ℂ) * ∏ i, ch (u i * δ i) =
      ∏ i, ((max (1 - |δ i / 2|) 0 : ℝ) : ℂ) := by
  have h : ∀ u : Fin 3 → ℝ, (M8.fejerDensity u : ℂ) * ∏ i, ch (u i * δ i) = ∏ i, ((wt (u i) : ℂ) * ch (u i * δ i)) := by
    intro u
    rw [fejerDensity_eq, ofReal_prod, Finset.prod_mul_distrib]
  simp_rw [h]
  rw [integral_fintype_prod_volume_eq_prod fun i (t : ℝ) => (wt t : ℂ) * ch (t * δ i)]
  exact Finset.prod_congr rfl fun i _ => integral_wt_ch (δ i)

lemma integral_density : ∫ u, M8.fejerDensity u = 1 := by
  have h := integral_density_prod_ch 0
  have e : ∀ u : Fin 3 → ℝ, ∏ i, ch (u i * (0 : Fin 3 → ℝ) i) = 1 := fun u => by simp [ch]
  simp only [e, mul_one] at h
  rw [integral_complex_ofReal] at h
  simp only [Pi.zero_apply, zero_div, abs_zero, sub_zero, zero_le_one, max_eq_left, ofReal_one, Finset.prod_const_one] at h
  exact_mod_cast h

/-- The average multiplies the `xy` block by the triangle functions. -/
lemma fejerAverage_eq_multiplier (hTilde : ℝ) (Ψ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (h0 : 0 < hTilde) :
    M8.fejerAverage hTilde Ψ = M8.fejerMultiplier hTilde Ψ := by
  ext p q
  simp only [M8.fejerAverage, M8.fejerMultiplier, Matrix.of_apply]
  have e : ∀ u : Fin 3 → ℝ, (M8.fejerDensity u : ℂ) *
      (conj (M8.fejerPhase hTilde u p.1.1) * Ψ p q * M8.fejerPhase hTilde u q.1.1) =
      ((M8.fejerDensity u : ℂ) * ∏ i, ch (u i * (((q.1.1 i : ℝ) - p.1.1 i) / hTilde))) * Ψ p q := by
    intro u
    rw [← conj_fejerPhase_mul]
    ring
  simp_rw [e]
  rw [integral_mul_const, integral_density_prod_ch, ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 3
  rw [abs_div, abs_div, abs_of_pos h0, abs_two, abs_sub_comm, Int.cast_sub, div_div, mul_comm hTilde]

lemma norm_toLp_rot (hTilde : ℝ) (u : Fin 3 → ℝ) (f : Λ × Fin M → ℂ) :
    ‖WithLp.toLp 2 (rot hTilde u f)‖ = ‖WithLp.toLp 2 f‖ := by
  simp only [EuclideanSpace.norm_eq, rot, norm_mul, norm_fejerPhase, one_mul]

lemma norm_dot_le_opNorm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (a b : n → ℂ) :
    ‖star a ⬝ᵥ (A *ᵥ b)‖ ≤ ‖WithLp.toLp 2 a‖ * (matOpNorm A * ‖WithLp.toLp 2 b‖) := by
  have e : star a ⬝ᵥ (A *ᵥ b) =
      inner ℂ (WithLp.toLp 2 a) (Matrix.toEuclideanCLM (𝕜 := ℂ) A (WithLp.toLp 2 b)) := by
    rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [e]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))

/-- The average does not increase the norm. -/
lemma matOpNorm_fejerAverage_le (hTilde : ℝ) (Ψ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    matOpNorm (M8.fejerAverage hTilde Ψ) ≤ matOpNorm Ψ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  set y := Matrix.toEuclideanCLM (𝕜 := ℂ) (M8.fejerAverage hTilde Ψ) v with hy
  have hy' : y.ofLp = M8.fejerAverage hTilde Ψ *ᵥ v.ofLp := Matrix.ofLp_toEuclideanCLM _ _
  have h1 : ‖y‖ ^ 2 = ‖star y.ofLp ⬝ᵥ (M8.fejerAverage hTilde Ψ *ᵥ v.ofLp)‖ := by
    rw [← hy', Lib.MatrixBasics.star_dotProduct_self, norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), EuclideanSpace.norm_sq_eq]
  have h2 : ‖y‖ ^ 2 ≤ ‖y‖ * (matOpNorm Ψ * ‖v‖) := by
    rw [h1, dot_fejerAverage]
    refine (norm_integral_le_of_norm_le (integrable_fejerDensity.mul_const (‖y‖ * (matOpNorm Ψ * ‖v‖)))
      (Filter.Eventually.of_forall fun u => ?_)).trans_eq ?_
    · rw [norm_mul, norm_real, Real.norm_of_nonneg (fejerDensity_nonneg u)]
      refine mul_le_mul_of_nonneg_left ((norm_dot_le_opNorm _ _ _).trans_eq ?_) (fejerDensity_nonneg u)
      rw [norm_toLp_rot, norm_toLp_rot, WithLp.toLp_ofLp, WithLp.toLp_ofLp]
    · rw [integral_mul_const, integral_density, one_mul]
  change ‖y‖ ≤ matOpNorm Ψ * ‖v‖
  rcases (norm_nonneg y).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · rw [sq] at h2
    exact le_of_mul_le_mul_left h2 h

/-! ### The weight -/

/-- The squared Euclidean length of `A v`. -/
noncomputable def sq2 (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (v : Λ × Fin M → ℂ) : ℝ :=
  ∑ p, ‖(A *ᵥ v) p‖ ^ 2

lemma sq2_nonneg (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (v : Λ × Fin M → ℂ) : 0 ≤ sq2 A v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma dot_conjTranspose_mul_self (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (v : Λ × Fin M → ℂ) :
    star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) = (sq2 A v : ℂ) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, Lib.MatrixBasics.star_dotProduct_self, sq2]

lemma dot_weightMatrix (P : Finset ℕ) (K : Finset (Fin 3 → ℕ)) (ℓin : ℝ) (γ : ℕ → ℝ) (h : ℕ → ℝ)
    (G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (v : Λ × Fin M → ℂ) :
    star v ⬝ᵥ (M8.weightMatrix P K ℓin γ h G *ᵥ v) =
      ((ℓin ^ (12 : ℕ) * ∑ p, ‖v p‖ ^ 2 + ∑ j ∈ P, h j ^ (-2 : ℝ) *
        ∑ k ∈ K, (sq2 (orbDisplaceNorm γ k (G j)) v + sq2 (orbDisplaceNorm γ k (G j)ᴴ) v) : ℝ) : ℂ) := by
  have hadj : ∀ j k, sq2 (orbDisplaceNorm γ k (G j)ᴴ) v = sq2 (orbDisplaceNorm γ k (G j))ᴴ v := by
    intro j k
    rw [Lib.orbDisplaceNorm_conjTranspose]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mulVec, Pi.smul_apply, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hself : ∀ A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      star v ⬝ᵥ ((A * Aᴴ) *ᵥ v) = (sq2 Aᴴ v : ℂ) := by
    intro A
    conv_lhs => rw [show A * Aᴴ = (Aᴴ)ᴴ * Aᴴ by rw [Matrix.conjTranspose_conjTranspose]]
    exact dot_conjTranspose_mul_self _ _
  simp only [M8.weightMatrix, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul, dot_conjTranspose_mul_self, hself, hadj,
    Lib.MatrixBasics.star_dotProduct_self, ofReal_add, ofReal_mul, ofReal_sum, Finset.mul_sum]

lemma isHermitian_weightMatrix (P : Finset ℕ) (K : Finset (Fin 3 → ℕ)) (ℓin : ℝ) (γ : ℕ → ℝ) (h : ℕ → ℝ)
    (G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : (M8.weightMatrix P K ℓin γ h G).IsHermitian := by
  simp only [Matrix.IsHermitian, M8.weightMatrix, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_one, RCLike.star_def, conj_ofReal]

lemma isHermitian_fejerAverage (hTilde : ℝ) (h0 : 0 < hTilde) {Ψ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hΨ : Ψ.IsHermitian) : (M8.fejerAverage hTilde Ψ).IsHermitian := by
  rw [fejerAverage_eq_multiplier _ _ h0]
  ext p q
  simp only [Matrix.conjTranspose_apply, M8.fejerMultiplier, Matrix.of_apply, star_mul', RCLike.star_def, conj_ofReal]
  rw [show conj (Ψ q p) = Ψ p q from hΨ.apply p q]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show q.1.1 i - p.1.1 i = -(p.1.1 i - q.1.1 i) by ring, Int.cast_neg, abs_neg]

/-! ### The denominators -/

/-- The cost of at most three derivatives: the ratio of two test denominators. -/
lemma denominator_ratio {L ht : ℝ} {qStar a m qmax : ℕ} (hL : 1 ≤ L) (ht1 : 1 ≤ ht) (hm : m ≤ 3) (hb : a + m ≤ qmax)
    (hq : 1 ≤ qmax) {Cq : ℝ} (hCq : 0 < Cq) (hqmax : (qmax : ℝ) ≤ Cq * Real.log L)
    (hbig : ((qStar + 3).factorial : ℝ) ^ 2 * (12 * Cq) ^ 6 ≤ L) :
    M3.jumpDenominators L ht qStar (a + m) / (ht ^ m * M3.jumpDenominators L ht qStar a) ≤ L ^ (35 : ℕ) := by
  have hL0 : 0 < L := by linarith
  have ht0 : 0 < ht := by linarith
  set e : ℕ → ℝ := fun j => 2 / 10 ^ 8 * (j : ℝ) + 10 * ((j - qStar : ℕ) : ℝ) with he
  set f : ℕ → ℝ := fun j => (j.factorial : ℝ) ^ (if qStar < j then 2 else 0) with hf
  have hγ : ∀ j, M3.jumpDenominators L ht qStar j = ht ^ j * L ^ e j * f j := fun j => rfl
  have hf1 : ∀ j, 1 ≤ f j := fun j => one_le_pow₀ (Nat.one_le_cast.2 j.factorial_pos)
  have hexp : e (a + m) ≤ 31 + e a := by
    have h1 : ((a + m - qStar : ℕ) : ℝ) ≤ ((a - qStar : ℕ) : ℝ) + 3 := by
      exact_mod_cast (by omega : a + m - qStar ≤ a - qStar + 3)
    have h2 : (m : ℝ) ≤ 3 := by exact_mod_cast hm
    simp only [he, Nat.cast_add]
    linarith
  have hfac : f (a + m) ≤ (((qStar + 3).factorial : ℝ) ^ 2 * (qmax : ℝ) ^ 6) * f a := by
    have hF1 : (1 : ℝ) ≤ ((qStar + 3).factorial : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (Nat.factorial_pos _))
    have hQ1 : (1 : ℝ) ≤ (qmax : ℝ) ^ 6 := one_le_pow₀ (Nat.one_le_cast.2 hq)
    have hfa := hf1 a
    by_cases h1 : qStar < a
    · have h2 : qStar < a + m := by omega
      have h3 : (a + m).factorial ≤ a.factorial * qmax ^ 3 := by
        rw [← Nat.factorial_mul_ascFactorial]
        refine Nat.mul_le_mul_left _ ((Nat.ascFactorial_le_pow_add a m).trans ?_)
        exact (Nat.pow_le_pow_left hb m).trans (Nat.pow_le_pow_right hq hm)
      have h4 : f (a + m) ≤ (qmax : ℝ) ^ 6 * f a := by
        simp only [hf, ite_eq_left h1, ite_eq_left h2]
        have h5 : ((a + m).factorial : ℝ) ≤ a.factorial * (qmax : ℝ) ^ 3 := by exact_mod_cast h3
        refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h5 2).trans_eq ?_
        ring
      refine h4.trans ?_
      refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hF1) (by positivity)
    · have h4 : f (a + m) ≤ ((qStar + 3).factorial : ℝ) ^ 2 := by
        simp only [hf]
        split_ifs with h2
        · refine pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (Nat.factorial_le (by omega))) 2
        · rw [pow_zero]
          exact hF1
      refine h4.trans ?_
      refine (le_mul_of_one_le_right (by positivity) hQ1).trans (le_mul_of_one_le_right (by positivity) hfa)
  have hlog : (qmax : ℝ) ^ 6 ≤ (12 * Cq) ^ 6 * L ^ (2⁻¹ : ℝ) := by
    have h1 := Real.log_le_rpow_div hL0.le (ε := 1 / 12) (by norm_num)
    have h2 : (qmax : ℝ) ≤ 12 * Cq * L ^ (1 / 12 : ℝ) := by
      refine hqmax.trans ((mul_le_mul_of_nonneg_left h1 hCq.le).trans_eq ?_)
      ring
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 6).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hL0.le]
    norm_num
  have hF : ((qStar + 3).factorial : ℝ) ^ 2 * (qmax : ℝ) ^ 6 ≤ L ^ (4 : ℕ) := by
    refine (mul_le_mul_of_nonneg_left hlog (by positivity)).trans ?_
    rw [← mul_assoc]
    have h1 : L ^ (2⁻¹ : ℝ) ≤ L ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    refine (mul_le_mul hbig h1 (by positivity) hL0.le).trans_eq ?_
    ring
  have hrp : L ^ e (a + m) ≤ L ^ (31 : ℕ) * L ^ e a := by
    rw [← Real.rpow_natCast L 31, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL (by exact_mod_cast hexp)
  have hfa := hf1 a
  have hfa0 : 0 ≤ f a := by linarith
  rw [hγ, hγ, div_le_iff₀ (by
    have := Real.rpow_pos_of_pos hL0 (e a)
    have : 0 < f a := by linarith
    positivity)]
  have h5 : f (a + m) ≤ L ^ (4 : ℕ) * f a := hfac.trans (mul_le_mul_of_nonneg_right hF hfa0)
  have h6 : L ^ e (a + m) * f (a + m) ≤ (L ^ (31 : ℕ) * L ^ e a) * (L ^ (4 : ℕ) * f a) :=
    mul_le_mul hrp h5 (le_trans zero_le_one (hf1 _)) (mul_nonneg (by positivity) (Real.rpow_nonneg hL0.le _))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h6 (pow_nonneg ht0.le _)).trans_eq ?_
  rw [pow_add]
  ring

/-! ### The Sobolev bound for a displaced matrix -/

/-- The order `k + k''` with `k'' ∈ {0,1}³`. -/
def raise (k : Fin 3 → ℕ) (ε : Fin 3 → Bool) : Fin 3 → ℕ :=
  fun i => k i + if ε i then 1 else 0

/-- The number of derivatives. -/
def count (ε : Fin 3 → Bool) : ℕ :=
  (Finset.univ.filter fun i => ε i = true).card

lemma count_le (ε : Fin 3 → Bool) : count ε ≤ 3 :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

lemma multiIndexAbs_raise (k : Fin 3 → ℕ) (ε : Fin 3 → Bool) :
    multiIndexAbs (raise k ε) = multiIndexAbs k + count ε := by
  simp only [multiIndexAbs, raise, count, Finset.sum_add_distrib, Finset.card_filter]

lemma continuous_sq2_rot (hTilde : ℝ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (v : Λ × Fin M → ℂ) :
    Continuous fun u => sq2 A (rot hTilde u v) := by
  unfold sq2
  refine continuous_finsetSum _ fun p _ => (Continuous.norm ?_).pow 2
  simp only [Matrix.mulVec, dotProduct, rot]
  exact continuous_finsetSum _ fun q _ => continuous_const.mul ((continuous_fejerPhase hTilde _).mul continuous_const)

lemma integrable_density_sq2 (hTilde : ℝ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (v : Λ × Fin M → ℂ) :
    Integrable fun u => M8.fejerDensity u * sq2 A (rot hTilde u v) := by
  refine integrable_fejerDensity.mul_bdd (c := ‖A‖ ^ 2 * ∑ p, ‖v p‖ ^ 2)
    (continuous_sq2_rot hTilde A v).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (sq2_nonneg _ _)]
  refine (Lib.MatrixNorms.sum_norm_sq_mulVec_le A _).trans_eq ?_
  simp only [rot, norm_mul, norm_fejerPhase, one_mul]

/-- The squared length of `G^{(k')} v` is controlled by the averages of the lengths at the orders `k' + k''`. -/
lemma sq2_le_average {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j) {hTilde B : ℝ} (h0 : 0 < hTilde) (k : Fin 3 → ℕ)
    (hB : ∀ ε, γ (multiIndexAbs k + count ε) / (hTilde ^ count ε * γ (multiIndexAbs k)) ≤ B)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (v : Λ × Fin M → ℂ) :
    sq2 (orbDisplaceNorm γ k G) v ≤ 4096 * B ^ 2 * ∑ ε : Fin 3 → Bool,
      ∫ u, M8.fejerDensity u * sq2 (orbDisplaceNorm γ (raise k ε) G) (rot hTilde u v) := by
  set ξ : (Λ × Fin M) → (Λ × Fin M) → Fin 3 → ℝ := fun p q i => ((q.1.1 i : ℝ) - p.1.1 i) / hTilde with hξ
  set a : (Λ × Fin M) → (Λ × Fin M) → ℂ := fun p q => orbDisplaceNorm γ k G p q * v q with ha
  set c : (Fin 3 → Bool) → ℂ := fun ε =>
    ((γ (multiIndexAbs (raise k ε)) : ℂ) * (γ (multiIndexAbs k) : ℂ)⁻¹) *
      ∏ i, (if ε i then -I / (hTilde : ℂ) else 1) with hc
  have hcB : ∀ ε, ‖c ε‖ ≤ B := by
    intro ε
    have hnorm : ∏ i, ‖(if ε i then -I / (hTilde : ℂ) else 1)‖ = (hTilde⁻¹) ^ count ε := by
      have e : ∀ i, ‖(if ε i then -I / (hTilde : ℂ) else 1)‖ = if ε i = true then hTilde⁻¹ else 1 := by
        intro i
        split_ifs
        · rw [norm_div, norm_neg, norm_I, norm_real, Real.norm_of_nonneg h0.le, one_div]
        · exact norm_one
      simp_rw [e]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, count]
    refine le_of_eq_of_le ?_ (hB ε)
    simp only [hc, norm_mul, norm_inv, norm_prod, hnorm, norm_real, Real.norm_of_nonneg (hγ _).le,
      multiIndexAbs_raise, inv_pow]
    rw [div_eq_mul_inv, mul_inv]
    ring
  have hterm : ∀ (ε : Fin 3 → Bool) (p q : Λ × Fin M) (u : Fin 3 → ℝ),
      a p q * ∏ i, (der (ε i) (ξ p q i) * ch (u i * ξ p q i)) =
        c ε * conj (M8.fejerPhase hTilde u p.1.1) *
          (orbDisplaceNorm γ (raise k ε) G p q * rot hTilde u v q) := by
    intro ε p q u
    have hmono : (displacementMonomial (raise k ε) (p.1.1 - q.1.1) : ℂ) =
        (displacementMonomial k (p.1.1 - q.1.1) : ℂ) *
          ∏ i, (if ε i then ((p.1.1 i : ℂ) - q.1.1 i) else 1) := by
      simp only [displacementMonomial, raise, pow_add, Finset.prod_mul_distrib, Int.cast_mul, Int.cast_prod,
        Int.cast_pow, Pi.sub_apply, Int.cast_sub]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> simp
    have hder : ∏ i, der (ε i) (ξ p q i) =
        (∏ i, (if ε i then -I / (hTilde : ℂ) else 1)) * ∏ i, (if ε i then ((p.1.1 i : ℂ) - q.1.1 i) else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [der, hξ]
      split_ifs
      · push_cast
        ring
      · rw [one_mul]
    have hk : (γ (multiIndexAbs (raise k ε)) : ℂ) ≠ 0 := ofReal_ne_zero.2 (hγ _).ne'
    rw [Finset.prod_mul_distrib, hder, ← conj_fejerPhase_mul]
    simp only [ha, hc, rot, Lib.orbDisplaceNorm_apply, hmono]
    field_simp
  have hcomp : ∀ p, ‖(orbDisplaceNorm γ k G *ᵥ v) p‖ ^ 2 ≤ 4096 * ∑ ε : Fin 3 → Bool,
      ∫ u, M8.fejerDensity u * (B ^ 2 * ‖(orbDisplaceNorm γ (raise k ε) G *ᵥ rot hTilde u v) p‖ ^ 2) := by
    intro p
    have h := sobolev 3 (a p) (ξ p)
    rw [show (4096 : ℝ) = 16 ^ 3 by norm_num]
    refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ => ?_) (by positivity))
    refine integral_mono (integrable_wt_expSum 3 (a p) (ξ p) ε) ?_ fun u => ?_
    · have hi := (integrable_density_sq2 hTilde (orbDisplaceNorm γ (raise k ε) G) v).const_mul (B ^ 2)
      refine hi.mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
      · refine integrable_fejerDensity.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
        refine continuous_const.mul ((Continuous.norm ?_).pow 2)
        simp only [Matrix.mulVec, dotProduct, rot]
        exact continuous_finsetSum _ fun q _ =>
          continuous_const.mul ((continuous_fejerPhase hTilde _).mul continuous_const)
      · rw [Real.norm_of_nonneg (mul_nonneg (fejerDensity_nonneg u) (mul_nonneg (sq_nonneg _) (sq_nonneg _))),
          mul_left_comm]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (fejerDensity_nonneg u)) (sq_nonneg _)
        exact Finset.single_le_sum (f := fun p => ‖(orbDisplaceNorm γ (raise k ε) G *ᵥ rot hTilde u v) p‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
    · change (∏ i, wt (u i)) * ‖∑ q, a p q * ∏ i, (der (ε i) (ξ p q i) * ch (u i * ξ p q i))‖ ^ 2 ≤ _
      rw [← fejerDensity_eq]
      refine mul_le_mul_of_nonneg_left ?_ (fejerDensity_nonneg u)
      have e : ∑ q, a p q * ∏ i, (der (ε i) (ξ p q i) * ch (u i * ξ p q i)) =
          c ε * conj (M8.fejerPhase hTilde u p.1.1) *
            (orbDisplaceNorm γ (raise k ε) G *ᵥ rot hTilde u v) p := by
        simp_rw [hterm]
        rw [← Finset.mul_sum]
        rfl
      rw [e, norm_mul, norm_mul, RCLike.norm_conj, norm_fejerPhase, mul_one, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hcB ε) 2) (sq_nonneg _)
  refine (Finset.sum_le_sum fun p _ => hcomp p).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  have hi : ∀ p : Λ × Fin M, Integrable fun u => M8.fejerDensity u *
      ‖(orbDisplaceNorm γ (raise k ε) G *ᵥ rot hTilde u v) p‖ ^ 2 := by
    intro p
    refine (integrable_density_sq2 hTilde (orbDisplaceNorm γ (raise k ε) G) v).mono' ?_
      (Filter.Eventually.of_forall fun u => ?_)
    · refine integrable_fejerDensity.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
      refine (Continuous.norm ?_).pow 2
      simp only [Matrix.mulVec, dotProduct, rot]
      exact continuous_finsetSum _ fun q _ =>
        continuous_const.mul ((continuous_fejerPhase hTilde _).mul continuous_const)
    · rw [Real.norm_of_nonneg (mul_nonneg (fejerDensity_nonneg u) (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (fejerDensity_nonneg u)
      exact Finset.single_le_sum (f := fun p => ‖(orbDisplaceNorm γ (raise k ε) G *ᵥ rot hTilde u v) p‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
  have e : ∀ u, M8.fejerDensity u * sq2 (orbDisplaceNorm γ (raise k ε) G) (rot hTilde u v) =
      ∑ p, M8.fejerDensity u * ‖(orbDisplaceNorm γ (raise k ε) G *ᵥ rot hTilde u v) p‖ ^ 2 :=
    fun u => Finset.mul_sum _ _ _
  simp_rw [e]
  rw [integral_finsetSum _ fun p _ => hi p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)

/-! ### The claim -/

/-- Raising the retained orders stays among all orders. -/
lemma sum_raise_le {qmax : ℕ} (hq : 3 ≤ qmax) (ε : Fin 3 → Bool) (F : (Fin 3 → ℕ) → ℝ) (hF : ∀ k, 0 ≤ F k) :
    ∑ k ∈ M8.ordersUpTo (qmax - 3), F (raise k ε) ≤ ∑ k ∈ M8.ordersUpTo qmax, F k := by
  have hinj : Set.InjOn (fun k => raise k ε) (M8.ordersUpTo (qmax - 3) : Set (Fin 3 → ℕ)) := by
    intro a _ b _ hab
    funext i
    exact Nat.add_right_cancel (congrFun hab i)
  rw [← Finset.sum_image (f := F) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun K hK => ?_) fun k _ _ => hF k
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hK
  rw [mem_ordersUpTo] at hk ⊢
  rw [multiIndexAbs_raise]
  have := count_le ε
  omega

theorem proof : QD.M8AverageClaim.Stmt := by
  refine ⟨fun Λ M hTilde Ψ h0 => ⟨fejerAverage_eq_multiplier hTilde Ψ h0, fun x => ?_,
    matOpNorm_fejerAverage_le hTilde Ψ⟩, fun qStar Cq hCq => ?_⟩
  · rw [fejerAverage_eq_multiplier hTilde Ψ h0]
    ext a b
    simp [block, M8.fejerMultiplier]
  refine ⟨max 32768 (((qStar + 3).factorial : ℝ) ^ 2 * (12 * Cq) ^ 6), fun ℓin hℓ jfin qmax h3 hqmax hTilde ht1
    Λ M h G hh => ?_⟩
  dsimp only
  set γ : ℕ → ℝ := M3.jumpDenominators ℓin hTilde qStar with hγdef
  have hℓ1 : 32768 ≤ ℓin := (le_max_left _ _).trans hℓ
  have hbig := (le_max_right (32768 : ℝ) _).trans hℓ
  have hL : (1 : ℝ) ≤ ℓin := le_trans (by norm_num) hℓ1
  have h0 : 0 < hTilde := by linarith
  have hγ : ∀ j, 0 < γ j := fun j =>
    lt_of_lt_of_le zero_lt_one ((Lib.jumpDenominators_facts (qstar := qStar) hL le_rfl ht1).1 j)
  have hΨ := isHermitian_weightMatrix (Finset.range (jfin + 1)) (M8.ordersUpTo qmax) ℓin γ h G
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · refine Matrix.IsHermitian.sub ?_ (isHermitian_weightMatrix _ _ _ _ _ _)
    have hc : IsSelfAdjoint (((ℓin ^ (80 : ℕ) : ℝ)) : ℂ) := conj_ofReal _
    exact IsSelfAdjoint.smul hc (isHermitian_fejerAverage hTilde h0 hΨ)
  set Φ : ℕ → (Fin 3 → ℝ) → ℝ := fun j u => ∑ k ∈ M8.ordersUpTo qmax,
    (sq2 (orbDisplaceNorm γ k (G j)) (rot hTilde u v) + sq2 (orbDisplaceNorm γ k (G j)ᴴ) (rot hTilde u v)) with hΦ
  have hΦ0 : ∀ j u, 0 ≤ Φ j u := fun j u => Finset.sum_nonneg fun k _ => add_nonneg (sq2_nonneg _ _) (sq2_nonneg _ _)
  have hΦi : ∀ j, Integrable fun u => M8.fejerDensity u * Φ j u := by
    intro j
    simp only [hΦ, Finset.mul_sum, mul_add]
    exact integrable_finsetSum _ fun k _ => (integrable_density_sq2 _ _ _).add (integrable_density_sq2 _ _ _)
  set F : (Fin 3 → ℝ) → ℝ := fun u => ∑ j ∈ Finset.range (jfin + 1), h j ^ (-2 : ℝ) * Φ j u with hF
  have hh2 : ∀ j, 0 ≤ h j ^ (-2 : ℝ) := fun j => Real.rpow_nonneg (hh j).le _
  have hF0 : ∀ u, 0 ≤ F u := fun u => Finset.sum_nonneg fun j _ => mul_nonneg (hh2 j) (hΦ0 j u)
  have hFi : Integrable fun u => M8.fejerDensity u * F u := by
    simp only [hF, Finset.mul_sum, mul_left_comm (M8.fejerDensity _)]
    exact integrable_finsetSum _ fun j _ => (hΦi j).const_mul _
  set I₀ : ℝ := ∫ u, M8.fejerDensity u * F u with hI
  have hI0 : 0 ≤ I₀ := integral_nonneg fun u => mul_nonneg (fejerDensity_nonneg u) (hF0 u)
  set N : ℝ := ∑ p, ‖v p‖ ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the average of the full weight
  have hfull : star v ⬝ᵥ (M8.fejerAverage hTilde (M8.weightFull jfin qmax ℓin γ h G) *ᵥ v) =
      ((ℓin ^ (12 : ℕ) * N + I₀ : ℝ) : ℂ) := by
    have e : ∀ u, (M8.fejerDensity u : ℂ) *
        (star (rot hTilde u v) ⬝ᵥ (M8.weightFull jfin qmax ℓin γ h G *ᵥ rot hTilde u v)) =
        ((M8.fejerDensity u * (ℓin ^ (12 : ℕ) * N) + M8.fejerDensity u * F u : ℝ) : ℂ) := by
      intro u
      have hr : ∑ p, ‖rot hTilde u v p‖ ^ 2 = N := by
        simp only [hN, rot, norm_mul, norm_fejerPhase, one_mul]
      rw [M8.weightFull, dot_weightMatrix, hr, ← mul_add, ofReal_mul]
    have hcst : Integrable fun u => M8.fejerDensity u * (ℓin ^ (12 : ℕ) * N) := integrable_fejerDensity.mul_const _
    rw [dot_fejerAverage]
    simp_rw [e]
    rw [integral_complex_ofReal, integral_add hcst hFi, integral_mul_const, integral_density, one_mul]
  -- the retained orders
  have hB : ∀ k ∈ M8.ordersUpTo (qmax - 3), ∀ ε,
      γ (multiIndexAbs k + count ε) / (hTilde ^ count ε * γ (multiIndexAbs k)) ≤ ℓin ^ (35 : ℕ) := by
    intro k hk ε
    rw [mem_ordersUpTo] at hk
    have := count_le ε
    exact denominator_ratio hL ht1 (count_le ε) (by omega : multiIndexAbs k + count ε ≤ qmax) (by omega) hCq hqmax hbig
  have hret : ∀ j, ∑ k ∈ M8.ordersUpTo (qmax - 3),
      (sq2 (orbDisplaceNorm γ k (G j)) v + sq2 (orbDisplaceNorm γ k (G j)ᴴ) v) ≤
        32768 * ℓin ^ (70 : ℕ) * ∫ u, M8.fejerDensity u * Φ j u := by
    intro j
    set T : (Fin 3 → Bool) → (Fin 3 → ℕ) → (Fin 3 → ℝ) → ℝ := fun ε k u =>
      M8.fejerDensity u * sq2 (orbDisplaceNorm γ (raise k ε) (G j)) (rot hTilde u v) +
        M8.fejerDensity u * sq2 (orbDisplaceNorm γ (raise k ε) (G j)ᴴ) (rot hTilde u v) with hT
    have hTi : ∀ ε k, Integrable (T ε k) := fun ε k =>
      (integrable_density_sq2 _ _ _).add (integrable_density_sq2 _ _ _)
    have h1 : ∀ k ∈ M8.ordersUpTo (qmax - 3),
        sq2 (orbDisplaceNorm γ k (G j)) v + sq2 (orbDisplaceNorm γ k (G j)ᴴ) v ≤
          4096 * ℓin ^ (70 : ℕ) * ∑ ε : Fin 3 → Bool, ∫ u, T ε k u := by
      intro k hk
      have e : (ℓin ^ (35 : ℕ)) ^ 2 = ℓin ^ (70 : ℕ) := by rw [← pow_mul]
      have ha := sq2_le_average hγ h0 k (hB k hk) (G j) v
      have hb := sq2_le_average hγ h0 k (hB k hk) (G j)ᴴ v
      rw [e] at ha hb
      refine (add_le_add ha hb).trans_eq ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun ε _ => ?_)
      exact (integral_add (integrable_density_sq2 _ _ _) (integrable_density_sq2 _ _ _)).symm
    have h2 : ∀ ε : Fin 3 → Bool, ∑ k ∈ M8.ordersUpTo (qmax - 3), ∫ u, T ε k u ≤
        ∫ u, M8.fejerDensity u * Φ j u := by
      intro ε
      rw [← integral_finsetSum _ fun k _ => hTi ε k]
      refine integral_mono (integrable_finsetSum _ fun k _ => hTi ε k) (hΦi j) fun u => ?_
      simp only [hT, ← mul_add, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (fejerDensity_nonneg u)
      exact sum_raise_le h3 ε (fun K => sq2 (orbDisplaceNorm γ K (G j)) (rot hTilde u v) +
        sq2 (orbDisplaceNorm γ K (G j)ᴴ) (rot hTilde u v)) fun _ => add_nonneg (sq2_nonneg _ _) (sq2_nonneg _ _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ => h2 ε) (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  have hsum : ∑ j ∈ Finset.range (jfin + 1), h j ^ (-2 : ℝ) * ∑ k ∈ M8.ordersUpTo (qmax - 3),
      (sq2 (orbDisplaceNorm γ k (G j)) v + sq2 (orbDisplaceNorm γ k (G j)ᴴ) v) ≤ 32768 * ℓin ^ (70 : ℕ) * I₀ := by
    have e : I₀ = ∑ j ∈ Finset.range (jfin + 1), h j ^ (-2 : ℝ) * ∫ u, M8.fejerDensity u * Φ j u := by
      simp only [hI, hF, Finset.mul_sum, mul_left_comm (M8.fejerDensity _)]
      rw [integral_finsetSum _ fun j _ => (hΦi j).const_mul _]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    rw [e, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    refine (mul_le_mul_of_nonneg_left (hret j) (hh2 j)).trans_eq ?_
    ring
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hfull, M8.weightRetained,
    dot_weightMatrix, ← ofReal_mul, ← ofReal_sub, zero_le_real, sub_nonneg]
  have h80 : ℓin ^ (12 : ℕ) * N ≤ ℓin ^ (80 : ℕ) * (ℓin ^ (12 : ℕ) * N) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL)
  have h70 : 32768 * ℓin ^ (70 : ℕ) ≤ ℓin ^ (80 : ℕ) := by
    rw [show (80 : ℕ) = 10 + 70 from rfl, pow_add ℓin 10 70]
    exact mul_le_mul_of_nonneg_right (hℓ1.trans (le_self_pow₀ hL (by norm_num))) (by positivity)
  rw [mul_add]
  exact add_le_add h80 (hsum.trans (mul_le_mul_of_nonneg_right h70 hI0))

end QD.M8AverageClaim
