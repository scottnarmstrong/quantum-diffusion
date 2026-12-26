module

public import QD.Statements.M1.Stability
public import QD.Statements.M4.M4RankClaim
public import QD.Statements.M7.M7aBlockNetsClaim
public import QD.Statements.M7.M7aExpConjClaim
public import QD.Statements.M7.M7aFourierCutoffClaim
public import QD.Statements.M7.ContinuationInitial
public import QD.Lib.ProfileBounds
public import QD.Proofs.ContinuationInitial.Scalar
public import QD.Proofs.ContinuationInitial.Tests
public import QD.Proofs.ContinuationInitial.Empirical
public import QD.Proofs.ContinuationInitial.Path

/-!
# Proof of Lemma 11.2: initial values of the orbital tests

The tests at `s_J` follow from the pointwise decay of the displaced blocks: inside the
cutoff the displacement factor beats the volume, outside it the profile (base family) or the exponential conjugation of the
inverse (further families) does. Item (ii) gives (P1) by Jensen's inequality for `S`, and the path norms follow from
`M7aBlockNetsClaim` and Schur's test for blocks.
-/

public section

open MeasureTheory Filter QD.Lib.BlockDecay QD.Lib.ProfileBounds QD.Lib.SiteFacts
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace QD.ContinuationInitial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The displacement monomial of order `|k|` is at most the distance to that power. -/
lemma abs_displacementMonomial_le (k : Fin 3 → ℕ) (x y : Fin 3 → ℤ) :
    ‖(displacementMonomial k (x - y) : ℂ)‖ ≤ (supDist x y : ℝ) ^ multiIndexAbs k := by
  unfold displacementMonomial multiIndexAbs
  rw [Int.cast_prod, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [Int.cast_pow, norm_pow, Complex.norm_intCast, Pi.sub_apply]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  have h : (x i - y i).natAbs ≤ supDist x y := Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact Nat.cast_le.2 h

/-- The blocks of a displaced resolvent in either orientation, from the decay of the blocks of the resolvent. -/
lemma norm_block_displaced_le (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {hd ε : ℝ} (hd0 : 0 < hd) (k : Fin 3 → ℕ)
    (hG : ∀ x y : Λ, ((supDist x.1 y.1 : ℝ) / hd) ^ multiIndexAbs k * ‖block G x y‖ ≤ ε * rate x.1 y.1) :
    ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ x y : Λ,
      ‖block (orbDisplaceNorm (M3.familyDenominators hd) k G') x y‖ ≤ ε * rate x.1 y.1 := by
  intro G' hG' x y
  have h : block (orbDisplaceNorm (M3.familyDenominators hd) k G') x y =
      (((hd ^ multiIndexAbs k : ℝ) : ℂ)⁻¹ * (displacementMonomial k (x.1 - y.1) : ℂ)) • block G' x y := by
    ext a b
    simp only [block, orbDisplaceNorm, orbDisplace, M3.familyDenominators, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [h, norm_smul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hd0.le _)]
  have h1 : (hd ^ multiIndexAbs k)⁻¹ * ‖(displacementMonomial k (x.1 - y.1) : ℂ)‖ ≤
      ((supDist x.1 y.1 : ℝ) / hd) ^ multiIndexAbs k := by
    rw [div_pow, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (abs_displacementMonomial_le k x.1 y.1) (inv_nonneg.2 (pow_nonneg hd0.le _))
  refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ?_
  rcases Set.mem_insert_iff.1 hG' with rfl | hG'
  · exact hG x y
  · rw [Set.mem_singleton_iff] at hG'
    have h2 : block G' x y = (block G y x)ᴴ := by
      rw [hG']
      rfl
    have h3 : supDist x.1 y.1 = supDist y.1 x.1 := QD.Lib.SupDist.supDist_comm _ _
    rw [h2, Matrix.l2_opNorm_conjTranspose, h3, rate_comm]
    exact hG y x

/-- A bound `(d/h_d)^q f(d) (1 + d)⁴ ≤ J^{-200}` and `‖G_{xy}‖ ≤ b f(d)` with `b ≤ J^{50}` give the decay. -/
lemma decay_of_scalar {J d hd f b n : ℝ} {q : ℕ} (hJ : 1 ≤ J) (hd0 : 0 < hd) (hdd : 0 ≤ d) (hn : n ≤ b * f)
    (hb : 0 ≤ b) (hbJ : b ≤ J ^ (50 : ℝ)) (h : (d / hd) ^ q * f * (1 + d) ^ 4 ≤ J ^ (-200 : ℝ)) :
    (d / hd) ^ q * n ≤ J ^ (-150 : ℝ) * ((1 + d) ^ 4)⁻¹ := by
  have hJ0 : 0 < J := by linarith
  have h4 : (0 : ℝ) < (1 + d) ^ 4 := pow_pos (by linarith) _
  rw [← div_eq_mul_inv, le_div_iff₀ h4]
  have h1 : (d / hd) ^ q * n * (1 + d) ^ 4 ≤ b * ((d / hd) ^ q * f * (1 + d) ^ 4) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (pow_nonneg (div_nonneg hdd hd0.le) q)) h4.le
    refine this.trans_eq ?_
    ring
  refine h1.trans ((mul_le_mul_of_nonneg_left h hb).trans ?_)
  refine (mul_le_mul_of_nonneg_right hbJ (Real.rpow_nonneg hJ0.le _)).trans_eq ?_
  rw [← Real.rpow_add hJ0]
  norm_num

/-- The profile decays at least like the square in the fourth power. -/
lemma profile_pow_four_le {Cpr q J : ℝ} (hC : 0 < Cpr) (hq : 1 ≤ q) (hJ : 0 < J) (x y : Fin 3 → ℤ) :
    profile Cpr q J x y ^ 4 ≤
      ((1 + (supDist x y : ℝ)) ^ 2)⁻¹ * ((1 + (supDist x y : ℝ) / (Cpr * q * J)) ^ 2)⁻¹ := by
  have hd : (0 : ℝ) ≤ supDist x y := Nat.cast_nonneg _
  have h1 : (0 : ℝ) < 1 + supDist x y := by linarith
  have hL : 0 < Cpr * q * J := mul_pos (mul_pos hC (by linarith)) hJ
  have h2 : (1 : ℝ) ≤ 1 + (supDist x y : ℝ) / (Cpr * q * J) := le_add_of_nonneg_right (div_nonneg hd hL.le)
  have h3 : (0 : ℝ) < 1 + (supDist x y : ℝ) / (Cpr * q * J) := by linarith
  have hrw : ∀ t : ℝ, 0 < t → (t ^ 2)⁻¹ = t ^ (-2 : ℝ) := fun t ht => by
    rw [Real.rpow_neg ht.le, Real.rpow_two]
  unfold profile
  rw [mul_pow, ← Real.rpow_mul_natCast h1.le, ← Real.rpow_mul_natCast h3.le, hrw _ h1, hrw _ h3]
  refine mul_le_mul (le_of_eq (by norm_num)) (Real.rpow_le_rpow_of_exponent_le h2 ?_) (Real.rpow_nonneg h3.le _)
    (Real.rpow_nonneg h1.le _)
  push_cast
  linarith

/-- The fourth-power test from the crude profile bound. -/
lemma fourth_of_profile {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Cpr q J R B : ℝ} (hC : 1 ≤ Cpr) (hq : 1 ≤ q)
    (hJ : 1 ≤ J) (hR : 0 ≤ R) (hG : ∀ x y : Λ, ‖block G x y‖ ≤ R * profile Cpr q J x.1 y.1)
    (hB : R ^ 4 * (54 * (Cpr * q * J)) ≤ B) :
    ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ →
      ∑ x, M3.columnWeight G' x₀ ψ x ^ 2 ≤ B := by
  intro G' hG' x₀ ψ hψ
  have hL : 1 ≤ Cpr * q * J := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hq) hJ
  have hn : ∀ x : Λ, ‖block G' x x₀‖ ≤ R * profile Cpr q J x.1 x₀.1 := fun x => by
    rcases Set.mem_insert_iff.1 hG' with rfl | hG'
    · exact hG x x₀
    · rw [Set.mem_singleton_iff] at hG'
      have h2 : block G' x x₀ = (block G x₀ x)ᴴ := by
        rw [hG']
        rfl
      have h3 : profile Cpr q J x.1 x₀.1 = profile Cpr q J x₀.1 x.1 := by
        unfold profile
        rw [QD.Lib.SupDist.supDist_comm]
      rw [h2, Matrix.l2_opNorm_conjTranspose, h3]
      exact hG x₀ x
  have h1 : ∀ x : Λ, M3.columnWeight G' x₀ ψ x ^ 2 ≤
      R ^ 4 * (((1 + (supDist x.1 x₀.1 : ℝ)) ^ 2)⁻¹ *
        ((1 + (supDist x.1 x₀.1 : ℝ) / (Cpr * q * J)) ^ 2)⁻¹) := fun x => by
    have h2 := (columnWeight_le G' x₀ x ψ hψ).trans (pow_le_pow_left₀ (norm_nonneg _) (hn x) 2)
    refine (pow_le_pow_left₀ (QD.Lib.columnWeight_nonneg _ _ _ _) h2 2).trans ?_
    rw [← pow_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (profile_pow_four_le (by linarith) hq (by linarith) x.1 x₀.1) (pow_nonneg hR 4)
  refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_trans ?_ hB)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_site_le x₀.1 hL) (pow_nonneg hR 4)

/-- A positive lower bound of `Im G_{x₀x₀}` bounds `U(ψ)` from below. -/
lemma le_testU (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) (ψ : Fin M → ℂ) (hψ : M3.IsUnitVec ψ) (r : ℝ)
    (h : (matImPart (block G x₀ x₀) - ((r : ℝ) : ℂ) • 1).PosSemidef) : r ≤ M4.testU G x₀ ψ := by
  have h1 := h.re_dotProduct_nonneg ψ
  have h2 : star ψ ⬝ᵥ ψ = 1 := by
    have h3 : star ψ ⬝ᵥ ψ = ((∑ i, ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [h3, show ∑ i, ‖ψ i‖ ^ 2 = 1 from hψ, Complex.ofReal_one]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, h2, smul_eq_mul,
    mul_one, map_sub] at h1
  change 0 ≤ M4.testU G x₀ ψ - r at h1
  linarith

/-- The sum of the diagonal blocks `P_x Z P_x`. -/
lemma sum_siteProj_mul (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ∑ x : Λ, siteProj M x * Z * siteProj M x = Matrix.of fun p q : Λ × Fin M => if p.1 = q.1 then Z p q else 0 := by
  ext p q
  rw [Matrix.sum_apply, Matrix.of_apply]
  simp only [siteProj, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_ite, ite_mul, one_mul, mul_one, zero_mul,
    mul_zero]
  rw [Finset.sum_eq_single p.1]
  · simp [eq_comm]
  · intro x _ hx
    simp [Ne.symm hx]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The length at the initial time: `J/2 ≤ h ≤ J`. -/
lemma length_bounds {J η s : ℝ} (hJ : 0 < J) (hs : 1 - s = (J ^ 2)⁻¹) (hη : 0 ≤ η) (hη' : η ≤ (J ^ 2)⁻¹) :
    J / 2 ≤ heightLength (1 - s) η ∧ heightLength (1 - s) η ≤ J := by
  have hJ2 : 0 < J ^ 2 := pow_pos hJ 2
  have hbase : 0 < 1 - s + η := by
    rw [hs]
    exact add_pos_of_pos_of_nonneg (inv_pos.2 hJ2) hη
  have hh0 : 0 ≤ heightLength (1 - s) η := Real.rpow_nonneg hbase.le _
  have hh2 : heightLength (1 - s) η ^ 2 = (1 - s + η)⁻¹ := by
    unfold heightLength
    rw [← Real.rpow_mul_natCast hbase.le, ← Real.rpow_neg_one]
    norm_num
  constructor
  · refine le_of_pow_le_pow_left₀ two_ne_zero hh0 ?_
    rw [hh2, le_inv_comm₀ (pow_pos (half_pos hJ) 2) hbase, hs, div_pow, inv_div]
    have h1 : (J ^ 2)⁻¹ + (J ^ 2)⁻¹ ≤ 2 ^ 2 / J ^ 2 := by
      rw [div_eq_mul_inv]
      linarith [inv_pos.2 hJ2]
    linarith
  · refine le_of_pow_le_pow_left₀ two_ne_zero hJ.le ?_
    rw [hh2, inv_le_comm₀ hbase hJ2, hs]
    exact le_add_of_nonneg_right hη

/-- The four tests at the initial time for one parameter. -/
lemma tests_at {S : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hSrow : ∀ x, ∑ y, S x y = 1) {cE : ℝ} (hcE : 0 < cE)
    (hE : ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b₁ b₂ : ℝ),
      IsUnit Z → IsRangeOne Z → 0 ≤ b₁ → 0 < b₂ →
      matOpNorm (Z - Matrix.of fun p q => if p.1 = q.1 then Z p q else 0) ≤ b₁ →
      matOpNorm Z⁻¹ ≤ b₂ →
      ∀ y₀ : Λ,
        let ℓ := cE / (1 + b₁ * b₂)
        let D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
          Matrix.diagonal fun p => ((Real.exp (ℓ * supDist p.1.1 y₀.1) : ℝ) : ℂ)
        let D' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
          Matrix.diagonal fun p => ((Real.exp (-(ℓ * supDist p.1.1 y₀.1)) : ℝ) : ℂ)
        matOpNorm (D * Z * D' - Z) ≤ 1 / (2 * b₂) ∧
        ∀ x : Λ,
          matOpNorm (block Z⁻¹ x y₀) ≤ 2 * b₂ * Real.exp (-(cE * supDist x.1 y₀.1) / (1 + b₁ * b₂)) ∧
          matOpNorm (block Z⁻¹ y₀ x) ≤ 2 * b₂ * Real.exp (-(cE * supDist x.1 y₀.1) / (1 + b₁ * b₂)))
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (hH1 : IsRangeOne H) {z : ℂ} {g : Λ → ℂ}
    {Cpr J R η s sFin θ Cd : ℝ} {q₀ qStar n N : ℕ} {further : List (ℕ × ℝ)} (hz : z.im = η) (hη : 0 ≤ η)
    (hη' : η ≤ (J ^ 2)⁻¹) (hs : 1 - s = (J ^ 2)⁻¹) (hsJ : s = timeOf J) (hg : SolvesShifted H S s z g)
    (hcr : CrudeBoundsCore Cpr q₀ J R H (shiftedResolvent H S s z g)) (hCpr : 1 ≤ Cpr) (hJ : 216 ≤ J)
    (hR1 : 1 ≤ R) (hRJ : R ≤ J) (hMR : (M : ℝ) ≤ R) (hR6 : R ^ 6 ≤ J ^ (1 / 10 ^ 9 : ℝ)) (hθ : 0 < θ)
    (hθJ : J⁻¹ ≤ θ) (hK : 108 * Cpr * q₀ ≤ θ * J ^ (1 / 10 ^ 9 : ℝ)) (hK1 : 2 * Cpr * q₀ ≤ J ^ (1 / 10 ^ 9 : ℝ))
    (hqN : 10 ^ 14 ≤ qStar) (hq₀N : 10 ^ 13 * (qStar + 1) ≤ q₀) (hfur : ∀ F ∈ further, qStar ≤ F.1 ∧ F.1 + 4 ≤ N)
    (hY : ∀ y, J ≤ y → y ^ (5 * N + 200) * Real.exp (-(cE / 3 * y)) ≤ Real.exp (-(cE / 3))) :
    M4.ContinuationTests θ S g (shiftedResolvent H S s z g) (shiftedResolvent H S s z g) n J η s s sFin qStar Cd
      further := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hJ2 : 2 ≤ J := by linarith
  have hR0 : 0 < R := by linarith
  have hJ2pos : 0 < J ^ 2 := pow_pos hJ0 2
  obtain ⟨hHR, hIm, hprof⟩ := hcr
  set G := shiftedResolvent H S s z g with hG
  have hHR' : ‖H‖ ≤ R := hHR
  have hprof' : ∀ x y : Λ, ‖block G x y‖ ≤ R * profile Cpr q₀ J x.1 y.1 := hprof
  have hg0 : ∀ x, g x = siteTrace G x := hg.2
  have himg : 0 < M → ∀ x, R⁻¹ ≤ (g x).im ∧ (g x).im ≤ R := fun hM x => by
    rw [hg0 x]
    exact im_siteTrace_mem hM G x _ _ (hIm x).1 (hIm x).2
  have hgR : ∀ x, (g x).im ≤ R := fun x => by
    rcases Nat.eq_zero_or_pos M with hM | hM
    · have : IsEmpty (Fin M) := by
        rw [hM]
        infer_instance
      rw [hg0 x, siteTrace, Fintype.sum_empty, mul_zero, Complex.zero_im]
      exact hR0.le
    · exact (himg hM x).2
  have hwR : ∀ x, M4.weightField S g x ≤ R := fun x => by
    refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hgR y) (hS0 x y)).trans_eq ?_
    rw [← Finset.sum_mul, hSrow x, one_mul]
  have hUle : ∀ x₀ ψ, M3.IsUnitVec ψ → R⁻¹ ≤ M4.testU G x₀ ψ := fun x₀ ψ hψ => le_testU G x₀ ψ hψ _ (hIm x₀).1
  have hq₀1 : (1 : ℝ) ≤ q₀ := by
    have h1 : 0 < 10 ^ 13 * (qStar + 1) := Nat.mul_pos (pow_pos (by norm_num) _) (Nat.succ_pos _)
    exact_mod_cast (h1.trans_le hq₀N : 0 < q₀)
  obtain ⟨hhge, hhle⟩ := length_bounds hJ0 hs hη hη'
  have hhJ : heightLength (1 - timeOf J) η = heightLength (1 - s) η := by rw [hsJ]
  set h : ℝ := heightLength (1 - s) η with hh
  have hh0 : 0 ≤ h := le_trans (half_pos hJ0).le hhge
  have hhne : h ≠ 0 := (lt_of_lt_of_le (half_pos hJ0) hhge).ne'
  have hhd : J ^ (1 + 1 / 10 ^ 8 : ℝ) / 2 ≤ M3.familyLength Cd M3.baseLengthExp J h h := by
    unfold M3.familyLength M3.baseLengthExp
    rw [Real.rpow_add hJ0, Real.rpow_one, div_self hhne, Real.one_rpow, mul_one,
      show J * J ^ (1 / 10 ^ 8 : ℝ) / 2 = J / 2 * J ^ (1 / 10 ^ 8 : ℝ) by ring]
    exact mul_le_mul hhge (le_max_right _ _) (Real.rpow_nonneg hJ0.le _) hh0
  have hhd0 : 0 < M3.familyLength Cd M3.baseLengthExp J h h :=
    lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hJ0 _) two_pos) hhd
  refine continuationTests_of_decay (R := R) hθJ hJ hhge hhle hR1 hRJ hMR hwR hUle ?_ ?_
  · -- the fourth-power test
    rw [← hh, hhJ]
    intro G' hG' x₀ ψ hψ
    unfold M4.FourthPowerTest M4.wCont
    refine fourth_of_profile hCpr hq₀1 hJ1 hR0.le hprof' ?_ G' hG' x₀ ψ hψ
    have hUx := hUle x₀ ψ hψ
    set u := M4.testU G x₀ ψ
    have hRi : 0 ≤ R⁻¹ := inv_nonneg.2 hR0.le
    have h1 : θ * (J ^ (1 + 1 / 10 ^ 8 : ℝ) / 2 * R⁻¹ ^ 2) ≤
        θ * (M3.familyLength Cd M3.baseLengthExp J h h * u ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hhd (pow_le_pow_left₀ hRi hUx 2) (sq_nonneg _) hhd0.le) hθ.le
    refine le_trans ?_ h1
    have h2 : R ^ 4 * (54 * (Cpr * q₀ * J)) * (2 * R ^ 2) ≤ θ * J ^ (1 + 1 / 10 ^ 8 : ℝ) := by
      calc R ^ 4 * (54 * (Cpr * q₀ * J)) * (2 * R ^ 2) = 108 * Cpr * q₀ * R ^ 6 * J := by ring
        _ ≤ θ * J ^ (1 / 10 ^ 9 : ℝ) * J ^ (1 / 10 ^ 9 : ℝ) * J := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul hK hR6 (pow_nonneg hR0.le _) ?_) hJ0.le
            exact mul_nonneg hθ.le (Real.rpow_nonneg hJ0.le _)
        _ = θ * J ^ (1 / 10 ^ 9 + 1 / 10 ^ 9 + 1 : ℝ) := by
            rw [Real.rpow_add hJ0, Real.rpow_add hJ0, Real.rpow_one]
            ring
        _ ≤ θ * J ^ (1 + 1 / 10 ^ 8 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)) hθ.le
    rw [show θ * (J ^ (1 + 1 / 10 ^ 8 : ℝ) / 2 * R⁻¹ ^ 2) =
      θ * J ^ (1 + 1 / 10 ^ 8 : ℝ) / (2 * R ^ 2) by ring, le_div_iff₀ (mul_pos two_pos (pow_pos hR0 2))]
    exact h2
  · -- the decay of the tested displaced blocks
    rw [← hh, hhJ]
    intro p hp
    have key : ∀ (hd : ℝ), 0 < hd → ∀ k : Fin 3 → ℕ,
        (∀ x y : Λ, 0 < M → ((supDist x.1 y.1 : ℝ) / hd) ^ multiIndexAbs k * ‖block G x y‖ ≤
          J ^ (-150 : ℝ) * rate x.1 y.1) →
        ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ x y : Λ,
          ‖block (orbDisplaceNorm (M3.familyDenominators hd) k G') x y‖ ≤ J ^ (-150 : ℝ) * rate x.1 y.1 := by
      intro hd hd0 k hk
      refine norm_block_displaced_le G hd0 k fun x y => ?_
      rcases Nat.eq_zero_or_pos M with hM | hM
      · have : IsEmpty (Fin M) := by
          rw [hM]
          infer_instance
        rw [Subsingleton.elim (block G x y) 0, norm_zero, mul_zero]
        exact mul_nonneg (Real.rpow_nonneg hJ0.le _) (rate_nonneg _ _)
      · exact hk x y hM
    have hR50 : R ≤ J ^ (50 : ℝ) :=
      hRJ.trans ((Real.rpow_one J).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)))
    rcases hp with ⟨hp1, hp2⟩ | ⟨F, hF, hp1, hp2⟩
    · rw [hp1]
      refine key _ hhd0 _ fun x y _ => ?_
      rw [hp2]
      refine decay_of_scalar hJ1 hhd0 (Nat.cast_nonneg _)
        ((hprof' x y).trans (mul_le_mul_of_nonneg_left (profile_le (by linarith) (Nat.cast_nonneg _) hJ0.le _ _)
          hR0.le)) hR0.le hR50 ?_
      exact base_decay (by linarith) hCpr hK1 hhd hqN hq₀N _
    · have hFq : 10 ^ 14 ≤ F.1 := hqN.trans (hfur F hF).1
      have hhF : J ^ 9 / 2 ≤ M3.familyLength F.2 M3.furtherLengthExp J h h := by
        unfold M3.familyLength M3.furtherLengthExp
        rw [div_self hhne, Real.one_rpow, mul_one, show J ^ 9 / 2 = J / 2 * J ^ 8 by ring]
        refine mul_le_mul hhge (le_trans (le_of_eq ?_) (le_max_right _ _)) (pow_nonneg hJ0.le _) hh0
        rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hF1 : 1 ≤ M3.familyLength F.2 M3.furtherLengthExp J h h := by
        refine le_trans ?_ hhF
        rw [le_div_iff₀ two_pos, one_mul]
        exact hJ2.trans (le_self_pow₀ hJ1 (by norm_num))
      have hF0 : 0 < M3.familyLength F.2 M3.furtherLengthExp J h h := lt_of_lt_of_le one_pos hF1
      rw [hp1]
      refine key _ hF0 _ fun x y hM => ?_
      rw [hp2]
      rcases le_or_gt (supDist x.1 y.1 : ℝ) (J ^ 5) with hd5 | hd5
      · refine decay_of_scalar (f := 1) hJ1 hF0 (Nat.cast_nonneg _) ?_ hR0.le hR50 ?_
        · exact (hprof' x y).trans (mul_le_mul_of_nonneg_left
            (profile_le_one (by linarith) (Nat.cast_nonneg _) hJ0.le _ _) hR0.le)
        · rw [mul_one]
          exact further_decay_near hJ2 hhF hFq _ hd5
      · have hRJ2 : 0 < R * J ^ 2 := mul_pos hR0 hJ2pos
        have hres : ‖shiftedResolvent H S s z g‖ ≤ R * J ^ 2 := by
          have h1 := norm_shifted_le hH S s z g hg.1 (inv_pos.2 hRJ2) fun w => by
            have h2 : R⁻¹ ≤ (S *ᵥ fun y => (g y).im) w := by
              refine le_trans ?_ (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (himg hM y).1 (hS0 w y))
              rw [← Finset.sum_mul, hSrow w, one_mul]
            rw [hz, hs, mul_inv, mul_comm R⁻¹]
            exact le_add_of_nonneg_of_le hη (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hJ2pos.le))
          rwa [inv_inv] at h1
        have hoff : ‖H - Matrix.of fun p q : Λ × Fin M => if p.1 = q.1 then H p q else 0‖ ≤ 2 * R := by
          refine (norm_sub_le _ _).trans ?_
          linarith [norm_blockDiagonal_le H hR0.le hHR']
        have hexp := exp_block_le (hE := hE) hH1 S s z g hg.1 (mul_nonneg zero_le_two hR0.le) hRJ2 hoff hres x y
        refine decay_of_scalar (f := Real.exp (-(cE / 3 * supDist x.1 y.1 / J ^ 4))) (b := 2 * (R * J ^ 2)) hJ1 hF0
          (Nat.cast_nonneg _) ?_ (mul_nonneg zero_le_two hRJ2.le) ?_ ?_
        · refine hexp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg zero_le_two hRJ2.le))
          have h1 : 1 + 2 * R * (R * J ^ 2) ≤ 3 * J ^ 4 := by
            have h2 : R ^ 2 ≤ J ^ 2 := pow_le_pow_left₀ hR0.le hRJ 2
            have h3 : (1 : ℝ) ≤ J ^ 4 := one_le_pow₀ hJ1
            have h4 := mul_le_mul_of_nonneg_right h2 hJ2pos.le
            linarith [show J ^ 2 * J ^ 2 = J ^ 4 by ring, show 2 * R * (R * J ^ 2) = 2 * (R ^ 2 * J ^ 2) by ring]
          rw [neg_div, neg_le_neg_iff, show cE / 3 * (supDist x.1 y.1 : ℝ) / J ^ 4 =
            cE * supDist x.1 y.1 / (3 * J ^ 4) by ring]
          refine div_le_div_of_nonneg_left (mul_nonneg hcE.le (Nat.cast_nonneg _)) ?_ h1
          exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg zero_le_two hR0.le) hRJ2.le)
        · have h1 : 2 * (R * J ^ 2) ≤ J ^ 4 := by
            have h2 : 2 * R ≤ J ^ 2 := by
              rw [sq]
              exact mul_le_mul hJ2 hRJ hR0.le hJ0.le
            have h3 := mul_le_mul_of_nonneg_right h2 hJ2pos.le
            linarith [show J ^ 2 * J ^ 2 = J ^ 4 by ring]
          refine h1.trans ?_
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
        · exact further_decay_far hJ2 hF1 (div_pos hcE three_pos).le (hfur F hF).2 hY _ hd5

/-- Item (ii) of Definition 10.2 gives (P1), also with no orbitals. -/
lemma persistP1_of_excess {S : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hsym : ∀ x y, S x y = S y x)
    (hrow : ∀ x, ∑ y, S x y = 1) (hrange : ∀ x y, S x y ≠ 0 → supDist x.1 y.1 ≤ 1) {n : ℕ}
    (hcube : IsCubeOfSide Λ n) {J η Cd Cw Cemp μ R : ℝ} (hJn : J ≤ n) (hηJ : η ≤ J ^ (-10 : ℝ)) (hR : 0 < R)
    (hC : 0 < Cemp) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hμcw : 8 * μ ≤ Cd ^ (-4 : ℝ)) (hcw1 : Cd ^ (-4 : ℝ) ≤ 1)
    (hCw : 27 * 2 ^ (Numbers.excessExp - 1) * (Cemp ^ Numbers.excessExp + 1) ≤ Cw) (hCCw : Cemp ≤ Cw) (hCw1 : 1 ≤ Cw)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) (hg : ∀ x, g x = siteTrace G x)
    (hIm : ∀ x, (matImPart (block G x x) - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef ∧
      (((R : ℝ) : ℂ) • 1 - matImPart (block G x x)).PosSemidef)
    (hex : ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast J Q → ExcessesAtMost Cemp μ Q G g) : M4.PersistP1 η J Cd Cw n S g := by
  have hcw0 : 0 < Cd ^ (-4 : ℝ) := lt_of_lt_of_le (mul_pos (by norm_num) hμ) hμcw
  refine ⟨hηJ, Cd ^ (-4 : ℝ), le_rfl, ?_⟩
  rcases Nat.eq_zero_or_pos M with hM | hM
  · have : IsEmpty (Fin M) := by
      rw [hM]
      infer_instance
    have hw : M4.weightField S g = 0 := by
      have : (fun x => (g x).im) = 0 := by
        funext x
        rw [hg x, siteTrace, Fintype.sum_empty, mul_zero, Complex.zero_im, Pi.zero_apply]
      unfold M4.weightField
      rw [this, Matrix.mulVec_zero]
    refine ⟨hCw1, hcw0, hcw1, fun Q _ _ => ?_⟩
    have hk : Numbers.excessExp ≠ 0 := by
      unfold Numbers.excessExp
      exact Nat.succ_ne_zero _
    have h1 : max (0 - Cw) 0 = 0 := max_eq_right (by linarith)
    have h2 : boxMean (Λ := Λ) Q (fun _ => 0) = 0 := by
      unfold boxMean
      rw [Finset.sum_const_zero, zero_div]
    have h3 : (fun x => (M4.weightField S g x)⁻¹ ^ 1000) = fun _ => (0 : ℝ) := by
      funext x
      rw [hw, Pi.zero_apply, inv_zero, zero_pow (Nat.succ_ne_zero _)]
    have h4 : (fun x => max (M4.weightField S g x - Cw) 0 ^ 2) = fun _ => (0 : ℝ) := by
      funext x
      rw [hw, Pi.zero_apply, h1, zero_pow two_ne_zero]
    rw [h3, h4, h2, Real.sqrt_zero]
    exact ⟨by linarith, hcw0.le⟩
  · have himg : ∀ x, 0 < (g x).im := fun x => by
      rw [hg x]
      exact lt_of_lt_of_le (inv_pos.2 hR) (im_siteTrace_mem hM G x _ _ (hIm x).1 (hIm x).2).1
    have hle : ∀ x, (g x).im ≤ matOpNorm (block G x x) := fun x => by
      have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
      refine (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans ?_)
      change ‖g x‖ ≤ ‖block G x x‖
      rw [hg x, siteTrace, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hMr]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun a _ => QD.Lib.Walk.norm_entry_le_norm (block G x x) a a).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact empiricalBounds_of_excess hS0 hsym hrow hrange hcube hJn G g himg hle hC hμ hμ1 hμcw hcw1 hCw hCCw hCw1
      hex

theorem proof : QD.Stability.Stmt → QD.M4RankClaim.Stmt → QD.M7aBlockNetsClaim.Stmt → QD.M7aExpConjClaim.Stmt →
    QD.M7aFourierCutoffClaim.Stmt → QD.ContinuationInitial.Stmt := by
  intro _ _ hNets hExp _
  obtain ⟨cE, hcE, hE⟩ := hExp
  obtain ⟨Cn, cn, hCn, hcn, hN⟩ := hNets
  intro cstar hc0 _ a b _ _ _ Cpr hCpr Cgrid _ Cemp hCemp
  set Cw : ℝ := 27 * 2 ^ (Numbers.excessExp - 1) * (Cemp ^ Numbers.excessExp + 1) with hCwdef
  have h2k : (1 : ℝ) ≤ 27 * 2 ^ (Numbers.excessExp - 1) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ one_le_two)
  have hCk : 0 ≤ Cemp ^ Numbers.excessExp := pow_nonneg hCemp.le _
  have hCw1 : 1 ≤ Cw := one_le_mul_of_one_le_of_one_le h2k (le_add_of_nonneg_left hCk)
  have hCCw : Cemp ≤ Cw := by
    have h1 : Cemp ≤ Cemp ^ Numbers.excessExp + 1 := by
      rcases le_total Cemp 1 with h | h
      · linarith
      · have hk : Numbers.excessExp ≠ 0 := by
          unfold Numbers.excessExp
          exact Nat.succ_ne_zero _
        linarith [le_self_pow₀ h hk]
    exact h1.trans (le_mul_of_one_le_left (add_nonneg hCk zero_le_one) h2k)
  refine ⟨Cw, hCw1, 0, fun qStar _ hq => ?_⟩
  have hqN : 10 ^ 14 ≤ qStar := by
    have h1 : (10 : ℝ) ^ (14 : ℕ) < qStar := by
      have h2 : (10 : ℝ) ^ (-6 : ℤ) * qStar = qStar / 10 ^ 6 := by
        rw [zpow_neg, inv_mul_eq_div]
        norm_num
      rw [h2, lt_div_iff₀ (by positivity), ← pow_add] at hq
      exact hq
    exact_mod_cast h1.le
  refine ⟨0, fun Cd _ hCd q₀ hq₀ => ?_⟩
  have hq₀N : 10 ^ 13 * (qStar + 1) ≤ q₀ := by exact_mod_cast hq₀.le
  have hCd0 : 0 < Cd := by linarith
  set cw : ℝ := Cd ^ (-4 : ℝ) with hcw
  have hcw0 : 0 < cw := Real.rpow_pos_of_pos hCd0 _
  have hcw1 : cw ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  refine ⟨cw / 8, div_pos hcw0 (by norm_num), by linarith, fun _ => 0, fun further hfur ν₀ hν0 hν => ?_⟩
  refine ⟨Cn, cn / 2332800, hCn, div_pos hcn (by norm_num), fun θ hθ => ?_⟩
  set N : ℕ := (further.map Prod.fst).sum + 4 with hNdef
  have hb : 0 < cE / 3 := by linarith
  have hev : ∀ᶠ J : ℝ in atTop, 216 ≤ J ∧ 108 * Cpr * q₀ * (1 + θ⁻¹) ≤ J ^ (1 / 10 ^ 9 : ℝ) ∧ 9 ≤ J ^ ν₀ ∧
      2332800 * Cn / cn ≤ J ∧ ∀ y, J ≤ y → y ^ (5 * N + 200) * Real.exp (-(cE / 3 * y)) ≤ Real.exp (-(cE / 3)) :=
    (eventually_ge_atTop _).and <| ((tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _).and <|
      ((tendsto_rpow_atTop hν0).eventually_ge_atTop _).and <|
      (eventually_ge_atTop _).and (eventually_pow_mul_exp hb _)
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 hev
  refine ⟨J₀, fun M J hJJ n hset Λ hΛ cf hcf hdeg 𝒢 _ η U hU _ μ hμ hμμ sJ sF hsJ hsF => ?_⟩
  obtain ⟨hJ216, hK, hR9, hJn', hY⟩ := hJ₀ J hJJ
  obtain ⟨hJ2, -, -, hnJ, hMR⟩ := hset
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  intro S 𝒬 R Gof ItemsUpper ItemsReal Tests
  have hRdef : R = J ^ ν₀ := rfl
  have hR9' : 9 ≤ R := hR9
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hRJ : R ≤ J := by
    refine (Real.rpow_le_rpow_of_exponent_le hJ1 (hν.trans ?_)).trans_eq (Real.rpow_one J)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hMR' : (M : ℝ) ≤ R := (le_max_left _ _).trans hMR
  have hR6 : R ^ 6 ≤ J ^ (1 / 10 ^ 9 : ℝ) := by
    rw [hRdef, ← Real.rpow_mul_natCast hJ0.le]
    refine Real.rpow_le_rpow_of_exponent_le hJ1 ?_
    have : (10 : ℝ) ^ (-16 : ℝ) = 1 / 10 ^ 16 := by
      rw [show (-16 : ℝ) = -((16 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    rw [this] at hν
    push_cast
    linarith
  have hcf0 : ∀ x j, 0 ≤ cf x j := fun x j => hc0.le.trans (hcf x j)
  have hS0 : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg hcf0 hdeg
  have hSsym : ∀ x y, S x y = S y x := QD.Lib.Walk.walkMatrix_symm
  have hSrow : ∀ x, ∑ y, S x y = 1 := QD.Lib.Walk.walkMatrix_row_sum
  have hη0 : 0 ≤ η := by
    rcases hU with ⟨h, -⟩ | ⟨h, -⟩
    exacts [h.ge, h.le]
  have hηJ : η ≤ J ^ (-10 : ℝ) := by
    rcases hU with ⟨h, -⟩ | ⟨-, ⟨hlen, η', -, hη', hz', -⟩, hz⟩
    · rw [h]
      exact Real.rpow_nonneg hJ0.le _
    · obtain ⟨z, hzU⟩ : ∃ z, z ∈ U := by
        refine List.exists_mem_of_length_pos ?_
        omega
      rw [← hz z hzU, hz' z hzU]
      exact hη'
  have hzim : ∀ z ∈ U, z.im = η := by
    intro z hz
    rcases hU with ⟨h, E, hUE⟩ | ⟨-, -, h⟩
    · rw [hUE, List.mem_singleton] at hz
      rw [hz, h, Complex.ofReal_im]
    · exact h z hz
  -- the times and the length
  have hτ : 1 - (sJ : ℝ) = J ^ (-2 : ℝ) := by
    rw [hsJ]
    unfold timeOf
    ring
  have hτ' : J ^ (-2 : ℝ) = (J ^ 2)⁻¹ := by rw [Real.rpow_neg hJ0.le, Real.rpow_two]
  have hJ2pos : 0 < J ^ 2 := pow_pos hJ0 2
  have hτ2 : 1 - (sJ : ℝ) = (J ^ 2)⁻¹ := by rw [hτ, hτ']
  have hηJ2 : η ≤ (J ^ 2)⁻¹ := by
    rw [← hτ']
    exact hηJ.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
  have hJn : J ≤ n := by
    refine le_trans ?_ hnJ
    exact (Real.rpow_one J).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
  -- the threshold `J ^ (10⁻⁹)`
  have hKJ : J ^ (1 / 10 ^ 9 : ℝ) ≤ J :=
    (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num : (1 / 10 ^ 9 : ℝ) ≤ 1)).trans_eq (Real.rpow_one J)
  have hθi : 0 < θ⁻¹ := inv_pos.2 hθ
  have h0 : (0 : ℝ) ≤ Cpr * q₀ := mul_nonneg (zero_le_one.trans hCpr) (Nat.cast_nonneg _)
  have h1q : (1 : ℝ) ≤ q₀ := by
    have h1 : 0 < 10 ^ 13 * (qStar + 1) := Nat.mul_pos (pow_pos (by norm_num) _) (Nat.succ_pos _)
    exact_mod_cast (h1.trans_le hq₀N : 0 < q₀)
  have hCq : 1 ≤ Cpr * q₀ := one_le_mul_of_one_le_of_one_le hCpr h1q
  have hKθ : 0 ≤ 108 * Cpr * q₀ * θ⁻¹ := by
    rw [mul_assoc 108]
    exact mul_nonneg (mul_nonneg (by norm_num) h0) hθi.le
  have hK' : 108 * Cpr * q₀ + 108 * Cpr * q₀ * θ⁻¹ ≤ J ^ (1 / 10 ^ 9 : ℝ) := le_trans (le_of_eq (by ring)) hK
  have hK1 : 2 * Cpr * q₀ ≤ J ^ (1 / 10 ^ 9 : ℝ) := by
    refine le_trans ?_ hK'
    linarith
  have hK2 : 108 * Cpr * q₀ ≤ θ * J ^ (1 / 10 ^ 9 : ℝ) := by
    have h4 : 108 * Cpr * q₀ * θ⁻¹ ≤ J ^ (1 / 10 ^ 9 : ℝ) := by linarith
    rwa [← div_eq_mul_inv, div_le_iff₀ hθ, mul_comm (J ^ (1 / 10 ^ 9 : ℝ))] at h4
  have hθJ : J⁻¹ ≤ θ := by
    refine inv_le_of_inv_le₀ hθ (le_trans ?_ (hK'.trans hKJ))
    have h1 : θ⁻¹ ≤ 108 * Cpr * q₀ * θ⁻¹ := le_mul_of_one_le_left hθi.le (by linarith)
    linarith
  have hfur' : ∀ F ∈ further, qStar ≤ F.1 ∧ F.1 + 4 ≤ N := fun F hF => by
    refine ⟨(hfur F hF).1, ?_⟩
    have : F.1 ≤ (further.map Prod.fst).sum := List.le_sum_of_mem (List.mem_map_of_mem hF)
    omega
  have core : ∀ (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H.IsHermitian → IsRangeOne H → ∀ z ∈ U, ∀ g : Λ → ℂ,
      SolvesShifted H S sJ z g → CrudeBoundsCore Cpr q₀ J R H (Gof H z g) →
      M4.ContinuationTests θ S g (Gof H z g) (Gof H z g) n J η sJ sJ sF qStar Cd further :=
    fun H hH hH1 z hz g hg hcr => tests_at hS0 hSrow hcE hE hH hH1 (hzim z hz) hη0 hηJ2 hτ2 hsJ hg hcr hCpr hJ216
      hR1 hRJ hMR' hR6 hθ hθJ hK2 hK1 hqN hq₀N hfur' hY
  have p1 : ∀ (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ), (∀ x, g x = siteTrace G x) →
      (∀ x, (matImPart (block G x x) - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef ∧
        (((R : ℝ) : ℂ) • 1 - matImPart (block G x x)).PosSemidef) →
      (∀ Q ⊆ Λ, IsBoxWithSidesAtLeast J Q → ExcessesAtMost Cemp μ Q G g) → M4.PersistP1 η J Cd Cw n S g :=
    fun G g hg hIm hex => persistP1_of_excess hS0 hSsym hSrow QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero hΛ hJn
      hηJ hR0 hCemp hμ (hμμ.trans (by linarith)) (by linarith) hcw1 le_rfl hCCw hCw1 G g hg hIm hex
  refine ⟨fun H hH hH1 => ⟨fun _ gU hgU hIt => ⟨fun z hz => ?_, fun hex z hz => ?_⟩, fun hη E hUE g hg hIt => ?_⟩, ?_⟩
  · exact core H hH hH1 z hz (gU z) (hgU z hz).2.1 (hIt.1 z hz)
  · exact p1 (Gof H z (gU z)) (gU z) (hgU z hz).2.1.2 (hIt.1 z hz).2.1 (hex z hz)
  · refine ⟨fun z hz => ?_, fun hex => ?_⟩
    · rw [hUE, List.mem_singleton] at hz
      subst hz
      exact core H hH hH1 _ (by rw [hUE, List.mem_singleton]) g hg.2.1 hIt.1
    · rw [← hη]
      exact p1 (Gof H E g) g hg.2.1.2 hIt.1.2.1 hex
  · -- the path norms
    intro Ω mΩ P ℱ W hW H' hH' z _ A hA
    rcases Nat.eq_zero_or_pos M with hM | hM
    · have : IsEmpty (Fin M) := by
        rw [hM]
        infer_instance
      refine le_of_eq_of_le (measure_mono_null (fun ω hω => ?_) measure_empty) zero_le
      obtain ⟨-, -, s, -, -, hbad⟩ := hω
      have h0 : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, matOpNorm Z = 0 := fun Z => by
        change ‖Z‖ = 0
        rw [Subsingleton.elim Z 0, norm_zero]
      rw [h0, h0] at hbad
      have : 0 < R ^ 2 / 2 := div_pos (pow_pos hR0 2) two_pos
      rcases hbad with hbad | hbad <;> exact absurd hbad (not_le.2 this)
    have hcf1 : ∀ x j, 0 ≤ cf x j ∧ cf x j ≤ 1 := fun x j => by
      refine ⟨hcf0 x j, ?_⟩
      have h1 : cf x j ≤ cf.degree x := by
        refine le_trans (le_add_of_nonneg_right (hcf0 (x - coordVec j) j)) ?_
        exact Finset.single_le_sum (f := fun j => cf x j + cf (x - coordVec j) j)
          (fun i _ => add_nonneg (hcf0 _ _) (hcf0 _ _)) (Finset.mem_univ j)
      linarith [hdeg x]
    have hnJ' : J < (n : ℝ) := by
      refine lt_of_lt_of_le ?_ hnJ
      exact (Real.rpow_one J).symm.le.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num))
    have hsJ' : (sJ : ℝ) = 1 - (J ^ 2)⁻¹ := by rw [← hτ', ← hτ]; ring
    have hsF1 : (sF : ℝ) ≤ 1 := by
      rw [hsF]
      unfold M7.finalTime
      split_ifs
      exacts [sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _), le_rfl]
    have hsJF : (sJ : ℝ) < sF := by
      rw [hsJ', hsF]
      unfold M7.finalTime
      split_ifs
      · have h1 : (n : ℝ) ^ (-2 : ℝ) < (J ^ 2)⁻¹ := by
          rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two]
          exact inv_strictAnti₀ hJ2pos (pow_lt_pow_left₀ hnJ' hJ0.le two_ne_zero)
        linarith
      · linarith [inv_pos.2 hJ2pos]
    have hsJF' : sJ < sF := by exact_mod_cast hsJF
    refine measure_pathNorm_le hCn hcn cf (fun Ω mΩ P ℱ W hW s₀ s₁ hs H' hH' a ha A hA =>
      hN n Λ hΛ cf hcf1 M hM Ω mΩ P ℱ W hW s₀ s₁ hs H' hH' a ha A hA) hW hsJF' hH' hR9' hJ1 hJn'
      (by linarith) hA _ fun ω hω => ?_
    obtain ⟨⟨g, -, hcr⟩, s, hs1, hs2, hbad⟩ := hω
    refine ⟨hcr.1, s, hs1, hs2, ?_⟩
    rw [← sum_siteProj_mul]
    exact hbad

end QD.ContinuationInitial
