module

public import QD.Defs.M4.Tests
public import QD.Proofs.ContinuationInitial.Decay
public import QD.Lib.FourthTools
public import QD.Lib.MatrixNorms
public import QD.Lib.NormSq
public import QD.Lib.SchattenNorm
public import QD.Lib.SiteFacts

/-!
# Lemma 11.2: the orbital tests from the decay of the displaced blocks

The column, block and Schatten tests follow from the pointwise decay
`‖G^{(k)}_{xy}‖ ≤ J^{-150} (1 + |x - y|)^{-4}` of the tested displaced resolvents.
-/

public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
open QD.M3 QD.M4 QD.Lib.SiteFacts

namespace QD.ContinuationInitial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The decay rate `(1 + |x - y|)^{-4}`, summable over sites. -/
@[expose] noncomputable def rate (x y : Fin 3 → ℤ) : ℝ :=
  ((1 + (supDist x y : ℝ)) ^ 4)⁻¹

lemma rate_nonneg (x y : Fin 3 → ℤ) : 0 ≤ rate x y :=
  inv_nonneg.2 (by positivity)

lemma rate_le_one (x y : Fin 3 → ℤ) : rate x y ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (supDist x y)]))

lemma sum_rate_left (y : Fin 3 → ℤ) : ∑ x : Λ, rate x.1 y ≤ 54 :=
  sum_site_fourth_le y

lemma rate_comm (x y : Fin 3 → ℤ) : rate x y = rate y x := by
  have h : supDist x y = supDist y x := Finset.sup_congr rfl fun i _ => by omega
  rw [rate, rate, h]

/-- Hilbert–Schmidt bound for an orbital matrix cut to the rows or columns over `T` sites, from the decay of its blocks. -/
lemma sum_sq_le_of_blocks (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (T : Finset Λ) {B : ℝ}
    (hZ : ∀ x y, ‖block Z x y‖ ≤ B * rate x.1 y.1) :
    ∑ x ∈ T, ∑ y, ∑ a, ∑ b, ‖Z (x, a) (y, b)‖ ^ 2 ≤ T.card * (M * B ^ 2 * 54) := by
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_
  have h : ∀ y, ∑ a, ∑ b, ‖Z (x, a) (y, b)‖ ^ 2 ≤ M * B ^ 2 * rate y.1 x.1 := fun y => by
    refine (QD.Lib.NormSq.sum_sum_norm_sq_le (block Z x y)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)
    refine (pow_le_pow_left₀ (norm_nonneg _) (hZ x y) 2).trans ?_
    rw [mul_pow, rate_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg B)
    exact pow_le_of_le_one (rate_nonneg _ _) (rate_le_one _ _) two_ne_zero
  refine (Finset.sum_le_sum fun y _ => h y).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_rate_left x.1) (mul_nonneg (Nat.cast_nonneg M) (sq_nonneg B))

/-- The Schatten norms of the two cuts `P_{Λ'} Φ` and `Φ P_{Λ'}`, from the decay of the blocks of `Φ`. -/
lemma schatten_cut_le (Φ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Λ' : Finset (Fin 3 → ℤ)) {p B : ℝ} (hp : 2 ≤ p)
    (hΦ : ∀ x y, ‖block Φ x y‖ ≤ B * rate x.1 y.1) :
    max (schattenNorm p (orbProjSet M Λ' * Φ)) (schattenNorm p (Φ * orbProjSet M Λ')) ≤
      √((Finset.univ.filter fun x : Λ => x.1 ∈ Λ').card * (M * B ^ 2 * 54)) := by
  set T := Finset.univ.filter fun x : Λ => x.1 ∈ Λ' with hT
  have key : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      (∑ q, ∑ r, ‖Z q r‖ ^ 2) ≤ T.card * (M * B ^ 2 * 54) → schattenNorm p Z ≤ √(T.card * (M * B ^ 2 * 54)) := by
    intro Z h
    refine (QD.Lib.SchattenNorm.schattenNorm_le_schattenNorm_two hp Z).trans ?_
    rw [QD.Lib.SchattenNorm.schattenNorm_two_eq_hsNorm]
    exact Real.sqrt_le_sqrt h
  have hsum : ∀ F : Λ → ℝ, ∑ x, (if x.1 ∈ Λ' then F x else 0) = ∑ x ∈ T, F x := fun F => by
    rw [hT, Finset.sum_filter]
  refine max_le (key _ ?_) (key _ ?_)
  · have h : ∑ q, ∑ r, ‖(orbProjSet (Λ := Λ) M Λ' * Φ) q r‖ ^ 2 =
        ∑ x ∈ T, ∑ y, ∑ a, ∑ b, ‖Φ (x, a) (y, b)‖ ^ 2 := by
      rw [← hsum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · rw [Finset.sum_comm (f := fun y a => ∑ b, ‖Φ (x, a) (y, b)‖ ^ 2)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type]
        simp [orbProjSet, Matrix.diagonal_mul, hx]
      · simp [orbProjSet, Matrix.diagonal_mul, hx]
    rw [h]
    exact sum_sq_le_of_blocks Φ T hΦ
  · have h : ∑ q, ∑ r, ‖(Φ * orbProjSet (Λ := Λ) M Λ') q r‖ ^ 2 =
        ∑ x ∈ T, ∑ y, ∑ a, ∑ b, ‖Φᴴ (x, a) (y, b)‖ ^ 2 := by
      rw [← hsum, Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · have e : ∀ (a : Fin M) (q : Λ × Fin M), ‖(Φ * orbProjSet (Λ := Λ) M Λ') q (x, a)‖ ^ 2 = ‖Φᴴ (x, a) q‖ ^ 2 := by
          intro a q
          simp [orbProjSet, Matrix.mul_diagonal, hx]
        simp only [e, Fintype.sum_prod_type (f := fun q => ‖Φᴴ (x, _) q‖ ^ 2)]
        rw [Finset.sum_comm]
      · simp [orbProjSet, Matrix.mul_diagonal, hx]
    rw [h]
    refine sum_sq_le_of_blocks Φᴴ T fun x y => ?_
    have : block Φᴴ x y = (block Φ y x)ᴴ := rfl
    rw [this, Matrix.l2_opNorm_conjTranspose, rate_comm]
    exact hΦ y x

/-- A continuation box has at most `(h₀⁴ + 1)³` sites. -/
lemma card_contBox_le {n : ℕ} {h₀ : ℝ} {Λ' : Finset (Fin 3 → ℤ)} (h : IsContinuationBox Λ n h₀ Λ') :
    (Λ'.card : ℝ) ≤ (h₀ ^ 4 + 1) ^ 3 := by
  obtain ⟨-, lo, hi, -, rfl, hs⟩ := h
  have hc : (box lo hi).card = (min n ⌈h₀ ^ 4⌉₊) ^ 3 := by
    unfold box
    rw [Pi.card_Icc]
    have h1 : ∀ i : Fin 3, (Finset.Icc (lo i) (hi i)).card = min n ⌈h₀ ^ 4⌉₊ := fun i => by
      have h2 := hs i
      unfold boxSide at h2
      rw [Int.card_Icc]
      omega
    rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h4 : (0 : ℝ) ≤ h₀ ^ 4 := by positivity
  rw [hc, Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _)
    ((Nat.cast_le.2 (min_le_right _ _)).trans (Nat.ceil_lt_add_one h4).le) 3

/-- At the initial time the doubling interval starts at the current length. -/
lemma doublingStart_self (h hFin : ℝ) (hh : h ≠ 0) : doublingStart h hFin h = h := by
  unfold doublingStart doublingIndex
  rw [div_self hh, Real.logb_one, Nat.floor_zero, Nat.zero_min, pow_zero, mul_one]

/-- The blocks of the weighted displaced resolvent. -/
lemma norm_block_weighted_le (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (γ : ℕ → ℝ) (k : Fin 3 → ℕ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {R : ℝ} (hR : 0 ≤ R) (hw : ∀ x, weightField S g₀ x ≤ R) (x y : Λ) :
    ‖block (weightedDisplaced S g₀ γ k G) x y‖ ≤ R * ‖block (orbDisplaceNorm γ k G) x y‖ := by
  have h : block (weightedDisplaced S g₀ γ k G) x y =
      (((√(weightField S g₀ x) : ℝ) : ℂ) * ((√(weightField S g₀ y) : ℝ) : ℂ)) • block (orbDisplaceNorm γ k G) x y := by
    ext a b
    simp only [block, weightedDisplaced, orbDiag, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      smul_eq_mul]
    ring
  rw [h, norm_smul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc √(weightField S g₀ x) * √(weightField S g₀ y) ≤ √R * √R :=
        mul_le_mul (Real.sqrt_le_sqrt (hw x)) (Real.sqrt_le_sqrt (hw y)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = R := Real.mul_self_sqrt hR

/-- The four tests for the continuation at the initial time, from the fourth-power test and the decay of the tested displaced
blocks. -/
lemma continuationTests_of_decay {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {n qStar : ℕ}
    {θ J η s sFin Cd R : ℝ} {further : List (ℕ × ℝ)} (hθ : J⁻¹ ≤ θ) (hJ : 216 ≤ J)
    (hh1 : J / 2 ≤ heightLength (1 - s) η) (hh2 : heightLength (1 - s) η ≤ J) (hR1 : 1 ≤ R) (hRJ : R ≤ J)
    (hMR : (M : ℝ) ≤ R) (hwR : ∀ x, weightField S g₀ x ≤ R)
    (hU : ∀ x₀ ψ, IsUnitVec ψ → R⁻¹ ≤ testU G x₀ ψ)
    (hfour : ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, IsUnitVec ψ →
      FourthPowerTest θ (wCont (familyLength Cd baseLengthExp J (heightLength (1 - s) η)
        (heightLength (1 - timeOf J) η)) (testU G x₀ ψ)) G' x₀ ψ)
    (hdec : ∀ p ∈ continuationTested J (heightLength (1 - s) η) (heightLength (1 - timeOf J) η) qStar Cd further,
      ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ x y : Λ,
        ‖block (orbDisplaceNorm p.1 p.2 G') x y‖ ≤ J ^ (-150 : ℝ) * rate x.1 y.1) :
    ContinuationTests θ S g₀ G G n J η s s sFin qStar Cd further := by
  unfold ContinuationTests
  set h := heightLength (1 - s) η with hh
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hR0 : 0 < R := by linarith
  have hh0 : 0 < h := by linarith
  have hθ0 : 0 < θ := lt_of_lt_of_le (inv_pos.2 hJ0) hθ
  set ε : ℝ := J ^ (-150 : ℝ) with hε
  have hε0 : 0 ≤ ε := Real.rpow_nonneg hJ0.le _
  have hpow : ∀ m : ℕ, J ^ (-(m : ℝ)) = (J ^ m)⁻¹ := fun m => by rw [Real.rpow_neg hJ0.le, Real.rpow_natCast]
  have hε' : ε = (J ^ 150)⁻¹ := by
    rw [hε, ← hpow]
    norm_num
  have hθJ : 1 ≤ θ * J := by
    have := mul_le_mul_of_nonneg_right hθ hJ0.le
    rwa [inv_mul_cancel₀ hJ0.ne'] at this
  -- the one numerical inequality behind the three tests
  have hbig : ∀ (c : ℝ) (m : ℕ), c ≤ J → m + 2 ≤ 150 → c * ε * J ^ m ≤ θ := by
    intro c m hc hm
    rw [hε', mul_comm c, mul_assoc, inv_mul_le_iff₀ (pow_pos hJ0 _)]
    have h1 : J ^ (m + 2) ≤ J ^ 150 := pow_le_pow_right₀ hJ1 hm
    have h2 : c * J ^ m * J ≤ J ^ (m + 2) * 1 := by
      rw [mul_one, pow_add, sq, mul_comm c, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hJ0.le) (by positivity)
    have h3 : c * J ^ m * J ≤ J ^ 150 * (θ * J) :=
      h2.trans (mul_le_mul h1 hθJ zero_le_one (by positivity))
    rw [← mul_assoc] at h3
    exact le_of_mul_le_mul_right h3 hJ0
  have hblock : ∀ p ∈ continuationTested J h (heightLength (1 - timeOf J) η) qStar Cd further,
      ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ x y : Λ,
        ‖block (orbDisplaceNorm p.1 p.2 G') x y‖ ≤ ε := fun p hp G' hG' x y =>
    (hdec p hp G' hG' x y).trans (mul_le_of_le_one_right hε0 (rate_le_one _ _))
  intro G' hG'
  refine ⟨fun x₀ ψ hψ => ⟨hfour G' hG' x₀ ψ hψ, fun p hp => ?_⟩, fun p hp => ⟨fun x y => ?_, fun Λ' hΛ' => ?_⟩⟩
  · -- the column test
    unfold ColumnTest
    have h1 : ∀ x, weightField S g₀ x * columnWeight (orbDisplaceNorm p.1 p.2 G') x₀ ψ x ≤
        R * ε ^ 2 * rate x.1 x₀.1 := fun x => by
      rw [mul_assoc]
      refine mul_le_mul (hwR x) ?_ (QD.Lib.columnWeight_nonneg _ _ _ _) hR0.le
      refine (columnWeight_le _ _ _ _ hψ).trans
        ((pow_le_pow_left₀ (norm_nonneg _) (hdec p hp G' hG' x x₀) 2).trans ?_)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (rate_nonneg _ _) (rate_le_one _ _) two_ne_zero)
        (sq_nonneg _)
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_rate_left x₀.1) (mul_nonneg hR0.le (sq_nonneg _))).trans ?_
    have h2 : J ^ 2 / 4 * R⁻¹ ≤ h ^ 2 * testU G x₀ ψ := by
      refine mul_le_mul ?_ (hU x₀ ψ hψ) (inv_nonneg.2 hR0.le) (sq_nonneg _)
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ J / 2) hh1 2
      linarith [show (J / 2) ^ 2 = J ^ 2 / 4 by ring]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hθ0.le)
    have h3 : J * ε * J ^ 4 ≤ θ := hbig J 4 le_rfl (by norm_num)
    have h4 : ε ≤ 1 := by
      rw [hε']
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hJ1)
    have h5 : R * ε ^ 2 * 54 * (4 * R) ≤ J * ε * J ^ 4 := by
      have h6 : 216 * R ^ 2 * ε ^ 2 ≤ J * J ^ 2 * ε := by
        refine mul_le_mul (mul_le_mul hJ (pow_le_pow_left₀ hR0.le hRJ 2) (sq_nonneg _) hJ0.le) ?_ (sq_nonneg _)
          (by positivity)
        exact pow_le_of_le_one hε0 h4 two_ne_zero
      have h7 : J * J ^ 2 * ε ≤ J * ε * J ^ 4 := by
        have h8 : J ^ 2 ≤ J ^ 4 := pow_le_pow_right₀ hJ1 (by norm_num)
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_left h8 (mul_nonneg hJ0.le hε0)
      linarith [show R * ε ^ 2 * 54 * (4 * R) = 216 * R ^ 2 * ε ^ 2 by ring]
    have h9 : R * ε ^ 2 * 54 * (4 * R) ≤ θ * J ^ 2 :=
      (h5.trans h3).trans (le_mul_of_one_le_right hθ0.le (one_le_pow₀ hJ1))
    rw [show θ * (J ^ 2 / 4 * R⁻¹) = θ * J ^ 2 / (4 * R) by ring, le_div_iff₀ (by positivity)]
    exact h9
  · -- the block test
    refine (hblock p hp G' hG' x y).trans ?_
    unfold bCont
    have h1 : J⁻¹ ≤ h ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one]
      refine (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num : (-1 : ℝ) ≤ -(1 / 2))).trans ?_
      exact Real.rpow_le_rpow_of_nonpos hh0 hh2 (by norm_num)
    have h2 : (1 : ℝ) ≤ J ^ (1 / 10 ^ 4 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
    have h3 : J⁻¹ ≤ J ^ (1 / 10 ^ 4 : ℝ) * h ^ (-(1 / 2 : ℝ)) :=
      h1.trans (le_mul_of_one_le_left (Real.rpow_nonneg hh0.le _) h2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 hθ0.le)
    have h4 := hbig 1 1 hJ1 (by norm_num)
    rw [one_mul, pow_one] at h4
    rw [← div_eq_mul_inv, le_div_iff₀ hJ0]
    exact h4
  · -- the Schatten test
    unfold SchattenTest
    have hΦ : ∀ x y, ‖block (weightedDisplaced S g₀ p.1 p.2 G') x y‖ ≤ R * ε * rate x.1 y.1 := fun x y => by
      refine (norm_block_weighted_le S g₀ p.1 p.2 G' hR0.le hwR x y).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hdec p hp G' hG' x y) hR0.le
    refine (schatten_cut_le _ Λ' (by norm_num) hΦ).trans ?_
    have hbox : IsContinuationBox Λ n h Λ' := by
      have := hΛ'
      rwa [Set.mem_ofPred_eq, doublingStart_self h _ hh0.ne'] at this
    set T := Finset.univ.filter fun x : Λ => x.1 ∈ Λ' with hT
    have hTc : (T.card : ℝ) ≤ 8 * J ^ 12 := by
      have h1 : T.card ≤ Λ'.card :=
        Finset.card_le_card_of_injOn Subtype.val (fun x hx => (Finset.mem_filter.1 hx).2) Subtype.val_injective.injOn
      refine (Nat.cast_le.2 h1).trans ((card_contBox_le hbox).trans ?_)
      have h2 : h ^ 4 + 1 ≤ 2 * J ^ 4 := by
        have h3 := pow_le_pow_left₀ hh0.le hh2 4
        have h4 : (1 : ℝ) ≤ J ^ 4 := one_le_pow₀ hJ1
        linarith
      refine (pow_le_pow_left₀ (by positivity) h2 3).trans_eq ?_
      rw [mul_pow, ← pow_mul]
      norm_num
    have hsq : (T.card : ℝ) * (M * (R * ε) ^ 2 * 54) ≤ (J * ε * J ^ 9) ^ 2 := by
      have h1 : (T.card : ℝ) * (M * (R * ε) ^ 2 * 54) ≤ 8 * J ^ 12 * (J * (J * ε) ^ 2 * 54) := by
        refine mul_le_mul hTc ?_ (by positivity) (by positivity)
        refine mul_le_mul_of_nonneg_right (mul_le_mul (hMR.trans hRJ) ?_ (sq_nonneg _) hJ0.le) (by norm_num)
        exact pow_le_pow_left₀ (mul_nonneg hR0.le hε0) (mul_le_mul_of_nonneg_right hRJ hε0) 2
      refine h1.trans ?_
      have h2 : (432 : ℝ) ≤ J ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 216) hJ 3
        linarith [show (432 : ℝ) ≤ 216 ^ 3 by norm_num]
      calc 8 * J ^ 12 * (J * (J * ε) ^ 2 * 54) = 432 * (J ^ 15 * ε ^ 2) := by ring
        _ ≤ J ^ 3 * (J ^ 15 * ε ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ J ^ 2 * (J ^ 3 * (J ^ 15 * ε ^ 2)) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hJ1)
        _ = (J * ε * J ^ 9) ^ 2 := by ring
    refine (Real.sqrt_le_sqrt hsq).trans ?_
    rw [Real.sqrt_sq (mul_nonneg (mul_nonneg hJ0.le hε0) (by positivity))]
    refine (hbig J 9 le_rfl (by norm_num)).trans (le_mul_of_one_le_right hθ0.le ?_)
    unfold fCont
    have h1 : (1 : ℝ) ≤ h := by linarith
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h1 (by norm_num)) (one_le_pow₀ h1)

end QD.ContinuationInitial
