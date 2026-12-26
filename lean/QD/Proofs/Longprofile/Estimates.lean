module

public import QD.Defs.M4.Tests
public import QD.Lib.Displacement
public import QD.Lib.HeightLength
public import QD.Lib.ProfileBounds
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Estimates for Proposition 11.6

The lower bound of the profile in the three distance ranges (proof of Proposition 11.6), and the block bound that the tests
of a further
family give at a time with `h ≥ J^40`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Longprofile

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The profile is at least `v^{-1/2} u^{-q/2}` up to `2^{q+1}`, if `1 + |x-y| ≤ 2v` and `1 + |x-y|/(C q h) ≤ 2u`. -/
lemma profile_lower {Cpr h u v : ℝ} {q : ℕ} (x y : Fin 3 → ℤ) (hc : 0 ≤ Cpr * q * h) (hv0 : 0 < v) (hu0 : 0 < u)
    (hv : 1 + (supDist x y : ℝ) ≤ 2 * v) (hu : 1 + (supDist x y : ℝ) / (Cpr * q * h) ≤ 2 * u) :
    v ^ (-(1 / 2 : ℝ)) * u ^ (-((q : ℝ) / 2)) ≤ 2 ^ (q + 1) * profile Cpr q h x y := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have h1 : (2 * v) ^ (-(1 / 2 : ℝ)) ≤ (1 + (supDist x y : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hv (by norm_num)
  have h2 : (2 * u) ^ (-((q : ℝ) / 2)) ≤ (1 + (supDist x y : ℝ) / (Cpr * q * h)) ^ (-((q : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_nonpos
      (add_pos_of_pos_of_nonneg one_pos (div_nonneg (Nat.cast_nonneg _) hc)) hu (by linarith)
  have h3 : (1 : ℝ) ≤ 2 ^ (q + 1) * (2 ^ (-(1 / 2 : ℝ)) * 2 ^ (-((q : ℝ) / 2))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    refine Real.one_le_rpow one_le_two ?_
    push_cast
    linarith
  have h4 := mul_le_mul h1 h2 (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
  rw [Real.mul_rpow zero_le_two hv0.le, Real.mul_rpow zero_le_two hu0.le] at h4
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by positivity))
  refine le_trans (le_mul_of_one_le_left (by positivity) h3) (le_of_eq ?_)
  ring

/-- Beyond the length `h` the decay `(C h / r)^q` of the block test gives that of the profile. -/
lemma far_bound {Cf h r : ℝ} {q q₁ : ℕ} (hC : 0 ≤ Cf) (hh : 0 < h) (hr : h ≤ r) (hq : q₁ + 2 ≤ 2 * q) :
    h ^ (-(1 / 2 : ℝ)) * (Cf * h / r) ^ q ≤ Cf ^ q * (r ^ (-(1 / 2 : ℝ)) * (r / h) ^ (-((q₁ : ℝ) / 2))) := by
  have hr0 : 0 < r := hh.trans_le hr
  set u := r / h with hu
  have hu1 : 1 ≤ u := (one_le_div hh).2 hr
  have hu0 : 0 < u := one_pos.trans_le hu1
  have h1 : h ^ (-(1 / 2 : ℝ)) = r ^ (-(1 / 2 : ℝ)) * u ^ (1 / 2 : ℝ) := by
    have e : r = h * u := by rw [hu]; field_simp
    rw [e, Real.mul_rpow hh.le hu0.le, mul_assoc, ← Real.rpow_add hu0]
    norm_num
  have h2 : (Cf * h / r) ^ q = Cf ^ q * u ^ (-(q : ℝ)) := by
    have e : Cf * h / r = Cf * u⁻¹ := by rw [hu, inv_div, mul_div_assoc]
    rw [e, mul_pow, Real.rpow_neg hu0.le, Real.rpow_natCast, inv_pow]
  have h3 : u ^ (1 / 2 : ℝ) * u ^ (-(q : ℝ)) ≤ u ^ (-((q₁ : ℝ) / 2)) := by
    rw [← Real.rpow_add hu0]
    refine Real.rpow_le_rpow_of_exponent_le hu1 ?_
    have : (q₁ : ℝ) + 2 ≤ 2 * q := by exact_mod_cast hq
    linarith
  calc h ^ (-(1 / 2 : ℝ)) * (Cf * h / r) ^ q
      = Cf ^ q * (r ^ (-(1 / 2 : ℝ)) * (u ^ (1 / 2 : ℝ) * u ^ (-(q : ℝ)))) := by
        rw [h1, h2]; ring
    _ ≤ Cf ^ q * (r ^ (-(1 / 2 : ℝ)) * u ^ (-((q₁ : ℝ) / 2))) := by
        gcongr

/-- For `h ≥ J^40` and `h(s_J) ≤ J` the displacement length of a further family is `C_fam h`. -/
lemma furtherLength_eq {Cf J h hJ : ℝ} (hJ1 : 1 ≤ J) (hCf : 1 ≤ Cf) (hh : J ^ (40 : ℕ) ≤ h) (h0 : 0 ≤ hJ) (hle : hJ ≤ J) :
    M3.familyLength Cf M3.furtherLengthExp J h hJ = h * Cf := by
  have hJ0 : 0 < J := one_pos.trans_le hJ1
  have hh0 : 0 < h := (pow_pos hJ0 _).trans_le hh
  have h1 : hJ / h ≤ J ^ (-32 : ℝ) := by
    rw [div_le_iff₀ hh0, Real.rpow_neg hJ0.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hJ0 _)]
    have e : J ^ (32 : ℝ) = J ^ (32 : ℕ) := by exact_mod_cast Real.rpow_natCast J 32
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_right hle (by positivity)) (le_trans ?_ hh)
    rw [← pow_succ']
    exact pow_le_pow_right₀ hJ1 (by norm_num)
  have h2 : (hJ / h) ^ (1 / 4 : ℝ) ≤ J ^ (-8 : ℝ) := by
    refine (Real.rpow_le_rpow (div_nonneg h0 hh0.le) h1 (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul hJ0.le]
    norm_num
  have h3 : J ^ M3.furtherLengthExp * (hJ / h) ^ (1 / 4 : ℝ) ≤ Cf := by
    unfold M3.furtherLengthExp
    refine (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hJ0.le _)).trans (le_trans (le_of_eq ?_) hCf)
    rw [← Real.rpow_add hJ0, add_neg_cancel, Real.rpow_zero]
  rw [M3.familyLength, max_eq_left h3]

/-- A bound for a block of the normalized displacement in a pure direction is a decaying bound for the block. -/
lemma block_of_displaced {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {x y : Λ} {q : ℕ} {D b r : ℝ} (i : Fin 3) (hD : 0 < D)
    (hr : 0 < r) (hi : |((x.1 i - y.1 i : ℤ) : ℝ)| = r)
    (h : matOpNorm (block (orbDisplaceNorm (M3.familyDenominators D) (Pi.single i q) G) x y) ≤ b) :
    matOpNorm (block G x y) ≤ b * (D / r) ^ q := by
  have hk : multiIndexAbs (Pi.single i q) = q := by
    simp [multiIndexAbs]
  have hb : block (orbDisplaceNorm (M3.familyDenominators D) (Pi.single i q) G) x y =
      (((D ^ q)⁻¹ * ((x.1 i - y.1 i : ℤ) : ℝ) ^ q : ℝ) : ℂ) • block G x y := by
    ext a c
    simp only [block, orbDisplaceNorm, orbDisplace, Matrix.smul_apply, smul_eq_mul, hk, M3.familyDenominators,
      Lib.displacementMonomial_single, Pi.sub_apply]
    push_cast
    ring
  change ‖block (orbDisplaceNorm (M3.familyDenominators D) (Pi.single i q) G) x y‖ ≤ b at h
  change ‖block G x y‖ ≤ b * (D / r) ^ q
  rw [hb, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow, abs_pow, abs_of_pos hD, hi] at h
  have hDq : 0 < D ^ q := pow_pos hD _
  have hrq : 0 < r ^ q := pow_pos hr _
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ hrq]
  rw [mul_assoc, inv_mul_le_iff₀ hDq] at h
  linarith

/-- The block test of a further family `(q, C_fam)` at a time with `h ≥ J^40`: at distance `r > 0` the block is at most
`J^{10⁻⁴} h^{-1/2} (C_fam h / r)^q` (proof of Proposition 11.6). -/
lemma block_test_bound {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {n qStar q : ℕ}
    {J η s sIn sFin Cd Cf : ℝ} {further : List (ℕ × ℝ)}
    (hT : M4.ContinuationTests 1 S g₀ G₀ G n J η s sIn sFin qStar Cd further) (hF : (q, Cf) ∈ further) (hJ1 : 1 ≤ J)
    (hCf : 1 ≤ Cf) (hh : J ^ (40 : ℕ) ≤ heightLength (1 - s) η) (h0 : 0 ≤ heightLength (1 - timeOf J) η)
    (hle : heightLength (1 - timeOf J) η ≤ J) (x y : Λ) (hr : 0 < supDist x.1 y.1) :
    matOpNorm (block G x y) ≤ M4.bCont J (heightLength (1 - s) η) *
      (Cf * heightLength (1 - s) η / (supDist x.1 y.1 : ℝ)) ^ q := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (x.1 i - y.1 i).natAbs
  have hh0 : 0 < heightLength (1 - s) η := (pow_pos (one_pos.trans_le hJ1) _).trans_le hh
  have hmem : (M3.familyDenominators (Cf * heightLength (1 - s) η), Pi.single i q) ∈
      M4.continuationTested J (heightLength (1 - s) η) (heightLength (1 - timeOf J) η) qStar Cd further := by
    refine Or.inr ⟨(q, Cf), hF, ?_, by simp [multiIndexAbs]⟩
    rw [furtherLength_eq hJ1 hCf hh h0 hle, mul_comm]
  have hb := ((hT G (Set.mem_insert _ _)).2 _ hmem).1 x y
  rw [one_mul] at hb
  refine block_of_displaced i (mul_pos (one_pos.trans_le hCf) hh0) (Nat.cast_pos.2 hr) ?_ hb
  have e : supDist x.1 y.1 = (x.1 i - y.1 i).natAbs := hi
  rw [e, Nat.cast_natAbs, Int.cast_abs]

end QD.Longprofile
