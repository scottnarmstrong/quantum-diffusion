module

public import QD.Statements.M2.M2Bracket
public import QD.Statements.M2.M2Ito
public import QD.Statements.M1.M1Inverse
public import QD.Statements.M3.M3Drift
public import QD.Statements.M3.M3Ward
public import QD.Statements.M4.Orbitalbounds
public import QD.Statements.M4.M4DriftClaim
public import QD.Statements.Exist.ExistResidualDrift
public import QD.Statements.M7.ContinuationCoefficients
public import QD.Proofs.ContinuationCoefficients.Drift
public import QD.Lib.Walk

/-!
# Lemma 11.4: coefficients for a conjugate pair

 .
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.ContinuationCoefficients

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma orbDisplaceNorm_zero (k : Fin 3 → ℕ) (hk : k = 0) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    orbDisplaceNorm (fun _ => 1) k Z = Z := by
  have e1 : orbDisplace k Z = Z := by
    ext p q
    simp [orbDisplace, displacementMonomial, hk]
  unfold orbDisplaceNorm
  rw [e1]
  simp

/-- The fourth-power hypothesis from the tests for the continuation. -/
lemma fourthPower_of_tests {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {n : ℕ} {J η s sIn sFin : ℝ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {R h hd : ℝ}
    (hT : M4.ContinuationTests 1 S g₀ G₀ G n J η s sIn sFin qStar Cd further)
    (ehd : hd = M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - s) η) (heightLength (1 - timeOf J) η))
    (hR : 1 ≤ R) (hhd : 0 ≤ hd) (hh : 0 < h)
    (h1 : ∀ x, Matrix.PosSemidef (matImPart (block G₀ x x) - ((R⁻¹ : ℝ) : ℂ) • 1))
    (h2 : ∀ x, Matrix.PosSemidef (((R : ℝ) : ℂ) • 1 - matImPart (block G₀ x x))) :
    M3.FourthPowerHyp (M4.upsilonCont R hd h) h G := by
  intro G' hG' x₀ ψ hψ
  have ht := ((hT G' hG').1 x₀ ψ hψ).1
  unfold M4.FourthPowerTest M4.wCont at ht
  rw [← ehd, one_mul] at ht
  set U := M4.testU G₀ x₀ ψ with hU
  have hψ1 : star ψ ⬝ᵥ ψ = 1 := by
    have e : star ψ ⬝ᵥ ψ = ((M3.euclidNormSq ψ : ℝ) : ℂ) := by
      unfold dotProduct M3.euclidNormSq
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj']
    rw [e, show M3.euclidNormSq ψ = 1 from hψ, Complex.ofReal_one]
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hUlo : 0 ≤ U := by
    have := (h1 x₀).re_dotProduct_nonneg ψ
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hψ1] at this
    simp only [smul_eq_mul, mul_one, map_sub, RCLike.re_to_complex, Complex.ofReal_re] at this
    have h3 : 0 ≤ R⁻¹ := inv_nonneg.2 hR0.le
    change 0 ≤ (star ψ ⬝ᵥ (matImPart (block G₀ x₀ x₀) *ᵥ ψ)).re
    linarith
  have hUhi : U ≤ R := by
    have := (h2 x₀).re_dotProduct_nonneg ψ
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hψ1] at this
    simp only [smul_eq_mul, mul_one, map_sub, RCLike.re_to_complex, Complex.ofReal_re] at this
    change (star ψ ⬝ᵥ (matImPart (block G₀ x₀ x₀) *ᵥ ψ)).re ≤ R
    linarith
  have e : M4.upsilonCont R hd h * h = R ^ 2 * √hd := by
    unfold M4.upsilonCont
    rw [← Real.sqrt_eq_rpow]
    have := hh.ne'
    field_simp
  rw [e, Real.sqrt_le_left (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))]
  refine ht.trans ?_
  rw [mul_pow, Real.sq_sqrt hhd, mul_comm ((R ^ 2) ^ 2)]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hUlo (hUhi.trans ?_) 2) hhd
  exact le_self_pow₀ hR two_ne_zero

/-- `υ = R² h_d^{1/2} h⁻¹` lies in `(0, 1]` for large `J`. -/
lemma upsilon_le_one {J ν₀ h hJ Cd : ℝ} (hν0 : 0 < ν₀) (hν : ν₀ ≤ 10 ^ (-16 : ℝ)) (hCd : 100 ≤ Cd) (hJ4 : 4 * Cd ^ 2 ≤ J)
    (hhJ : J / 2 ≤ h) (hJ0 : 0 ≤ hJ) (hJJ : hJ ≤ J) :
    0 < M4.upsilonCont (J ^ ν₀) (M3.familyLength Cd M3.baseLengthExp J h hJ) h ∧
      M4.upsilonCont (J ^ ν₀) (M3.familyLength Cd M3.baseLengthExp J h hJ) h ≤ 1 ∧
      0 ≤ M3.familyLength Cd M3.baseLengthExp J h hJ := by
  have hJ1 : (1 : ℝ) ≤ J := le_trans (by nlinarith) hJ4
  have hJp : 0 < J := lt_of_lt_of_le one_pos hJ1
  have hh : 0 < h := lt_of_lt_of_le (by positivity) hhJ
  set A := max Cd (J ^ M3.baseLengthExp * (hJ / h) ^ (1 / 4 : ℝ)) with hA
  have hA0 : 0 < A := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ehd : M3.familyLength Cd M3.baseLengthExp J h hJ = h * A := rfl
  rw [ehd]
  have hhd : 0 < h * A := mul_pos hh hA0
  have hR : 0 < J ^ ν₀ := Real.rpow_pos_of_pos hJp _
  have hpos : 0 < M4.upsilonCont (J ^ ν₀) (h * A) h := by
    unfold M4.upsilonCont
    have := Real.rpow_pos_of_pos hhd (1 / 2 : ℝ)
    positivity
  refine ⟨hpos, ?_, hhd.le⟩
  have hsqrtJ : 2 * Cd ≤ √J := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq (by ring)) hJ4)
  have hAle : (J ^ ν₀) ^ 4 * A ≤ h := by
    have hr : hJ / h ≤ 2 := by
      rw [div_le_iff₀ hh]
      linarith
    have hq : (hJ / h) ^ (1 / 4 : ℝ) ≤ 2 :=
      calc (hJ / h) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (div_nonneg hJ0 hh.le) hr (by norm_num)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
        _ = 2 := Real.rpow_one _
    have hb : A ≤ Cd * J ^ M3.baseLengthExp := by
      have hb1 : (1 : ℝ) ≤ J ^ M3.baseLengthExp := Real.one_le_rpow hJ1 (by unfold M3.baseLengthExp; norm_num)
      refine max_le (le_mul_of_one_le_right (by linarith) hb1) ?_
      rw [mul_comm Cd]
      exact mul_le_mul_of_nonneg_left (hq.trans (by linarith)) (by positivity)
    have hRpow : (J ^ ν₀) ^ 4 * J ^ M3.baseLengthExp ≤ √J := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJp.le, ← Real.rpow_add hJp, Real.sqrt_eq_rpow]
      refine Real.rpow_le_rpow_of_exponent_le hJ1 ?_
      have h16 : (10 : ℝ) ^ (-16 : ℝ) ≤ 1 / 100 := by
        rw [show (-16 : ℝ) = ((-16 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
        norm_num
      unfold M3.baseLengthExp
      push_cast
      have := hν.trans h16
      linarith
    have hs : √J * √J = J := Real.mul_self_sqrt hJp.le
    calc (J ^ ν₀) ^ 4 * A ≤ (J ^ ν₀) ^ 4 * (Cd * J ^ M3.baseLengthExp) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = Cd * ((J ^ ν₀) ^ 4 * J ^ M3.baseLengthExp) := by ring
      _ ≤ Cd * √J := mul_le_mul_of_nonneg_left hRpow (by linarith)
      _ ≤ J / 2 := by
          have := mul_le_mul_of_nonneg_right hsqrtJ (Real.sqrt_nonneg J)
          linarith
      _ ≤ h := hhJ
  have hsq : M4.upsilonCont (J ^ ν₀) (h * A) h ^ 2 ≤ 1 := by
    unfold M4.upsilonCont
    rw [← Real.sqrt_eq_rpow, mul_pow, mul_pow, Real.sq_sqrt hhd.le]
    have e : ((J ^ ν₀) ^ 2) ^ 2 * (h * A) * h⁻¹ ^ 2 = (J ^ ν₀) ^ 4 * A / h := by
      have := hh.ne'
      field_simp
    rw [e, div_le_one hh]
    exact hAle
  exact (pow_le_one_iff_of_nonneg hpos.le two_ne_zero).1 hsq

/-- A matrix with rows of sum at most `C` applied to the family `u_ι`. -/
lemma sum_mulVec_row_le (P : Matrix Λ Λ ℂ) (u : CubeDirection Λ M → Λ → ℂ) {C T₀ : ℝ} (hP : ∀ x, ∑ y, ‖P x y‖ ≤ C)
    (hu : ∀ y, ∑ ι, ‖u ι y‖ ^ 2 ≤ T₀) (hT : 0 ≤ T₀) (x : Λ) : ∑ ι, ‖(P *ᵥ u ι) x‖ ^ 2 ≤ C ^ 2 * T₀ := by
  have hrow0 : 0 ≤ ∑ y, ‖P x y‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h1 : ∀ ι, ‖(P *ᵥ u ι) x‖ ^ 2 ≤ (∑ y, ‖P x y‖) * ∑ y, ‖P x y‖ * ‖u ι y‖ ^ 2 := by
    intro ι
    have h2 : ‖(P *ᵥ u ι) x‖ ≤ ∑ y, ‖P x y‖ * ‖u ι y‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => (norm_mul _ _).le)
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => norm_nonneg _)
      (fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) fun y _ => le_of_eq ?_
    ring
  refine (Finset.sum_le_sum fun ι _ => h1 ι).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h3 : ∑ y, ∑ ι, ‖P x y‖ * ‖u ι y‖ ^ 2 ≤ (∑ y, ‖P x y‖) * T₀ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hu y) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left h3 hrow0).trans ?_
  rw [← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrow0 (hP x) 2) hT

lemma sum_twoRes_left {α : Type*} (I : Finset α) (A : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : ∑ i ∈ I, twoRes (A i) B = twoRes (∑ i ∈ I, A i) B := by
  ext x y
  rw [Matrix.sum_apply]
  unfold twoRes
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by rw [Matrix.sum_apply, Finset.sum_mul]

lemma sum_twoRes_right {α : Type*} (I : Finset α) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (B : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : ∑ i ∈ I, twoRes A (B i) = twoRes A (∑ i ∈ I, B i) := by
  ext x y
  rw [Matrix.sum_apply]
  unfold twoRes
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by rw [Matrix.sum_apply, Finset.mul_sum]

/-- `∑_b 𝒲_b = G Υ G` with `Υ` over all roots. -/
lemma sum_rootDrift (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ∑ b : Root Λ, rootDrift S s G b = G * M3.upsilonOn S s G Finset.univ * G := by
  have hadd : ∀ f : Root Λ → Λ → ℂ, ∑ b, orbDiag (cplx S *ᵥ f b) =
      (orbDiag (cplx S *ᵥ ∑ b, f b) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
    intro f
    ext p q
    rw [Matrix.sum_apply, Matrix.mulVec_sum]
    unfold orbDiag
    by_cases h : p = q
    · subst h
      simp only [Matrix.diagonal_apply_eq, Finset.sum_apply]
    · simp only [Matrix.diagonal_apply_ne _ h, Finset.sum_const_zero]
  have htr : ∑ b : Root Λ, rootTraceDrift S s G b = M3.traceDriftOn S s G Finset.univ := by
    unfold rootTraceDrift M3.traceDriftOn M3.upsilonZeroOn
    rw [← Matrix.mulVec_sum]
    congr 1
    funext x
    rw [Finset.sum_apply]
    unfold siteTraces siteTrace
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  unfold rootDrift
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  congr 2
  unfold upsilon M3.upsilonOn M3.upsilonZeroOn
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, hadd, htr]

/-- The drift bound of (11.12), from the bounds on `𝓘` and on `Υ`. -/
lemma drift_bound {S : Matrix Λ Λ ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s R h υ CW CD k : ℝ}
    (hBulk : Bulk S G s R h υ) (hSn : ‖cplx S‖ ≤ 1) (hsum : ∑ b : Root Λ, rootMatrix S b = S) (hCW : 0 < CW) (hk : k = CW + 3)
    (hts2 : matOpNorm (traceSolve S s G) ≤ 2)
    (htsrow : ∀ x y, ∑ y', ‖traceSolve S s G x y'‖ + ∑ x', ‖traceSolve S s G x' y‖ ≤ CW * R ^ 10)
    (hCD : 0 ≤ CD) (hU : ‖M3.upsilonOn S s G Finset.univ‖ ≤ CD * R ^ 150 * υ)
    (hU' : ‖M3.upsilonOn S s Gᴴ Finset.univ‖ ≤ CD * R ^ 150 * υ) :
    ‖M7.remainderDrift S s G Gᴴ‖ ≤ (2 * CD + 24 * k + k ^ 2) * R ^ 156 * υ * h ^ 4 := by
  have hk0 : 0 ≤ k := by linarith
  have hSnn := hBulk.Snonneg
  have hSrow := hBulk.Srow
  have hR1 := hBulk.R1
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR1
  have hMR' := hBulk.MR
  have hυ0 := hBulk.υ0
  have hh1 := hBulk.h1
  have hhp : 0 < h := lt_of_lt_of_le one_pos hh1
  set w : CubeDirection Λ M → Λ → ℂ := fun ι => cplx S *ᵥ traceCoeff S s G (direction S ι) with hw
  set P : Matrix Λ Λ ℂ := cplx S * traceSolve S s G with hP
  have ew : ∀ ι x, ‖w ι x‖ = ‖(P *ᵥ fun y => uvec S G ι y) x‖ := by
    intro ι x
    have : w ι = -(P *ᵥ fun y => uvec S G ι y) := by
      simp only [hw, hP, traceCoeff, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
      rfl
    rw [this, Pi.neg_apply, norm_neg]
  have hProw : ∀ x, ∑ z', ‖P x z'‖ ≤ CW * R ^ 10 := by
    intro x
    have h1 : ∀ z', ‖P x z'‖ ≤ ∑ y, S x y * ‖traceSolve S s G y z'‖ := by
      intro z'
      rw [hP, Matrix.mul_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => le_of_eq ?_)
      rw [norm_mul]
      change ‖((S x y : ℝ) : ℂ)‖ * _ = _
      rw [Complex.norm_real, Real.norm_of_nonneg (hSnn x y)]
    refine (Finset.sum_le_sum fun z' _ => h1 z').trans ?_
    rw [Finset.sum_comm]
    have h2 : ∀ y, ∑ z', S x y * ‖traceSolve S s G y z'‖ ≤ S x y * (CW * R ^ 10) := by
      intro y
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hSnn x y)
      have h3 : 0 ≤ ∑ x', ‖traceSolve S s G x' y‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h4 : (∑ y', ‖traceSolve S s G y y'‖) + ∑ x', ‖traceSolve S s G x' y‖ ≤ CW * R ^ 10 := htsrow y y
      linarith
    refine (Finset.sum_le_sum fun y _ => h2 y).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, hSrow, one_mul]
  have hPn : ‖P‖ ≤ 2 := by
    rw [hP]
    exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hSn hts2 (norm_nonneg _) zero_le_one).trans (one_mul _).le)
  have hMR2 : (M : ℝ) ≤ R ^ 2 := hMR'.trans (le_self_pow₀ hR1 two_ne_zero)
  have hΦ : ∀ c₀ : ℝ, 0 ≤ c₀ → c₀ ≤ k ^ 2 * R ^ 20 → c₀ * (M * υ ^ 2 * h ^ 2) ≤ (k * R ^ 11 * (υ * h)) ^ 2 := by
    intro c₀ hc0' hc
    have h1 : c₀ * (M : ℝ) ≤ k ^ 2 * R ^ 20 * R ^ 2 :=
      mul_le_mul hc hMR2 (Nat.cast_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (υ * h) ^ 2 from sq_nonneg _)
    refine le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq (by ring)))
  have hrows : ∀ x, ∑ ι, ‖w ι x‖ ^ 2 ≤ (k * R ^ 11 * (υ * h)) ^ 2 := by
    intro x
    simp only [ew]
    refine (sum_mulVec_row_le P (fun ι y => uvec S G ι y) hProw (fun y => hBulk.sum_uvec_site_le hsum y)
      (by positivity) x).trans ?_
    rw [mul_pow, ← pow_mul]
    refine hΦ _ (by positivity) (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact pow_le_pow_left₀ hCW.le (by linarith) 2
  have hcols : ∀ y : Λ, ∀ [DecidablePred fun ι : CubeDirection Λ M => ι.root ∈ rootsAt y],
      ∑ ι : CubeDirection Λ M with ι.root ∈ rootsAt y, ∑ x, ‖w ι x‖ ^ 2 ≤ (k * R ^ 11 * (υ * h)) ^ 2 := by
    intro y _
    have h1 : ∀ ι : CubeDirection Λ M, ∑ x, ‖w ι x‖ ^ 2 ≤ 4 * ∑ x, ‖uvec S G ι x‖ ^ 2 := by
      intro ι
      simp only [ew]
      refine (QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le P _).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact (pow_le_pow_left₀ (norm_nonneg _) hPn 2).trans (by norm_num)
    refine (Finset.sum_le_sum fun ι _ => h1 ι).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hBulk.sum_uvec_root_le hsum y) (by norm_num)).trans ?_
    have h9 : (8 : ℝ) ≤ k ^ 2 * R ^ 20 := by
      have h3 : (9 : ℝ) ≤ k ^ 2 := by nlinarith
      have h4 : (1 : ℝ) ≤ R ^ 20 := one_le_pow₀ hR1
      have := mul_le_mul h3 h4 zero_le_one (sq_nonneg _)
      linarith
    refine le_trans (le_of_eq (by ring)) (hΦ 8 (by norm_num) h9)
  have key := hBulk.drift_le hsum w hk0 hrows hcols hCD hU hU'
  have hW1e : ∑ b : Root Λ, rootDrift S s G b = G * M3.upsilonOn S s G Finset.univ * G :=
    sum_rootDrift S s G
  have hW2e : ∑ b : Root Λ, rootDrift S s Gᴴ b = Gᴴ * M3.upsilonOn S s Gᴴ Finset.univ * Gᴴ :=
    sum_rootDrift S s Gᴴ
  have hmod : ∀ ι : CubeDirection Λ M, modDirection S s Gᴴ (direction S ι) =
      (modDirection S s G (direction S ι))ᴴ := fun ι =>
    QD.Lib.modDirection_conjTranspose S s G _ (QD.Lib.Direction.isHermitian_direction S ι)
  have e : M7.remainderDrift S s G Gᴴ = twoRes (G * M3.upsilonOn S s G Finset.univ * G) Gᴴ +
      twoRes G (Gᴴ * M3.upsilonOn S s Gᴴ Finset.univ * Gᴴ) +
      ∑ ι : CubeDirection Λ M,
        (twoRes (G * (direction S ι - ((1 - s : ℝ) : ℂ) • orbDiag (w ι)) * G)
            (Gᴴ * (direction S ι - ((1 - s : ℝ) : ℂ) • orbDiag (w ι))ᴴ * Gᴴ) -
          twoRes (G * direction S ι * G) (Gᴴ * direction S ι * Gᴴ)) := by
    unfold M7.remainderDrift pairRootDrift
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hW1e, ← hW2e, sum_twoRes_left, sum_twoRes_right]
    congr 1
    simp only [hmod]
    exact Finset.sum_fiberwise (Finset.univ : Finset (CubeDirection Λ M)) (fun ι => ι.root)
      (fun ι => twoRes (G * modDirection S s G (direction S ι) * G) (Gᴴ * (modDirection S s G (direction S ι))ᴴ * Gᴴ) -
        twoRes (G * direction S ι * G) (Gᴴ * direction S ι * Gᴴ))
  rw [e]
  exact key

theorem proof : QD.M1Inverse.Stmt → QD.M2Bracket.Stmt → QD.M2Ito.Stmt → QD.M3Drift.Stmt → QD.M3Ward.Stmt →
    QD.Orbitalbounds.Stmt → QD.M4DriftClaim.Stmt → QD.ExistResidualDrift.Stmt → QD.ContinuationCoefficients.Stmt := by
  intro _ hBr _ _ hWard _ hDrift _ cstar hc0 hc12 a b ha hab hb qStar _ Cd hCd further _ ν₀ hν0 hν
  obtain ⟨CW, LW, εW, hCW, hLW, hεW, hW⟩ := hWard cstar hc0 hc12 a b ha hab hb
  obtain ⟨CD, LD, εD, hCD, hLD, hεD, hD⟩ := hDrift cstar hc0 hc12 a b ha hab hb
  obtain ⟨CD', hCD', hD2⟩ := hD 2 two_pos
  obtain ⟨CB, hCB, hB⟩ := hBr 6 (by norm_num)
  set k : ℝ := CW + 3 with hk
  have hk0 : 0 ≤ k := by linarith
  refine ⟨520 * CB + (2 * CD + 24 * k + k ^ 2) + CW, min εW εD, max (max LW LD) (max 2 (4 * Cd ^ 2)), by positivity,
    lt_min hεW hεD, ?_⟩
  intro ε₂ hε0 hε M J hJ n hsetup Λ _ hcube cf hcf hdeg η z hη0 hzim hzre hη s hs0 hs1 H₀ H g₀ g hH₀ hH S R m h G₀ G
    υ hbr₀ hbr hoff hbasic hevo htests
  have hLWJ : LW ≤ J := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hJ
  have hLDJ : LD ≤ J := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hJ
  have hJ2 : 2 ≤ J := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hJ
  have hJ4 : 4 * Cd ^ 2 ≤ J := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hJ
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJp : 0 < J := by linarith
  have hν16 : ν₀ ≤ 1 / 10 ^ 16 := by
    refine hν.trans (le_of_eq ?_)
    rw [show (-16 : ℝ) = ((-16 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  have hR1 : 1 ≤ R := Real.one_le_rpow hJ1 hν0.le
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR1
  obtain ⟨-, -, -, hn90, hMR⟩ := hsetup
  have hMR' : (M : ℝ) ≤ R := (le_max_left _ _).trans hMR
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := le_trans (Real.one_le_rpow hJ1 (by norm_num)) hn90
    exact_mod_cast this
  obtain ⟨hblock, him, hplus, hpp, -, -⟩ := hevo
  obtain ⟨hlog, hhJ, hPSD⟩ := hbasic
  have hh1 : 1 ≤ h := le_trans (by linarith) hhJ
  have hhp : 0 < h := lt_of_lt_of_le one_pos hh1
  -- times
  have hJm : J ^ (-2 : ℝ) ≤ 1 / 4 := by
    rw [Real.rpow_neg hJp.le, Real.rpow_two, one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  have hJm0 : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJp _
  have htJ : timeOf J = 1 - J ^ (-2 : ℝ) := rfl
  have hshalf : 1 / 2 ≤ timeOf J := by
    rw [htJ]
    linarith
  have hsfin : M7.finalTime n η ≤ 1 := by
    unfold M7.finalTime
    split_ifs
    · have : (0 : ℝ) ≤ (n : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      linarith
    · exact le_rfl
  have hsle : s ≤ 1 := hs1.trans hsfin
  have hs00 : 0 ≤ s := by linarith
  have hseta : η = 0 → s < 1 := by
    intro h0
    unfold M7.finalTime at hs1
    rw [ite_eq_left h0] at hs1
    have : (0 : ℝ) < (n : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn1) _
    linarith
  have hη1 : η ≤ 1 := hη.trans (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  have hz : z = ⟨z.re, η⟩ := Complex.ext rfl hzim
  have hτh : (1 - s) * h ^ 2 ≤ 1 := by
    have h0 : 0 ≤ 1 - s + η := by linarith
    have e : h ^ 2 = (1 - s + η)⁻¹ := by
      change ((1 - s + η) ^ (-(1 / 2 : ℝ))) ^ 2 = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0, show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
    rw [e, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (by linarith) h0
  -- the orbital number is positive
  have hM : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    swap
    · exact h0
    obtain ⟨x⟩ := ‹Nonempty Λ›
    have hg : g x = siteTrace G x := by
      rcases hbr with h1 | ⟨h1, h2⟩
      · exact h1.2.1.2 x
      · have e : (z.re : ℂ) = z := Complex.ext rfl (by simp [h1])
        have := h2.2.1.2 x
        rwa [e] at this
    have : g x = 0 := by
      subst h0
      rw [hg]
      simp [siteTrace]
    have h3 := (him x).1
    rw [this, Complex.zero_im] at h3
    exact absurd h3 (not_le.2 (inv_pos.2 (pow_pos hR0 2)))
  -- `υ`
  have hhJle : heightLength (1 - timeOf J) η ≤ J := by
    have e : (J ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) = J := by
      rw [← Real.rpow_mul hJp.le, show (-2 : ℝ) * (-(1 / 2)) = 1 by norm_num, Real.rpow_one]
    unfold heightLength
    rw [htJ, sub_sub_cancel]
    exact le_trans (Real.rpow_le_rpow_of_nonpos hJm0 (by linarith) (by norm_num)) e.le
  have hhJ0 : 0 ≤ heightLength (1 - timeOf J) η := by
    unfold heightLength
    refine Real.rpow_nonneg ?_ _
    rw [htJ]
    linarith
  obtain ⟨hυ0, hυ1, hhd0⟩ := upsilon_le_one hν0 hν hCd hJ4 hhJ hhJ0 hhJle
  have hfour : M3.FourthPowerHyp υ h G :=
    fourthPower_of_tests htests rfl hR1 hhd0 hhp (fun x => (hPSD x).1) (fun x => (hPSD x).2.1)
  -- Lemma 7.2
  have hbrW : M4.IsStabilityBranch H S s ⟨z.re, η⟩ g := hz ▸ hbr
  have hWd := hW ν₀ hν0 hν16 J hLWJ ε₂ hε0 (hε.trans (min_le_left _ _)) n Λ hcube cf hcf hdeg M hM H hH s hs00 hsle
    z.re η hzre hη0 hη1 g hbrW
  rw [← hz] at hWd
  obtain ⟨hW1, hW2, hW3⟩ := hWd
  have hW1' := (hW1 R hR1 hblock him).2
  have hdata : M3.DataBounds S s η m n J (M3.lengthR J ν₀) ε₂ G g := ⟨hlog, hhJ, hblock, him, hplus, hpp⟩
  have hW2' := hW2 hdata
  have hW3' := hW3 υ hfour
  have hGmem : G ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := Or.inl rfl
  have hGHmem : Gᴴ ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := Or.inr rfl
  obtain ⟨hunit, hts2, htsrow⟩ := hW2' G hGmem
  have hSnn : ∀ x y, 0 ≤ S x y := fun x y =>
    QD.Lib.Walk.walkMatrix_nonneg (fun x j => le_trans hc0.le (hcf x j)) hdeg x y
  have hSsymm : ∀ x y, S x y = S y x := QD.Lib.Walk.walkMatrix_symm
  have hSrow : ∀ x, ∑ y, S x y = 1 := QD.Lib.Walk.walkMatrix_row_sum
  have hsum : ∑ b : Root Λ, rootMatrix S b = S := by
    refine QD.Lib.Direction.sum_rootMatrix cf S fun x y hxy => ?_
    change walkMatrix cf Λ x y = _
    unfold walkMatrix
    rw [ite_eq_right hxy]
  have hBulk : Bulk S G s R h υ := by
    refine ⟨hSnn, hSsymm, hSrow, hM, hMR', hR1, hh1, hυ0, hυ1, by linarith, hτh, (hW1' G hGmem).1,
      fun x => ((hW1' G hGmem).2.1 x).1, fun x => ((hW1' G hGmem).2.1 x).2, fun x => ?_, fun y => ?_, hplus⟩
    · exact (Real.sqrt_le_left (by have := hυ0.le; positivity)).1 (hW3'.1 x)
    · exact (Real.sqrt_le_left (by have := hυ0.le; positivity)).1 (hW3'.2 y)
  -- the jacobian
  have hjac : normInfInf (traceSolve S s G) ≤ CW * R ^ 10 := by
    refine Finset.sup'_le _ _ fun x _ => ?_
    have h1 : 0 ≤ ∑ x', ‖traceSolve S s G x' x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h2 : (∑ y', ‖traceSolve S s G x y'‖) + ∑ x', ‖traceSolve S s G x' x‖ ≤ CW * R ^ 10 := htsrow x x
    linarith
  -- the noise
  have hgap : matOpNorm (traceSolve S s G) + (1 - s) * matOpNorm (twoRes G Gᴴ) ≤ 6 := by
    have h1 : (1 - s) * matOpNorm (twoRes G Gᴴ) ≤ (1 - s) * (4 * h ^ 2) :=
      mul_le_mul_of_nonneg_left hplus (by linarith)
    linarith
  have hbrk := (hB cstar hc0 hc12 n Λ hn1 hcube cf hcf hdeg M hM s G hs00 hsle hunit hgap).1 (fun _ => 1)
    ⟨fun _ => one_pos, rfl⟩ 0 Finset.univ
  have hrank : ∀ u w : Λ × Fin M → ℂ, ∑ ι, ‖(Matrix.vecMulVec u w * modDirection S s G (direction S ι)).trace‖ ^ 2 ≤
      CB * (M : ℝ)⁻¹ * ∑ x : Λ, ∑ y : Λ, S x y * hsNorm (block (Matrix.vecMulVec u w) y x) ^ 2 := by
    intro u w
    have := hbrk.2.1 u w
    simp only [orbDisplaceNorm_zero 0 rfl, one_pow, inv_one, mul_one] at this
    exact this
  have hnoise := hBulk.noise_le hCB.le hrank
  -- the drift
  have hdrift : ‖M7.remainderDrift S s G Gᴴ‖ ≤ (2 * CD + 24 * k + k ^ 2) * R ^ 156 * υ * h ^ 4 := by
    have hD3 := hD2 ν₀ hν0 hν16 J hLDJ ε₂ hε0 (hε.trans (min_le_right _ _)) n Λ hcube cf hcf hdeg M hM z.re η hzre hη0
      hη1 (timeOf J) s hshalf hs0 hsle hseta H₀ H g₀ g hH₀ hH
    rw [← hz] at hD3
    have hD4 := hD3 hbr₀ hbr υ hυ0 hυ1 ⟨hlog, hhJ, hPSD⟩ hblock him hplus hpp 1 (fun _ => 1) 0
    have hdisp : M3.DisplacedHyp 2 R 1 υ h (fun _ => 1) 0 G := by
      refine ⟨⟨fun _ => one_pos, rfl⟩, fun h0 => absurd h0 (by norm_num), ?_, le_rfl, by linarith, ?_⟩
      · intro k' hk'
        have e : k' = 0 := by
          funext i
          have : k' i ≤ multiIndexAbs k' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          simp only [Pi.zero_apply]
          omega
        subst e
        have h0 : Finset.Iic (0 : Fin 3 → ℕ) = {0} := by
          ext x
          simp
        have h00 : (0 : Fin 3 → ℕ) - 0 = 0 := by
          funext i
          simp
        rw [h0, Finset.sum_singleton, h00, h0, Finset.sum_singleton, h00]
        simp [splitCoeff, multiIndexFact]
      · intro G' hG' k' hk'
        have e : k' = 0 := by
          funext i
          have : k' i ≤ multiIndexAbs k' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          simp only [Pi.zero_apply]
          omega
        rw [orbDisplaceNorm_zero k' e]
        have hR24 : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by norm_num)
        obtain ⟨hn', hP, -⟩ := hW1' G' hG'
        refine ⟨?_, fun x => ?_⟩
        · refine hn'.trans ?_
          have : R ^ 2 * h ^ 2 ≤ R ^ 4 * h ^ 2 := mul_le_mul_of_nonneg_right hR24 (sq_nonneg _)
          have : 0 ≤ R ^ 4 * h ^ 2 := by positivity
          linarith
        · have : R ^ 2 * h ≤ R ^ 4 * h := mul_le_mul_of_nonneg_right hR24 hhp.le
          have := (hP x).1
          have := (hP x).2
          linarith
    have hD5 := hD4 hdisp hfour
    have hU : ‖M3.upsilonOn S s G Finset.univ‖ ≤ CD * R ^ 150 * υ := (hD5 G hGmem).2.1
    have hU' : ‖M3.upsilonOn S s Gᴴ Finset.univ‖ ≤ CD * R ^ 150 * υ := (hD5 Gᴴ hGHmem).2.1
    obtain ⟨-, -, -, hSn, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ)
      (fun x j => le_trans hc0.le (hcf x j)) hdeg
    exact drift_bound hBulk hSn hsum hCW hk hts2 htsrow hCD.le hU hU'
  refine ⟨?_, hunit, hjac.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  swap
  · have : 0 ≤ 2 * CD + 24 * k + k ^ 2 := by positivity
    linarith
  set C := 520 * CB + (2 * CD + 24 * k + k ^ 2) + CW with hC
  change ‖_‖ + ‖_‖ + h ^ 2 * ‖_‖ ≤ _
  have hυ := hυ0.le
  have h8 : R ^ 8 ≤ R ^ 1000 := pow_le_pow_right₀ hR1 (by norm_num)
  have h156 : R ^ 156 ≤ R ^ 1000 := pow_le_pow_right₀ hR1 (by norm_num)
  have hX : 0 ≤ υ * h ^ 6 := by positivity
  have e1 : 260 * CB * R ^ 8 * υ * h ^ 6 ≤ 260 * CB * (R ^ 1000 * (υ * h ^ 6)) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8 hX) (show 0 ≤ 260 * CB by positivity)
    exact le_trans (le_of_eq (by ring)) this
  have hcoef : 0 ≤ 2 * CD + 24 * k + k ^ 2 := by positivity
  have e2 : h ^ 2 * ‖M7.remainderDrift S s G Gᴴ‖ ≤ (2 * CD + 24 * k + k ^ 2) * (R ^ 1000 * (υ * h ^ 6)) := by
    refine (mul_le_mul_of_nonneg_left hdrift (sq_nonneg _)).trans ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h156 hX) hcoef
    exact le_trans (le_of_eq (by ring)) this
  have hlast : 0 ≤ CW * (R ^ 1000 * (υ * h ^ 6)) := by
    have := hCW.le
    positivity
  refine (add_le_add (add_le_add (hnoise.1.trans e1) (hnoise.2.trans e1)) e2).trans ?_
  have e3 : C * R ^ 1000 * υ * h ^ 6 = 260 * CB * (R ^ 1000 * (υ * h ^ 6)) + 260 * CB * (R ^ 1000 * (υ * h ^ 6)) +
      (2 * CD + 24 * k + k ^ 2) * (R ^ 1000 * (υ * h ^ 6)) + CW * (R ^ 1000 * (υ * h ^ 6)) := by
    rw [hC]
    ring
  rw [e3]
  linarith

end QD.ContinuationCoefficients
