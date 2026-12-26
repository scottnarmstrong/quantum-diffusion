module

public import QD.Statements.M6.M6MaximumClaim
public import QD.Lib.M6Path
public import QD.Lib.PairIncrement
public import QD.Lib.ContinuationInverses
public import QD.Lib.Walk
public import QD.Lib.Approx
public import QD.Proofs.M6Relative.ContAlg
public import QD.Proofs.M6Relative.YBounds
public import QD.Proofs.M6Relative.MatrixTime

/-!
# Lemma 10.7, matrix part: one doubling interval (Steps 1–2 for `h₀⁻²𝒴`)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The inverses of (10.26) at a time `t` from the distance bound there (Step 1, proof of Lemma 10.7). -/
lemma cont_at {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {η ε t δ : ℝ} {m : ℂ} (hη : 0 ≤ η)
    (hm : ‖m‖ ^ 2 * (1 + η) ≤ 1) (hm0 : m ≠ 0) (ht : 0 ≤ t) (hpos : 0 < 1 - t + η) (hδ : 0 ≤ δ)
    (hδH : δ * (1 - t + η)⁻¹ ≤ 3 / 4) (hε : ε ≤ 1 / 8) {X : Matrix Λ Λ ℂ}
    (hX : (1 - t + η) * ‖X - walkKernel S t m (conj m)‖ ≤ ε) :
    IsUnit (1 - (δ : ℂ) • (X * cplx S)) ∧ ‖contFactorLeft S δ X‖ ≤ 8 ∧ ‖contFactorRight S δ X‖ ≤ 8 ∧
      ‖continuation S δ X‖ ≤ 9 * (1 - t + η)⁻¹ ∧ ‖X‖ ≤ 9 / 8 * (1 - t + η)⁻¹ := by
  have hm' : ‖conj m‖ ^ 2 * (1 + η) ≤ 1 := by rwa [Complex.norm_conj]
  have hK := QD.Lib.ContinuationInverses.norm_walkKernel_le hS ht hpos hη hm hm' hm0 ((map_ne_zero _).2 hm0)
  have hX' : ‖X - walkKernel S t m (conj m)‖ ≤ ε * (1 - t + η)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact hX
  obtain ⟨h1, h2, h3, h4⟩ := QD.Lib.ContinuationInverses.continuation_bounds hS hδ (inv_nonneg.2 hpos.le) hδH hK hX' hε
  refine ⟨h1, h2, h3, h4, ?_⟩
  have h5 := norm_add_le (X - walkKernel S t m (conj m)) (walkKernel S t m (conj m))
  rw [sub_add_cancel] at h5
  have h6 : ε * (1 - t + η)⁻¹ ≤ 1 / 8 * (1 - t + η)⁻¹ := mul_le_mul_of_nonneg_right hε (inv_nonneg.2 hpos.le)
  linarith

/-- The variance bound of the continued noise on the interval. -/
lemma var_arith {v K len q c : ℝ} {M : ℕ} (hM : 0 < M) (hv0 : 0 ≤ v)
    (hv : √v ≤ c * (K * len ^ 3 / M)) (hL : len ^ 2 ≤ 4 * q) :
    v ≤ 64 * c ^ 2 * K ^ 2 * q ^ 3 / (M : ℝ) ^ 2 := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1 : v ≤ (c * (K * len ^ 3 / M)) ^ 2 := by
    rw [← Real.sq_sqrt hv0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg v) hv 2
  have h2 : (len ^ 2) ^ 3 ≤ (4 * q) ^ 3 := pow_le_pow_left₀ (sq_nonneg len) hL 3
  refine h1.trans ?_
  have e : (c * (K * len ^ 3 / M)) ^ 2 = c ^ 2 * K ^ 2 * (len ^ 2) ^ 3 / (M : ℝ) ^ 2 := by ring
  rw [e, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ c ^ 2 * K ^ 2 by positivity)]

/-- The drift bound of the continued matrix on the interval. -/
lemma drift_arith {p v u K len q ℓ : ℝ} {M : ℕ} (hM : 0 < M) (hK : 0 ≤ K) (hv0 : 0 ≤ v)
    (hp : p ≤ K * len ^ 4 / (M : ℝ) ^ 2) (hv : √v ≤ K * len ^ 3 / M) (hL : len ^ 2 ≤ 4 * q) (hu0 : 0 ≤ u)
    (hu : u ≤ ℓ) (hℓq : ℓ * q = 1) :
    64 * (p + 8 * u * v) ≤ 64 * (16 * K + 512 * K ^ 2) * q ^ 2 / (M : ℝ) ^ 2 := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hv' : v ≤ 64 * 1 ^ 2 * K ^ 2 * q ^ 3 / (M : ℝ) ^ 2 := var_arith hM hv0 (by rwa [one_mul]) hL
  have hp' : p ≤ 16 * K * q ^ 2 / (M : ℝ) ^ 2 := by
    refine hp.trans ?_
    rw [div_le_div_iff_of_pos_right (by positivity)]
    have h2 : (len ^ 2) ^ 2 ≤ (4 * q) ^ 2 := pow_le_pow_left₀ (sq_nonneg len) hL 2
    have e : len ^ 4 = (len ^ 2) ^ 2 := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h2 hK]
  have huv : u * v ≤ ℓ * (64 * K ^ 2 * q ^ 3 / (M : ℝ) ^ 2) := by
    have h3 : v ≤ 64 * K ^ 2 * q ^ 3 / (M : ℝ) ^ 2 := hv'.trans (le_of_eq (by ring))
    exact mul_le_mul hu h3 hv0 (hu0.trans hu)
  have e : ℓ * (64 * K ^ 2 * q ^ 3 / (M : ℝ) ^ 2) = 64 * K ^ 2 * q ^ 2 / (M : ℝ) ^ 2 := by
    rw [show ℓ * (64 * K ^ 2 * q ^ 3 / (M : ℝ) ^ 2) = (ℓ * q) * (64 * K ^ 2 * q ^ 2 / (M : ℝ) ^ 2) by ring, hℓq, one_mul]
  rw [e] at huv
  have e2 : 64 * (16 * K + 512 * K ^ 2) * q ^ 2 / (M : ℝ) ^ 2 =
      64 * (16 * K * q ^ 2 / (M : ℝ) ^ 2 + 8 * (64 * K ^ 2 * q ^ 2 / (M : ℝ) ^ 2)) := by ring
  rw [e2]
  nlinarith

/-- The times of the interval `[s₀, s₁]`, `4(s₁ - s₀) ≤ 3(1 - s₀ + η)`, at a time `t` in it. -/
lemma time_at {s₀ s₁ t η : ℝ} (h0 : s₀ ≤ t) (h1 : t ≤ s₁) (hpos : 0 < 1 - s₁ + η)
    (hlen : 4 * (s₁ - s₀) ≤ 3 * (1 - s₀ + η)) :
    0 < 1 - t + η ∧ (s₁ - t) * (1 - t + η)⁻¹ ≤ 3 / 4 ∧ heightLength (1 - t) η ^ 2 ≤ 4 * (1 - s₀ + η)⁻¹ ∧
      s₁ - t ≤ 1 - s₀ + η ∧ (s₁ - t) * (1 - s₀ + η)⁻¹ ≤ 3 / 4 ∧ 0 ≤ heightLength (1 - t) η := by
  have hp : 0 < 1 - t + η := by linarith
  have hℓ : 0 < 1 - s₀ + η := by linarith
  refine ⟨hp, ?_, ?_, by linarith, ?_, Real.rpow_nonneg hp.le _⟩
  · rw [← div_eq_mul_inv, div_le_iff₀ hp]
    linarith
  · rw [QD.Lib.HeightLength.heightLength_sq hp]
    calc (1 - t + η)⁻¹ ≤ ((1 - s₀ + η) / 4)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = 4 * (1 - s₀ + η)⁻¹ := by rw [inv_div, div_eq_mul_inv]
  · rw [← div_eq_mul_inv, div_le_iff₀ hℓ]
    linarith

/-- The undone factor of the continuation. -/
lemma norm_one_sub_le {n : Type*} [Fintype n] [DecidableEq n] {δ : ℝ} (hδ : 0 ≤ δ) (A B : Matrix n n ℂ) :
    ‖1 - (δ : ℂ) • (A * B)‖ ≤ 1 + δ * (‖A‖ * ‖B‖) := by
  refine (norm_sub_le _ _).trans (add_le_add QD.Lib.Approx.norm_one_le ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ]
  exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) hδ

lemma sub_le_of_decomp {n : Type*} [Fintype n] [DecidableEq n] {A B N₁ N₀ D : Matrix n n ℂ}
    (h : A = B + (N₁ - N₀) + D) : ‖A - B‖ ≤ ‖N₁ - N₀‖ + ‖D‖ := by
  rw [h, add_assoc, add_sub_cancel_left]
  exact norm_add_le _ _

/-- The final arithmetic of one interval. -/
lemma final_arith {ℓ q ℓs F1 F2 Nn Dd K : ℝ} {M : ℕ} (hM : 1 ≤ M) (hK : 0 ≤ K) (hℓq : ℓ * q = 1)
    (hℓs : 0 ≤ ℓs) (hℓsℓ : ℓs ≤ ℓ) (hF1 : F1 ≤ 2) (hF2 : F2 ≤ 8) (hF20 : 0 ≤ F2) (hNn0 : 0 ≤ Nn)
    (hDd0 : 0 ≤ Dd) (hNn : Nn ≤ (M : ℝ) ^ (0.48 : ℝ) * (512 * K * q / M))
    (hDd : Dd ≤ 64 * (16 * K + 512 * K ^ 2) * q ^ 2 / (M : ℝ) ^ 2 * ℓ) {x : ℝ} (hx : x ≤ F1 * (Nn + Dd) * F2) :
    ℓs * x ≤ (24576 * K + 524288 * K ^ 2) * (M : ℝ) ^ (-0.52 : ℝ) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have e1 : (M : ℝ) ^ (0.48 : ℝ) / M = (M : ℝ) ^ (-0.52 : ℝ) := by
    rw [show (-0.52 : ℝ) = 0.48 - 1 by norm_num, Real.rpow_sub hMr, Real.rpow_one]
  have h2 : 1 / (M : ℝ) ^ 2 ≤ (M : ℝ) ^ (-0.52 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hM1 (show (-2 : ℝ) ≤ -0.52 by norm_num)
    rwa [Real.rpow_neg hMr.le, Real.rpow_two, inv_eq_one_div] at this
  have hP : 0 ≤ (M : ℝ) ^ (-0.52 : ℝ) := Real.rpow_nonneg hMr.le _
  have hND : Nn + Dd ≤ 512 * K * ((M : ℝ) ^ (0.48 : ℝ) / M) * q + 64 * (16 * K + 512 * K ^ 2) * (1 / (M : ℝ) ^ 2) * q ^ 2 * ℓ := by
    have e : (M : ℝ) ^ (0.48 : ℝ) * (512 * K * q / M) = 512 * K * ((M : ℝ) ^ (0.48 : ℝ) / M) * q := by ring
    have e' : 64 * (16 * K + 512 * K ^ 2) * q ^ 2 / (M : ℝ) ^ 2 * ℓ =
        64 * (16 * K + 512 * K ^ 2) * (1 / (M : ℝ) ^ 2) * q ^ 2 * ℓ := by ring
    linarith
  rw [e1] at hND
  have hND' : ℓ * (Nn + Dd) ≤ 512 * K * (M : ℝ) ^ (-0.52 : ℝ) + 64 * (16 * K + 512 * K ^ 2) * (1 / (M : ℝ) ^ 2) := by
    have hℓ0 : 0 ≤ ℓ := by
      by_contra h
      push Not at h
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left hND hℓ0
    have e : ℓ * (512 * K * (M : ℝ) ^ (-0.52 : ℝ) * q + 64 * (16 * K + 512 * K ^ 2) * (1 / (M : ℝ) ^ 2) * q ^ 2 * ℓ) =
        (ℓ * q) * (512 * K * (M : ℝ) ^ (-0.52 : ℝ)) + (ℓ * q) ^ 2 * (64 * (16 * K + 512 * K ^ 2) * (1 / (M : ℝ) ^ 2)) := by
      ring
    rw [e, hℓq] at h3
    linarith
  have h4 : x ≤ 16 * (Nn + Dd) := by
    have h5 : F1 * (Nn + Dd) * F2 ≤ 2 * (Nn + Dd) * 8 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hF1 (by positivity)) hF2 hF20 (by positivity)
    linarith
  have h6 : ℓs * x ≤ ℓ * (16 * (Nn + Dd)) := by
    rcases le_or_gt 0 x with hx0 | hx0
    · exact mul_le_mul hℓsℓ h4 hx0 (hℓs.trans hℓsℓ)
    · nlinarith
  have h7 : 64 * (16 * K + 512 * K ^ 2) * (1 / (M : ℝ) ^ 2) ≤ 64 * (16 * K + 512 * K ^ 2) * (M : ℝ) ^ (-0.52 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith

theorem matrix_run (hCont : QD.M2Continuation.Stmt) (hMax : QD.M6MaximumClaim.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar)
    (hcs' : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {n : ℕ} (hΛ : IsCubeOfSide Λ n) (cd : Cond)
    (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M) (z : ℂ) (hzre : z.re ∈ Set.Icc a b')
    (hη0 : 0 ≤ z.im) (hη1 : z.im ≤ 1) {m : ℂ} (hm : ‖m‖ ^ 2 * (1 + z.im) ≤ 1) (hm0 : m ≠ 0) {ε K : ℝ} (hε : ε ≤ 1 / 8)
    (hK : 0 < K) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (σ : Ω → ℝ≥0)
    (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0))) (gs : ℝ≥0 → Ω → Λ → ℂ) (s₀ s₁ : ℝ≥0) (hs : s₀ ≤ s₁)
    (hs₁ : (s₁ : ℝ) ≤ 1) (hpos : 0 < 1 - (s₁ : ℝ) + z.im) (hlen : 4 * ((s₁ : ℝ) - s₀) ≤ 3 * (1 - s₀ + z.im))
    (hgood : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s₁ → t ≤ σ ω →
      let S := walkMatrix cd Λ
      let G := shiftedResolvent (hermitianBM S W t ω) S t z (gs t ω)
      (if 0 < z.im then IsUpperSolution (hermitianBM S W t ω) S t z (gs t ω)
        else IsPositiveBranch (hermitianBM S W t ω) S t z.re (gs t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S)) ∧
      (1 - t + z.im) * ‖twoRes G Gᴴ - walkKernel S t m (conj m)‖ ≤ ε ∧
      √(familyVariance fun ι : CubeDirection Λ M => pairNoise S t G Gᴴ ι) ≤ K * heightLength (1 - t) z.im ^ 3 / M ∧
      ‖∑ r : Root Λ, pairRootDrift S t G Gᴴ r‖ ≤ K * heightLength (1 - t) z.im ^ 4 / (M : ℝ) ^ 2) :
    ∃ E : Set Ω, P E ≤ ENNReal.ofReal ((Fintype.card Λ + Fintype.card Λ : ℝ) *
        Real.exp (-(((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2)) ∧
      ∀ᵐ ω ∂P, ω ∉ E → ∀ s : ℝ≥0, s₀ ≤ s → s ≤ s₁ → s ≤ σ ω →
        let S := walkMatrix cd Λ
        let X : ℝ≥0 → Matrix Λ Λ ℂ := fun t => twoRes (shiftedResolvent (hermitianBM S W t ω) S t z (gs t ω))
          (shiftedResolvent (hermitianBM S W t ω) S t z (gs t ω))ᴴ
        (1 - s + z.im) * ‖X s - continuation S (s - s₀) (X s₀)‖ ≤
          (24576 * K + 524288 * K ^ 2) * (M : ℝ) ^ (-0.52 : ℝ) := by
  classical
  obtain ⟨-, -, -, hS, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := cd) (Λ := Λ) (fun x j => hcs.le.trans (hcd x j)) hdeg
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hs' : (s₀ : ℝ) ≤ s₁ := hs
  set ℓ₀ : ℝ := 1 - s₀ + z.im with hℓ₀
  have hℓ0 : 0 < ℓ₀ := by linarith
  set q : ℝ := ℓ₀⁻¹ with hq
  have hq0 : 0 < q := inv_pos.2 hℓ0
  have hℓq : ℓ₀ * q = 1 := mul_inv_cancel₀ hℓ0.ne'
  have hG2 : ∀ (t : ℝ≥0) (ω : Ω), shiftedResolvent (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t (conj z)
      (fun x => conj (gs t ω x)) =
      (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z (gs t ω))ᴴ := fun t ω => by
    have h := QD.Lib.PairIncrement.sideRes_eq (isHermitian_input (walkMatrix cd Λ) (coords W t ω)) (walkMatrix cd Λ) t
      true z (gs t ω)
    simp only [QD.Lib.PairIncrement.sideRes, ↓reduceIte] at h
    exact h
  have hHm : Measurable[ℱ s₀] ((fun t ω => hermitianBM (walkMatrix cd Λ) W t ω) s₀) :=
    (continuous_input (walkMatrix cd Λ)).measurable.comp
      (@Measurable.of_eval _ _ _ (ℱ s₀) _ _ fun ι => hW.2.2.2.1 ι.toLattice s₀)
  have hinterval : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s₁ →
      (fun t ω => hermitianBM (walkMatrix cd Λ) W t ω) t ω = (fun t ω => hermitianBM (walkMatrix cd Λ) W t ω) s₀ ω +
      ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice s₀ ω : ℝ) : ℂ) • direction (walkMatrix cd Λ) ι +
        Matrix.of (timeIntegral (fun _ => Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) s₀ t) := by
    refine ae_of_all _ fun ω t _ _ => ?_
    have e0 : timeIntegral (fun _ => Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) s₀ t = 0 :=
      intervalIntegral.integral_zero
    have e : Matrix.of (timeIntegral (fun _ => Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) s₀ t) =
        (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
      rw [e0]
      rfl
    rw [e, add_zero]
    exact input_sub (walkMatrix cd Λ) _ _
  have hbr2 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (s₀ ≤ t ∧ t ≤ s₁ ∧ (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0)) →
      ∀ zg ∈ [(z, gs), (z, gs)],
      (if 0 < zg.1.im then IsUpperSolution (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t zg.1 (zg.2 t ω)
        else IsPositiveBranch (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t zg.1.re (zg.2 t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes
        (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t zg.1 (zg.2 t ω))
        (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t zg.1 (zg.2 t ω)) *
          cplx (walkMatrix cd Λ))) := by
    filter_upwards [hgood] with ω hω t ht zg hzg
    have e : zg = (z, gs) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hzg
      exact hzg
    rw [e]
    obtain ⟨h1, h2, -⟩ := hω t ht.1 ht.2.1 (WithTop.coe_le_coe.1 ht.2.2)
    exact ⟨h1, h2⟩
  obtain ⟨H₀, g₁₀, g₂₀, -, -, -, hag, -, hcontd⟩ := hCont cstar hcs hcs' a b' ha hab hb' n Λ hΛ cd hcd hdeg M hM z z
    false true hzre hzre hη0 hη1 rfl Ω mΩ P ℱ W hW s₀ s₁ (fun ω => (σ ω : WithTop ℝ≥0)) hs hs₁ hσ
    (fun t ω => hermitianBM (walkMatrix cd Λ) W t ω) (fun _ _ => 0) gs gs
    hHm (ae_of_all _ fun ω => isHermitian_input (walkMatrix cd Λ) _) (isStronglyProgressive_const _ _)
    (fun _ _ => Matrix.isHermitian_zero) (ae_of_all _ fun _ _ => intervalIntegrable_const) hinterval hbr2
  -- the continuation inverses on the live times
  have hcont : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s₁ → t ≤ σ ω → ∀ δ : ℝ, 0 ≤ δ → δ ≤ s₁ - t →
      let G := shiftedResolvent (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z (gs t ω)
      IsUnit (1 - (δ : ℂ) • (twoRes G Gᴴ * cplx (walkMatrix cd Λ))) ∧
        ‖contFactorLeft (walkMatrix cd Λ) δ (twoRes G Gᴴ)‖ ≤ 8 ∧
        ‖contFactorRight (walkMatrix cd Λ) δ (twoRes G Gᴴ)‖ ≤ 8 ∧
        ‖continuation (walkMatrix cd Λ) δ (twoRes G Gᴴ)‖ ≤ 9 * (1 - t + z.im)⁻¹ ∧
        ‖twoRes G Gᴴ‖ ≤ 9 / 8 * (1 - t + z.im)⁻¹ := by
    filter_upwards [hgood] with ω hω t h0 h1 h2 δ hδ hδ'
    obtain ⟨-, -, hd, -, -⟩ := hω t h0 h1 h2
    obtain ⟨hp, hδH, -⟩ := time_at (NNReal.coe_le_coe.2 h0) (NNReal.coe_le_coe.2 h1) hpos hlen
    have hδH' : δ * (1 - t + z.im)⁻¹ ≤ 3 / 4 :=
      (mul_le_mul_of_nonneg_right hδ' (inv_nonneg.2 hp.le)).trans hδH
    exact cont_at hS hη0 hm hm0 t.2 hp hδ hδH' hε hd
  obtain ⟨NY, hNY, hdecY⟩ := hcontd s₁ le_rfl hs₁ (by
    filter_upwards [hcont] with ω hω t ht
    simp only [↓reduceIte, Bool.false_eq_true, hG2]
    exact (hω t ht.1 ht.2.1 (WithTop.coe_le_coe.1 ht.2.2) _ (sub_nonneg.2 (NNReal.coe_le_coe.2 ht.2.1)) le_rfl).1)
  simp only [↓reduceIte, Bool.false_eq_true, hG2, inputDrift_zero_right, Matrix.mul_zero, Matrix.zero_mul,
    add_zero] at hdecY
  have hM0 : 0 < M := by omega
  have hS' : ‖cplx (walkMatrix cd Λ)‖ ≤ 1 := hS
  -- the variance of the continued noise and the maximal bound
  set aC : ℝ := 64 * 64 ^ 2 * K ^ 2 * q ^ 3 / (M : ℝ) ^ 2 with haC
  have haC0 : 0 < aC := by positivity
  have hWc : IsBrownianFamily P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) :=
    QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective
  have htI : timeIntegral (fun _ : ℝ≥0 => aC) s₀ s₁ = ((s₁ : ℝ) - s₀) * aC := by
    rw [timeIntegral, intervalIntegral.integral_const, smul_eq_mul]
  set u : ℝ := (M : ℝ) ^ (0.48 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hMr _
  set Ev : Set Ω := {ω | s₀ < s₁ ∧ ENNReal.ofReal (u * √(timeIntegral (fun _ : ℝ≥0 => aC) s₀ s₁)) ≤
      ⨆ s ∈ Set.Icc s₀ s₁, ‖NY s ω - NY s₀ ω‖ₑ} with hEv
  refine ⟨Ev, ?_, ?_⟩
  · by_cases hlt : s₀ < s₁
    swap
    · have e : Ev = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hlt hω.1
      rw [e, measure_empty]
      exact zero_le
    have hpI : 0 < timeIntegral (fun _ : ℝ≥0 => aC) s₀ s₁ := by
      rw [htI]
      exact mul_pos (sub_pos.2 (NNReal.coe_lt_coe.2 hlt)) haC0
    refine le_trans (measure_mono fun ω hω => hω.2) (hMax Ω mΩ P ℱ (CubeDirection Λ M) (fun ι => W ι.toLattice) hWc
      (↥Λ) (↥Λ) _ NY hNY s₀ s₁ (fun _ => aC) hs intervalIntegrable_const hpI ?_ u hu0)
    filter_upwards [hgood, hcont, hag] with ω hω hcω hagω s h0 h1
    by_cases hl : s ≤ σ ω
    · have hlive : s₀ ≤ s ∧ s ≤ s₁ ∧ (s : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) := ⟨h0, h1, WithTop.coe_le_coe.2 hl⟩
      obtain ⟨e1, e2, e3⟩ := hagω s hlive
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, h0, h1, hl, WithTop.coe_le_coe, and_self, ↓reduceIte, e1, e2, e3,
        Bool.false_eq_true, hG2]
      obtain ⟨-, -, -, hvN, -⟩ := hω s h0 h1 hl
      obtain ⟨-, hR, hR', -⟩ := hcω s h0 h1 hl _ (sub_nonneg.2 (NNReal.coe_le_coe.2 h1)) le_rfl
      obtain ⟨-, -, hL, -⟩ := time_at (NNReal.coe_le_coe.2 h0) (NNReal.coe_le_coe.2 h1) hpos hlen
      exact var_arith (c := 64) hM0 (QD.Lib.FamilyVariance.familyVariance_nonneg _)
        ((sqrt_familyVariance_cont_le _ _ _ hR hR').trans (mul_le_mul_of_nonneg_left hvN (by norm_num))) hL
    · have hnl : ¬ (s₀ ≤ s ∧ s ≤ s₁ ∧ (s : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0)) := fun h =>
        hl (WithTop.coe_le_coe.1 h.2.2)
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hnl, ↓reduceIte]
      have e : familyVariance (fun _ : CubeDirection Λ M => (0 : Matrix Λ Λ ℂ)) = 0 := by
        simp [familyVariance, matOpNorm]
      rw [e]
      exact haC0.le
  · filter_upwards [hgood, hcont, hdecY] with ω hω hcω hdω hnot s h0 h1 hsσ
    intro S' X'
    change (1 - (s : ℝ) + z.im) * ‖twoRes (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W s ω) (walkMatrix cd Λ) s z
        (gs s ω)) (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W s ω) (walkMatrix cd Λ) s z (gs s ω))ᴴ -
      continuation (walkMatrix cd Λ) ((s : ℝ) - s₀) (twoRes (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W s₀ ω)
        (walkMatrix cd Λ) s₀ z (gs s₀ ω)) (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W s₀ ω) (walkMatrix cd Λ) s₀ z
          (gs s₀ ω))ᴴ)‖ ≤ (24576 * K + 524288 * K ^ 2) * (M : ℝ) ^ (-0.52 : ℝ)
    have hP : 0 ≤ (24576 * K + 524288 * K ^ 2) * (M : ℝ) ^ (-0.52 : ℝ) := by positivity
    rcases eq_or_lt_of_le h0 with heq | hlt
    · subst heq
      simp only [sub_self, continuation, Complex.ofReal_zero, zero_smul, sub_zero, inv_one, one_mul, norm_zero,
        mul_zero]
      exact hP
    have hs0' : (s₀ : ℝ) ≤ s := h0
    have hs1' : (s : ℝ) ≤ s₁ := h1
    have hs01 : s₀ < s₁ := lt_of_lt_of_le hlt h1
    have hσ0 : s₀ ≤ σ ω := h0.trans hsσ
    obtain ⟨hps, -, -, -, hδs, -⟩ := time_at hs0' hs1' hpos hlen
    obtain ⟨-, -, -, hl0, hδ0, -⟩ := time_at le_rfl hs' hpos hlen
    set Xs := twoRes (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W s ω) (walkMatrix cd Λ) s z (gs s ω))
      (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W s ω) (walkMatrix cd Λ) s z (gs s ω))ᴴ with hXs
    set Xa := twoRes (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W s₀ ω) (walkMatrix cd Λ) s₀ z (gs s₀ ω))
      (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W s₀ ω) (walkMatrix cd Λ) s₀ z (gs s₀ ω))ᴴ with hXa
    obtain ⟨hA, -, -, -, hXsn⟩ := hcω s h0 h1 hsσ ((s₁ : ℝ) - s) (sub_nonneg.2 hs1') le_rfl
    obtain ⟨ha', -, -, hYn, -⟩ := hcω s₀ le_rfl hs hσ0 ((s : ℝ) - s₀) (sub_nonneg.2 hs0') (by linarith)
    obtain ⟨hb', -⟩ := hcω s₀ le_rfl hs hσ0 ((s₁ : ℝ) - s₀) (by linarith) le_rfl
    have e : ((s₁ : ℝ) - s) + (s - s₀) = s₁ - s₀ := by ring
    have key := norm_sub_continuation_le (walkMatrix cd Λ) ((s₁ : ℝ) - s) ((s : ℝ) - s₀) Xs Xa hA ha'
      (by rw [e]; exact hb')
    rw [e] at key
    obtain ⟨hint, hY⟩ := hdω s ⟨h0, h1, WithTop.coe_le_coe.2 hsσ⟩
    -- the noise
    have hI : timeIntegral (fun _ : ℝ≥0 => aC) s₀ s₁ ≤ (512 * K * q / M) ^ 2 := by
      have e2 : ℓ₀ * aC = (512 * K * q / M) ^ 2 := by
        rw [haC, show ℓ₀ * (64 * 64 ^ 2 * K ^ 2 * q ^ 3 / (M : ℝ) ^ 2) =
          (ℓ₀ * q) * (64 * 64 ^ 2 * K ^ 2 * q ^ 2 / (M : ℝ) ^ 2) by ring, hℓq]
        ring
      rw [htI, ← e2]
      exact mul_le_mul_of_nonneg_right hl0 haC0.le
    have hsq : √(timeIntegral (fun _ : ℝ≥0 => aC) s₀ s₁) ≤ 512 * K * q / M := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 512 * K * q / M)]
      exact Real.sqrt_le_sqrt hI
    have hN : ‖NY s ω - NY s₀ ω‖ ≤ u * (512 * K * q / M) := by
      have hc : ¬ ENNReal.ofReal (u * √(timeIntegral (fun _ : ℝ≥0 => aC) s₀ s₁)) ≤
          ⨆ v ∈ Set.Icc s₀ s₁, ‖NY v ω - NY s₀ ω‖ₑ := fun hc => hnot ⟨hs01, hc⟩
      have h2 : ‖NY s ω - NY s₀ ω‖ₑ < ENNReal.ofReal (u * √(timeIntegral (fun _ : ℝ≥0 => aC) s₀ s₁)) :=
        lt_of_le_of_lt (le_iSup₂ (f := fun v (_ : v ∈ Set.Icc s₀ s₁) => ‖NY v ω - NY s₀ ω‖ₑ) s ⟨h0, h1⟩)
          (not_le.1 hc)
      rw [← ofReal_norm] at h2
      have h3 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).1 h2
      exact h3.le.trans (mul_le_mul_of_nonneg_left hsq hu0.le)
    -- the drift
    have hsum : ‖continuation (walkMatrix cd Λ) ((s₁ : ℝ) - s) Xs - continuation (walkMatrix cd Λ) ((s₁ : ℝ) - s₀) Xa‖ ≤
        ‖NY s ω - NY s₀ ω‖ + 64 * (16 * K + 512 * K ^ 2) * q ^ 2 / (M : ℝ) ^ 2 * ((s : ℝ) - s₀) := by
      refine (sub_le_of_decomp hY).trans (add_le_add le_rfl ?_)
      refine norm_of_integral_le hs0' hint fun r hr => ?_
      have hr0 : 0 ≤ r := s₀.coe_nonneg.trans hr.1.le
      set t' : ℝ≥0 := r.toNNReal with ht'
      have htr : (t' : ℝ) = r := Real.coe_toNNReal r hr0
      have ht0 : s₀ ≤ t' := by
        rw [← NNReal.coe_le_coe, htr]
        exact hr.1.le
      have ht1 : t' ≤ s := Real.toNNReal_le_iff_le_coe.2 hr.2
      obtain ⟨-, -, -, hvN, hΨ⟩ := hω t' ht0 (ht1.trans h1) (ht1.trans hsσ)
      obtain ⟨-, hR, hR', -⟩ := hcω t' ht0 (ht1.trans h1) (ht1.trans hsσ) _
        (sub_nonneg.2 (NNReal.coe_le_coe.2 (ht1.trans h1))) le_rfl
      obtain ⟨-, -, hL, hu', -⟩ := time_at (NNReal.coe_le_coe.2 ht0) (NNReal.coe_le_coe.2 (ht1.trans h1)) hpos hlen
      simp only [Equiv.apply_symm_apply]
      refine (norm_cont_drift_le CubeDirection.root _ _ (cplx (walkMatrix cd Λ)) _ _ ((s₁ : ℝ) - t')
        (sub_nonneg.2 (NNReal.coe_le_coe.2 (ht1.trans h1))) hS' hR hR').trans ?_
      exact drift_arith hM0 hK.le (QD.Lib.FamilyVariance.familyVariance_nonneg _) hΨ hvN hL
        (sub_nonneg.2 (NNReal.coe_le_coe.2 (ht1.trans h1))) hu' hℓq
    -- the undone factors
    have hF1 : ‖1 - (((s₁ : ℝ) - s : ℝ) : ℂ) • (Xs * cplx (walkMatrix cd Λ))‖ ≤ 2 := by
      have h1' := norm_one_sub_le (sub_nonneg.2 hs1') Xs (cplx (walkMatrix cd Λ))
      have h2 : ‖Xs‖ * ‖cplx (walkMatrix cd Λ)‖ ≤ 9 / 8 * (1 - s + z.im)⁻¹ :=
        (mul_le_of_le_one_right (norm_nonneg _) hS').trans hXsn
      have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hs1')
      have h4 : ((s₁ : ℝ) - s) * (9 / 8 * (1 - s + z.im)⁻¹) = 9 / 8 * (((s₁ : ℝ) - s) * (1 - s + z.im)⁻¹) := by ring
      obtain ⟨-, hδ1, -⟩ := time_at hs0' hs1' hpos hlen
      linarith
    have hF2 : ‖1 - (((s₁ : ℝ) - s : ℝ) : ℂ) • (cplx (walkMatrix cd Λ) * continuation (walkMatrix cd Λ) ((s : ℝ) - s₀) Xa)‖
        ≤ 8 := by
      have h1' := norm_one_sub_le (sub_nonneg.2 hs1') (cplx (walkMatrix cd Λ))
        (continuation (walkMatrix cd Λ) ((s : ℝ) - s₀) Xa)
      have h2 : ‖cplx (walkMatrix cd Λ)‖ * ‖continuation (walkMatrix cd Λ) ((s : ℝ) - s₀) Xa‖ ≤ 9 * (1 - s₀ + z.im)⁻¹ :=
        (mul_le_of_le_one_left (norm_nonneg _) hS').trans hYn
      have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hs1')
      have h4 : ((s₁ : ℝ) - s) * (9 * (1 - s₀ + z.im)⁻¹) = 9 * (((s₁ : ℝ) - s) * (1 - s₀ + z.im)⁻¹) := by ring
      linarith
    have hd0 : 0 ≤ 64 * (16 * K + 512 * K ^ 2) * q ^ 2 / (M : ℝ) ^ 2 := by positivity
    refine final_arith hM hK.le hℓq hps.le (by linarith) hF1 hF2 (norm_nonneg _) (norm_nonneg _)
      (mul_nonneg hd0 (sub_nonneg.2 hs0')) hN (mul_le_mul_of_nonneg_left (by linarith) hd0) ?_
    exact key.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsum (norm_nonneg _)) le_rfl (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (by positivity)))

end QD.M6Relative
