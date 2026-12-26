module

public import QD.Proofs.M3Drift.Core
public import QD.Lib.OrbDisplace
public import QD.Lib.OrbitalNorms

/-!
# The bounds of (7.17) for one orientation (proof of Lemma 7.5)
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M3Drift

open QD.Lib.OrbDisplace

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Displacement of matrices -/

lemma orbDisplaceNorm_smul (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (c : ℂ) (X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    orbDisplaceNorm γ k (c • X) = c • orbDisplaceNorm γ k X := by
  ext p q
  simp only [Matrix.smul_apply, Lib.orbDisplaceNorm_apply, smul_eq_mul]
  ring

/-- Displacement and adjunction commute up to the sign `(-1)^{|k|}`. -/
lemma norm_orbDisplaceNorm_conjTranspose (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ‖orbDisplaceNorm γ k Zᴴ‖ = ‖orbDisplaceNorm γ k Z‖ := by
  have hm : ∀ d e : Fin 3 → ℤ, displacementMonomial k (d - e) =
      (-1) ^ (∑ i, k i) * displacementMonomial k (e - d) := by
    intro d e
    unfold displacementMonomial
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_pow]
    simp
  have e : orbDisplaceNorm γ k Zᴴ = ((-1 : ℂ) ^ (∑ i, k i)) • (orbDisplaceNorm γ k Z)ᴴ := by
    ext p q
    simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, Lib.orbDisplaceNorm_apply, smul_eq_mul, star_mul',
      star_inv₀, Complex.star_def, Complex.conj_ofReal, map_intCast]
    rw [hm p.1.1 q.1.1]
    push_cast
    ring
  rw [e, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Matrix.l2_opNorm_conjTranspose]

lemma norm_orbDisplaceNorm_orbDiag_le {γ : ℕ → ℝ} (hγ : γ 0 = 1) (k : Fin 3 → ℕ) (f : Λ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ x, ‖f x‖ ≤ B) :
    ‖orbDisplaceNorm γ k (orbDiag f : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)‖ ≤ B := by
  set c : ℂ := ((γ (multiIndexAbs k))⁻¹ : ℂ) * (displacementMonomial k 0 : ℂ) with hc
  have e : orbDisplaceNorm γ k (orbDiag f : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =
      Matrix.diagonal fun p => c * f p.1 := by
    ext p q
    rw [Lib.orbDisplaceNorm_apply, orbDiag]
    rcases eq_or_ne p q with rfl | h
    · simp only [Matrix.diagonal_apply_eq, sub_self, hc]
      ring
    · simp [h]
  have hc1 : ‖c‖ ≤ 1 := by
    by_cases hk : k = 0
    · have h0 : multiIndexAbs k = 0 := by simp [hk, multiIndexAbs]
      rw [hc, h0, hγ]
      simp [hk, displacementMonomial]
    · have h0 : displacementMonomial k 0 = 0 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
        exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
      simp [hc, h0]
  rw [e, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hB).2 fun p => ?_
  rw [norm_mul]
  exact (mul_le_mul hc1 (hf _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The product rule bounds `A U A` between two multipliers. -/
lemma norm_displace_triple_le {γ : ℕ → ℝ} {Cq a b u : ℝ} {qmax : ℕ} (hγ : IsDenominatorSeq γ)
    (hs : QD.M3.SplitSumBound γ Cq qmax) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (A U X Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (k : Fin 3 → ℕ) (hk : multiIndexAbs k ≤ qmax)
    (hX : ∀ j : Fin 3 → ℕ, multiIndexAbs j ≤ qmax → ‖X * orbDisplaceNorm γ j A‖ ≤ a)
    (hY : ∀ j : Fin 3 → ℕ, multiIndexAbs j ≤ qmax → ‖orbDisplaceNorm γ j A * Y‖ ≤ b)
    (hU : ∀ j : Fin 3 → ℕ, multiIndexAbs j ≤ qmax → ‖orbDisplaceNorm γ j U‖ ≤ u) :
    ‖X * orbDisplaceNorm γ k (A * U * A) * Y‖ ≤ Cq * (a * u * b) := by
  rw [Lib.orbDisplaceNorm_mul_mul hγ.1]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs k hk) (mul_nonneg (mul_nonneg ha hu) hb))
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j₁ h₁ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j₂ _ => ?_)
  have h1 : multiIndexAbs j₁ ≤ qmax := (multiIndexAbs_mono (Finset.mem_Iic.1 h₁)).trans hk
  have h2 : multiIndexAbs j₂ ≤ qmax := by
    rename_i h₂
    exact (multiIndexAbs_mono ((Finset.mem_Iic.1 h₂).trans tsub_le_self)).trans hk
  have h3 : multiIndexAbs (k - j₁ - j₂) ≤ qmax := (multiIndexAbs_mono (tsub_le_self.trans tsub_le_self)).trans hk
  have h0 := Lib.splitCoeff_nonneg hγ.1 j₁ j₂ (k - j₁ - j₂)
  rw [Matrix.mul_smul, Matrix.smul_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg h0]
  refine mul_le_mul_of_nonneg_left ?_ h0
  have e : X * (orbDisplaceNorm γ j₁ A * orbDisplaceNorm γ j₂ U * orbDisplaceNorm γ (k - j₁ - j₂) A) * Y =
      (X * orbDisplaceNorm γ j₁ A) * orbDisplaceNorm γ j₂ U * (orbDisplaceNorm γ (k - j₁ - j₂) A * Y) := by
    simp only [Matrix.mul_assoc]
  rw [e]
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ?_ (hY _ h3) (norm_nonneg _) (mul_nonneg ha hu))
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hX _ h1) (hU _ h2) (norm_nonneg _) ha)

/-! ### The bounds for one orientation -/

/-- The bounds of Lemma 7.2 and Lemma 7.3 for one orientation `A` of the resolvent. -/
structure Data (S : Matrix Λ Λ ℝ) (s : ℝ) (𝒮 : Finset (Root Λ)) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (υ h R Cw Ct : ℝ) : Prop where
  norm : ‖A‖ ≤ R ^ 2 * h ^ 2
  left : ∀ x, ‖siteProj M x * A‖ ≤ R ^ 2 * h
  right : ∀ x, ‖A * siteProj M x‖ ≤ R ^ 2 * h
  row : ∀ x, √(∑ y, ‖block A x y‖ ^ 4) ≤ M * υ * h
  col : ∀ y, √(∑ x, ‖block A x y‖ ^ 4) ≤ M * υ * h
  solve : ∀ f : Λ → ℂ, ∑ y, ‖((cplx S * traceSolve S s A) *ᵥ f) y‖ ^ 2 ≤ 4 * ∑ y, ‖f y‖ ^ 2
  rows : ∀ x, ∑ y, ‖traceSolve S s A x y‖ ≤ Cw * R ^ 10
  trace : ∀ x, ∑ ι ∈ rootDirs M 𝒮, ‖(cplx S *ᵥ traceCoeff S s A (direction S ι)) x‖ ^ 2 ≤ (Ct * R ^ 30 * υ * h) ^ 2

/-- The constant of the bound for `Υ⁰`. -/
@[expose] noncomputable def constZero (Cq Ct : ℝ) : ℝ :=
  4 * Real.exp Cq * Cq ^ 2 + Ct ^ 2 * Cq

variable {S : Matrix Λ Λ ℝ} {𝒮 : Finset (Root Λ)} {s υ h R Cw Ct : ℝ} {A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- Steps 1–3: the bound for `Υ⁰` at the retained orders. -/
lemma norm_displace_upsilonZero_le (hS : IsWalk S) (hM : 0 < M) (hD : Data S s 𝒮 A υ h R Cw Ct) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hυ : 0 ≤ υ) (hh : 1 ≤ h) (hτh : (1 - s) * h ^ 2 ≤ 1) (hR : 1 ≤ R) {Cq f : ℝ} {γ : ℕ → ℝ}
    {qmax : ℕ} (hCq : 0 ≤ Cq) (hH : QD.M3.DisplacedHyp Cq R f υ h γ qmax A) (k : Fin 3 → ℕ)
    (hk : multiIndexAbs k ≤ qmax) :
    ‖orbDisplaceNorm γ k (QD.M3.upsilonZeroOn S s A 𝒮)‖ ≤ constZero Cq Ct * R ^ 64 * υ := by
  obtain ⟨hγ, hγ1, hsplit, hf, hυf, hA⟩ := hH
  have hτ0 : (0 : ℝ) ≤ 1 - s := by linarith
  have hτ1 : 1 - s ≤ 1 := by linarith
  have hh0 : 0 ≤ h := zero_le_one.trans hh
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hf0 : 0 ≤ f := zero_le_one.trans hf
  set d : CubeDirection Λ M → Λ → ℂ := fun ι => cplx S *ᵥ traceCoeff S s A (direction S ι) with hd
  set T : Matrix Λ Λ ℂ := cplx S * traceSolve S s A with hT
  have hdT : ∀ ι y, d ι y = -∑ y', T y y' * siteTrace (A * direction S ι * A) y' := by
    intro ι y
    simp only [hd, traceCoeff, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← hT, Pi.neg_apply]
    rfl
  have hVh : ∀ ι : CubeDirection Λ M, (direction S ι)ᴴ = direction S ι := fun ι =>
    (QD.Lib.Direction.isHermitian_direction S ι).eq
  set T1 := mixedSum S 𝒮 A d with hT1
  set T1' := mixedSum S 𝒮 Aᴴ (fun ι => star (d ι)) with hT1'
  set T3 := ∑ ι ∈ rootDirs M 𝒮,
    (orbDiag (d ι) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) * A * orbDiag (d ι) with hT3
  have expand : QD.M3.upsilonZeroOn S s A 𝒮 =
      -(((1 - s : ℝ) : ℂ) • (T1 + T1'ᴴ)) + (((1 - s : ℝ) : ℂ) ^ 2) • T3 := by
    have h1 : T1'ᴴ = ∑ ι ∈ rootDirs M 𝒮, orbDiag (d ι) * A * direction S ι := by
      rw [hT1', mixedSum, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun ι _ => ?_
      have h2 : (orbDiag (star (d ι)) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)ᴴ = orbDiag (d ι) := by
        rw [orbDiag, orbDiag, Matrix.diagonal_conjTranspose]
        exact congrArg Matrix.diagonal (funext fun p => star_star (d ι p.1))
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h2, hVh,
        Matrix.mul_assoc]
    rw [h1, hT1, hT3, mixedSum, QD.M3.upsilonZeroOn]
    unfold upsilonZero
    rw [sum_rootDirs, ← Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ι _ => ?_
    simp only [modDirection, hd]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    module
  have hKC : 0 ≤ 2 * Real.exp Cq * Cq * (Cq * R ^ 4 * h) * υ * h := by positivity
  have hB : 0 ≤ Cq * R ^ 4 * h := by positivity
  have hsite : ∀ G' ∈ ({A, Aᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ j : Fin 3 → ℕ, multiIndexAbs j ≤ qmax →
      ∀ y, ‖orbDisplaceNorm γ j G' * siteProj M y‖ ≤ Cq * R ^ 4 * h := by
    intro G' hG' j hj y
    exact le_trans (le_add_of_nonneg_left (norm_nonneg _)) ((hA G' hG' j hj).2 y)
  have hblock : ∀ x y, ‖block Aᴴ x y‖ = ‖block A y x‖ := by
    intro x y
    rw [show block Aᴴ x y = (block A y x)ᴴ from rfl, Matrix.l2_opNorm_conjTranspose]
  have b1 : ‖orbDisplaceNorm γ k T1‖ ≤ 2 * Real.exp Cq * Cq * (Cq * R ^ 4 * h) * υ * h :=
    norm_displace_mixedSum_le hS hM T A d hdT hD.solve υ h hυ hh hD.row hD.col γ Cq _ qmax hCq hB hγ hγ1 hsplit
      (hsite A (Set.mem_insert _ _)) k hk
  have b2 : ‖orbDisplaceNorm γ k T1'ᴴ‖ ≤ 2 * Real.exp Cq * Cq * (Cq * R ^ 4 * h) * υ * h := by
    rw [norm_orbDisplaceNorm_conjTranspose]
    refine norm_displace_mixedSum_le hS hM (T.map star) Aᴴ _ ?_ ?_ υ h hυ hh ?_ ?_ γ Cq _ qmax hCq hB hγ hγ1
      hsplit (hsite Aᴴ (Set.mem_insert_of_mem _ rfl)) k hk
    · intro ι y
      have h2 : ∀ y', siteTrace (Aᴴ * direction S ι * Aᴴ) y' = star (siteTrace (A * direction S ι * A) y') := by
        intro y'
        have h3 : Aᴴ * direction S ι * Aᴴ = (A * direction S ι * A)ᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hVh, Matrix.mul_assoc]
        rw [h3]
        simp only [siteTrace, Matrix.conjTranspose_apply, star_mul', star_sum, star_inv₀, star_natCast]
      rw [Pi.star_apply, hdT, star_neg, star_sum]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun y' _ => by rw [h2, star_mul', Matrix.map_apply])
    · intro g
      have h2 : ∀ y, ‖(T.map star *ᵥ g) y‖ = ‖(T *ᵥ star g) y‖ := by
        intro y
        have h3 : (T.map star *ᵥ g) y = star ((T *ᵥ star g) y) := by
          simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Matrix.map_apply, Pi.star_apply, star_star]
        rw [h3, norm_star]
      simp only [h2]
      refine (hD.solve (star g)).trans_eq ?_
      simp only [Pi.star_apply, norm_star]
    · intro x
      simp only [hblock]
      exact hD.col x
    · intro y
      simp only [hblock]
      exact hD.row y
  have b3 : ‖orbDisplaceNorm γ k T3‖ ≤ (Cq * R ^ 4 * f * h ^ 2) * (Ct * R ^ 30 * υ * h) ^ 2 := by
    have e : orbDisplaceNorm γ k T3 = ∑ ι ∈ rootDirs M 𝒮,
        (orbDiag (d ι) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) * orbDisplaceNorm γ k A * orbDiag (d ι) := by
      ext p q
      simp only [hT3, Lib.orbDisplaceNorm_apply, Matrix.sum_apply, Finset.mul_sum, orbDiag, Matrix.mul_diagonal,
        Matrix.diagonal_mul]
      exact Finset.sum_congr rfl fun ι _ => by ring
    rw [e]
    refine (norm_sum_diagonal_le (rootDirs M 𝒮) (fun ι (p : Λ × Fin M) => d ι p.1) _ _ (sq_nonneg _)
      fun p => hD.trace p.1).trans ?_
    exact mul_le_mul_of_nonneg_right (hA A (Set.mem_insert _ _) k hk).1 (sq_nonneg _)
  have hτn : ‖((1 - s : ℝ) : ℂ)‖ = 1 - s := by rw [Complex.norm_real, Real.norm_of_nonneg hτ0]
  have m1 : (1 - s) * ‖orbDisplaceNorm γ k (T1 + T1'ᴴ)‖ ≤ 4 * Real.exp Cq * Cq ^ 2 * R ^ 64 * υ := by
    rw [Lib.orbDisplaceNorm_add]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add b1 b2)) hτ0).trans ?_
    have e : (1 - s) * (2 * Real.exp Cq * Cq * (Cq * R ^ 4 * h) * υ * h +
        2 * Real.exp Cq * Cq * (Cq * R ^ 4 * h) * υ * h) =
        (4 * Real.exp Cq * Cq ^ 2 * R ^ 4 * υ) * ((1 - s) * h ^ 2) := by ring
    rw [e]
    refine (mul_le_of_le_one_right (by positivity) hτh).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by norm_num)) (by positivity)) hυ
  have m2 : (1 - s) ^ 2 * ‖orbDisplaceNorm γ k T3‖ ≤ Ct ^ 2 * Cq * R ^ 64 * υ := by
    refine (mul_le_mul_of_nonneg_left b3 (sq_nonneg _)).trans ?_
    have e : (1 - s) ^ 2 * (Cq * R ^ 4 * f * h ^ 2 * (Ct * R ^ 30 * υ * h) ^ 2) =
        (Ct ^ 2 * Cq * R ^ 64 * υ) * ((υ * f) * ((1 - s) * h ^ 2) ^ 2) := by ring
    rw [e]
    refine mul_le_of_le_one_right (by positivity) ?_
    have h1 : ((1 - s) * h ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg hτ0 (sq_nonneg _)) hτh
    exact (mul_le_mul hυf h1 (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [expand, Lib.orbDisplaceNorm_add, orbDisplaceNorm_neg, orbDisplaceNorm_smul, orbDisplaceNorm_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_smul, norm_smul, norm_pow, hτn]
  refine (add_le_add m1 m2).trans_eq ?_
  unfold constZero
  ring

/-- The hypotheses of order zero hold under the bounds of Lemma 7.2 alone. -/
lemma displacedHyp_zero (hD : Data S s 𝒮 A υ h R Cw Ct) (hυ1 : υ ≤ 1) (hh : 1 ≤ h) (hR : 1 ≤ R) :
    QD.M3.DisplacedHyp 2 R 1 υ h (fun _ => 1) 0 A := by
  have hz : ∀ k : Fin 3 → ℕ, multiIndexAbs k ≤ 0 → k = 0 := by
    intro k hk
    funext i
    have := Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hk) i (Finset.mem_univ i)
    simpa using this
  have h0 : multiIndexAbs (0 : Fin 3 → ℕ) = 0 := by simp [multiIndexAbs]
  have hd : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, orbDisplaceNorm (fun _ => (1 : ℝ)) 0 Z = Z := by
    intro Z
    ext p q
    simp [Lib.orbDisplaceNorm_apply, displacementMonomial]
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hh0 : 0 ≤ h := zero_le_one.trans hh
  have hRR : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR (by norm_num)
  have hP : ∀ x : Λ, (siteProj M x)ᴴ = siteProj M x := by
    intro x
    rw [siteProj, Matrix.diagonal_conjTranspose]
    refine congrArg Matrix.diagonal (funext fun p => ?_)
    simp only [Pi.star_apply]
    split_ifs <;> simp
  refine ⟨⟨fun _ => one_pos, rfl⟩, fun h => absurd h (by norm_num), ?_, le_rfl, by simpa using hυ1, ?_⟩
  · intro k hk
    rw [hz k hk]
    have e : ∀ n : Fin 3 → ℕ, n = 0 → Finset.Iic n = {0} := by
      intro n hn
      ext m
      simp [hn]
    rw [e 0 rfl, Finset.sum_singleton, e _ (tsub_self _), Finset.sum_singleton]
    simp [splitCoeff, multiIndexFact]
  · intro G' hG' k hk
    rw [hz k hk, hd]
    have key : ‖G'‖ ≤ R ^ 2 * h ^ 2 ∧ ∀ x, ‖siteProj M x * G'‖ ≤ R ^ 2 * h ∧ ‖G' * siteProj M x‖ ≤ R ^ 2 * h := by
      rcases hG' with rfl | hG'
      · exact ⟨hD.norm, fun x => ⟨hD.left x, hD.right x⟩⟩
      · rw [Set.mem_singleton_iff.1 hG']
        refine ⟨(Matrix.l2_opNorm_conjTranspose A).trans_le hD.norm, fun x => ⟨?_, ?_⟩⟩
        · rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP]
          exact hD.right x
        · rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP]
          exact hD.left x
    change ‖G'‖ ≤ 2 * R ^ 4 * 1 * h ^ 2 ∧ ∀ x, ‖siteProj M x * G'‖ + ‖G' * siteProj M x‖ ≤ 2 * R ^ 4 * h
    refine ⟨key.1.trans ?_, fun x => (add_le_add (key.2 x).1 (key.2 x).2).trans ?_⟩
    · rw [mul_one]
      exact mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hR0 4]) (sq_nonneg _)
    · rw [← two_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hh0

/-- The constant of the bound for `Υ`. -/
@[expose] noncomputable def constUpsilon (Cq Cw Ct : ℝ) : ℝ :=
  constZero Cq Ct + Cw * constZero 2 Ct

/-- (7.17) for one orientation. -/
lemma drift_bounds (hS : IsWalk S) (hM : 0 < M) (hD : Data S s 𝒮 A υ h R Cw Ct) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hυ : 0 ≤ υ) (hυ1 : υ ≤ 1) (hh : 1 ≤ h) (hτh : (1 - s) * h ^ 2 ≤ 1) (hR : 1 ≤ R) (hCw : 0 ≤ Cw)
    {Cq f : ℝ} {γ : ℕ → ℝ} {qmax : ℕ} (hCq : 0 ≤ Cq) (hH : QD.M3.DisplacedHyp Cq R f υ h γ qmax A)
    (k : Fin 3 → ℕ) (hk : multiIndexAbs k ≤ qmax) :
    ‖orbDisplaceNorm γ k (QD.M3.upsilonOn S s A 𝒮)‖ ≤ constUpsilon Cq Cw Ct * R ^ 78 * υ ∧
    (∀ x, ‖QD.M3.traceDriftOn S s A 𝒮 x‖ ≤ Cw * constZero 2 Ct * R ^ 78 * υ * h ^ 2) ∧
    ‖orbDisplaceNorm γ k (QD.M3.resolventDriftOn S s A 𝒮)‖ ≤
      Cq ^ 3 * constUpsilon Cq Cw Ct * R ^ 86 * υ * f ^ 2 * h ^ 4 ∧
    (∀ x, ‖siteProj M x * orbDisplaceNorm γ k (QD.M3.resolventDriftOn S s A 𝒮)‖ +
      ‖orbDisplaceNorm γ k (QD.M3.resolventDriftOn S s A 𝒮) * siteProj M x‖ ≤
      2 * Cq ^ 3 * constUpsilon Cq Cw Ct * R ^ 86 * υ * f * h ^ 3) ∧
    ∀ x y, ‖block (orbDisplaceNorm γ k (QD.M3.resolventDriftOn S s A 𝒮)) x y‖ ≤
      Cq ^ 3 * constUpsilon Cq Cw Ct * R ^ 86 * υ * h ^ 2 := by
  have hτ0 : (0 : ℝ) ≤ 1 - s := by linarith
  have hh0 : 0 ≤ h := zero_le_one.trans hh
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hf : 1 ≤ f := hH.2.2.2.1
  have hf0 : 0 ≤ f := zero_le_one.trans hf
  have ha0 : 0 ≤ constZero 2 Ct := by unfold constZero; positivity
  have ha : 0 ≤ constZero Cq Ct := by unfold constZero; positivity
  have haU : 0 ≤ constUpsilon Cq Cw Ct := add_nonneg ha (mul_nonneg hCw ha0)
  have h00 : multiIndexAbs (0 : Fin 3 → ℕ) ≤ 0 := by simp [multiIndexAbs]
  have zero := norm_displace_upsilonZero_le hS hM hD hs0 hs1 hυ hh hτh hR (by norm_num : (0 : ℝ) ≤ 2)
    (displacedHyp_zero hD hυ1 hh hR) 0 h00
  have hd : orbDisplaceNorm (fun _ => (1 : ℝ)) 0 (QD.M3.upsilonZeroOn S s A 𝒮) = QD.M3.upsilonZeroOn S s A 𝒮 := by
    ext p q
    simp [Lib.orbDisplaceNorm_apply, displacementMonomial]
  rw [hd] at zero
  have hg : ∀ x, ‖QD.M3.traceDriftOn S s A 𝒮 x‖ ≤ Cw * constZero 2 Ct * R ^ 78 * υ * h ^ 2 := by
    intro x
    set w := R ^ 2 * h * (constZero 2 Ct * R ^ 64 * υ) * (R ^ 2 * h) with hw
    have hw0 : 0 ≤ w := by positivity
    have ht : ∀ y, ‖siteTraces (A * QD.M3.upsilonZeroOn S s A 𝒮 * A) y‖ ≤ w := fun y =>
      norm_siteTrace_le hM A _ y _ _ (by positivity) (hD.left y) (hD.right y) zero
    have h1 : ‖QD.M3.traceDriftOn S s A 𝒮 x‖ ≤ (∑ y, ‖traceSolve S s A x y‖) * w := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ht y) (norm_nonneg _)
    refine h1.trans ((mul_le_mul_of_nonneg_right (hD.rows x) hw0).trans_eq ?_)
    rw [hw]
    ring
  have hΥ : ∀ j : Fin 3 → ℕ, multiIndexAbs j ≤ qmax →
      ‖orbDisplaceNorm γ j (QD.M3.upsilonOn S s A 𝒮)‖ ≤ constUpsilon Cq Cw Ct * R ^ 78 * υ := by
    intro j hj
    have h1 := norm_displace_upsilonZero_le hS hM hD hs0 hs1 hυ hh hτh hR hCq hH j hj
    set w := Cw * constZero 2 Ct * R ^ 78 * υ * h ^ 2 with hw
    have hw0 : 0 ≤ w := by positivity
    have h2 : ∀ x, ‖(cplx S *ᵥ QD.M3.traceDriftOn S s A 𝒮) x‖ ≤ w := by
      intro x
      refine (norm_sum_le _ _).trans ?_
      have h3 : ∀ y, ‖cplx S x y * QD.M3.traceDriftOn S s A 𝒮 y‖ ≤ S x y * w := by
        intro y
        rw [norm_mul, show cplx S x y = (S x y : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonneg (hS.nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (hg y) (hS.nonneg _ _)
      refine (Finset.sum_le_sum fun y _ => h3 y).trans_eq ?_
      rw [← Finset.sum_mul, hS.row, one_mul]
    have h4 := norm_orbDisplaceNorm_orbDiag_le (M := M) hH.1.2 j _ w hw0 h2
    rw [QD.M3.upsilonOn, Lib.orbDisplaceNorm_add, orbDisplaceNorm_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0]
    have h5 : (1 - s) * w ≤ Cw * constZero 2 Ct * R ^ 78 * υ := by
      have e : (1 - s) * w = (Cw * constZero 2 Ct * R ^ 78 * υ) * ((1 - s) * h ^ 2) := by
        rw [hw]
        ring
      rw [e]
      exact mul_le_of_le_one_right (by positivity) hτh
    have h6 : constZero Cq Ct * R ^ 64 * υ ≤ constZero Cq Ct * R ^ 78 * υ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by norm_num)) ha) hυ
    refine (add_le_add (h1.trans h6) ((mul_le_mul_of_nonneg_left h4 hτ0).trans h5)).trans_eq ?_
    unfold constUpsilon
    ring
  obtain ⟨hγ, -, hsplit, -, -, hA⟩ := hH
  have hA' := hA A (Set.mem_insert _ _)
  set U := constUpsilon Cq Cw Ct * R ^ 78 * υ with hU
  have hU0 : 0 ≤ U := by positivity
  set a := Cq * R ^ 4 * f * h ^ 2 with haa
  set b := Cq * R ^ 4 * h with hbb
  have ha' : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have h1n : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) * Z = Z :=
    Matrix.one_mul
  have full : ∀ j : Fin 3 → ℕ, multiIndexAbs j ≤ qmax → ‖orbDisplaceNorm γ j A‖ ≤ a := fun j hj => (hA' j hj).1
  have pl : ∀ x, ∀ j : Fin 3 → ℕ, multiIndexAbs j ≤ qmax → ‖siteProj M x * orbDisplaceNorm γ j A‖ ≤ b :=
    fun x j hj => le_trans (le_add_of_nonneg_right (norm_nonneg _)) ((hA' j hj).2 x)
  have pr : ∀ x, ∀ j : Fin 3 → ℕ, multiIndexAbs j ≤ qmax → ‖orbDisplaceNorm γ j A * siteProj M x‖ ≤ b :=
    fun x j hj => le_trans (le_add_of_nonneg_left (norm_nonneg _)) ((hA' j hj).2 x)
  have one_l : ∀ j : Fin 3 → ℕ, multiIndexAbs j ≤ qmax → ‖1 * orbDisplaceNorm γ j A‖ ≤ a := fun j hj => by
    rw [Matrix.one_mul]
    exact full j hj
  have one_r : ∀ j : Fin 3 → ℕ, multiIndexAbs j ≤ qmax → ‖orbDisplaceNorm γ j A * 1‖ ≤ a := fun j hj => by
    rw [Matrix.mul_one]
    exact full j hj
  refine ⟨hΥ k hk, hg, ?_, fun x => ?_, fun x y => ?_⟩
  · have := norm_displace_triple_le hγ hsplit ha' ha' hU0 A _ 1 1 k hk one_l one_r hΥ
    rw [Matrix.one_mul, Matrix.mul_one] at this
    refine this.trans_eq ?_
    rw [haa, hU]
    ring
  · have l := norm_displace_triple_le hγ hsplit hb ha' hU0 A _ (siteProj M x) 1 k hk (pl x) one_r hΥ
    have r := norm_displace_triple_le hγ hsplit ha' hb hU0 A _ 1 (siteProj M x) k hk one_l (pr x) hΥ
    rw [Matrix.mul_one] at l
    rw [Matrix.one_mul] at r
    refine (add_le_add l r).trans_eq ?_
    rw [haa, hbb, hU]
    ring
  · refine (norm_block_le _ x y).trans ?_
    refine (norm_displace_triple_le hγ hsplit hb hb hU0 A _ (siteProj M x) (siteProj M y) k hk (pl x) (pr y)
      hΥ).trans_eq ?_
    rw [hbb, hU]
    ring

end QD.M3Drift
