module

public import QD.Statements.M8.M8Weight
public import QD.Statements.M4.M4Coefficients
public import QD.Statements.M4.Orbitalbounds
public import QD.Statements.M2.M2SplitClaim
public import QD.Statements.M8.M8BasicClaim
public import QD.Lib.UpperUniqueHermitian
public import QD.Lib.M8Lengths
public import QD.Lib.HeightLength
public import QD.Lib.SplitSums
public import QD.Lib.OrdersUpTo
public import QD.Lib.SqNormMul
public import QD.Lib.BlockTools
public import QD.Lib.ColumnWeight
public import QD.Lib.OrbitalNorms
public import QD.Lib.Walk
public import QD.Lib.M8Shared
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proof of Lemma 13.5

One positive summand of the weight gives `‖G^{(k)} Ψ^{-1/2}‖ ≤ h_j`. For the two-sided bound the
resolvent is telescoped from `z_j` to `z_{j_fin}`, each difference split by (6.13), with the coefficients summed by
Lemma 8.16; the last term and the site bounds use (8.7) of Proposition 8.8, whose hypotheses are the bounds before
stopping (`M8BasicClaim`) and the tests of the stopping rule.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
open Filter QD.Lib.M8Shared

namespace QD.M8Weight

section Matrices

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `A^* A ⪯ h² W` and `P W P = 1` with `P` Hermitian give `‖A P‖ ≤ h`, and `A A^* ⪯ h² W` gives `‖P A‖ ≤ h`. -/
lemma norm_mul_le_of_dom {P W A : Matrix n n ℂ} (hP : Pᴴ = P) (hPW : P * W * P = 1) {h : ℝ} (hh : 0 ≤ h)
    (h1 : (((h ^ 2 : ℝ) : ℂ) • W - Aᴴ * A).PosSemidef) (h2 : (((h ^ 2 : ℝ) : ℂ) • W - A * Aᴴ).PosSemidef) :
    ‖A * P‖ ≤ h ∧ ‖P * A‖ ≤ h := by
  have hone : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one]
    exact norm_diagonal_le_of zero_le_one fun _ => norm_one.le
  have key : ∀ X : Matrix n n ℂ, (((h ^ 2 : ℝ) : ℂ) • W - X * Xᴴ).PosSemidef → ‖P * X‖ ≤ h := by
    intro X hX
    have h3 := QD.Lib.SqNormMul.sq_norm_mul_le P (sq_nonneg h) hX
    rw [hP, hPW] at h3
    have h4 : ‖P * X‖ ^ 2 ≤ h ^ 2 := h3.trans (mul_le_of_le_one_right (sq_nonneg _) hone)
    exact (sq_le_sq₀ (norm_nonneg _) hh).1 h4
  refine ⟨?_, key A h2⟩
  have h3 := key Aᴴ (by rwa [Matrix.conjTranspose_conjTranspose])
  rwa [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP] at h3

end Matrices

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A diagonal left factor passes through a displacement. -/
lemma orbDisplaceNorm_orbDiag_mul (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (d : Λ → ℂ) (B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    orbDisplaceNorm γ k (orbDiag d * B) = orbDiag d * orbDisplaceNorm γ k B := by
  ext p q
  simp only [orbDisplaceNorm, orbDisplace, orbDiag, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul]
  ring

/-- The bounds (13.13) for a weight whose index sets contain the parameters from `j` on and the orders below `k`. -/
lemma ends (hsplit : QD.M2SplitClaim.Stmt) {j jfin : ℕ} (hj : j ≤ jfin) {Ps : Finset ℕ} {Ks : Finset (Fin 3 → ℕ)}
    {ℓin R Cq B : ℝ} {γ h : ℕ → ℝ} {G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hγ : IsDenominatorSeq γ)
    (k : Fin 3 → ℕ) (hPs : ∀ i, j ≤ i → i ≤ jfin → i ∈ Ps) (hKs : ∀ k', k' ≤ k → k' ∈ Ks) (hh : ∀ i, 0 < h i)
    (hR : 1 ≤ R) (hℓ : 4 ≤ ℓin) (hcoef : ∑ a ∈ Finset.Iic k, splitCoeff γ a (k - a) 0 ≤ Cq)
    (hstep : ∀ i, j ≤ i → i < jfin → h (i + 1) ≤ h i ∧ ∃ d : Λ → ℂ, (∀ x, ‖d x‖ ≤ 3 * R ^ 2 * (h i ^ 2)⁻¹) ∧
      G i - G (i + 1) = G i * orbDiag d * G (i + 1))
    (hlast : ‖orbDisplaceNorm γ k (G jfin)‖ ≤ B)
    (hsum : ((jfin : ℝ) + 1) * (Cq * (3 * R ^ 2)) + (ℓin ^ 12)⁻¹ * B ≤ ℓin ^ 2)
    (hsize : ∀ i ∈ Ps, ∀ k' ∈ Ks, ∀ x : Λ, ‖siteProj M x * orbDisplaceNorm γ k' (G i)‖ ≤ 5 * R ^ 2 * h i ∧
      ‖orbDisplaceNorm γ k' (G i) * siteProj M x‖ ≤ 5 * R ^ 2 * h i)
    (hcount : (Ps.card : ℝ) * Ks.card * (50 * R ^ 4) ≤ ℓin ^ 12) :
    let W := M8.weightMatrix Ps Ks ℓin γ h G
    let Pm := cfc (fun x : ℝ => (Real.sqrt x)⁻¹) W
    let A := orbDisplaceNorm γ k (G j)
    ‖A * Pm‖ ≤ h j ∧ ‖Pm * A‖ ≤ h j ∧ ‖Pm * A * Pm‖ ≤ ℓin ^ 2 ∧
      ∀ x : Λ, ‖siteProj M x * A * Pm‖ + ‖Pm * A * siteProj M x‖ ≤ ℓin ^ 9 := by
  intro W Pm A
  have hℓ0 : 0 < ℓin := by linarith
  obtain ⟨hW, hWℓ, hdom⟩ := weight_facts Ps Ks hℓ0 γ hh G
  obtain ⟨hPH, hQH, hQQ, hQP, hPQ, hPWP⟩ := cfc_sqrt_facts hW
  set Q := cfc Real.sqrt W with hQdef
  have hPmH : Pmᴴ = Pm := hPH
  have hPmW : Pm * W * Pm = 1 := hPWP
  have hQPm : Q * Pm = 1 := hQP
  have hPmQ : Pm * Q = 1 := hPQ
  have hone : ‖(1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one]
    exact norm_diagonal_le_of zero_le_one fun _ => norm_one.le
  have hside : ∀ i, j ≤ i → i ≤ jfin → ∀ k', k' ≤ k →
      ‖orbDisplaceNorm γ k' (G i) * Pm‖ ≤ h i ∧ ‖Pm * orbDisplaceNorm γ k' (G i)‖ ≤ h i := by
    intro i h1 h2 k' hk'
    obtain ⟨d1, d2⟩ := hdom i (hPs i h1 h2) k' (hKs k' hk')
    exact norm_mul_le_of_dom hPmH hPmW (hh i).le d1 d2
  -- the norm of `Ψ^{-1/2}`
  have hPm2 : ‖Pm‖ ^ 2 ≤ (ℓin ^ 12)⁻¹ := by
    have hk0 : 0 ≤ (ℓin ^ 12)⁻¹ := by positivity
    have h1 : ((((ℓin ^ 12)⁻¹ : ℝ) : ℂ) • W -
        (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) * (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)ᴴ).PosSemidef := by
      have h2 := hWℓ.smul (Complex.zero_le_real.2 hk0)
      have e : (ℓin ^ 12)⁻¹ * ℓin ^ 12 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hℓ0.ne')
      rw [smul_sub, smul_smul, ← Complex.ofReal_mul, e, Complex.ofReal_one, one_smul] at h2
      rwa [Matrix.conjTranspose_one, Matrix.mul_one]
    have h3 := QD.Lib.SqNormMul.sq_norm_mul_le Pm hk0 h1
    rw [Matrix.mul_one, hPmH, hPmW] at h3
    exact h3.trans (mul_le_of_le_one_right hk0 hone)
  -- the last parameter
  have hfin : ‖Pm * orbDisplaceNorm γ k (G jfin) * Pm‖ ≤ (ℓin ^ 12)⁻¹ * B := by
    have h1 : ‖Pm * orbDisplaceNorm γ k (G jfin) * Pm‖ ≤ ‖Pm‖ * ‖orbDisplaceNorm γ k (G jfin)‖ * ‖Pm‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    have h2 : ‖Pm‖ * ‖orbDisplaceNorm γ k (G jfin)‖ * ‖Pm‖ = ‖Pm‖ ^ 2 * ‖orbDisplaceNorm γ k (G jfin)‖ := by ring
    exact h1.trans (h2 ▸ mul_le_mul hPm2 hlast (norm_nonneg _) (by positivity))
  have hCq0 : 0 ≤ Cq := by
    refine le_trans (Finset.sum_nonneg fun a _ => ?_) hcoef
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
      (div_nonneg (mul_nonneg (mul_nonneg (hγ.1 _).le (hγ.1 _).le) (hγ.1 _).le) (hγ.1 _).le)
  -- one difference of consecutive parameters
  have hdiff : ∀ i, j ≤ i → i < jfin →
      ‖Pm * orbDisplaceNorm γ k (G i) * Pm‖ ≤ ‖Pm * orbDisplaceNorm γ k (G (i + 1)) * Pm‖ + Cq * (3 * R ^ 2) := by
    intro i h1 h2
    obtain ⟨hmono, d, hd, he⟩ := hstep i h1 h2
    have hG : G i = G i * (orbDiag d * G (i + 1)) + G (i + 1) := by
      rw [← Matrix.mul_assoc, ← he, sub_add_cancel]
    have hexp : orbDisplaceNorm γ k (G i * (orbDiag d * G (i + 1))) =
        ∑ a ∈ Finset.Iic k, (splitCoeff γ a (k - a) 0 : ℂ) •
          (orbDisplaceNorm γ a (G i) * (orbDiag d * orbDisplaceNorm γ (k - a) (G (i + 1)))) := by
      obtain ⟨-, h3, -⟩ := hsplit γ hγ k
      rw [(h3 Λ M (G i) (orbDiag d * G (i + 1)) 1).2]
      rw [QD.Lib.SplitSums.sum_splits_two k fun a b => (splitCoeff γ a b 0 : ℂ) •
        (orbDisplaceNorm γ a (G i) * orbDisplaceNorm γ b (orbDiag d * G (i + 1)))]
      simp only [orbDisplaceNorm_orbDiag_mul]
    have hA : orbDisplaceNorm γ k (G i) =
        orbDisplaceNorm γ k (G i * (orbDiag d * G (i + 1))) + orbDisplaceNorm γ k (G (i + 1)) := by
      rw [← QD.Lib.orbDisplaceNorm_add, ← hG]
    rw [hA, Matrix.mul_add, Matrix.add_mul, add_comm ‖Pm * orbDisplaceNorm γ k (G (i + 1)) * Pm‖]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [hexp, Matrix.mul_sum, Matrix.sum_mul]
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun a ha => ?_)
      (le_trans (le_of_eq (Finset.sum_mul _ _ _).symm) (mul_le_mul_of_nonneg_right hcoef (by positivity))))
    rw [Finset.mem_Iic] at ha
    have hc0 : 0 ≤ splitCoeff γ a (k - a) 0 :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
        (div_nonneg (mul_nonneg (mul_nonneg (hγ.1 _).le (hγ.1 _).le) (hγ.1 _).le) (hγ.1 _).le)
    rw [Matrix.mul_smul, Matrix.smul_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc0]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    have hL := (hside i h1 h2.le a ha).2
    have hRt := (hside (i + 1) (by omega) h2 (k - a) tsub_le_self).1
    have hD : ‖(orbDiag d : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)‖ ≤ 3 * R ^ 2 * (h i ^ 2)⁻¹ :=
      norm_diagonal_le_of (by positivity) fun p => hd p.1
    have e : Pm * (orbDisplaceNorm γ a (G i) * (orbDiag d * orbDisplaceNorm γ (k - a) (G (i + 1)))) * Pm =
        (Pm * orbDisplaceNorm γ a (G i)) * orbDiag d * (orbDisplaceNorm γ (k - a) (G (i + 1)) * Pm) := by
      simp only [Matrix.mul_assoc]
    have e2 : h i * (3 * R ^ 2 * (h i ^ 2)⁻¹) * h i = 3 * R ^ 2 := by
      have := (hh i).ne'
      field_simp
    rw [e, ← e2]
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hL hD (norm_nonneg _) (hh i).le)) (hRt.trans hmono) (norm_nonneg _) ?_)
    exact mul_nonneg (hh i).le (by positivity)
  -- the telescopic sum
  have htel : ∀ m i, i + m = jfin → j ≤ i →
      ‖Pm * orbDisplaceNorm γ k (G i) * Pm‖ ≤ m * (Cq * (3 * R ^ 2)) + (ℓin ^ 12)⁻¹ * B := by
    intro m
    induction m with
    | zero =>
      intro i h1 _
      obtain rfl : i = jfin := by omega
      simpa using hfin
    | succ m ih =>
      intro i h1 h2
      have h3 := hdiff i h2 (by omega)
      have h4 := ih (i + 1) (by omega) (by omega)
      push_cast
      linarith
  have htwo : ‖Pm * A * Pm‖ ≤ ℓin ^ 2 := by
    refine (htel (jfin - j) j (by omega) le_rfl).trans (le_trans (add_le_add ?_ le_rfl) hsum)
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hCq0 (by positivity))
    have : ((jfin - j : ℕ) : ℝ) ≤ (jfin : ℝ) := Nat.cast_le.2 (Nat.sub_le _ _)
    linarith
  have hkk := hside j le_rfl hj k le_rfl
  refine ⟨hkk.1, hkk.2, htwo, fun x => ?_⟩
  have hPQx : ‖siteProj M x * Q‖ ≤ 2 * ℓin ^ 6 := by
    have h1 : ((((1 : ℝ)) : ℂ) • W - Q * Qᴴ).PosSemidef := by
      rw [hQH, hQQ, Complex.ofReal_one, one_smul, sub_self]
      exact Matrix.PosSemidef.zero
    have h2 := QD.Lib.SqNormMul.sq_norm_mul_le (siteProj M x) zero_le_one h1
    rw [one_mul, conjTranspose_siteProj] at h2
    have h3 := norm_siteProj_weight_le (Ps := Ps) (Ks := Ks) hℓ0.le (γ := γ) hh (G := G) (a := 5 * R ^ 2)
      (by positivity) x (fun i hi k' hk' => hsize i hi k' hk' x)
    have e : 2 * (5 * R ^ 2) ^ 2 = 50 * R ^ 4 := by ring
    rw [e] at h3
    have h4 : ‖siteProj M x * Q‖ ^ 2 ≤ (2 * ℓin ^ 6) ^ 2 := by
      have e2 : (2 * ℓin ^ 6) ^ 2 = 4 * ℓin ^ 12 := by ring
      have h5 : 0 ≤ ℓin ^ 12 := by positivity
      rw [e2]
      linarith [h2.trans h3]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h4
  have hQPx : ‖Q * siteProj M x‖ ≤ 2 * ℓin ^ 6 := by
    rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, conjTranspose_siteProj, hQH]
    exact hPQx
  have h1 : ‖siteProj M x * A * Pm‖ ≤ 2 * ℓin ^ 6 * ℓin ^ 2 := by
    have e : siteProj M x * A * Pm = (siteProj M x * Q) * (Pm * A * Pm) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Pm, hQPm, Matrix.one_mul]
    rw [e]
    exact (norm_mul_le _ _).trans (mul_le_mul hPQx htwo (norm_nonneg _) (by positivity))
  have h2 : ‖Pm * A * siteProj M x‖ ≤ ℓin ^ 2 * (2 * ℓin ^ 6) := by
    have e : Pm * A * siteProj M x = (Pm * A * Pm) * (Q * siteProj M x) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pm Q, hPmQ, Matrix.one_mul]
    rw [e]
    exact (norm_mul_le _ _).trans (mul_le_mul htwo hQPx (norm_nonneg _) (by positivity))
  have h3 : 4 * ℓin ^ 8 ≤ ℓin ^ 9 := by
    rw [pow_succ ℓin 8, mul_comm (ℓin ^ 8)]
    exact mul_le_mul_of_nonneg_right hℓ (by positivity)
  have e1 : 2 * ℓin ^ 6 * ℓin ^ 2 = 2 * ℓin ^ 8 := by ring
  have e2 : ℓin ^ 2 * (2 * ℓin ^ 6) = 2 * ℓin ^ 8 := by ring
  linarith

/-- The difference of two shifted resolvents at consecutive heights, with its diagonal middle factor. -/
lemma resolvent_step {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j)
    (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {t R η : ℝ} (ht : t ≤ 1) (hR : 1 ≤ R) (hη : 0 ≤ η) {z z' : ℂ}
    (hz : z - z' = -(Complex.I * (η : ℂ))) {g g' : Λ → ℂ} (h : SolvesShifted H (walkMatrix cf Λ) t z g)
    (h' : SolvesShifted H (walkMatrix cf Λ) t z' g') (hg : ∀ x, ‖g x‖ ≤ R ^ 2) (hg' : ∀ x, ‖g' x‖ ≤ R ^ 2) :
    ∃ d : Λ → ℂ, (∀ x, ‖d x‖ ≤ 3 * R ^ 2 * (1 - t + η)) ∧
      shiftedResolvent H (walkMatrix cf Λ) t z g - shiftedResolvent H (walkMatrix cf Λ) t z' g' =
        shiftedResolvent H (walkMatrix cf Λ) t z g * orbDiag d *
          shiftedResolvent H (walkMatrix cf Λ) t z' g' := by
  set S := walkMatrix cf Λ with hS
  set d : Λ → ℂ := fun x => (z - z') + ((1 - t : ℝ) : ℂ) * ((cplx S *ᵥ g) x - (cplx S *ᵥ g') x) with hd
  have hSg : ∀ g : Λ → ℂ, (∀ x, ‖g x‖ ≤ R ^ 2) → ∀ x, ‖(cplx S *ᵥ g) x‖ ≤ R ^ 2 := by
    intro g hg x
    have h1 : ∀ y, ‖cplx S x y * g y‖ ≤ S x y * R ^ 2 := by
      intro y
      have h0 := QD.Lib.Walk.walkMatrix_nonneg hcf hdeg x y
      rw [norm_mul]
      simp only [cplx, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg h0, hS]
      exact mul_le_mul_of_nonneg_left (hg y) h0
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => h1 y).trans (le_of_eq ?_))
    rw [← Finset.sum_mul, hS, QD.Lib.Walk.walkMatrix_row_sum, one_mul]
  refine ⟨d, fun x => ?_, ?_⟩
  · have hτ : 0 ≤ 1 - t := sub_nonneg.2 ht
    have h1 : ‖z - z'‖ = η := by
      rw [hz, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hη]
    have h2 : ‖(cplx S *ᵥ g) x - (cplx S *ᵥ g') x‖ ≤ 2 * R ^ 2 :=
      (norm_sub_le _ _).trans (by linarith [hSg g hg x, hSg g' hg' x])
    have h3 : ‖d x‖ ≤ η + (1 - t) * (2 * R ^ 2) := by
      refine (norm_add_le _ _).trans (add_le_add h1.le ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ]
      exact mul_le_mul_of_nonneg_left h2 hτ
    have h4 : 1 ≤ R ^ 2 := one_le_pow₀ hR
    have h5 : η ≤ 3 * R ^ 2 * η := le_mul_of_one_le_left hη (by linarith)
    have h6 : 0 ≤ (1 - t) * R ^ 2 := mul_nonneg hτ (by positivity)
    linarith
  · have hdiff : shiftedArg H S t z' g' - shiftedArg H S t z g = orbDiag d := by
      ext p q
      rcases eq_or_ne p q with rfl | hne
      · simp only [shiftedArg, orbDiag, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          Matrix.diagonal_apply_eq, smul_eq_mul, hd]
        ring
      · simp [shiftedArg, orbDiag, hne]
    have h1 : shiftedResolvent H S t z g * shiftedArg H S t z g = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 h.1)
    have h2 : shiftedArg H S t z' g' * shiftedResolvent H S t z' g' = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h'.1)
    rw [← hdiff, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h2, h1, Matrix.mul_one, Matrix.one_mul]

/-- The trace field is bounded by the blocks of the resolvent. -/
lemma norm_siteTrace_le (hM : 0 < M) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) {b : ℝ} (hG : ‖block G x x‖ ≤ b) :
    ‖siteTrace G x‖ ≤ b := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have h1 : ‖∑ a, G (x, a) (x, a)‖ ≤ (M : ℝ) * b := by
    have h2 : ∀ a : Fin M, ‖G (x, a) (x, a)‖ ≤ b := fun a =>
      (QD.Lib.Walk.norm_entry_le_norm (block G x x) a a).trans hG
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => h2 a).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [siteTrace, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hMr]
  exact h1

/-- The telescopic sum and the last term stay below `ℓ_in^2`. -/
lemma sum_le {ℓin R K Cq J : ℝ} (h28 : 28 ≤ ℓin) (hR0 : 0 ≤ R) (hRsmall : R ≤ ℓin ^ (1 / 4 : ℝ)) (hK : 0 ≤ K)
    (hCq : 0 ≤ Cq) (hLC : 6 * K * Cq + 1 ≤ ℓin) (hJ : J ≤ K * Real.log ℓin) :
    J * (Cq * (3 * R ^ 2)) + (ℓin ^ 12)⁻¹ * (28 * R * ℓin ^ (1 / 10 ^ 4 : ℝ) * ℓin ^ 10) ≤ ℓin ^ 2 := by
  have hL0 : 0 < ℓin := by linarith
  have hL1 : 1 ≤ ℓin := by linarith
  have hlogs : Real.log ℓin ≤ 2 * ℓin ^ (1 / 2 : ℝ) := by
    refine (Real.log_le_rpow_div hL0.le (show (0 : ℝ) < 1 / 2 by norm_num)).trans (le_of_eq ?_)
    ring
  have hR2 : R ^ 2 ≤ ℓin ^ (1 / 2 : ℝ) := by
    refine (pow_le_pow_left₀ hR0 hRsmall 2).trans (le_of_eq ?_)
    rw [← Real.rpow_mul_natCast hL0.le]
    norm_num
  have hhalf : ℓin ^ (1 / 2 : ℝ) * ℓin ^ (1 / 2 : ℝ) = ℓin := by
    rw [← Real.rpow_add hL0]
    norm_num
  have h1 : J * (Cq * (3 * R ^ 2)) ≤ 6 * K * Cq * ℓin := by
    have h2 : J ≤ K * (2 * ℓin ^ (1 / 2 : ℝ)) := hJ.trans (mul_le_mul_of_nonneg_left hlogs hK)
    have h3 : Cq * (3 * R ^ 2) ≤ Cq * (3 * ℓin ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hCq
    refine (mul_le_mul h2 h3 (mul_nonneg hCq (by positivity))
      (mul_nonneg hK (mul_nonneg two_pos.le (Real.rpow_nonneg hL0.le _)))).trans (le_of_eq ?_)
    have e : K * (2 * ℓin ^ (1 / 2 : ℝ)) * (Cq * (3 * ℓin ^ (1 / 2 : ℝ))) =
        6 * K * Cq * (ℓin ^ (1 / 2 : ℝ) * ℓin ^ (1 / 2 : ℝ)) := by ring
    rw [e, hhalf]
  have h4 : (ℓin ^ 12)⁻¹ * (28 * R * ℓin ^ (1 / 10 ^ 4 : ℝ) * ℓin ^ 10) ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    have h5 : R * ℓin ^ (1 / 10 ^ 4 : ℝ) ≤ ℓin := by
      refine (mul_le_mul_of_nonneg_right hRsmall (Real.rpow_nonneg hL0.le _)).trans ?_
      rw [← Real.rpow_add hL0]
      conv_rhs => rw [← Real.rpow_one ℓin]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h6 : 28 * (R * ℓin ^ (1 / 10 ^ 4 : ℝ)) ≤ ℓin ^ 2 := by
      rw [sq]
      exact mul_le_mul h28 h5 (mul_nonneg hR0 (Real.rpow_nonneg hL0.le _)) hL0.le
    have e : ℓin ^ 12 = ℓin ^ 2 * ℓin ^ 10 := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith
  have h7 : (6 * K * Cq + 1) * ℓin ≤ ℓin ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hLC hL0.le
  linarith

theorem proof :
    QD.M4Coefficients.Stmt → QD.Orbitalbounds.Stmt → QD.M2SplitClaim.Stmt → QD.M8BasicClaim.Stmt → QD.M8Weight.Stmt := by
  intro coeff orb split basic cstar hc0 hc12 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μmax, hμ0, hμ1, hbasic⟩ := basic cstar hc0 hc12 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  refine ⟨μmax, hμ0, hμ1, fun μ hμ hμm => ?_⟩
  obtain ⟨μ₀max, h0, hlt, hbasic⟩ := hbasic μ hμ hμm
  refine ⟨μ₀max, h0, hlt, fun μ₀ hμ₀ hμ₀m => ?_⟩
  intro b₁ b₂ hb1 hb12 Cvol hCvol qpol hqpol
  obtain ⟨qStar₀, hbasic⟩ := hbasic μ₀ hμ₀ hμ₀m b₁ b₂ hb1 hb12 Cvol hCvol qpol hqpol
  refine ⟨max qStar₀ 1, fun qStar hqs qin cbox hcbox Cgrid hCgrid => ?_⟩
  obtain ⟨Cw, -, M₀b, hbasic⟩ := hbasic qStar (le_of_max_le_left hqs) qin cbox hcbox Cgrid hCgrid
  have hqs1 : 1 ≤ qStar := le_of_max_le_right hqs
  obtain ⟨Cq, hCq0, hco⟩ := coeff
  obtain ⟨L₀, horb⟩ := mthree orb hc0 hc12 ha hab hb qpol qStar
  set K : ℝ := (qStar : ℝ) + 10 + 6 * Cvol with hK
  have hK10 : 10 ≤ K := by
    have := Nat.cast_nonneg (α := ℝ) qStar
    linarith
  set L₁ : ℝ := max L₀ (max 28 (max (50 * K ^ 4) (6 * K * Cq qStar + 1))) with hL₁
  have hexp : (0 : ℝ) < 9 / 10 * (10 : ℝ) ^ (-9 : ℤ) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop L₁ |>.and (eventually_ge_atTop 1))
  refine ⟨max M₀b N, fun M hM Θ ℓ hset hcell E hE Λ _ hcube Λobs hsub hcobs cf hcf hdeg 𝒢 hgrid hord => ?_⟩
  intro S 𝒬 ℓin s₀ sFin jfin H₀ hH₀ hrange hinit g₀ hg₀ t hct ht0 ht1 qm H hH hstop G gs hGs hT γ hj Ψm Ψj isq j hjle
  obtain ⟨hML, hM1⟩ := hN M (by exact_mod_cast (le_max_right _ _).trans hM)
  have hM0 : 0 < M := hM1
  obtain ⟨hlow, hLℓ, hℓ1⟩ := QD.Lib.M8Lengths.ellIn_bounds hM1 hset
  have hLL : L₁ ≤ ℓin := le_trans hML hlow
  have hLL₀ : L₀ ≤ ℓin := (le_max_left _ _).trans hLL
  have h28 : 28 ≤ ℓin := (le_max_left _ _).trans ((le_max_right _ _).trans hLL)
  have hL50 : 50 * K ^ 4 ≤ ℓin :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLL))
  have hLC : 6 * K * Cq qStar + 1 ≤ ℓin :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLL))
  have hL0 : 0 < ℓin := by linarith
  have hL1 : 1 ≤ ℓin := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hcf0 : ∀ x j, 0 ≤ cf x j := fun x j => hc0.le.trans (hcf x j)
  -- the times
  have hstrict : ℓin < ℓ := ellIn_lt hM1 hset h28
  have hs₀ : 1 / 2 ≤ s₀ := by
    have h1 : ℓin ^ (-2 : ℝ) ≤ 1 / 2 := by
      rw [Real.rpow_neg hL0.le, Real.rpow_two, one_div]
      refine inv_anti₀ two_pos (le_trans ?_ (le_self_pow₀ hL1 two_ne_zero))
      linarith
    change 1 / 2 ≤ 1 - ℓin ^ (-2 : ℝ)
    linarith
  have hsF : s₀ < sFin := by
    have h1 : ℓ ^ (-2 : ℝ) < ℓin ^ (-2 : ℝ) := Real.rpow_lt_rpow_of_neg hL0 hstrict (by norm_num)
    change 1 - ℓin ^ (-2 : ℝ) < 1 - ℓ ^ (-2 : ℝ)
    linarith
  have hℓm : 0 < ℓ ^ (-2 : ℝ) := Real.rpow_pos_of_pos hℓ0 _
  have hsF1 : sFin < 1 := sub_lt_self _ hℓm
  have ht00 : 0 ≤ t := le_trans (by linarith) ht0
  have ht11 : t ≤ 1 := by linarith
  have hτ0 : 0 < 1 - t := by linarith
  have hτ1 : 1 - t ≤ 1 := by linarith
  -- the parameters
  have hzim : ∀ i, (M8.param E ℓ i).im = M8.eta ℓ i := fun i => by simp [M8.param]
  have hη0 : ∀ i, 0 < M8.eta ℓ i := fun i => mul_pos (by positivity) hℓm
  have hsum0 : ∀ i, 0 < 1 - t + M8.eta ℓ i := fun i => add_pos hτ0 (hη0 i)
  have hjpos : ∀ i, 0 < hj i := fun i => Real.rpow_pos_of_pos (hsum0 i) _
  have hjsq : ∀ i, hj i ^ 2 = (1 - t + M8.eta ℓ i)⁻¹ := fun i => QD.Lib.HeightLength.heightLength_sq (hsum0 i)
  have hjsq' : ∀ i, (hj i ^ 2)⁻¹ = 1 - t + M8.eta ℓ i := fun i => by rw [hjsq, inv_inv]
  -- the orders
  have hord1 : Θ + ℓ ^ 2 + (M8.sideLength ℓ : ℝ) ^ 3 + (M : ℝ) ^ 2 ≤ ℓin ^ Cvol := hord.1
  have hΘ0 : 0 ≤ Θ := le_trans (Real.rpow_nonneg (Nat.cast_nonneg _) _) hset.2.2.2.1
  have hn0 : (0 : ℝ) ≤ (M8.sideLength ℓ : ℝ) ^ 3 := by positivity
  have hℓ2 : ℓ ^ 2 ≤ ℓin ^ Cvol := by
    have := sq_nonneg (M : ℝ)
    linarith
  have hℓC : ℓ ≤ ℓin ^ Cvol := (le_self_pow₀ hℓ1 two_ne_zero).trans hℓ2
  have hlog1 : 1 ≤ Real.log ℓin := by
    rw [Real.le_log_iff_exp_le hL0]
    have := Real.exp_one_lt_d9
    linarith
  have hlogL : Real.log ℓin ≤ ℓin := Real.log_le_self hL0.le
  obtain ⟨hjf, hηf⟩ := jFin_facts hL1 hCvol.le hℓ0 hℓ2
  have hjfK : (jfin : ℝ) + 1 ≤ K * Real.log ℓin := by
    have h1 : (jfin : ℝ) ≤ 2 * Cvol * Real.log ℓin + 1 := hjf
    have h2 : (10 + 6 * Cvol) * Real.log ℓin ≤ K * Real.log ℓin := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      have := Nat.cast_nonneg (α := ℝ) qStar
      linarith
    have h3 := mul_nonneg hCvol.le (show 0 ≤ Real.log ℓin by linarith)
    linarith
  have hqm : qStar ≤ qm := Nat.le_add_right _ _
  have hqmK : (qm : ℝ) + 1 ≤ K * Real.log ℓin := by
    have h1 := correctionsFrom_le (t := t) hL1 hCvol.le hℓC
    have h2 : (qm : ℝ) = qStar + 3 * (M8.correctionsFrom ℓ ℓin t : ℝ) := by
      change ((qStar + 3 * M8.correctionsFrom ℓ ℓin t : ℕ) : ℝ) = _
      push_cast
      ring
    have h3 : ((qStar : ℝ) + 10) * 1 ≤ ((qStar : ℝ) + 10) * Real.log ℓin :=
      mul_le_mul_of_nonneg_left hlog1 (by positivity)
    have h4 : K * Real.log ℓin = ((qStar : ℝ) + 10) * Real.log ℓin + 6 * Cvol * Real.log ℓin := by
      rw [hK]
      ring
    linarith
  -- `R`
  set R : ℝ := M8.radius ℓin with hRdef
  have hRsmall : R ≤ ℓin ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hR1 : 1 ≤ R := Real.one_le_rpow hL1 (by positivity)
  have hR0 : 0 < R := by linarith
  have hRL : R ≤ ℓin := by
    refine hRsmall.trans ?_
    conv_rhs => rw [← Real.rpow_one ℓin]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  -- the denominators
  have hT1 : 1 ≤ hT := by
    refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by norm_num)
  have hγf := QD.Lib.jumpDenominators_facts (qstar := qStar) hL1 le_rfl hT1
  have hγ : IsDenominatorSeq γ := ⟨fun i => lt_of_lt_of_le one_pos (hγf.1 i), hγf.2.1⟩
  -- the bounds before stopping and (8.7)
  have hall : ∀ i, i ≤ jfin → (∀ x y, ‖block (G i) x y‖ ≤ R ^ 2) ∧ ∀ k : Fin 3 → ℕ, multiIndexAbs k ≤ qm →
      ‖orbDisplaceNorm γ k (G i)‖ ≤ 28 * R * ℓin ^ (1 / 10 ^ 4 : ℝ) * hj i ^ 2 ∧
      ∀ x : Λ, ‖siteProj M x * orbDisplaceNorm γ k (G i)‖ ≤ 5 * R ^ 2 * hj i ∧
        ‖orbDisplaceNorm γ k (G i) * siteProj M x‖ ≤ 5 * R ^ 2 * hj i := by
    intro i hi
    obtain ⟨hup, hGi⟩ := hGs i hi
    have hb := hbasic M (by exact_mod_cast (le_max_left _ _).trans hM) Θ ℓ hset hcell E hE Λ hcube Λobs hsub hcobs cf
      hcf hdeg 𝒢 hgrid hord H₀ hH₀ hrange hinit g₀ hg₀ t ht0 ht1 qm H hH hstop i hi (gs i) hup
    obtain ⟨hB, hEv, -, -⟩ := hb
    obtain ⟨g', hg', hst⟩ := hstop i hi
    obtain rfl : g' = gs i := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM0 hH hcf0 hdeg ht00 ht11 hg' hup
    obtain ⟨-, -, -, -, htests, -⟩ := hst
    set z := M8.param E ℓ i with hz
    have hblocks : ∀ x y, ‖block (G i) x y‖ ≤ R ^ 2 := fun x y => by
      rw [hGi]
      exact hEv.1 x y
    refine ⟨hblocks, fun k hk => ?_⟩
    have hηi : z.im = M8.eta ℓ i := hzim i
    have hzre : z.re ∈ Set.Icc (min a 0) (max b 0) := param_re_mem hE hsF1.le i
    have hzη1 : z.im ≤ 1 := by
      rw [hηi]
      exact eta_le_one hℓ1 h28 hi
    have hpow := card_pow_le (Λ := Λ) hcube hM1 hL1 hCvol hqpol (show ℓ ^ 2 + (M8.sideLength ℓ : ℝ) ^ 3 + (M : ℝ) ^ 2 ≤
      ℓin ^ Cvol by linarith)
    have hqpol0 : (0 : ℝ) < qpol := lt_of_lt_of_le (by positivity) hqpol
    have hbb : M4.BasicBounds (M8.sideLength ℓ) ℓin R (heightLength (1 - t) z.im)
        (shiftedResolvent H₀ S s₀ z (g₀ i)) (shiftedResolvent H S t z (gs i)) := by
      rw [hηi]
      exact hB
    have hmain := horb ℓin hLL₀ (M8.sideLength ℓ) Λ hcube cf hcf hdeg M hM0 z hzre (by rw [hηi]; exact (hη0 i).le) hzη1
      s₀ sFin t hs₀ hsF hsF1 ht0 ht1 H₀ H (g₀ i) (gs i) hH₀ hH (hg₀ i hi) hup hqpol0 hpow hqs1 qm hqm hbb
      (jumpTests_of_strict htests) k hk
    have ehj : hj i = heightLength (1 - t) z.im := by rw [hηi]
    have eG : G i = shiftedResolvent H S t z (gs i) := hGi
    rw [eG, ehj]
    exact hmain
  -- one step between consecutive parameters
  have hstep : ∀ i, i < jfin → hj (i + 1) ≤ hj i ∧ ∃ d : Λ → ℂ, (∀ x, ‖d x‖ ≤ 3 * R ^ 2 * (hj i ^ 2)⁻¹) ∧
      G i - G (i + 1) = G i * orbDiag d * G (i + 1) := by
    intro i hi
    have e : M8.eta ℓ (i + 1) = 2 * M8.eta ℓ i := by
      rw [M8.eta, M8.eta, pow_succ]
      ring
    have hmono : hj (i + 1) ≤ hj i := by
      refine Real.rpow_le_rpow_of_nonpos (hsum0 i) ?_ (by norm_num)
      have := hη0 i
      linarith
    obtain ⟨hup, hGi⟩ := hGs i hi.le
    obtain ⟨hup', hGi'⟩ := hGs (i + 1) hi
    have hg : ∀ m, m ≤ jfin → IsUpperSolution H S t (M8.param E ℓ m) (gs m) →
        G m = shiftedResolvent H S t (M8.param E ℓ m) (gs m) → ∀ x, ‖gs m x‖ ≤ R ^ 2 := by
      intro m hm hu hGm x
      rw [hu.2.1.2 x, ← hGm]
      exact norm_siteTrace_le hM0 _ x ((hall m hm).1 x x)
    have hz : M8.param E ℓ i - M8.param E ℓ (i + 1) = -(Complex.I * (M8.eta ℓ i : ℂ)) := by
      rw [M8.param, M8.param, e]
      push_cast
      ring
    obtain ⟨d, hd, heq⟩ := resolvent_step (H := H) hcf0 hdeg ht11 hR1 (hη0 i).le hz hup.2.1 hup'.2.1
      (hg i hi.le hup hGi) (hg (i + 1) hi hup' hGi')
    refine ⟨hmono, d, fun x => ?_, ?_⟩
    · rw [hjsq']
      exact hd x
    · rw [hGi, hGi']
      exact heq
  -- the sizes
  set B : ℝ := 28 * R * ℓin ^ (1 / 10 ^ 4 : ℝ) * ℓin ^ 10 with hBdef
  have hlast : ∀ k : Fin 3 → ℕ, multiIndexAbs k ≤ qm → ‖orbDisplaceNorm γ k (G jfin)‖ ≤ B := by
    intro k hk
    refine (((hall jfin le_rfl).2 k hk).1).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hjsq]
    have h1 : ℓin ^ (-10 : ℝ) ≤ 1 - t + M8.eta ℓ jfin := hηf.trans (le_add_of_nonneg_left hτ0.le)
    have h2 := inv_anti₀ (Real.rpow_pos_of_pos hL0 _) h1
    rwa [Real.rpow_neg hL0.le, inv_inv, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
  have hsumB : ((jfin : ℝ) + 1) * (Cq qStar * (3 * R ^ 2)) + (ℓin ^ 12)⁻¹ * B ≤ ℓin ^ 2 :=
    sum_le h28 hR0.le hRsmall (by linarith) (hCq0 qStar).le hLC hjfK
  have hcount : ∀ (Ps : Finset ℕ) (Ks : Finset (Fin 3 → ℕ)), (Ps.card : ℝ) ≤ (jfin : ℝ) + 1 →
      (Ks.card : ℝ) ≤ ((qm : ℝ) + 1) ^ 3 → (Ps.card : ℝ) * Ks.card * (50 * R ^ 4) ≤ ℓin ^ 12 := by
    intro Ps Ks h1 h2
    have hKl : K * Real.log ℓin ≤ K * ℓin := mul_le_mul_of_nonneg_left hlogL (by linarith)
    exact count_le hL1 hR0.le hRL (by linarith) hL50 (Nat.cast_nonneg _) (h1.trans (hjfK.trans hKl))
      (h2.trans (pow_le_pow_left₀ (by positivity) (hqmK.trans hKl) 3))
  -- the coefficients
  have hcoef : ∀ k : Fin 3 → ℕ, multiIndexAbs k ≤ qm → ∑ a ∈ Finset.Iic k, splitCoeff γ a (k - a) 0 ≤ Cq qStar :=
    fun k hk => (hco.2 ℓin (by linarith) hT (by linarith) qStar qm hqs1 k hk).2.1
  have hends : ∀ (Ps : Finset ℕ) (Ks : Finset (Fin 3 → ℕ)) (k : Fin 3 → ℕ), multiIndexAbs k ≤ qm →
      (∀ i, j ≤ i → i ≤ jfin → i ∈ Ps) → (∀ k', k' ≤ k → k' ∈ Ks) → (∀ i ∈ Ps, i ≤ jfin) →
      (∀ k' ∈ Ks, multiIndexAbs k' ≤ qm) → (Ps.card : ℝ) ≤ (jfin : ℝ) + 1 → (Ks.card : ℝ) ≤ ((qm : ℝ) + 1) ^ 3 →
      let Pm := isq (M8.weightMatrix Ps Ks ℓin γ hj G)
      let A := orbDisplaceNorm γ k (G j)
      matOpNorm (A * Pm) ≤ hj j ∧ matOpNorm (Pm * A) ≤ hj j ∧ matOpNorm (Pm * A * Pm) ≤ ℓin ^ (2 : ℕ) ∧
        ∀ x : Λ, matOpNorm (siteProj M x * A * Pm) + matOpNorm (Pm * A * siteProj M x) ≤ ℓin ^ (9 : ℕ) := by
    intro Ps Ks k hk hP1 hK1 hP2 hK2 hPc hKc
    exact ends split hjle hγ k hP1 hK1 hjpos hR1 (by linarith) (hcoef k hk) (fun i _ hi => hstep i hi) (hlast k hk) hsumB
      (fun i hi k' hk' x => ((hall i (hP2 i hi)).2 k' (hK2 k' hk')).2 x) (hcount Ps Ks hPc hKc)
  have habs : ∀ k' k : Fin 3 → ℕ, k' ≤ k → multiIndexAbs k' ≤ multiIndexAbs k := fun k' k h =>
    Finset.sum_le_sum fun i _ => h i
  have hcardO : ∀ q, q ≤ qm → ((M8.ordersUpTo q).card : ℝ) ≤ ((qm : ℝ) + 1) ^ 3 := by
    intro q hq
    have h1 := (card_ordersUpTo_le q).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hq 1) 3)
    exact_mod_cast h1
  refine ⟨fun k hk => ?_, ?_⟩
  · have hk' := QD.Lib.OrdersUpTo.mem_ordersUpTo.1 hk
    refine hends (Finset.range (jfin + 1)) (M8.ordersUpTo (qm - 3)) k (hk'.trans (Nat.sub_le _ _))
      (fun i _ hi => Finset.mem_range.2 (by omega))
      (fun k' h => QD.Lib.OrdersUpTo.mem_ordersUpTo.2 ((habs k' k h).trans hk'))
      (fun i hi => Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      (fun k' h => (QD.Lib.OrdersUpTo.mem_ordersUpTo.1 h).trans (Nat.sub_le _ _)) ?_ (hcardO _ (Nat.sub_le _ _))
    rw [Finset.card_range, Nat.cast_add_one]
  · have h00 : multiIndexAbs (0 : Fin 3 → ℕ) = 0 := by simp [multiIndexAbs]
    refine hends (Finset.Icc j jfin) {0} 0 (h00 ▸ Nat.zero_le _) (fun i h1 h2 => Finset.mem_Icc.2 ⟨h1, h2⟩)
      (fun k' h => Finset.mem_singleton.2 (le_antisymm h fun _ => Nat.zero_le _)) (fun i hi => (Finset.mem_Icc.1 hi).2)
      (fun k' h => by rw [Finset.mem_singleton.1 h, h00]; exact Nat.zero_le _) ?_ ?_
    · have h1 : (Finset.Icc j jfin).card ≤ jfin + 1 := by
        rw [Nat.card_Icc]
        omega
      exact_mod_cast h1
    · rw [Finset.card_singleton, Nat.cast_one]
      exact one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))

end QD.M8Weight
