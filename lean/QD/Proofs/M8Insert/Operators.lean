module

public import QD.Lib.M8Shared
public import QD.Lib.MatrixNorms
public import QD.Lib.M8Sizes
public import QD.Lib.SqNormMul
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Lemma 13.6: the operator facts

The sum of the box terms whose outer factors have orthogonal ranges except for boxes near each
other (the paper colours the boxes), the rank of the discarded part of a
spectral truncation, and the Hilbert-Schmidt norm of `Ψ^{1/2} Y Ψ^{1/2}` for a matrix `Y` with few nonzero blocks in a row (the
paper's seven shifts and Schur's test).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

namespace QD.M8Insert

/-! ### Sums with orthogonality between distant indices -/

section Near

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {s : Finset ι} {near : ι → ι → Prop}
  [DecidableRel near] {D : ℝ}

/-- A sum of vectors which are orthogonal unless their indices are near, each index having at most `D` near ones. -/
lemma norm_sum_sq_le_of_near (hsymm : ∀ i j, near i j → near j i) (hD : ∀ i ∈ s, ((s.filter (near i)).card : ℝ) ≤ D)
    (x : ι → H) {b : ι → ℝ} (hb : ∀ i ∈ s, ‖x i‖ ≤ b i) (horth : ∀ i ∈ s, ∀ j ∈ s, ¬ near i j → ⟪x i, x j⟫_ℂ = 0) :
    ‖∑ i ∈ s, x i‖ ^ 2 ≤ D * ∑ i ∈ s, b i ^ 2 := by
  have hsq : ∀ i ∈ s, ‖x i‖ ^ 2 ≤ b i ^ 2 := fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hb i hi) 2
  have h1 : ‖∑ i ∈ s, x i‖ ^ 2 ≤ ∑ i ∈ s, ∑ j ∈ s, if near i j then (b i ^ 2 + b j ^ 2) / 2 else 0 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner, map_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [inner_sum, map_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    split_ifs with h
    · have h2 := (RCLike.re_le_norm (⟪x i, x j⟫_ℂ)).trans (norm_inner_le_norm (x i) (x j))
      have h3 := two_mul_le_add_sq ‖x i‖ ‖x j‖
      linarith [hsq i hi, hsq j hj]
    · rw [horth i hi j hj h, map_zero]
  have h2 : ∑ i ∈ s, ∑ j ∈ s, (if near i j then (b i ^ 2 + b j ^ 2) / 2 else 0) =
      ∑ i ∈ s, ((s.filter (near i)).card : ℝ) * b i ^ 2 := by
    have e : ∀ i j, (if near i j then (b i ^ 2 + b j ^ 2) / 2 else 0) =
        (if near i j then b i ^ 2 / 2 else 0) + (if near i j then b j ^ 2 / 2 else 0) := by
      intro i j
      split_ifs <;> ring
    have e2 : ∑ i ∈ s, ∑ j ∈ s, (if near i j then b j ^ 2 / 2 else 0) =
        ∑ i ∈ s, ∑ j ∈ s, (if near i j then b i ^ 2 / 2 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact if_congr ⟨hsymm _ _, hsymm _ _⟩ rfl rfl
    simp_rw [e, Finset.sum_add_distrib]
    rw [e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [h2] at h1
  refine h1.trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hD i hi) (sq_nonneg _)

variable [CompleteSpace H]

/-- The dual bound: contractions with orthogonal ranges for distant indices. -/
lemma sum_norm_adjoint_sq_le (hsymm : ∀ i j, near i j → near j i) (hD0 : 0 ≤ D)
    (hD : ∀ i ∈ s, ((s.filter (near i)).card : ℝ) ≤ D) (g : ι → H →L[ℂ] H) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (horth : ∀ i ∈ s, ∀ j ∈ s, ¬ near i j → ∀ v w, ⟪g i v, g j w⟫_ℂ = 0) (v : H) :
    ∑ i ∈ s, ‖ContinuousLinearMap.adjoint (g i) v‖ ^ 2 ≤ D * ‖v‖ ^ 2 := by
  set a : ι → H := fun i => ContinuousLinearMap.adjoint (g i) v with ha
  set S : ℝ := ∑ i ∈ s, ‖a i‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : S = RCLike.re ⟪v, ∑ i ∈ s, g i (a i)⟫_ℂ := by
    rw [inner_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact congrArg RCLike.re (ContinuousLinearMap.adjoint_inner_left (g i) (a i) v)
  have h2 : ‖∑ i ∈ s, g i (a i)‖ ^ 2 ≤ D * S :=
    norm_sum_sq_le_of_near hsymm hD (fun i => g i (a i))
      (fun i hi => ((g i).le_of_opNorm_le (hg i hi) (a i)).trans_eq (one_mul _))
      (fun i hi j hj h => horth i hi j hj h _ _)
  have h3 : S ≤ ‖v‖ * ‖∑ i ∈ s, g i (a i)‖ := h1.le.trans ((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _))
  have h4 : S * S ≤ (D * ‖v‖ ^ 2) * S := by
    have h5 := mul_le_mul h3 h3 hS0 (by positivity)
    have h6 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖v‖)
    nlinarith
  rcases hS0.eq_or_lt with h | h
  · rw [← h]
    positivity
  · exact le_of_mul_le_mul_right h4 h

end Near

/-- `‖∑ᵢ Fᵢ Tᵢ Gᵢ^*‖ ≤ D θ` for contractions `Fᵢ`, `Gᵢ` with orthogonal ranges for distant indices and `‖Tᵢ‖ ≤ θ`. -/
lemma norm_sum_mul_mul_le {ι n : Type*} [Fintype n] [DecidableEq n] (s : Finset ι) (near : ι → ι → Prop)
    [DecidableRel near] (hsymm : ∀ i j, near i j → near j i) {D θ : ℝ} (hD0 : 0 ≤ D) (hθ : 0 ≤ θ)
    (hD : ∀ i ∈ s, ((s.filter (near i)).card : ℝ) ≤ D) (F T G : ι → Matrix n n ℂ) (hF : ∀ i ∈ s, ‖F i‖ ≤ 1)
    (hG : ∀ i ∈ s, ‖G i‖ ≤ 1) (hT : ∀ i ∈ s, ‖T i‖ ≤ θ) (hFF : ∀ i ∈ s, ∀ j ∈ s, ¬ near i j → (F i)ᴴ * F j = 0)
    (hGG : ∀ i ∈ s, ∀ j ∈ s, ¬ near i j → (G i)ᴴ * G j = 0) : ‖∑ i ∈ s, F i * T i * (G i)ᴴ‖ ≤ D * θ := by
  set e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n) with he
  have hn : ∀ A : Matrix n n ℂ, ‖e A‖ = ‖A‖ := fun A => (Matrix.cstar_norm_def A).symm
  have hadj : ∀ A : Matrix n n ℂ, e Aᴴ = ContinuousLinearMap.adjoint (e A) := fun A => by
    rw [← Matrix.star_eq_conjTranspose, map_star, ContinuousLinearMap.star_eq_adjoint]
  have horth : ∀ (A : ι → Matrix n n ℂ), (∀ i ∈ s, ∀ j ∈ s, ¬ near i j → (A i)ᴴ * A j = 0) →
      ∀ i ∈ s, ∀ j ∈ s, ¬ near i j → ∀ v w, ⟪e (A i) v, e (A j) w⟫_ℂ = 0 := by
    intro A hA i hi j hj h v w
    rw [← ContinuousLinearMap.adjoint_inner_right, ← hadj, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, ← map_mul, hA i hi j hj h, map_zero]
    simp
  rw [← hn, map_sum]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hD0 hθ) fun v => ?_
  set a := fun i => ContinuousLinearMap.adjoint (e (G i)) v with ha
  have h1 : (∑ i ∈ s, e (F i * T i * (G i)ᴴ)) v = ∑ i ∈ s, e (F i) (e (T i) (a i)) := by
    rw [sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, hadj]
    rfl
  have h2 := norm_sum_sq_le_of_near hsymm hD (fun i => e (F i) (e (T i) (a i))) (b := fun i => θ * ‖a i‖)
    (fun i hi => by
      have h3 := (e (F i)).le_of_opNorm_le ((hn _).trans_le (hF i hi)) (e (T i) (a i))
      rw [one_mul] at h3
      exact h3.trans ((e (T i)).le_of_opNorm_le ((hn _).trans_le (hT i hi)) (a i)))
    (fun i hi j hj h => horth F hFF i hi j hj h _ _)
  have h3 : ∑ i ∈ s, ‖a i‖ ^ 2 ≤ D * ‖v‖ ^ 2 :=
    sum_norm_adjoint_sq_le hsymm hD0 hD (fun i => e (G i)) (fun i hi => (hn _).trans_le (hG i hi)) (horth G hGG) v
  have h4 : ∑ i ∈ s, (θ * ‖a i‖) ^ 2 = θ ^ 2 * ∑ i ∈ s, ‖a i‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_pow _ _ _
  rw [h1]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h2.trans ?_)
  rw [h4]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg θ)) hD0).trans_eq ?_
  ring

/-! ### Square roots -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The outer factor `Ψ^{1/2} E S Ψ_Q^{-1/2}` is a contraction when `S^* (E^* Ψ E) S ⪯ Ψ_Q`. -/
lemma norm_outer_le {m : Type*} [Fintype m] [DecidableEq m] {Ψ : Matrix m m ℂ} (hΨ : Ψ.PosDef) {ΨQ : Matrix n n ℂ}
    (hΨQ : ΨQ.PosDef) {E : Matrix m n ℂ} {S : Matrix n n ℂ} (hdom : (ΨQ - Sᴴ * (Eᴴ * Ψ * E) * S).PosSemidef) :
    ‖cfc Real.sqrt Ψ * E * S * cfc (fun x : ℝ => (Real.sqrt x)⁻¹) ΨQ‖ ≤ 1 := by
  obtain ⟨-, hQ, hQQ, -, -, -⟩ := QD.Lib.M8Shared.cfc_sqrt_facts hΨ
  obtain ⟨hP, -, -, -, -, hPWP⟩ := QD.Lib.M8Shared.cfc_sqrt_facts hΨQ
  set Q := cfc Real.sqrt Ψ
  set P := cfc (fun x : ℝ => (Real.sqrt x)⁻¹) ΨQ
  set M := Q * E * S * P with hM
  have e : Mᴴ * M = P * (Sᴴ * (Eᴴ * Ψ * E) * S) * P := by
    rw [hM, ← hQQ]
    simp only [Matrix.conjTranspose_mul, hQ, hP, Matrix.mul_assoc]
  have h1 : Mᴴ * M ≤ 1 := by
    rw [Matrix.le_iff, e, ← hPWP]
    have h2 := hdom.mul_mul_conjTranspose_same P
    rwa [hP, Matrix.mul_sub, Matrix.sub_mul] at h2
  have h3 := CStarAlgebra.norm_le_norm_of_le_of_nonneg h1 (Matrix.posSemidef_conjTranspose_mul_self M).nonneg
  have h4 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one]
    exact QD.Lib.M8Shared.norm_diagonal_le_of zero_le_one fun _ => norm_one.le
  have h5 := h3.trans h4
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← sq] at h5
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (h5.trans_eq (one_pow 2).symm)

/-! ### The spectral truncation -/

/-- The rank of a finite sum is at most the sum of the ranks. -/
lemma rank_sum_le {ι m : Type*} [Fintype m] (s : Finset ι) (A : ι → Matrix m m ℂ) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  have hadd : ∀ B C : Matrix m m ℂ, (B + C).rank ≤ B.rank + C.rank := by
    intro B C
    have h1 : LinearMap.range (B + C).mulVecLin ≤ LinearMap.range B.mulVecLin ⊔ LinearMap.range C.mulVecLin := by
      rintro x ⟨v, rfl⟩
      rw [Matrix.mulVecLin_add, LinearMap.add_apply]
      exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
    exact (Submodule.finrank_mono h1).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hadd _ _).trans (Nat.add_le_add_left ih _)

/-! ### Hilbert-Schmidt norms -/

/-- `‖Ψ^{1/2} Y Ψ^{1/2}‖_HS ≤ ‖Y Ψ‖_HS` for Hermitian `Y` and `Ψ ≻ 0`, as sums of squares of entries. -/
lemma sum_norm_sq_sqrt_conj_le {Ψ Y : Matrix n n ℂ} (hΨ : Ψ.PosDef) (hY : Y.IsHermitian) :
    ∑ i, ∑ j, ‖(cfc Real.sqrt Ψ * Y * cfc Real.sqrt Ψ) i j‖ ^ 2 ≤ ∑ i, ∑ j, ‖(Y * Ψ) i j‖ ^ 2 := by
  obtain ⟨-, hQ, hQQ, -, -, -⟩ := QD.Lib.M8Shared.cfc_sqrt_facts hΨ
  set Q := cfc Real.sqrt Ψ
  set Z := Q * Y * Q with hZ
  set X := Y * Ψ with hX
  have hZH : Zᴴ = Z := by
    rw [hZ]
    simp only [Matrix.conjTranspose_mul, hQ, hY.eq, Matrix.mul_assoc]
  have h1 : (Zᴴ * Z).trace = (X * X).trace := by
    have e : Zᴴ * Z = Q * (Y * Ψ * Y * Q) := by
      rw [hZH, hZ, ← hQQ]
      simp only [Matrix.mul_assoc]
    have e2 : X * X = Y * Ψ * Y * Q * Q := by
      rw [hX, ← hQQ]
      simp only [Matrix.mul_assoc]
    rw [e, e2, Matrix.trace_mul_comm]
  have h2 : ∀ A : Matrix n n ℂ, (Aᴴ * A).trace.re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    intro A
    rw [Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h3 : (X * X).trace.re ≤ ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
    rw [Matrix.trace, Complex.re_sum]
    have h4 : ∀ i, ((X * X).diag i).re ≤ ∑ j, (‖X i j‖ ^ 2 + ‖X j i‖ ^ 2) / 2 := by
      intro i
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_le_sum fun j _ => (Complex.re_le_norm _).trans ?_
      rw [norm_mul]
      have := two_mul_le_add_sq ‖X i j‖ ‖X j i‖
      linarith
    refine (Finset.sum_le_sum fun i _ => h4 i).trans_eq ?_
    simp only [← Finset.sum_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => ‖X j i‖ ^ 2)]
    ring
  rw [← h2, h1]
  exact h3

/-- The rows of `Y Ψ` for a matrix `Y` whose rows meet at most seven sites (proof of Lemma 13.6: the seven shifts).
-/
lemma sum_norm_sq_mul_le_of_nbr {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ} {Y Ψ : Matrix (σ × Fin M) (σ × Fin M) ℂ}
    (hΨ : Ψ.IsHermitian) (nbr : σ → Finset σ) (hcard : ∀ x, (nbr x).card ≤ 7)
    (hY : ∀ p q, q.1 ∉ nbr p.1 → Y p q = 0) {K : ℝ} (hK : ∀ w, ‖Ψ * siteProj M w‖ ^ 2 ≤ K) :
    ∑ p, ∑ r, ‖(Y * Ψ) p r‖ ^ 2 ≤ 7 * K * ∑ p, ∑ q, ‖Y p q‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  set z : σ → σ × Fin M → ℂ := fun w r => ∑ q, (if q.1 = w then Y p q else 0) * Ψ q r with hz
  have h1 : ∀ r, (Y * Ψ) p r = ∑ w ∈ nbr p.1, z w r := by
    intro r
    rw [Matrix.mul_apply, hz, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_mul, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [hY p q h]
  have h2 : ∀ w, ∑ r, ‖z w r‖ ^ 2 ≤ K * ∑ q, (if q.1 = w then ‖Y p q‖ ^ 2 else 0) := by
    intro w
    set v : σ × Fin M → ℂ := fun q => if q.1 = w then conj (Y p q) else 0 with hv
    have e : ∀ r, ‖z w r‖ = ‖((Ψ * siteProj M w) *ᵥ v) r‖ := by
      intro r
      rw [← Complex.norm_conj]
      congr 1
      simp only [hz, map_sum, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [siteProj, Matrix.mul_diagonal, hv, map_mul]
      have hs : conj (Ψ q r) = Ψ r q := hΨ.apply r q
      rw [hs]
      dsimp only
      split_ifs with h
      · rw [mul_one, mul_comm]
      · simp
    have h3 := QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le (Ψ * siteProj M w) v
    have e2 : ∑ q, ‖v q‖ ^ 2 = ∑ q, (if q.1 = w then ‖Y p q‖ ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hv]
      dsimp only
      split_ifs <;> simp
    simp_rw [e]
    rw [e2] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (hK w) (Finset.sum_nonneg fun q _ => by positivity))
  have hK0 : 0 ≤ ∑ q, ‖Y p q‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : ∀ r, ‖(Y * Ψ) p r‖ ^ 2 ≤ 7 * ∑ w ∈ nbr p.1, ‖z w r‖ ^ 2 := by
    intro r
    rw [h1]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact_mod_cast hcard p.1
  refine (Finset.sum_le_sum fun r _ => h3 r).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (Finset.sum_le_sum fun w _ => h2 w).trans ?_
  rw [← Finset.mul_sum]
  rcases isEmpty_or_nonempty σ with h | ⟨⟨w₀⟩⟩
  · exact (h.false p.1).elim
  refine mul_le_mul_of_nonneg_left ?_ ((sq_nonneg _).trans (hK w₀))
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

end QD.M8Insert
