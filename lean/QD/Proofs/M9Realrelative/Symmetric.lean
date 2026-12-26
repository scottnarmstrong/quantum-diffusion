module

public import QD.Proofs.M9Realrelative.Step2
public import QD.Lib.LevelGrid
public import QD.Lib.RealFactors
public import QD.Lib.RpowEventually
public import QD.Lib.Resolvent

/-!
# Lemma 14.22, Step 2: application of Lemma 14.14

proof of Lemma 14.22, the deterministic estimate on the event: `‖𝒞⁰ - 𝒰⁰‖_𝒰` is at most the relative norm of the
antisymmetric part plus `𝖾 + C (log J)^{-0.47}`.
-/

@[expose] public section

open Matrix QD.Lib.Cplx
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ENNReal

namespace QD.M9Realrelative

variable {M : ℕ}

/-- The representative of a set of sites. -/
noncomputable def rep (s : Finset Site) : Site :=
  if h : s.Nonempty then h.choose else 0

lemma rep_mem {s : Finset Site} (h : s.Nonempty) : rep s ∈ s := by
  unfold rep
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The cells of a grid of level `ℓ` with `6ℓ ≤ J` have representatives within `J/2` of their sites. -/
lemma exists_cell_rep {Λ : Finset (Fin 3 → ℤ)} {𝒢 : Finpartition Λ} {ℓ : ℕ} (h𝒢 : IsGridOfLevel ℓ Λ 𝒢) {J : ℝ}
    (hℓ : 6 * (ℓ : ℝ) ≤ J) :
    ∃ f : Λ → Λ, (∀ (x : Λ) i, |((x.1 i - (f x).1 i : ℤ) : ℝ)| ≤ J / 2) ∧
      ∀ x y : Λ, cellAverage 𝒢 x y ≠ 0 → f x = f y := by
  have hne : ∀ x : Λ, (𝒢.part x.1).Nonempty := fun x => ⟨x.1, 𝒢.mem_part x.2⟩
  have hmem : ∀ x : Λ, rep (𝒢.part x.1) ∈ Λ := fun x => 𝒢.part_subset _ (rep_mem (hne x))
  refine ⟨fun x => ⟨rep (𝒢.part x.1), hmem x⟩, fun x i => ?_, fun x y h => ?_⟩
  · obtain ⟨a, n, -, P, hP, hparts⟩ := h𝒢
    have hp : 𝒢.part x.1 ∈ 𝒢.parts := 𝒢.part_mem.2 x.2
    rw [hparts, Finset.mem_image] at hp
    obtain ⟨I, hI, hIe⟩ := hp
    have h1 : x.1 i ∈ I i := by
      have hx : x.1 ∈ Fintype.piFinset I := by
        rw [hIe]
        exact 𝒢.mem_part x.2
      exact Fintype.mem_piFinset.1 hx i
    have h2 : rep (𝒢.part x.1) i ∈ I i := by
      have hx : rep (𝒢.part x.1) ∈ Fintype.piFinset I := by
        rw [hIe]
        exact rep_mem (hne x)
      exact Fintype.mem_piFinset.1 hx i
    obtain ⟨⟨u, v, he⟩, -, hc⟩ := hP i (I i) (Fintype.mem_piFinset.1 hI i)
    rw [he, Finset.mem_Icc] at h1 h2
    rw [he, Int.card_Icc] at hc
    have h3 : |x.1 i - rep (𝒢.part x.1) i| ≤ (3 * ℓ : ℕ) := by
      rw [abs_le]
      omega
    have h4 : |((x.1 i - rep (𝒢.part x.1) i : ℤ) : ℝ)| ≤ ((3 * ℓ : ℕ) : ℝ) := by
      exact_mod_cast h3
    refine h4.trans ?_
    push_cast
    linarith
  · have he : 𝒢.part x.1 = 𝒢.part y.1 := by
      by_contra hc
      exact h (ite_eq_right hc)
    exact Subtype.ext (congrArg rep he)

/-- The form of a real matrix at a real vector is at most the operator norm times the square length. -/
lemma abs_real_form_le {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℝ) (x : n → ℝ) :
    |x ⬝ᵥ (R *ᵥ x)| ≤ ‖cplx R‖ * (x ⬝ᵥ x) := by
  set w : EuclideanSpace ℂ n := WithLp.toLp 2 fun i => (x i : ℂ) with hw
  have h1 : ‖w‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [hw]; simp [sq]
  have h2 : inner ℂ w (Matrix.toEuclideanCLM (𝕜 := ℂ) (cplx R) w) = ((x ⬝ᵥ (R *ᵥ x) : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, hw, dotProduct_comm]
    have e : star (fun i => (x i : ℂ)) = fun i => (x i : ℂ) := by
      funext i
      exact Complex.conj_ofReal _
    change star (fun i => (x i : ℂ)) ⬝ᵥ (cplx R *ᵥ fun i => (x i : ℂ)) = _
    rw [e, cplx_mulVec]
    simp [dotProduct]
  have h3 := norm_inner_le_norm (𝕜 := ℂ) w (Matrix.toEuclideanCLM (𝕜 := ℂ) (cplx R) w)
  rw [h2, Complex.norm_real, Real.norm_eq_abs] at h3
  refine h3.trans ?_
  rw [← h1, Matrix.cstar_norm_def]
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans_eq ?_
  ring

/-- A real symmetric matrix within `1/2` of the identity lies between `1/2` and `2`. -/
lemma posSemidef_of_norm_sub_one {n : Type*} [Fintype n] [DecidableEq n] {Pm : Matrix n n ℝ} (hs : Pmᵀ = Pm)
    (h : ‖cplx Pm - 1‖ ≤ 1 / 2) :
    (Pm - (1 / 2 : ℝ) • 1).PosSemidef ∧ ((2 : ℝ) • 1 - Pm).PosSemidef := by
  have hf : ∀ x : n → ℝ, |x ⬝ᵥ ((Pm - 1) *ᵥ x)| ≤ 1 / 2 * (x ⬝ᵥ x) := fun x => by
    refine (abs_real_form_le _ _).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · rwa [cplx_sub, cplx_one]
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hh : ∀ A : Matrix n n ℝ, Aᵀ = A → (∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)) → A.PosSemidef := fun A hA hq => by
    refine posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun x => ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hA]
    · rw [star_trivial]
      exact hq x
  have e : ∀ (a b : ℝ) (x : n → ℝ), x ⬝ᵥ ((a • (1 : Matrix n n ℝ) + b • (Pm - 1)) *ᵥ x) =
      a * (x ⬝ᵥ x) + b * (x ⬝ᵥ ((Pm - 1) *ᵥ x)) := fun a b x => by
    rw [add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
  constructor
  · refine hh _ (by rw [transpose_sub, transpose_smul, transpose_one, hs]) fun x => ?_
    have e1 : Pm - (1 / 2 : ℝ) • 1 = (1 / 2 : ℝ) • (1 : Matrix n n ℝ) + (1 : ℝ) • (Pm - 1) := by module
    rw [e1, e]
    have := abs_le.1 (hf x)
    linarith [this.1]
  · refine hh _ (by rw [transpose_sub, transpose_smul, transpose_one, hs]) fun x => ?_
    have e1 : (2 : ℝ) • (1 : Matrix n n ℝ) - Pm = (1 : ℝ) • (1 : Matrix n n ℝ) + (-1 : ℝ) • (Pm - 1) := by module
    rw [e1, e]
    have h1 := abs_le.1 (hf x)
    have h2 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith [h1.2]

/-! ### The displacements of `𝒞⁰` and `𝒰⁰` -/

/-- `W = τ(1 + τ - S)⁻¹` is `(1 - s) K_s` at the time `s = (1 + τ)⁻¹`, hence has bounded displacements. -/
lemma DB_reference {Λ : Finset (Fin 3 → ℤ)} {S : Matrix Λ Λ ℝ} {E τ J bK : ℝ} (hE4 : E ^ 2 ≤ 4) (hJ0 : 0 < J)
    (hτ : τ = J ^ (-2 : ℝ)) (hτ1 : τ ≤ 1) (hBu : IsUnit (((1 + τ : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) - cplx S))
    (hkern : ∀ s : ℝ, 0 ≤ s → s < 1 → J ≤ heightLength (1 - s) 0 → heightLength (1 - s) 0 ≤ 2 * J →
      DB J bK (((1 - s : ℝ) : ℂ) • walkKernel S s (mscBoundary E) (conj (mscBoundary E)))) :
    DB J bK ((τ : ℂ) • (((1 + τ : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) - cplx S)⁻¹) := by
  have hτ0 : 0 < τ := by
    rw [hτ]
    exact Real.rpow_pos_of_pos hJ0 _
  set B := ((1 + τ : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) - cplx S with hB
  set s' : ℝ := (1 + τ)⁻¹ with hs'
  have h1τ : (0 : ℝ) < 1 + τ := by linarith
  have hs'0 : 0 ≤ s' := inv_nonneg.2 h1τ.le
  have hs'1 : s' < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h1s : 1 - s' = τ / (1 + τ) := by
    rw [hs']
    field_simp
    ring
  have hτ' : 0 < 1 - s' := by linarith
  have hh' : heightLength (1 - s') 0 = J * (1 + τ) ^ (1 / 2 : ℝ) := by
    have e1 : τ ^ (-(1 / 2 : ℝ)) = J := by
      rw [hτ, ← Real.rpow_mul hJ0.le]
      norm_num
    rw [heightLength, add_zero, h1s, Real.div_rpow hτ0.le h1τ.le, e1, Real.rpow_neg h1τ.le, div_inv_eq_mul]
  have h2 : (1 : ℝ) ≤ (1 + τ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h3 : (1 + τ) ^ (1 / 2 : ℝ) ≤ 2 := by
    have h4 : (1 + τ) ^ (1 / 2 : ℝ) ≤ (1 + τ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h4
    linarith
  have h := hkern s' hs'0 hs'1 (by rw [hh']; exact le_mul_of_one_le_right hJ0.le h2)
    (by rw [hh', mul_comm 2]; exact mul_le_mul_of_nonneg_left h3 hJ0.le)
  have e : ((1 - s' : ℝ) : ℂ) • walkKernel S s' (mscBoundary E) (conj (mscBoundary E)) = (τ : ℂ) • B⁻¹ := by
    have hl : walkLambda (mscBoundary E) (conj (mscBoundary E)) = 1 := by
      rw [walkLambda, Complex.mul_conj, Complex.normSq_eq_norm_sq, QD.Lib.BranchRegularity.norm_mscBoundary hE4]
      simp
    have hs'c : (s' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero h1τ.ne')
    have e1 : (1 : Matrix Λ Λ ℂ) - (s' : ℂ) • cplx S = (s' : ℂ) • B := by
      have h5 : (s' : ℂ) * ((1 + τ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, hs', inv_mul_cancel₀ h1τ.ne', Complex.ofReal_one]
      rw [hB, smul_sub, smul_smul, h5, one_smul]
    have e2 : ((s' : ℂ) • B)⁻¹ = (s' : ℂ)⁻¹ • B⁻¹ := by
      refine inv_eq_left_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs'c, one_smul,
        nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hBu)]
    have e3 : ((1 - s' : ℝ) : ℂ) * (s' : ℂ)⁻¹ = (τ : ℂ) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, h1s, hs', inv_inv, div_mul_cancel₀ _ h1τ.ne']
    rw [walkKernel, hl, one_smul, e1, e2, smul_smul, e3]
  rwa [e] at h

/-- The displacements of the transfer `𝓕`. -/
lemma DB_transfer {Λ : Finset (Fin 3 → ℤ)} {S : Matrix Λ Λ ℝ} {J τ bX Cv : ℝ} {X : Matrix Λ Λ ℂ} (hS : DB J 1 (cplx S))
    (hX : DB J bX ((τ : ℂ) • X)) (hunit : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))))
    (hVb : ‖(1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹‖ ≤ Cv) :
    DB J (1 + 2 ^ 200 * (invC (1 + 2 ^ 200 * (bX * 2)) Cv * bX)) (transfer S τ X) := by
  have hL : DB J 2 (1 - cplx S) := (DB_one.sub hS).mono (by norm_num)
  have hA : DB J (1 + 2 ^ 200 * (bX * 2)) (1 + (τ : ℂ) • (X * (1 - cplx S))) := by
    have h := DB_one.add (hX.mul hL)
    rwa [Matrix.smul_mul] at h
  exact DB_one.sub ((hA.inv hunit hVb).mul hX)

/-- The displacements of the reference form `𝒰 = 𝒫 - τ𝒫(1 - S + τ𝒫)⁻¹𝒫`. -/
lemma DB_form {Λ : Finset (Fin 3 → ℤ)} {S : Matrix Λ Λ ℝ} {J τ bK bP : ℝ} {P : Matrix Λ Λ ℂ} (hτ0 : 0 < τ)
    (hSn : ‖cplx S‖ ≤ 1) (hP : DB J bP P) (hP1 : ‖P - 1‖ ≤ 1 / 2)
    (hW : IsUnit (((1 + τ : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) - cplx S) →
      DB J bK ((τ : ℂ) • (((1 + τ : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) - cplx S)⁻¹)) :
    DB J (bP + 2 ^ 200 * (2 ^ 200 * (bP * (2 ^ 200 * (invC (1 + 2 ^ 200 * (bK * (bP + 1))) 2 * bK))) * bP))
      (generalMinForm S τ P) := by
  set B := ((1 + τ : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) - cplx S with hB
  have hBn : ‖((1 + τ : ℝ) : ℂ)‖ = 1 + τ := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  obtain ⟨hBu, hBinv⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le (a := ((1 + τ : ℝ) : ℂ)) hSn (by rw [hBn]; linarith)
  rw [hBn, add_sub_cancel_left, ← hB] at hBinv
  rw [← hB] at hBu
  have hDW := hW hBu
  set W := (τ : ℂ) • B⁻¹ with hWe
  have hWn : ‖W‖ ≤ 1 := by
    rw [hWe, norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
    exact (mul_le_mul_of_nonneg_left hBinv hτ0.le).trans_eq (mul_inv_cancel₀ hτ0.ne')
  have hWP : ‖W * (P - 1)‖ ≤ 1 / 2 :=
    (norm_mul_le _ _).trans ((mul_le_mul hWn hP1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  set A := 1 + W * (P - 1) with hA
  have hAu : IsUnit A := by
    have h1 := isUnit_one_sub_of_norm_lt_one (x := -(W * (P - 1))) (by rw [norm_neg]; linarith)
    rwa [sub_neg_eq_add] at h1
  have hAi : ‖A⁻¹‖ ≤ 2 := by
    have h := QD.Lib.RealFactors.norm_inv_le_of_near (A := A) (B := 1) (Bi := 1) (b := 1) (e := 1 / 2) hAu
      (Matrix.one_mul _) norm_one_le (by rw [hA, sub_add_cancel_left, norm_neg]; exact hWP) (by norm_num)
    rwa [mul_one] at h
  have hDA : DB J (1 + 2 ^ 200 * (bK * (bP + 1))) A := DB_one.add (hDW.mul (hP.sub DB_one))
  have hDV := hDA.inv hAu hAi
  have hres : (τ : ℂ) • (1 - cplx S + (τ : ℂ) • P)⁻¹ = A⁻¹ * W := by
    have e1 : 1 - cplx S + (τ : ℂ) • P = B * A := by
      have e2 : B * W = (τ : ℂ) • 1 := by
        rw [hWe, Matrix.mul_smul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hBu)]
      rw [hA, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, e2, Matrix.smul_mul, Matrix.one_mul, hB, smul_sub]
      push_cast
      rw [add_smul, one_smul]
      abel
    rw [e1, Matrix.mul_inv_rev, hWe, Matrix.mul_smul]
  have hUe : generalMinForm S τ P = P - P * (A⁻¹ * W) * P := by
    rw [generalMinForm, ← hres, Matrix.mul_smul, Matrix.smul_mul]
  rw [hUe]
  exact hP.sub ((hP.mul (hDV.mul hDW)).mul hP)

/-- A transform within `1/5` of the identity has `‖TᵗT - 1‖ ≤ 1/2`. -/
lemma norm_formP_sub_one {n : Type*} [Fintype n] [DecidableEq n] {T : Matrix n n ℂ} (hT : ‖T - 1‖ ≤ 1 / 5) :
    ‖formP T - 1‖ ≤ 1 / 2 := by
  have e : formP T - 1 = (T - 1)ᵀ * (T - 1) + (T - 1)ᵀ + (T - 1) := by
    rw [formP, transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
      Matrix.one_mul, Matrix.one_mul]
    abel
  have h1 : ‖(T - 1)ᵀ‖ ≤ 1 / 5 := (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans hT
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul h1 hT (norm_nonneg _) (by norm_num))) h1)) hT).trans (by norm_num))

/-- **The displacements of `𝒞⁰` and `𝒰⁰`** are bounded uniformly in the cube. -/
lemma exists_DB_forms (hmult : QD.M9MultiplierClaim.Stmt) (hwalk : QD.M1Walk.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) {Eb : ℝ} (hE0 : 0 ≤ Eb) (hE2 : Eb < 2) (Cv : ℝ) (hCv : 0 ≤ Cv) :
    ∃ bC bU : ℝ, 0 ≤ bC ∧ 0 ≤ bU ∧ ∀ J : ℝ, 4 ≤ J → ∀ (a₀ : Fin 3 → ℤ) (n : ℕ), J ^ (10 : ℝ) ≤ n →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ E : ℝ, |E| ≤ Eb →
      ∀ (T X : Matrix (cube a₀ n) (cube a₀ n) ℂ) (f : cube a₀ n → cube a₀ n),
      let S := walkMatrix c (cube a₀ n)
      let τ := tauOf J
      (∀ (x : cube a₀ n) i, |((x.1 i - (f x).1 i : ℤ) : ℝ)| ≤ J / 2) → (∀ x y, f x ≠ f y → (T - 1) x y = 0) →
      ‖T - 1‖ ≤ 1 / 5 → IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))) →
      ‖(1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹‖ ≤ Cv → ‖(τ : ℂ) • X‖ ≤ Cv →
      (∀ i, displacementError τ 0 i X (walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤ 1 / 5) →
      DB J bC (comparisonC T (transfer S τ X)) ∧ DB J bU (generalMinForm S τ (formP T)) := by
  obtain ⟨κ, hκ1, hκ⟩ := exists_interp hmult
  obtain ⟨bK, hbK, hK⟩ := exists_DB_kernel hwalk hc0 hc1 hE0 hE2
  obtain ⟨t, ht, htt⟩ : ∃ t : ℝ, 0 ≤ t ∧ (2 : ℝ) ^ 200 = t := ⟨_, pow_nonneg zero_le_two _, rfl⟩
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ1
  set bX : ℝ := κ * (Cv + bK + 1 / 5) + bK with hbX
  set bF : ℝ := 1 + t * (invC (1 + t * (bX * 2)) Cv * bX) with hbF
  set bT : ℝ := t * (1 / 5) + 1 with hbT
  set bP : ℝ := t * (bT * bT) with hbP
  have hbX0 : 0 ≤ bX := add_nonneg (mul_nonneg hκ0 (by linarith)) hbK
  have hbI : 0 ≤ invC (1 + t * (bX * 2)) Cv :=
    invC_nonneg (add_nonneg zero_le_one (mul_nonneg ht (mul_nonneg hbX0 zero_le_two))) hCv
  have hbF0 : 0 ≤ bF := add_nonneg zero_le_one (mul_nonneg ht (mul_nonneg hbI hbX0))
  have hbT0 : 0 ≤ bT := add_nonneg (mul_nonneg ht (by norm_num)) zero_le_one
  have hbP0 : 0 ≤ bP := mul_nonneg ht (mul_nonneg hbT0 hbT0)
  have hbW : 0 ≤ invC (1 + t * (bK * (bP + 1))) 2 :=
    invC_nonneg (add_nonneg zero_le_one (mul_nonneg ht (mul_nonneg hbK (by linarith)))) zero_le_two
  refine ⟨t * (t * (bT * bF) * bT), bP + t * (t * (bP * (t * (invC (1 + t * (bK * (bP + 1))) 2 * bK))) * bP),
    mul_nonneg ht (mul_nonneg (mul_nonneg ht (mul_nonneg hbT0 hbF0)) hbT0),
    add_nonneg hbP0 (mul_nonneg ht (mul_nonneg (mul_nonneg ht (mul_nonneg hbP0 (mul_nonneg ht
      (mul_nonneg hbW hbK)))) hbP0)), ?_⟩
  intro J hJ4 a₀ n hJn c hc hdeg E hE T X f S τ hf hTcell hT hunit hVb hτX hdisp
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJ0 : (0 : ℝ) < J := by linarith
  have hτ : τ = J ^ (-2 : ℝ) := rfl
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hJ0 _
  have hτ1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hsτ : 1 - timeOf J = τ := sub_sub_cancel 1 _
  have hs0 : 0 ≤ timeOf J := sub_nonneg.2 hτ1
  have hs1 : timeOf J < 1 := by linarith
  have hcc : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hnn : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg hcc hdeg
  have hSsym : ∀ x y, S x y = S y x := QD.Lib.Walk.walkMatrix_symm
  have hSn : ‖cplx S‖ ≤ 1 :=
    QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic S hSsym hnn QD.Lib.Walk.walkMatrix_row_sum
  have hDS : DB J 1 (cplx S) :=
    DB_walk hJ1 hnn hSsym QD.Lib.Walk.walkMatrix_row_sum QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero
  have h2J : 2 * J ≤ n := by
    have h1 : J ^ (2 : ℝ) ≤ J ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    rw [Real.rpow_two] at h1
    nlinarith
  have hkern : ∀ s : ℝ, 0 ≤ s → s < 1 → J ≤ heightLength (1 - s) 0 → heightLength (1 - s) 0 ≤ 2 * J →
      DB J bK (((1 - s : ℝ) : ℂ) • walkKernel S s (mscBoundary E) (conj (mscBoundary E))) := fun s h0 h1 h2 h3 =>
    hK a₀ n c hc hdeg E hE s J h0 h1 hJ1 h2 h3 h2J
  have hh : heightLength τ 0 = J := heightLength_tau hJ0
  set K := walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E)) with hKdef
  have hDK : DB J bK ((τ : ℂ) • K) := by
    have h := hkern (timeOf J) hs0 hs1 (by rw [hsτ, hh]) (by rw [hsτ, hh]; linarith)
    rwa [hsτ] at h
  have hDX : DB J bX ((τ : ℂ) • X) := by
    have h2 : ‖(τ : ℂ) • (X - K)‖ ≤ Cv + bK := by
      rw [smul_sub]
      exact (norm_sub_le _ _).trans (add_le_add hτX hDK.norm_le)
    have h1 : DB J (κ * (Cv + bK + 1 / 5)) ((τ : ℂ) • (X - K)) := by
      refine hκ (cube a₀ n) J _ _ _ hJ0 h2 fun i => ?_
      have h3 := hdisp i
      rw [displacementError, hh] at h3
      have e1 : J ^ (-2 : ℝ) = τ := rfl
      have e2 : (Matrix.of fun x y : cube a₀ n => (((x.1 i - y.1 i : ℤ) : ℂ) / (J : ℂ)) ^ Numbers.displacementPower *
          (X - K) x y) = disp J i 200 (X - K) := by
        ext x y
        simp only [disp, du, of_apply, Numbers.displacementPower, Complex.ofReal_div, Complex.ofReal_intCast]
      rw [e1, e2, matOpNorm, ← Matrix.cstar_norm_def] at h3
      rw [disp_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
      exact h3
    have e : (τ : ℂ) • X = (τ : ℂ) • (X - K) + (τ : ℂ) • K := by
      rw [← smul_add, sub_add_cancel]
    rw [e, hbX]
    exact h1.add hDK
  have hDF : DB J bF (transfer S τ X) := by
    have h := DB_transfer (Cv := Cv) hDS hDX hunit hVb
    rwa [htt] at h
  have hDT1 : DB J (t * (1 / 5)) (T - 1) := by
    have h := DB_cells hJ0 f (fun x i => (hf x i).trans (by linarith)) hTcell
    rw [htt] at h
    exact h.mono (mul_le_mul_of_nonneg_left hT ht)
  have hDT : DB J bT T := by
    have h := hDT1.add DB_one
    rwa [sub_add_cancel] at h
  refine ⟨?_, ?_⟩
  · have h := (hDT.transpose.mul hDF).mul hDT
    rw [htt] at h
    exact h
  have hDP : DB J bP (formP T) := by
    have h := hDT.transpose.mul hDT
    rwa [htt] at h
  have h := DB_form (S := S) (bK := bK) hτ0 hSn hDP (norm_formP_sub_one hT) fun hBu =>
    DB_reference (by exact (QD.Lib.RealFactors.msc_im_lower hE hE2).2.2) hJ0 hτ hτ1 hBu hkern
  rwa [htt] at h

/-! ### The real matrices -/

/-- For a real transform and a real two-resolvent matrix, `𝒞` and `𝒰` are real, and `𝒰` is symmetric. -/
lemma real_forms {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) (hS : Sᵀ = S) (τ : ℝ) (T X : Matrix n n ℂ)
    (hT : ∀ x y, (T x y).im = 0) (hX : ∀ x y, (X x y).im = 0) :
    ∃ T0 C0 U0 : Matrix n n ℝ, cplx T0 = T ∧ cplx C0 = comparisonC T (transfer S τ X) ∧
      cplx U0 = generalMinForm S τ (formP T) ∧ U0ᵀ = U0 := by
  have hre : ∀ Z : Matrix n n ℂ, (∀ x y, (Z x y).im = 0) → cplx (Z.map Complex.re) = Z := fun Z h => by
    ext x y
    exact Complex.ext (by simp [cplx]) (by simp [cplx, h x y])
  set T0 : Matrix n n ℝ := T.map Complex.re with hT0
  have hcT : cplx T0 = T := hre T hT
  set X0 : Matrix n n ℝ := X.map Complex.re with hX0
  have hcX : cplx X0 = X := hre X hX
  set P0 : Matrix n n ℝ := T0ᵀ * T0 with hP0
  have hcP : cplx P0 = formP T := by rw [hP0, cplx_mul, cplx_transpose, hcT, formP]
  have hPt : P0ᵀ = P0 := by rw [hP0, transpose_mul, transpose_transpose]
  clear_value P0
  set F0 : Matrix n n ℝ := 1 - (1 + τ • (X0 * (1 - S)))⁻¹ * (τ • X0) with hF0
  have hcF : cplx F0 = transfer S τ X := by
    rw [hF0, cplx_sub, cplx_mul, ← cplx_inv, cplx_add, cplx_smul, cplx_mul, cplx_sub, cplx_smul, cplx_one, hcX]
    rfl
  set U0 : Matrix n n ℝ := P0 - τ • (P0 * (1 - S + τ • P0)⁻¹ * P0) with hU0
  have hcU : cplx U0 = generalMinForm S τ (formP T) := by
    rw [hU0, cplx_sub, cplx_smul, cplx_mul (P0 * (1 - S + τ • P0)⁻¹) P0, cplx_mul P0 (1 - S + τ • P0)⁻¹, ← cplx_inv,
      cplx_add, cplx_sub, cplx_smul, cplx_one, hcP]
    rfl
  refine ⟨T0, T0ᵀ * F0 * T0, U0, hcT, ?_, hcU, ?_⟩
  · rw [cplx_mul, cplx_mul, cplx_transpose, hcT, hcF, comparisonC]
  have hQ : (1 - S + τ • P0)ᵀ = 1 - S + τ • P0 := by
    rw [transpose_add, transpose_sub, transpose_one, hS, transpose_smul, hPt]
  rw [hU0, transpose_sub, transpose_smul, transpose_mul, transpose_mul, transpose_nonsing_inv, hQ, hPt,
    Matrix.mul_assoc]

/-- The range of `TᵗT` for a transform which differs from the identity only within cells. -/
lemma formP_range {Λ : Finset (Fin 3 → ℤ)} {J : ℝ} (hJ0 : 0 ≤ J) (f : Λ → Λ)
    (hf : ∀ (x : Λ) i, |((x.1 i - (f x).1 i : ℤ) : ℝ)| ≤ J / 2) (T0 : Matrix Λ Λ ℝ) (hT : ∀ x y, f x ≠ f y → T0 x y = 0)
    (x y : Λ) (h : J < supDist x.1 y.1) : (T0ᵀ * T0) x y = 0 := by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [transpose_apply]
  by_contra hne
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
  have e1 : f z = f x := by
    by_contra h'
    exact h1 (hT z x h')
  have e2 : f z = f y := by
    by_contra h'
    exact h2 (hT z y h')
  have e3 : f x = f y := e1.symm.trans e2
  have h4 : supDist x.1 y.1 ≤ ⌊J⌋₊ := by
    refine Finset.sup_le fun i _ => Nat.le_floor ?_
    have h5 := abs_le.1 (hf x i)
    have h6 := abs_le.1 (hf y i)
    rw [e3] at h5
    rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast at h5 h6 ⊢
    exact abs_le.2 ⟨by linarith [h5.1, h6.2], by linarith [h5.2, h6.1]⟩
  have h7 : (supDist x.1 y.1 : ℝ) ≤ J := (Nat.cast_le.2 h4).trans (Nat.floor_le hJ0)
  linarith

/-- Side partitions for Lemma 14.14. -/
lemma exists_auxSide {J : ℝ} (hJ : 1 ≤ J) (a₀ : Fin 3 → ℤ) (n : ℕ) (hn : J + 1 ≤ n) :
    ∃ P : (i : Fin 3) → Finpartition (Finset.Icc (a₀ i + 1) (a₀ i + n)), IsAuxSidePartitions J a₀ n P := by
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  set m := ⌈J⌉₊ with hm
  have hm0 : 0 < m := Nat.ceil_pos.2 hJ0
  have hmJ : J ≤ m := Nat.le_ceil _
  have hmJ' : (m : ℝ) < J + 1 := Nat.ceil_lt_add_one hJ0.le
  have hmn : m ≤ n := by
    have h : (m : ℝ) ≤ n := by linarith
    exact_mod_cast h
  refine ⟨fun i => QD.Lib.LevelGrid.sidePartition (a₀ i) n m hm0 hmn, fun i I hI => ?_⟩
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hI
  obtain ⟨h1, h2⟩ := QD.Lib.LevelGrid.card_block (l := a₀ i) (n := n) (t := k) hm0
  refine ⟨⟨_, _, rfl⟩, hmJ.trans (by exact_mod_cast h1), ?_⟩
  have h3 : ((QD.Lib.LevelGrid.block (a₀ i) n m k).card : ℝ) + 1 ≤ 2 * m := by exact_mod_cast h2
  linarith

/-- The relative norm of half of a matrix. -/
lemma relNorm_half_le {n : Type*} [Fintype n] (U Z : Matrix n n ℂ) : relNorm U ((1 / 2 : ℂ) • Z) ≤ relNorm U Z := by
  unfold relNorm
  refine le_sInf fun k hk => sInf_le fun v w => ?_
  refine le_trans ?_ (hk v w)
  rw [smul_mulVec, dotProduct_smul, enorm_smul]
  refine mul_le_of_le_one_left zero_le ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 (by norm_num)

/-- **Step 2.** The symmetric real error on the event. -/
theorem step2 (hsym : QD.M9Symmetric.Stmt) (hmult : QD.M9MultiplierClaim.Stmt) (hwalk : QD.M1Walk.Stmt) {cstar : ℝ}
    (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {Eb : ℝ} (hE0 : 0 ≤ Eb) (hE2 : Eb < 2) (Cv : ℝ) (hCv : 0 ≤ Cv) :
    ∃ Cs J₀ : ℝ, 0 ≤ Cs ∧ ∀ J : ℝ, J₀ ≤ J → ∀ (a₀ : Fin 3 → ℤ) (n : ℕ), J ^ (10 : ℝ) ≤ n →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ E : ℝ, |E| ≤ Eb →
      ∀ (T X : Matrix (cube a₀ n) (cube a₀ n) ℂ) (f : cube a₀ n → cube a₀ n),
      let S := walkMatrix c (cube a₀ n)
      let τ := tauOf J
      let C := comparisonC T (transfer S τ X)
      let U := generalMinForm S τ (formP T)
      (∀ x y, (T x y).im = 0) → (∀ x y, (X x y).im = 0) →
      (∀ (x : cube a₀ n) i, |((x.1 i - (f x).1 i : ℤ) : ℝ)| ≤ J / 2) → (∀ x y, f x ≠ f y → (T - 1) x y = 0) →
      ‖T - 1‖ ≤ 1 / 5 → IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))) →
      ‖(1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹‖ ≤ Cv → ‖(τ : ℂ) • X‖ ≤ Cv →
      (∀ i, displacementError τ 0 i X (walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤ 1 / 5) →
      C *ᵥ (fun _ => 1) = 0 → Cᵀ *ᵥ (fun _ => 1) = 0 → U *ᵥ (fun _ => 1) = 0 →
      ∀ e : ℝ, 0 ≤ e → e ≤ 1 →
      (∀ v : cube a₀ n → ℝ, IsSupportedInBox (J ^ (1.05 : ℝ)) v →
        ‖(fun x => (v x : ℂ)) ⬝ᵥ ((C - U) *ᵥ fun x => (v x : ℂ))‖ ≤
          e * ((fun x => (v x : ℂ)) ⬝ᵥ (U *ᵥ fun x => (v x : ℂ))).re) →
      relNorm U (C - U) ≤ relNorm U (C - Cᵀ) + ENNReal.ofReal (e + Cs * Real.log J ^ (-Numbers.gluingIncrementExp)) := by
  obtain ⟨κs, hκs, hblock⟩ := exists_block_bound hmult
  obtain ⟨bC, bU, hbC, hbU, hDB⟩ := exists_DB_forms hmult hwalk hc0 hc1 hE0 hE2 Cv hCv
  set bY : ℝ := 1 / 2 * (bC + bC) + bU with hbY
  obtain ⟨Cs, J₁, hs⟩ := hsym cstar hc0 hc1 1 (κs * bY)
  refine ⟨|Cs|, max J₁ 4, abs_nonneg _, fun J hJ a₀ n hJn c hc hdeg E hE T X f => ?_⟩
  intro S τ C U hTr hXr hf hTcell hT hunit hVb hτX hdisp hC1 hC1' hU1 e he0 he1 hsupp
  have hJ1 : J₁ ≤ J := (le_max_left _ _).trans hJ
  have hJ4 : (4 : ℝ) ≤ J := (le_max_right _ _).trans hJ
  have hJ1' : (1 : ℝ) ≤ J := by linarith
  have hJ0 : (0 : ℝ) < J := by linarith
  obtain ⟨hDC, hDU⟩ := hDB J hJ4 a₀ n hJn c hc hdeg E hE T X f hf hTcell hT hunit hVb hτX hdisp
  set Yc := (1 / 2 : ℂ) • (C + Cᵀ) - U with hYc
  have hDY : DB J bY Yc := by
    have h := ((hDC.add hDC.transpose).smul (1 / 2 : ℂ)).sub hDU
    have e : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rwa [e] at h
  have hSsym : Sᵀ = S := by
    ext x y
    rw [transpose_apply]
    exact QD.Lib.Walk.walkMatrix_symm y x
  obtain ⟨T0, C0, U0, hcT, hcC, hcU, hU0t⟩ := real_forms S hSsym τ T X hTr hXr
  change cplx C0 = C at hcC
  change cplx U0 = U at hcU
  set P0 : Matrix (cube a₀ n) (cube a₀ n) ℝ := T0ᵀ * T0 with hP0
  have hcP : cplx P0 = formP T := by rw [hP0, cplx_mul, cplx_transpose, hcT, formP]
  set Y : Matrix (cube a₀ n) (cube a₀ n) ℝ := (1 / 2 : ℝ) • (C0 + C0ᵀ) - U0 with hY
  have hcY : cplx Y = Yc := by
    rw [hY, cplx_sub, cplx_smul, cplx_add, cplx_transpose, hcC, hcU, hYc]
    norm_num
  have hUY : generalMinForm S τ (cplx P0) = U := by rw [hcP]
  have h10 : J + 1 ≤ n := by
    have h1 : J ^ (2 : ℝ) ≤ J ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1' (by norm_num)
    rw [Real.rpow_two] at h1
    nlinarith
  obtain ⟨Ps, haux⟩ := exists_auxSide hJ1' a₀ n h10
  have hPm := posSemidef_of_norm_sub_one (Pm := P0) (by rw [hP0, transpose_mul, transpose_transpose])
    (by rw [hcP]; exact norm_formP_sub_one hT)
  have hrange : ∀ x y : cube a₀ n, 1 * J < supDist x.1 y.1 → P0 x y = 0 := fun x y h => by
    have hT0c : ∀ z w, f z ≠ f w → T0 z w = 0 := fun z w h' => by
      have h1 := hTcell z w h'
      have hzw : z ≠ w := fun e => h' (congrArg f e)
      rw [Matrix.sub_apply, one_apply_ne hzw, sub_zero] at h1
      have h2 : cplx T0 z w = 0 := by rw [hcT, h1]
      exact Complex.ofReal_eq_zero.1 h2
    exact formP_range hJ0.le f hf T0 hT0c x y (by rwa [one_mul] at h)
  have hYs : Yᵀ = Y := by
    rw [hY, transpose_sub, transpose_smul, transpose_add, transpose_transpose, add_comm, hU0t]
  have hY1 : Y *ᵥ (fun _ => 1) = 0 := by
    have h : cplx Y *ᵥ (fun _ => 1) = 0 := by
      rw [hcY, hYc, sub_mulVec, smul_mulVec, add_mulVec, hC1, hC1', hU1, add_zero, smul_zero, sub_zero]
    have h' := cplx_mulVec Y (fun _ => (1 : ℝ))
    rw [Complex.ofReal_one, h] at h'
    funext x
    exact Complex.ofReal_eq_zero.1 (congrFun h' x).symm
  have hblocks : ∀ (I I' : Fin 3 → Finset ℤ) (k : Fin 3 → ℤ), IsBoxOffset Ps I I' k →
      matOpNorm (rectRestrict (productBox I) (productBox I') Y) ≤
        κs * bY * (1 + ((Finset.univ.sup fun i => (k i).natAbs : ℕ) : ℝ)) ^ (-200 : ℝ) := fun I I' k hk => by
    refine (matOpNorm_le_cplx _).trans ?_
    have e : cplx (rectRestrict (productBox I) (productBox I') Y) = cut (productBox I) (productBox I') Yc := by
      ext x y
      rw [← hcY]
      simp only [cplx, map_apply, rectRestrict, cut, of_apply]
      split_ifs <;> simp
    rw [e]
    exact hblock J bY a₀ n Ps haux hJ0 Yc hDY I I' k hk
  have hform : ∀ v : cube a₀ n → ℝ, IsSupportedInBox (J ^ (1.05 : ℝ)) v →
      |v ⬝ᵥ (Y *ᵥ v)| ≤
        e * ((fun x => (v x : ℂ)) ⬝ᵥ (generalMinForm S τ (cplx P0) *ᵥ fun x => (v x : ℂ))).re := fun v hv => by
    rw [hUY]
    have h := hsupp v hv
    have e1 : (fun x => (v x : ℂ)) ⬝ᵥ ((C - U) *ᵥ fun x => (v x : ℂ)) = ((v ⬝ᵥ (Y *ᵥ v) : ℝ) : ℂ) := by
      have h1 : ∀ Q : Matrix (cube a₀ n) (cube a₀ n) ℝ,
          (fun x => (v x : ℂ)) ⬝ᵥ (cplx Q *ᵥ fun x => (v x : ℂ)) = ((v ⬝ᵥ (Q *ᵥ v) : ℝ) : ℂ) := fun Q => by
        rw [cplx_mulVec]
        simp [dotProduct]
      have h2 : v ⬝ᵥ (C0ᵀ *ᵥ v) = v ⬝ᵥ (C0 *ᵥ v) := by
        rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
      have h3 : v ⬝ᵥ (Y *ᵥ v) = v ⬝ᵥ ((C0 - U0) *ᵥ v) := by
        rw [hY, sub_mulVec, sub_mulVec, smul_mulVec, add_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul,
          dotProduct_add, h2, smul_eq_mul]
        ring
      rw [h3, ← h1, cplx_sub, hcC, hcU]
    rwa [e1, Complex.norm_real, Real.norm_eq_abs] at h
  have hfin := hs J hJ1 a₀ n hJn c hc hdeg P0 (by rw [hP0, transpose_mul, transpose_transpose]) hrange hPm.1 hPm.2
    Ps haux Y e hYs hY1 hblocks he0 he1 hform
  rw [hUY, hcY] at hfin
  have hsplit : C - U = Yc + (1 / 2 : ℂ) • (C - Cᵀ) := by
    rw [hYc]
    module
  have hlog : 0 ≤ Real.log J ^ (-Numbers.gluingIncrementExp) := Real.rpow_nonneg (Real.log_nonneg hJ1') _
  rw [hsplit, add_comm (relNorm U (C - Cᵀ))]
  refine (QD.Lib.RelNorm.relNorm_add_le _ _ _).trans (add_le_add (hfin.trans (ENNReal.ofReal_le_ofReal ?_))
    (relNorm_half_le _ _))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_abs_self _) hlog)

end QD.M9Realrelative
