module

public import QD.Proofs.M11Form.Calculus
public import QD.Statements.M1.M1Walk
public import QD.Statements.M2.M2Interp
public import QD.Defs.Setting.Inputs
public import QD.Lib.Displacement
public import QD.Lib.MomentKernel
public import QD.Lib.Schur
public import QD.Lib.BranchRegularity.Margin

/-!
# Lemma 16.5, Step 4: the commutators of `τX⁺` and of `ℰ_τ`

The order-`200` commutator of `τX⁺` with `xᵢ/J` is bounded by the displacement error of (G1) and the moments of the walk kernel
`K⁺` (Lemma 5.5); the intermediate orders are interpolated (Lemma 6.4). `Id - ℰ_τ` is a multiple of the walk kernel at time
`(1 + τ)⁻¹`, whose moments bound its commutators.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M11Form

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The weight `xᵢ/J`. -/
noncomputable def coordW (J : ℝ) (i : Fin 3) (x : Λ) : ℂ := (x.1 i : ℂ) / (J : ℂ)

lemma coordW_sub (J : ℝ) (i : Fin 3) (x y : Λ) :
    coordW J i x - coordW J i y = ((x.1 i - y.1 i : ℤ) : ℂ) / (J : ℂ) := by
  rw [coordW, coordW, Int.cast_sub, sub_div]

lemma norm_coordW_sub_le {J : ℝ} (hJ : 0 < J) (i : Fin 3) (x y : Λ) :
    ‖coordW J i x - coordW J i y‖ ≤ (supDist x.1 y.1 : ℝ) / J := by
  rw [coordW_sub, norm_div, Complex.norm_real, Real.norm_of_nonneg hJ.le]
  refine div_le_div_of_nonneg_right ?_ hJ.le
  have h : (x.1 i - y.1 i).natAbs ≤ supDist x.1 y.1 :=
    Finset.le_sup (f := fun j => (x.1 j - y.1 j).natAbs) (Finset.mem_univ i)
  rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact_mod_cast h

lemma norm_coordW_sub_le_one {J : ℝ} (hJ : 0 < J) (i : Fin 3) {x y : Λ} (h : (supDist x.1 y.1 : ℝ) ≤ J) :
    ‖coordW J i x - coordW J i y‖ ≤ 1 :=
  (norm_coordW_sub_le hJ i x y).trans (div_le_one_of_le₀ h hJ.le)

/-- The bound of the commutators given by the walk moments `Cm`. -/
noncomputable def momBound (Cm : ℝ → ℝ) : ℝ := ∑ k ∈ Finset.range 201, 2 ^ 200 * |Cm k|

lemma momBound_nonneg (Cm : ℝ → ℝ) : 0 ≤ momBound Cm :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (abs_nonneg _)

/-- The moment bounds (5.11) of a kernel at the length `h`, rows and columns. -/
def HasMoments (Cm : ℝ → ℝ) (h : ℝ) (K : Matrix Λ Λ ℂ) : Prop :=
  ∀ m : ℝ, 0 ≤ m →
    (∀ x : Λ, ∑ y, ((supDist x.1 y.1 : ℝ) / h) ^ m * ‖K x y‖ ≤ Cm m * h ^ 2) ∧
    (∀ y : Λ, ∑ x, ((supDist x.1 y.1 : ℝ) / h) ^ m * ‖K x y‖ ≤ Cm m * h ^ 2)

/-- Schur's test: the moments of the walk kernel bound the commutators of `h⁻² K`, for `h ≤ 2J`. -/
lemma dbd_of_moments {Cm : ℝ → ℝ} {J h t : ℝ} {K : Matrix Λ Λ ℂ} (hJ : 0 < J) (hh : 0 < h) (hhJ : h ≤ 2 * J)
    (ht : t * h ^ 2 = 1) (hm : HasMoments Cm h K) (i : Fin 3) : DBd (coordW J i) ((t : ℂ) • K) (momBound Cm) := by
  intro k hk
  have ht0 : 0 < t := pos_of_mul_pos_left (by rw [ht]; exact one_pos) (sq_nonneg h)
  have hb : 2 ^ 200 * |Cm k| ≤ momBound Cm :=
    Finset.single_le_sum (f := fun j : ℕ => 2 ^ 200 * |Cm j|)
      (fun _ _ => mul_nonneg (by positivity) (abs_nonneg _)) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  refine le_trans ?_ hb
  have hentry : ∀ x y : Λ, ‖dpow (coordW J i) k ((t : ℂ) • K) x y‖ ≤
      (t * 2 ^ 200) * (((supDist x.1 y.1 : ℝ) / h) ^ (k : ℝ) * ‖K x y‖) := by
    intro x y
    rw [dpow, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ht0.le, Real.rpow_natCast]
    have h1 : ‖coordW J i x - coordW J i y‖ ≤ 2 * ((supDist x.1 y.1 : ℝ) / h) := by
      refine (norm_coordW_sub_le hJ i x y).trans ?_
      rw [← mul_div_assoc, div_le_div_iff₀ hJ hh]
      exact (mul_le_mul_of_nonneg_left hhJ (Nat.cast_nonneg _)).trans_eq (by ring)
    have h2 : ‖coordW J i x - coordW J i y‖ ^ k ≤ 2 ^ 200 * ((supDist x.1 y.1 : ℝ) / h) ^ k := by
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 k).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk)
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hh.le) _)
    refine (mul_le_mul_of_nonneg_right h2 (mul_nonneg ht0.le (norm_nonneg _))).trans_eq ?_
    ring
  have hsum : ∀ (f : Λ → ℝ), ∑ y, f y ≤ Cm k * h ^ 2 → (t * 2 ^ 200) * ∑ y, f y ≤ 2 ^ 200 * |Cm k| := by
    intro f hf
    refine (mul_le_mul_of_nonneg_left
      (hf.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg h)))
      (mul_nonneg ht0.le (by positivity))).trans_eq ?_
    linear_combination (2 ^ 200 * |Cm k|) * ht
  refine QD.Lib.Schur.norm_le_of_row_col_sum _ (mul_nonneg (by positivity) (abs_nonneg _)) (fun x => ?_) fun y => ?_
  · refine (Finset.sum_le_sum fun y _ => hentry x y).trans ?_
    rw [← Finset.mul_sum]
    exact hsum _ ((hm k (Nat.cast_nonneg k)).1 x)
  · refine (Finset.sum_le_sum fun x _ => hentry x y).trans ?_
    rw [← Finset.mul_sum]
    exact hsum _ ((hm k (Nat.cast_nonneg k)).2 y)

/-- Lemma 5.5 on a cube at a real bulk energy, opposite signs: the kernel exists and has its moments. -/
lemma walk_moments (hMW : QD.M1Walk.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : A < 2) : ∃ Cm : ℝ → ℝ, ∀ (c : Fin 3 → ℤ) (n : ℕ), 1 ≤ n →
      ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      ∀ E : ℝ, |E| ≤ A → ∀ s : ℝ, 0 ≤ s → s < 1 → heightLength (1 - s) 0 ≤ n →
        let S := walkMatrix cf (cube c n)
        let m := mscBoundary E
        IsUnit (walkLambda m (conj m) • (1 : Matrix (cube c n) (cube c n) ℂ) - (s : ℂ) • cplx S) ∧
          HasMoments Cm (heightLength (1 - s) 0) (walkKernel S s m (conj m)) := by
  obtain ⟨C, c', -, -, Cm, h⟩ := hMW cstar hc0 hc12 (-A) A (by linarith) (by linarith) hA 1 le_rfl 1 one_pos
  refine ⟨Cm, fun c n hn cf hcf hdeg E hE s hs0 hs1 hh => ?_⟩
  intro S m
  have hside : ∀ i, boxSide (fun i => c i + 1) (fun i => c i + n) i = n := fun i => by
    unfold boxSide
    ring
  have hle : (fun i => c i + 1) ≤ (fun i => c i + (n : ℤ)) := fun i => by
    change c i + 1 ≤ c i + n
    omega
  obtain ⟨-, -, -, -, hres⟩ := h (cube c n) _ _ n hle rfl (fun i => (hside i).le)
    (fun i => by rw [one_mul, hside]; exact le_of_eq (by simp)) cf hcf hdeg
  have hIcc : E ∈ Set.Icc (-A) A := abs_le.1 hE
  have hr := hres E E 0 hIcc hIcc le_rfl zero_le_one true false s hs0 hs1.le (by rw [add_zero]; linarith)
  simp only [lt_self_iff_false, ite_false, ite_true, Bool.false_eq_true] at hr
  obtain ⟨hu, -, -, hmom⟩ := hr (by rwa [one_mul])
  exact ⟨hu, hmom⟩

/-- `h = τ^{-1/2} = J` at `τ = J^{-2}`. -/
lemma heightLength_tauOf {J : ℝ} (hJ : 0 < J) : heightLength (tauOf J) 0 = J := by
  rw [heightLength, add_zero, tauOf, ← Real.rpow_mul hJ.le]
  norm_num

/-- `Id - ℰ_τ = τ(1 + τ)⁻¹ (Id - (1 + τ)⁻¹S)⁻¹` (proof of Lemma 16.5). -/
lemma energyForm_eq_kernel {S : Matrix Λ Λ ℝ} {τ : ℝ} (hτ : 0 < τ) {m : ℂ} (hm : walkLambda m (conj m) = 1)
    (hu : IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (((1 + τ)⁻¹ : ℝ) : ℂ) • cplx S)) :
    energyForm S τ 0 = 1 - ((τ / (1 + τ) : ℝ) : ℂ) • walkKernel S (1 + τ)⁻¹ m (conj m) := by
  have h1τ : ((1 + τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + τ : ℝ) ≠ 0)
  rw [walkKernel, hm, one_smul]
  rw [hm, one_smul] at hu
  set P := 1 - (((1 + τ)⁻¹ : ℝ) : ℂ) • cplx S with hP
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  set Q := 1 - cplx S + (((0 : ℝ) + τ : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) with hQ
  have hQP : Q = ((1 + τ : ℝ) : ℂ) • P := by
    rw [hQ, hP, smul_sub, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ h1τ, one_smul, zero_add,
      Complex.ofReal_add, Complex.ofReal_one]
    module
  have hQr : Q * (((1 + τ : ℝ) : ℂ)⁻¹ • P⁻¹) = 1 := by
    rw [hQP, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h1τ, one_smul, hPP]
  have hL : 1 - cplx S + ((0 : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) = Q - (τ : ℂ) • 1 := by
    rw [hQ, zero_add, Complex.ofReal_zero, zero_smul, add_zero, add_sub_cancel_right]
  rw [energyForm, ← hQ, hL, Matrix.inv_eq_right_inv hQr, Matrix.sub_mul, hQr, Matrix.smul_mul, Matrix.one_mul,
    smul_smul, Complex.ofReal_div, div_eq_mul_inv]

/-- "`(1 + τ)⁻¹` corresponds to length `√(1 + τ) J`" (proof of Lemma 16.5). -/
lemma heightLength_shift_sq {J : ℝ} (hJ : 1 ≤ J) :
    let h := heightLength (1 - (1 + tauOf J)⁻¹) 0
    0 < h ∧ h ≤ 2 * J ∧ tauOf J / (1 + tauOf J) * h ^ 2 = 1 := by
  intro h
  have hJ0 : 0 < J := one_pos.trans_le hJ
  set τ := tauOf J with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hJ0 _
  have hτ' : 1 - (1 + τ)⁻¹ = τ / (1 + τ) := by
    field_simp
    ring
  have hpos : 0 < τ / (1 + τ) := by positivity
  have hh0 : 0 < h := by
    change 0 < heightLength (1 - (1 + τ)⁻¹) 0
    rw [hτ']
    exact QD.Lib.Moment.heightLength_pos (by rwa [add_zero])
  have hh2 : h ^ 2 = (τ / (1 + τ))⁻¹ := by
    change heightLength (1 - (1 + τ)⁻¹) 0 ^ 2 = _
    rw [hτ', QD.Lib.Moment.heightLength_sq (by rwa [add_zero]), add_zero]
  have hτJ : τ = (J ^ 2)⁻¹ := by
    rw [hτ, tauOf, Real.rpow_neg hJ0.le, Real.rpow_two]
  refine ⟨hh0, le_of_sq_le_sq ?_ (by positivity), by rw [hh2, mul_inv_cancel₀ hpos.ne']⟩
  have hτ1 : τ ≤ 1 := by
    rw [hτJ]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hJ)
  have h1 : τ * J ^ 2 = 1 := by
    rw [hτJ]
    exact inv_mul_cancel₀ (pow_pos hJ0 2).ne'
  rw [hh2, inv_div, div_le_iff₀ hτ0]
  nlinarith

/-- The commutators of `ℰ_τ` through order `200` (proof of Lemma 16.5). -/
lemma dbd_energyForm {Cm : ℝ → ℝ} {J : ℝ} (hJ : 1 ≤ J) {S : Matrix Λ Λ ℝ} {m : ℂ} (hm : walkLambda m (conj m) = 1)
    (hu : IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (((1 + tauOf J)⁻¹ : ℝ) : ℂ) • cplx S))
    (hmom : HasMoments Cm (heightLength (1 - (1 + tauOf J)⁻¹) 0) (walkKernel S (1 + tauOf J)⁻¹ m (conj m)))
    (i : Fin 3) : DBd (coordW J i) (energyForm S (tauOf J) 0) (1 + momBound Cm) := by
  have hJ0 : 0 < J := one_pos.trans_le hJ
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  obtain ⟨hh0, hhJ, ht⟩ := heightLength_shift_sq hJ
  have hK := dbd_of_moments hJ0 hh0 hhJ ht hmom i
  rw [energyForm_eq_kernel hτ0 hm hu]
  exact (dbd_one _).sub hK

/-- The displacement error of (G1) is the order-`200` commutator of `τ(X - K)`. -/
lemma displacementError_eq_dpow {J : ℝ} (hJ : 0 < J) (i : Fin 3) (X K : Matrix Λ Λ ℂ) :
    displacementError (tauOf J) 0 i X K = tauOf J * ‖dpow (coordW J i) 200 (X - K)‖ := by
  have h1 : heightLength (tauOf J) 0 ^ (-2 : ℝ) = tauOf J := by
    rw [heightLength_tauOf hJ, tauOf]
  have h2 : (Matrix.of fun x y : Λ => ((((x.1 i - y.1 i : ℤ) : ℂ) / (heightLength (tauOf J) 0 : ℂ)) ^
      Numbers.displacementPower * (X - K) x y)) = dpow (coordW J i) 200 (X - K) := by
    ext x y
    rw [dpow, Matrix.of_apply, Matrix.of_apply, coordW_sub, heightLength_tauOf hJ, Numbers.displacementPower]
  rw [displacementError, h1, h2]
  rfl

/-- "For the intermediate orders use (16.11) and interpolation of displacements" (proof of Lemma 16.5): orders `0` and `200`
bound every order through `200`. -/
lemma dbd_interp (hMI : QD.M2Interp.Stmt) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Λ : Finset (Fin 3 → ℤ)) (J β : ℝ), 0 < J →
    ∀ Z : Matrix Λ Λ ℂ, ‖Z‖ ≤ β → (∀ j : Fin 3, ‖dpow (coordW J j) 200 Z‖ ≤ β) →
      ∀ i, DBd (coordW J i) Z (C * β) := by
  obtain ⟨C, hC, h⟩ := hMI 200 (by norm_num)
  refine ⟨max C 1, le_max_right _ _, fun Λ J β hJ Z h0 h200 i k hk => ?_⟩
  have hβ : 0 ≤ β := (norm_nonneg _).trans h0
  have hCβ : β ≤ max C 1 * β := le_mul_of_one_le_left hβ (le_max_right _ _)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [dpow_zero]
    exact h0.trans hCβ
  rcases hk.lt_or_eq with hk200 | rfl
  swap
  · exact (h200 i).trans hCβ
  set D : Fin 3 → ℕ → Matrix Λ Λ ℂ := fun j q =>
    Matrix.of fun x y => (displacementMonomial (Pi.single j q) (x.1 - y.1) : ℂ) * Z x y with hD
  have hDd : ∀ (j : Fin 3) (q : ℕ), D j q = ((J : ℂ) ^ q) • dpow (coordW J j) q Z := by
    intro j q
    ext x y
    have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ.ne'
    change (displacementMonomial (Pi.single j q) (x.1 - y.1) : ℂ) * Z x y = _
    rw [Matrix.smul_apply, dpow, Matrix.of_apply, smul_eq_mul, coordW_sub,
      QD.Lib.displacementMonomial_single, div_pow, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hJc),
      Int.cast_pow, Pi.sub_apply]
  have hnD : ∀ (j : Fin 3) (q : ℕ), ‖D j q‖ = J ^ q * ‖dpow (coordW J j) q Z‖ := by
    intro j q
    rw [hDd, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hJ.le]
  have hk' : multiIndexAbs (Pi.single i k) = k := by
    simp [multiIndexAbs]
  have hi := (h Λ Λ (fun x => x.1) (fun x => x.1) Z).1 (Pi.single i k) (by rw [hk']; exact hk0)
    (by rw [hk']; exact hk200)
  rw [hk'] at hi
  change ‖D i k‖ ≤ C * ‖Z‖ ^ (1 - (k : ℝ) / (200 : ℕ)) *
    (max (max ‖D 0 200‖ ‖D 1 200‖) ‖D 2 200‖) ^ ((k : ℝ) / (200 : ℕ)) at hi
  set θ : ℝ := (k : ℝ) / (200 : ℕ) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hθ1 : θ ≤ 1 := by
    rw [hθ]
    exact div_le_one_of_le₀ (by exact_mod_cast hk200.le) (Nat.cast_nonneg _)
  have hmax : max (max ‖D 0 200‖ ‖D 1 200‖) ‖D 2 200‖ ≤ J ^ 200 * β := by
    have hj : ∀ j, ‖D j 200‖ ≤ J ^ 200 * β := fun j => by
      rw [hnD]
      exact mul_le_mul_of_nonneg_left (h200 j) (pow_nonneg hJ.le _)
    exact max_le (max_le (hj 0) (hj 1)) (hj 2)
  have hpow : (J ^ 200 * β) ^ θ = J ^ k * β ^ θ := by
    rw [Real.mul_rpow (pow_nonneg hJ.le _) hβ, ← Real.rpow_natCast J 200, ← Real.rpow_mul hJ.le,
      ← Real.rpow_natCast J k]
    congr 2
    rw [hθ]
    push_cast
    ring
  have hsplit : β ^ (1 - θ) * β ^ θ = β := by
    rw [← Real.rpow_add' hβ (by rw [sub_add_cancel]; exact one_ne_zero), sub_add_cancel, Real.rpow_one]
  have hfin : J ^ k * ‖dpow (coordW J i) k Z‖ ≤ J ^ k * (C * β) := by
    rw [← hnD]
    refine hi.trans ?_
    have h1 : ‖Z‖ ^ (1 - θ) ≤ β ^ (1 - θ) := Real.rpow_le_rpow (norm_nonneg _) h0 (by linarith)
    have h2 : (max (max ‖D 0 200‖ ‖D 1 200‖) ‖D 2 200‖) ^ θ ≤ J ^ k * β ^ θ :=
      (Real.rpow_le_rpow ((norm_nonneg _).trans (le_max_right _ _)) hmax hθ0).trans_eq hpow
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 hC.le) h2 (Real.rpow_nonneg
      ((norm_nonneg _).trans (le_max_right _ _)) _) (mul_nonneg hC.le (Real.rpow_nonneg hβ _))).trans_eq ?_
    linear_combination (C * J ^ k) * hsplit
  exact (le_of_mul_le_mul_left hfin (pow_pos hJ k)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hβ)

end QD.M11Form
