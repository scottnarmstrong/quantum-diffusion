module

public import QD.Statements.M5.Multiaffine
public import QD.Statements.M5.M5FreshClaim
public import QD.Defs.M2.Directions
public import QD.Lib.Direction
public import QD.Lib.MatrixNorms
public import QD.Lib.ItoTools
public import QD.Lib.Lattice
public import QD.Lib.M6Path
public import QD.Proofs.M8Minors.Assembly
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Lemma 13.11, step 1: the shift of the imaginary part

The full determinant only increases in modulus under the shift; the complementary minor is
multiaffine in the real diagonal entries on the shifted set, which are independent Gaussians given all other entries; Proposition
9.5
and Markov's inequality.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder ENNReal NNReal
open QD.Lib.M6Path (input isHermitian_input continuous_input)

namespace QD.M8Minors

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The matrix as a function of the noise at time one -/

variable (S : Matrix Λ Λ ℝ)

lemma input_rangeOne (g : CubeDirection Λ M → ℝ) (p q : Λ × Fin M) (hpq : p.1 ≠ q.1)
    (hb : ¬ IsNNBond p.1.1 q.1.1) : input S g p q = 0 := by
  rw [input, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun ι _ => ?_
  rw [Matrix.smul_apply]
  by_cases h : direction S ι p q = 0
  · rw [h, smul_zero]
  have hs := QD.Lib.MatrixNorms.direction_support S ι p q h
  have hu : ∀ β : BondIndex Λ, IsNNBond β.1.1.1 β.upper.1 ∧ IsNNBond β.upper.1 β.1.1.1 := by
    intro β
    have h1 : ∀ x : Fin 3 → ℤ, ∀ i, IsNNBond x (x + coordVec i) ∧ IsNNBond (x + coordVec i) x := by
      intro x i
      have h2 : ∑ j, (coordVec i j).natAbs = 1 := by
        rw [Finset.sum_eq_single i]
        · simp [coordVec]
        · exact fun j _ hj => by simp [coordVec, hj]
        · exact fun h => (h (Finset.mem_univ _)).elim
      constructor
      · simpa [IsNNBond] using h2
      · simpa [IsNNBond] using h2
    exact h1 _ _
  cases hr : ι.root with
  | inl x =>
    rw [hr] at hs
    exact (hpq (hs.1.trans hs.2.symm)).elim
  | inr β =>
    rw [hr] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hb
      exact (hb (hu β).1).elim
    · rw [h1, h2] at hb
      exact (hb (hu β).2).elim

/-- The noise variables of the cube at time one are independent standard Gaussians. -/
lemma map_noise {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) :
    Measurable (fun ω (ι : CubeDirection Λ M) => W ι.toLattice 1 ω) ∧
      P.map (fun ω (ι : CubeDirection Λ M) => W ι.toLattice 1 ω) = Measure.pi fun _ => gaussianReal 0 1 := by
  have : IsProbabilityMeasure P := hW.1
  have hc := QD.Lib.ItoTools.brownian_subfamily hW (QD.Lib.toLattice_injective (Λ := Λ) (M := M))
  have hlaw : ∀ ι : CubeDirection Λ M, HasLaw (fun ω => W ι.toLattice 1 ω) (gaussianReal 0 1) P := fun ι =>
    (hc.2.1 ι).toIsPreBrownianReal.hasLaw_eval 1
  refine ⟨Measurable.of_eval fun ι => (hc.2.2.2.1 ι 1).mono (ℱ.le 1) le_rfl, ?_⟩
  have hi : iIndepFun (fun (ι : CubeDirection Λ M) ω => W ι.toLattice 1 ω) P :=
    hc.2.2.1.comp (fun _ path => path 1) fun _ => measurable_pi_apply 1
  rw [hi.map_fun_eq_pi_map fun ι => (hlaw ι).aemeasurable]
  exact congrArg Measure.pi (funext fun ι => (hlaw ι).map_eq)

/-! ### The full determinant increases under the shift (proof of Lemma 13.11) -/

/-- `Ĝ⁻¹ = (H - z) - i (k⁻² - η) P_{S₀}` with `z = E + iη`. -/
lemma shiftMat_eq (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (E η : ℝ) (k : ℕ) (S₀ : Finset (Λ × Fin M)) :
    shiftMat H E η k S₀ = H - ((E : ℂ) + Complex.I * (η : ℂ)) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) -
      (Complex.I * (((k : ℝ) ^ (-2 : ℝ) - η : ℝ) : ℂ)) •
        Matrix.diagonal fun p => if p ∈ S₀ then (1 : ℂ) else 0 := by
  ext p q
  simp only [shiftMat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [ite_true]
    split_ifs <;> push_cast <;> ring
  · simp only [hpq, ite_false, mul_zero, sub_zero]

lemma norm_det_le_shift (hMA : QD.Multiaffine.Stmt) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian)
    (E : ℝ) {η : ℝ} (hη : 0 < η) {k : ℕ} (hηk : η ≤ (k : ℝ) ^ (-2 : ℝ)) (S₀ : Finset (Λ × Fin M)) :
    ‖(H - ((E : ℂ) + Complex.I * (η : ℂ)) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)).det‖ ≤
      ‖(shiftMat H E η k S₀).det‖ := by
  obtain ⟨_, _, -, -, h3⟩ := hMA
  set z : ℂ := (E : ℂ) + Complex.I * (η : ℂ) with hz
  set A := H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) with hA
  have hzim : 0 < z.im := by simpa [hz] using hη
  have hAu := (Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.SchurComplement.isUnit_sub_smul hH hzim)
  rw [← hA] at hAu
  set G := A⁻¹ with hG
  set v := (k : ℝ) ^ (-2 : ℝ) - η with hv
  have hv0 : 0 ≤ v := sub_nonneg.2 hηk
  set P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := Matrix.diagonal fun p => if p ∈ S₀ then (1 : ℂ) else 0 with hP
  have hPh : Pᴴ = P := by
    rw [hP, Matrix.diagonal_conjTranspose]
    refine congrArg _ (funext fun p => ?_)
    rw [Pi.star_apply]
    split_ifs <;> simp
  have hPP : P * P = P := by
    rw [hP, Matrix.diagonal_mul_diagonal]
    refine congrArg _ (funext fun p => ?_)
    split_ifs <;> simp
  have hshift : shiftMat H E η k S₀ = A - (Complex.I * (v : ℂ)) • P := shiftMat_eq H E η k S₀
  set Y := (v : ℂ) • (P * G * P) with hY
  have hfac : shiftMat H E η k S₀ = A * (1 + (-(Complex.I * (v : ℂ))) • (G * P) * P) := by
    rw [hshift, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_assoc G, hPP, Matrix.mul_smul,
      hG, Matrix.mul_nonsing_inv_cancel_left _ _ hAu, neg_smul, ← sub_eq_add_neg]
  have hdet : (shiftMat H E η k S₀).det = A.det * (1 - Complex.I • Y).det := by
    rw [hfac, Matrix.det_mul, Matrix.det_one_add_mul_comm]
    congr 2
    rw [hY, Matrix.mul_smul, ← Matrix.mul_assoc, neg_smul, ← sub_eq_add_neg, smul_smul]
  have hGG : G - Gᴴ = (2 * Complex.I * (η : ℂ)) • (G * Gᴴ) := by
    have h1 : G * A = 1 := Matrix.nonsing_inv_mul _ hAu
    have h2 : Aᴴ * Gᴴ = 1 := by rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
    have h4 : Aᴴ - A = (2 * Complex.I * (η : ℂ)) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
      rw [hA, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq,
        sub_sub_sub_cancel_left, ← sub_smul]
      congr 1
      rw [hz]
      simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    calc G - Gᴴ = G * (Aᴴ * Gᴴ) - G * A * Gᴴ := by rw [h2, h1, Matrix.mul_one, Matrix.one_mul]
      _ = G * (Aᴴ - A) * Gᴴ := by noncomm_ring
      _ = _ := by rw [h4, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hYim : (matImPart Y).PosSemidef := by
    have h1 : matImPart Y = ((v * η : ℝ) : ℂ) • ((P * G) * (P * G)ᴴ) := by
      have h2 : Y - Yᴴ = (v : ℂ) • (P * (G - Gᴴ) * P) := by
        rw [hY, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPh,
          Complex.star_def, Complex.conj_ofReal, ← smul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc P Gᴴ]
      rw [matImPart, h2, hGG, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul, Matrix.conjTranspose_mul, hPh]
      congr 1
      · push_cast
        field_simp
      · simp only [Matrix.mul_assoc]
    rw [h1]
    exact (Matrix.posSemidef_self_mul_conjTranspose (P * G)).smul
      (Complex.zero_le_real.2 (mul_nonneg hv0 hη.le))
  have h1 : 1 ≤ ‖(1 - Complex.I • Y).det‖ := by
    obtain ⟨h4, h5⟩ := h3 (Λ × Fin M) Y hYim
    have h6 : 1 ≤ varsigma Y := Finset.one_le_prod₀ fun _ _ => le_max_left _ _
    have h7 : (1 : ℝ) ^ 2 ≤ ‖(1 - Complex.I • Y).det‖ ^ 2 :=
      (pow_le_pow_left₀ zero_le_one h6 2).trans (h4.trans h5)
    exact (pow_le_pow_iff_left₀ zero_le_one (norm_nonneg _) two_ne_zero).1 h7
  rw [hdet, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) h1

/-! ### Conditioning -/

/-- A product probability is at most `c` if all its sections in the variables `κ` are. -/
lemma pi_le_of_sections {α : Type*} [Fintype α] [DecidableEq α] (μ : Measure ℝ) [IsProbabilityMeasure μ] {K : ℕ}
    (κ : Fin K → α) (hκ : Function.Injective κ) (T : Set (α → ℝ)) (hT : MeasurableSet T) (c : ℝ≥0∞)
    (h : ∀ y : α → ℝ, Measure.pi (fun _ : Fin K => μ) {t | Function.extend κ t y ∈ T} ≤ c) :
    Measure.pi (fun _ : α => μ) T ≤ c := by
  set s := Finset.univ.image κ with hs
  set e : Fin K ≃ s := Equiv.ofBijective (fun j => ⟨κ j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    ⟨fun i j hij => hκ (Subtype.ext_iff.1 hij), fun ⟨a, ha⟩ => by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 ha
      exact ⟨j, Subtype.ext hj⟩⟩ with he
  have hind : Measurable (T.indicator (1 : (α → ℝ) → ℝ≥0∞)) := measurable_const.indicator hT
  rw [← lintegral_indicator_one hT, show c = ∫⁻ _, c ∂Measure.pi (fun _ : α => μ) by simp]
  refine lintegral_le_of_lmarginal_le s hind measurable_const fun y => ?_
  have hc : lmarginal (fun _ : α => μ) s (fun _ => c) y = c := by simp [lmarginal]
  rw [hc, lmarginal]
  rw [← (measurePreserving_piCongrLeft (fun _ : s => μ) e).lintegral_comp
    (f := fun z => T.indicator 1 (Function.updateFinset y s z)) (hind.comp measurable_updateFinset)]
  have hu : ∀ t : Fin K → ℝ,
      Function.updateFinset y s (MeasurableEquiv.piCongrLeft (fun _ : s => ℝ) e t) = Function.extend κ t y := by
    intro t
    funext a
    by_cases ha : ∃ j, κ j = a
    · obtain ⟨j, rfl⟩ := ha
      have hj : κ j ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have h1 : (⟨κ j, hj⟩ : s) = e j := rfl
      rw [hκ.extend_apply, Function.updateFinset, dite_eq_left hj, h1]
      exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : s => ℝ) e t j
    · have ha' : a ∉ s := by simpa [hs] using ha
      rw [Function.extend_apply' _ _ _ ha, Function.updateFinset, dite_eq_right ha']
  simp_rw [hu]
  have hm : Measurable fun t : Fin K → ℝ => Function.extend κ t y := by
    have h1 := (measurable_updateFinset (s := s) (x := y)).comp
      (MeasurableEquiv.piCongrLeft (fun _ : s => ℝ) e).measurable
    rw [← show _ = fun t => Function.extend κ t y from funext hu]
    exact h1
  have h2 : (fun t => T.indicator (1 : (α → ℝ) → ℝ≥0∞) (Function.extend κ t y)) =
      ((fun t => Function.extend κ t y) ⁻¹' T).indicator 1 := rfl
  rw [h2, lintegral_indicator_one (hm hT)]
  exact h y

/-- Markov's inequality for the ratio of a multiaffine polynomial and its shift (proof of Lemma
13.11). -/
lemma poly_tail {a Ca σg v T : ℝ} (ha : 0 < a) {K : ℕ} (s : Fin K → ℝ) (p : MvPolynomial (Fin K) ℂ)
    (hmom : p ≠ 0 → ∫⁻ x, (‖MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ) - Complex.I * (v : ℂ)) p‖ₑ /
          ‖MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p‖ₑ) ^ a
        ∂(Measure.pi fun i => gaussianReal 0 (Real.toNNReal (s i ^ 2))) ≤
      ENNReal.ofReal ((1 + Ca * (v / σg) ^ a) ^ K)) :
    Measure.pi (fun i => gaussianReal 0 (Real.toNNReal (s i ^ 2)))
        {x | Real.exp T * ‖MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p‖ <
          ‖MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ) - Complex.I * (v : ℂ)) p‖} ≤
      ENNReal.ofReal (Real.exp (-(a * T)) * (1 + Ca * (v / σg) ^ a) ^ K) := by
  set N := fun x : Fin K → ℝ => MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p with hN
  set N' := fun x : Fin K → ℝ => MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ) - Complex.I * (v : ℂ)) p with hN'
  by_cases hp : p = 0
  · have h0 : {x | Real.exp T * ‖N x‖ < ‖N' x‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => by simp [hN, hN', hp] at hx
    rw [h0, measure_empty]
    exact zero_le
  have hNm : Measurable N := ((MvPolynomial.continuous_eval p).comp (by fun_prop)).measurable
  have hN'm : Measurable N' := ((MvPolynomial.continuous_eval p).comp (by fun_prop)).measurable
  have hfm : Measurable fun x => (‖N' x‖ₑ / ‖N x‖ₑ) ^ a := (hN'm.enorm.div hNm.enorm).pow_const a
  have hsub : {x | Real.exp T * ‖N x‖ < ‖N' x‖} ⊆
      {x | ENNReal.ofReal (Real.exp (a * T)) ≤ (‖N' x‖ₑ / ‖N x‖ₑ) ^ a} := by
    intro x hx
    change Real.exp T * ‖N x‖ < ‖N' x‖ at hx
    have h1 : ENNReal.ofReal (Real.exp T) ≤ ‖N' x‖ₑ / ‖N x‖ₑ := by
      have h2 : 0 < ‖N' x‖ := (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)).trans_lt hx
      refine (ENNReal.le_div_iff_mul_le (Or.inr ?_) (Or.inl enorm_ne_top)).2 ?_
      · exact (enorm_pos.2 (norm_pos_iff.1 h2)).ne'
      · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hx.le
    change _ ≤ (‖N' x‖ₑ / ‖N x‖ₑ) ^ a
    rw [mul_comm, Real.exp_mul, ← ENNReal.ofReal_rpow_of_pos (Real.exp_pos _)]
    exact ENNReal.rpow_le_rpow h1 ha.le
  have hpos : ENNReal.ofReal (Real.exp (a * T)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hfm.aemeasurable hpos ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right (hmom hp) _).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), Real.exp_neg, inv_mul_eq_div]

/-- A minor of `H₀ + diag x - z` is a multiaffine polynomial in the real diagonal entries `x` on `A`, also at the shifted
entries `x - iv` (proof of Lemma 13.11, `M5FreshClaim`). -/
lemma exists_poly (hF : QD.M5FreshClaim.Stmt) {ι : Type} [Fintype ι] [DecidableEq ι] {H₀ : Matrix ι ι ℂ}
    (hH : H₀.IsHermitian) (A : Finset ι) (hA : ∀ a ∈ A, H₀ a a = 0) {z : ℂ} (hz : 0 < z.im) {K n : ℕ} (e : Fin K ≃ A)
    (r c : Fin n ↪ ι) :
    ∃ p : MvPolynomial (Fin K) ℂ, IsMultiaffine p ∧ ∀ (x : Fin K → ℝ) (v : ℝ),
      MvPolynomial.eval (fun j => ((x j : ℝ) : ℂ) - Complex.I * (v : ℂ)) p =
        ((H₀ + (Matrix.diagonal fun i => if h : i ∈ A then ((x (e.symm ⟨i, h⟩) : ℝ) : ℂ) else 0) -
          z • (1 : Matrix ι ι ℂ) -
          (Complex.I * (v : ℂ)) • Matrix.diagonal fun i => if i ∈ A then (1 : ℂ) else 0).submatrix r c).det := by
  obtain ⟨P, hP, hPe⟩ := (hF ι H₀ hH A hA z hz).2 n r c
  set D : (A → ℂ) → Matrix ι ι ℂ := fun w =>
    H₀ - z • (1 : Matrix ι ι ℂ) + Matrix.diagonal fun i => if h : i ∈ A then w ⟨i, h⟩ else 0 with hD
  set N : Matrix (Fin n) (Fin n) (MvPolynomial A ℂ) :=
    ((H₀ - z • (1 : Matrix ι ι ℂ)).map MvPolynomial.C +
      Matrix.diagonal fun i => if h : i ∈ A then MvPolynomial.X (⟨i, h⟩ : A) else 0).submatrix r c with hN
  have hNe : ∀ w : A → ℂ, MvPolynomial.eval w N.det = ((D w).submatrix r c).det := by
    intro w
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, hN, hD, Matrix.submatrix_apply, Matrix.add_apply, map_add,
      MvPolynomial.eval_C, Matrix.diagonal_apply]
    congr 1
    split_ifs <;> simp
  have hPN : P = N.det := by
    refine MvPolynomial.funext_set (fun _ => Set.range ((↑) : ℝ → ℂ))
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) fun w hw => ?_
    choose y hy using fun a => hw a (Set.mem_univ a)
    have hwy : w = fun a => ((y a : ℝ) : ℂ) := funext fun a => (hy a).symm
    rw [hwy, hPe y, hNe]
    congr 2
    rw [hD]
    exact add_sub_right_comm _ _ _
  refine ⟨MvPolynomial.rename e.symm P, fun m hm i => ?_, fun x v => ?_⟩
  · rw [MvPolynomial.support_rename_of_injective e.symm.injective, Finset.mem_image] at hm
    obtain ⟨m', hm', rfl⟩ := hm
    obtain ⟨a, rfl⟩ := e.symm.surjective i
    rw [Finsupp.mapDomain_apply_of_injective e.symm.injective]
    exact hP m' hm' a
  · rw [MvPolynomial.eval_rename, hPN, hNe]
    congr 2
    ext i j
    simp only [hD, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
      Function.comp_apply]
    split_ifs <;> ring

/-- **Step 1 of Lemma 13.11** for one choice of the shifted set `A` and one complementary minor. -/
lemma minor_tail (hF : QD.M5FreshClaim.Stmt) {Ca : ℝ}
    (hmom : ∀ (σg : ℝ) (k : ℕ) (m s : Fin k → ℝ), 0 < σg → (∀ i, σg ≤ s i) →
      ∀ p : MvPolynomial (Fin k) ℂ, p ≠ 0 → IsMultiaffine p → ∀ v : ℝ, 0 ≤ v →
        ∫⁻ x, (‖MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ) - Complex.I * (v : ℂ)) p‖ₑ /
            ‖MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p‖ₑ) ^ (99 / 100 : ℝ)
          ∂(Measure.pi fun i => gaussianReal (m i) (Real.toNNReal (s i ^ 2))) ≤
        ENNReal.ofReal ((1 + Ca * (v / σg) ^ (99 / 100 : ℝ)) ^ k))
    (hM : 1 ≤ M) (hS : ∀ x, 1 / 2 ≤ S x x) (A : Finset (Λ × Fin M)) {n : ℕ} (r c : Fin n ↪ Λ × Fin M) {z : ℂ}
    (hz : 0 < z.im) {v : ℝ} (hv : 0 ≤ v) (T : ℝ) :
    Measure.pi (fun _ : CubeDirection Λ M => gaussianReal 0 1)
        {g | Real.exp T *
            ‖((input S g - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)).submatrix r c).det‖ <
          ‖((input S g - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) -
            (Complex.I * (v : ℂ)) • Matrix.diagonal fun i => if i ∈ A then (1 : ℂ) else 0).submatrix r c).det‖} ≤
      ENNReal.ofReal (Real.exp (-(99 / 100 * T)) *
        (1 + Ca * (v / √(1 / (2 * M))) ^ (99 / 100 : ℝ)) ^ A.card) := by
  classical
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hcont := continuous_input (M := M) S
  set e : Fin A.card ≃ A := A.equivFin.symm with he
  set κ : Fin A.card → CubeDirection Λ M := fun j => Sum.inl (e j).1 with hκdef
  have hκ : Function.Injective κ := fun i j h => e.injective (Subtype.ext (Sum.inl.inj h))
  set s : Fin A.card → ℝ := fun j => √(S (e j).1.1 (e j).1.1 / M) with hsdef
  set σ := √(1 / (2 * (M : ℝ))) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 (by positivity)
  have hsσ : ∀ j, σ ≤ s j := by
    intro j
    refine Real.sqrt_le_sqrt ?_
    have h1 : 1 / (2 * (M : ℝ)) = (1 / 2) / M := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right (hS _) hM0.le
  refine pi_le_of_sections _ κ hκ _ (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet _ fun y => ?_
  set g₀ := Function.extend κ 0 y with hg₀
  set H₀ := input S g₀ with hH₀
  have hsplit : ∀ t : Fin A.card → ℝ, input S (Function.extend κ t y) = H₀ +
      Matrix.diagonal fun i => if h : i ∈ A then ((s (e.symm ⟨i, h⟩) * t (e.symm ⟨i, h⟩) : ℝ) : ℂ) else 0 := by
    intro t
    have h1 : Function.extend κ t y = fun ι => g₀ ι + Function.extend κ t 0 ι := by
      funext ι
      by_cases h : ∃ j, κ j = ι
      · obtain ⟨j, rfl⟩ := h
        simp only [hg₀, hκ.extend_apply, Pi.zero_apply, zero_add]
      · simp only [hg₀, Function.extend_apply' _ _ _ h, Pi.zero_apply, add_zero]
    have h2 : input S (Function.extend κ t y) = H₀ + ∑ j, ((t j : ℝ) : ℂ) • direction S (κ j) := by
      have h3 : ∑ j, ((t j : ℝ) : ℂ) • direction S (κ j) =
          ∑ ι, ((Function.extend κ t 0 ι : ℝ) : ℂ) • direction S ι := by
        refine Fintype.sum_of_injective κ hκ _ _ (fun ι hι => ?_) fun j => ?_
        · rw [Function.extend_apply' _ _ _ (by simpa using hι), Pi.zero_apply, Complex.ofReal_zero, zero_smul]
        · rw [hκ.extend_apply]
      rw [h3, hH₀, input, input, ← Finset.sum_add_distrib, h1]
      exact Finset.sum_congr rfl fun ι _ => by rw [Complex.ofReal_add, add_smul]
    rw [h2]
    congr 1
    ext p q
    rw [Matrix.sum_apply, Matrix.diagonal_apply]
    have h4 : ∀ j, (((t j : ℝ) : ℂ) • direction S (κ j)) p q =
        if p = (e j).1 ∧ q = (e j).1 then ((s j * t j : ℝ) : ℂ) else 0 := by
      intro j
      rw [Matrix.smul_apply, smul_eq_mul]
      change ((t j : ℝ) : ℂ) * (if p = ((e j).1.1, (e j).1.2) ∧ q = ((e j).1.1, (e j).1.2) then
        ((s j : ℝ) : ℂ) else 0) = _
      rw [Prod.mk.eta]
      split_ifs
      · rw [← Complex.ofReal_mul, mul_comm]
      · rw [mul_zero]
    simp_rw [h4]
    by_cases hpq : p = q
    · subst hpq
      simp only [and_self, ite_true]
      split_ifs with hp
      · rw [Finset.sum_eq_single (e.symm ⟨p, hp⟩)]
        · rw [ite_eq_left (by rw [e.apply_symm_apply])]
        · intro j _ hj
          refine ite_eq_right fun h => hj ?_
          rw [eq_comm, e.symm_apply_eq]
          exact Subtype.ext h
        · exact fun h => (h (Finset.mem_univ _)).elim
      · exact Finset.sum_eq_zero fun j _ => ite_eq_right fun (h : p = (e j).1) => hp (h ▸ (e j).2)
    · rw [ite_eq_right hpq]
      exact Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hpq (h.1.trans h.2.symm)
  have hdiag : ∀ a ∈ A, H₀ a a = 0 := by
    intro a ha
    rw [hH₀, input, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun ι _ => ?_
    rw [Matrix.smul_apply]
    by_cases hι : ι = Sum.inl a
    · have h1 : κ (e.symm ⟨a, ha⟩) = ι := by rw [hι, hκdef]; simp only [e.apply_symm_apply]
      rw [hg₀, ← h1, hκ.extend_apply, Pi.zero_apply, Complex.ofReal_zero, zero_smul]
    · have h1 : direction S ι a a = 0 := by
        rcases ι with ⟨x, b⟩ | ⟨p, im⟩ | ⟨β, b, b', im⟩
        · refine ite_eq_right fun h => hι ?_
          rw [h.1]
        · refine by_contra fun h => ?_
          rcases QD.Lib.MatrixNorms.hermPair_ne_zero h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact p.2.ne (Prod.mk.inj (h1.symm.trans h2)).2
          · exact p.2.ne (Prod.mk.inj (h2.symm.trans h1)).2
        · refine by_contra fun h => ?_
          have hne : β.1.1 ≠ β.upper := by
            intro h'
            have h1 := congrFun (congrArg Subtype.val h') β.1.2
            simp [BondIndex.upper, coordVec] at h1
          rcases QD.Lib.MatrixNorms.hermPair_ne_zero h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hne (Prod.mk.inj (h1.symm.trans h2)).1
          · exact hne (Prod.mk.inj (h2.symm.trans h1)).1
      rw [h1, smul_zero]
  obtain ⟨p, hp, hpe⟩ := exists_poly hF (isHermitian_input S g₀) A hdiag hz e r c
  set scale : (Fin A.card → ℝ) → Fin A.card → ℝ := fun t j => s j * t j with hscale
  set B := {x : Fin A.card → ℝ | Real.exp T * ‖MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p‖ <
    ‖MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ) - Complex.I * (v : ℂ)) p‖} with hB
  have hBm : MeasurableSet B := by
    have h1 : Continuous fun x : Fin A.card → ℝ => MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p :=
      (MvPolynomial.continuous_eval p).comp (by fun_prop)
    have h2 : Continuous fun x : Fin A.card → ℝ =>
        MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ) - Complex.I * (v : ℂ)) p :=
      (MvPolynomial.continuous_eval p).comp (by fun_prop)
    exact (isOpen_lt (continuous_const.mul h1.norm) h2.norm).measurableSet
  have hsec : {t | Function.extend κ t y ∈ {g | Real.exp T *
        ‖((input S g - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)).submatrix r c).det‖ <
      ‖((input S g - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) -
        (Complex.I * (v : ℂ)) • Matrix.diagonal fun i => if i ∈ A then (1 : ℂ) else 0).submatrix r c).det‖}} =
      scale ⁻¹' B := by
    ext t
    have h0 := hpe (scale t) 0
    have h1 := hpe (scale t) v
    simp only [Complex.ofReal_zero, mul_zero, sub_zero, zero_smul, hscale] at h0 h1
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hB, hsplit t, hscale, h0, h1]
    exact Iff.rfl
  have hmap : (Measure.pi fun _ : Fin A.card => gaussianReal 0 1).map scale =
      Measure.pi fun j => gaussianReal 0 (Real.toNNReal (s j ^ 2)) := by
    rw [hscale, Measure.pi_map_pi (μ := fun _ : Fin A.card => gaussianReal 0 1) (f := fun j x => s j * x)
      (fun j => (measurable_const_mul (s j)).aemeasurable)]
    refine congrArg Measure.pi (funext fun j => ?_)
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    refine congrArg _ (NNReal.eq ?_)
    exact (Real.coe_toNNReal _ (sq_nonneg _)).symm
  have hscm : Measurable scale := Measurable.of_eval fun j => (measurable_pi_apply j).const_mul _
  rw [hsec, ← Measure.map_apply hscm hBm, hmap]
  exact poly_tail (by norm_num) s p fun hp0 => hmom σ _ (fun _ => 0) s hσ0 hsσ p hp0 hp v hv

end QD.M8Minors
