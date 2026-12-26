module

public import QD.Statements.M5.M5Block
public import QD.Statements.M5.M5Groups
public import QD.Statements.M5.Multiaffine
public import QD.Statements.M5.M5GaussianClaim
public import QD.Statements.M5.M5ImaginaryClaim
public import QD.Proofs.M5Minors.Linear
public import QD.Proofs.M5Minors.Law
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The moments (9.2)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder ENNReal

namespace QD.M5Minors

section Accretive

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix whose imaginary part is at most `-c < 0` is invertible. -/
lemma det_ne_zero_of_neg_im {M : Matrix n n ℂ} {c : ℝ} (hc : 0 < c)
    (h : (-matImPart M - (c : ℂ) • (1 : Matrix n n ℂ)).PosSemidef) : M.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := h.dotProduct_mulVec_nonneg v
  have h2 : star v ⬝ᵥ (Mᴴ *ᵥ v) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hMv, star_zero, zero_dotProduct]
  have h3 : star v ⬝ᵥ (matImPart M *ᵥ v) = 0 := by
    rw [matImPart, Matrix.smul_mulVec, Matrix.sub_mulVec, hMv, dotProduct_smul, dotProduct_sub, dotProduct_zero,
      h2, sub_zero, smul_zero]
  rw [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_neg,
    h3, dotProduct_smul, neg_zero, zero_sub, smul_eq_mul] at h1
  have h4 : 0 < star v ⬝ᵥ v := Matrix.dotProduct_star_self_pos_iff.2 hv
  have h5 : 0 < (c : ℂ) * (star v ⬝ᵥ v) := mul_pos (Complex.zero_lt_real.2 hc) h4
  exact h5.not_ge (neg_nonneg.1 h1)

omit [Fintype n] [DecidableEq n] in
lemma matImPart_add_isHermitian {A F : Matrix n n ℂ} (hA : A.IsHermitian) : matImPart (A + F) = matImPart F := by
  rw [matImPart, matImPart, Matrix.conjTranspose_add, hA.eq, add_sub_add_left_eq_sub]

omit [Fintype n] in
lemma matImPart_sub_I_diagonal (F : Matrix n n ℂ) (d : n → ℝ) :
    matImPart (F - Complex.I • Matrix.diagonal (fun a => (d a : ℂ))) =
      matImPart F - Matrix.diagonal fun a => (d a : ℂ) := by
  have h : (Matrix.diagonal fun a => (d a : ℂ))ᴴ = Matrix.diagonal fun a => (d a : ℂ) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext a
    exact Complex.conj_ofReal _
  have h2 : (2 * Complex.I)⁻¹ * (-(2 * Complex.I)) = -1 := by
    rw [mul_neg, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  have h3 : F - Complex.I • Matrix.diagonal (fun a => (d a : ℂ)) -
      (F - Complex.I • Matrix.diagonal fun a => (d a : ℂ))ᴴ =
        (F - Fᴴ) + (-(2 * Complex.I)) • Matrix.diagonal fun a => (d a : ℂ) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, h, Complex.star_def, Complex.conj_I]
    module
  rw [matImPart, matImPart, h3, smul_add, smul_smul, h2, neg_one_smul, ← sub_eq_add_neg]

omit [Fintype n] in
/-- Lowering the diagonal keeps the sign of the imaginary part. -/
lemma accretive_sub {A F : Matrix n n ℂ} {c : ℝ} (hA : A.IsHermitian)
    (hF : (-matImPart F - (c : ℂ) • (1 : Matrix n n ℂ)).PosSemidef) (d : n → ℝ) (hd : ∀ a, 0 ≤ d a) :
    (-matImPart (A + (F - Complex.I • Matrix.diagonal fun a => (d a : ℂ))) - (c : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
  have hD : (Matrix.diagonal fun a => (d a : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun a => Complex.zero_le_real.2 (hd a)
  have e : -matImPart (A + (F - Complex.I • Matrix.diagonal fun a => (d a : ℂ))) - (c : ℂ) • (1 : Matrix n n ℂ) =
      (-matImPart F - (c : ℂ) • 1) + Matrix.diagonal fun a => (d a : ℂ) := by
    rw [matImPart_add_isHermitian hA, matImPart_sub_I_diagonal]
    abel
  rw [e]
  exact hF.add hD

end Accretive

section Polynomial

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The entry `(a, b)` of the Gaussian matrix as a polynomial in the noise. -/
noncomputable def entryPoly (sd : α → α → ℝ) (a b : α) : MvPolynomial (α × α) ℂ :=
  MvPolynomial.C ((sd a b / 2 : ℝ) : ℂ) *
    ((MvPolynomial.X (a, b) + MvPolynomial.X (b, a)) +
      MvPolynomial.C Complex.I * (MvPolynomial.X (a, b) - MvPolynomial.X (b, a)))

noncomputable def detPoly (sd : α → α → ℝ) (B : Matrix α α ℂ) : MvPolynomial (α × α) ℂ :=
  (Matrix.of fun a b => entryPoly sd a b + MvPolynomial.C (B a b)).det

lemma eval_detPoly (sd : α → α → ℝ) (B : Matrix α α ℂ) (x : α × α → ℝ) :
    MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) (detPoly sd B) = (gaussMatOfNoise sd x + B).det := by
  rw [detPoly, RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, entryPoly, map_add, map_mul, map_sub,
    MvPolynomial.eval_C, MvPolynomial.eval_X, gaussMatOfNoise, Matrix.add_apply]
  push_cast
  ring

/-- Each group of variables enters the determinant through one row and one column. -/
lemma detPoly_degree {q : ℕ} (e : α ≃ Fin q) (sd : α → α → ℝ) (B : Matrix α α ℂ) :
    HasGroupDegreeAtMost (detPoly sd B) (fun p => min (e p.1) (e p.2)) 2 := by
  classical
  intro m hm j
  set w : α × α → ℕ := fun p => if min (e p.1) (e p.2) = j then 1 else 0 with hw
  refine le_of_eq_of_le (b := Finsupp.weight w m) ?_ ?_
  · rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hw, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl
  let D : MvPolynomial (α × α) ℂ → ℕ → Prop := fun p d => ∀ m ∈ p.support, Finsupp.weight w m ≤ d
  have hC : ∀ c, D (MvPolynomial.C c) 0 := by
    intro c m hm
    rw [MvPolynomial.C_apply] at hm
    have := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
    rw [this, map_zero]
  have hX : ∀ i, D (MvPolynomial.X i) (w i) := by
    intro i m hm
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
    rw [hm, Finsupp.weight_single, one_smul]
  have hadd : ∀ p p' d, D p d → D p' d → D (p + p') d := by
    intro p p' d h h' m hm
    rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h1 | h1
    exacts [h m h1, h' m h1]
  have hmul : ∀ p p' d d', D p d → D p' d' → D (p * p') (d + d') := by
    intro p p' d d' h h' m hm
    obtain ⟨m1, h1, m2, h2, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p p' hm)
    rw [map_add]
    exact Nat.add_le_add (h m1 h1) (h' m2 h2)
  have hmono : ∀ p d d', D p d → d ≤ d' → D p d' := fun p d d' h hd m hm => (h m hm).trans hd
  have hneg : ∀ p d, D p d → D (-p) d := fun p d h m hm => h m (MvPolynomial.mem_support_iff.2 fun h0 =>
    MvPolynomial.mem_support_iff.1 hm (by simp [h0]))
  have hentry : ∀ a b, D (entryPoly sd a b + MvPolynomial.C (B a b)) (if min (e a) (e b) = j then 1 else 0) := by
    intro a b
    have h1 : D (MvPolynomial.X (a, b)) (if min (e a) (e b) = j then 1 else 0) := hX (a, b)
    have h2 : D (MvPolynomial.X (b, a)) (if min (e a) (e b) = j then 1 else 0) := by
      have := hX (b, a)
      simp only [hw, min_comm (e b)] at this
      exact this
    have h3 := hadd _ _ _ h1 h2
    have h4 := hmul _ _ _ _ (hC Complex.I) (hadd _ _ _ h1 (hneg _ _ h2))
    rw [zero_add, ← sub_eq_add_neg] at h4
    have h5 := hmul _ _ _ _ (hC ((sd a b / 2 : ℝ) : ℂ)) (hadd _ _ _ h3 h4)
    rw [zero_add] at h5
    exact hadd _ _ _ h5 (hmono _ _ _ (hC (B a b)) (Nat.zero_le _))
  have hprod : ∀ (s : Finset α) (f : α → MvPolynomial (α × α) ℂ) (d : α → ℕ), (∀ i ∈ s, D (f i) (d i)) →
      D (∏ i ∈ s, f i) (∑ i ∈ s, d i) := by
    intro s f d
    induction s using Finset.induction with
    | empty =>
      intro _
      rw [Finset.prod_empty, Finset.sum_empty, ← MvPolynomial.C_1]
      exact hC 1
    | insert a s ha ih =>
      intro h
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact hmul _ _ _ _ (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
  have hdet : D (detPoly sd B) 2 := by
    rw [detPoly, Matrix.det_apply]
    refine Finset.sum_induction _ (fun p => D p 2) (fun p p' h h' => hadd p p' 2 h h') (fun m hm => ?_) fun τ _ => ?_
    · simp at hm
    have h1 : D (∏ i, (Matrix.of fun a b => entryPoly sd a b + MvPolynomial.C (B a b)) (τ i) i) 2 := by
      refine hmono _ _ _ (hprod Finset.univ _ (fun i => if min (e (τ i)) (e i) = j then 1 else 0)
        fun i _ => hentry (τ i) i) ?_
      have h2 : ∀ i, (if min (e (τ i)) (e i) = j then 1 else 0) ≤
          (if e (τ i) = j then 1 else 0) + (if e i = j then 1 else 0) := by
        intro i
        split_ifs with h h' h'' <;> try omega
        rcases min_choice (e (τ i)) (e i) with h3 | h3 <;> rw [h3] at h <;> contradiction
      refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
      have h4 : ∑ i : α, (if e i = j then 1 else 0 : ℕ) = 1 := by
        have h5 : ∀ i, (e i = j) = (i = e.symm j) := fun i => propext e.eq_symm_apply.symm
        simp only [h5, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.sum_add_distrib, Equiv.sum_comp τ (fun i => if e i = j then 1 else 0 : α → ℕ), h4]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h]
    · rwa [one_smul]
    · rw [Units.neg_smul, one_smul]
      exact hneg _ _ h1
  exact hdet m hm

end Polynomial

section Logs

variable {α : Type} [Fintype α] [DecidableEq α]

/-- `log |det (M_noise + B)|`. -/
noncomputable def ld (sd : α → α → ℝ) (B : Matrix α α ℂ) (x : α × α → ℝ) : ℝ := Real.log ‖(gaussMatOfNoise sd x + B).det‖

/-- The data which Lemma 9.6 gives for `det (M_noise + B)`. -/
lemma groups_det {Ca : ℝ} (hG : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (q : ℕ) (grp : κ → Fin q)
      (p : MvPolynomial κ ℂ), p ≠ 0 → HasGroupDegreeAtMost p grp 2 →
      0 < gaussPolyNorm p ∧ gaussPolyNorm p < ⊤ ∧
      ∫⁻ x, ‖MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p‖ₑ ^ (-(1 / 4) : ℝ) ∂stdGaussianVec κ ≤
        ENNReal.ofReal (Ca ^ q) * gaussPolyNorm p ^ (-(1 / 4) : ℝ) ∧
      Integrable (fun x => Real.log ‖MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p‖) (stdGaussianVec κ) ∧
      Real.log (gaussPolyNorm p).toReal - Ca * q ≤
        ∫ x, Real.log ‖MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p‖ ∂stdGaussianVec κ ∧
      ∫ x, Real.log ‖MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p‖ ∂stdGaussianVec κ ≤ Real.log (gaussPolyNorm p).toReal)
    (sd : α → α → ℝ) (B : Matrix α α ℂ) (hB : B.det ≠ 0) :
    ∃ N : ℝ, 0 < N ∧ ∫⁻ x, ‖(gaussMatOfNoise sd x + B).det‖ₑ ^ (2 : ℝ) ∂stdGaussianVec (α × α) =
        ENNReal.ofReal (N ^ 2) ∧
      ∫⁻ x, ‖(gaussMatOfNoise sd x + B).det‖ₑ ^ (-(1 / 4) : ℝ) ∂stdGaussianVec (α × α) ≤
        ENNReal.ofReal (Ca ^ Fintype.card α) * ENNReal.ofReal N ^ (-(1 / 4) : ℝ) ∧
      Integrable (ld sd B) (stdGaussianVec (α × α)) ∧
      Real.log N - Ca * Fintype.card α ≤ ∫ x, ld sd B x ∂stdGaussianVec (α × α) ∧
      ∫ x, ld sd B x ∂stdGaussianVec (α × α) ≤ Real.log N := by
  set e := Fintype.equivFin α with he
  have hp : detPoly sd B ≠ 0 := by
    intro h
    have h1 := eval_detPoly sd B 0
    rw [h, map_zero] at h1
    have h2 : gaussMatOfNoise sd (0 : α × α → ℝ) = 0 := by
      ext a b
      simp [gaussMatOfNoise]
    rw [h2, zero_add] at h1
    exact hB h1.symm
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hG (α × α) (Fintype.card α) _ _ hp (detPoly_degree e sd B)
  simp only [eval_detPoly] at h3 h4 h5 h6
  refine ⟨(gaussPolyNorm (detPoly sd B)).toReal, ENNReal.toReal_pos h1.ne' h2.ne, ?_, ?_, h4, h5, h6⟩
  · rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h2.ne, gaussPolyNorm,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num [eval_detPoly]
  · rwa [ENNReal.ofReal_toReal h2.ne]

/-- The quotient bound (9.22). -/
lemma quotient_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (f g : Ω → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) (hg0 : ∀ x, g x ≠ 0) (hgt : ∀ x, g x ≠ ⊤) (hft : ∀ x, f x ≠ ⊤)
    {n1 n0 K : ℝ} (h1 : 0 < n1) (h0 : 0 < n0) (hK : 0 ≤ K) (hf2 : ∫⁻ x, f x ^ (2 : ℝ) ∂P = ENNReal.ofReal (n1 ^ 2))
    (hgi : ∫⁻ x, g x ^ (-(1 / 4) : ℝ) ∂P ≤ ENNReal.ofReal K * ENNReal.ofReal n0 ^ (-(1 / 4) : ℝ)) :
    ∫⁻ x, (f x / g x) ^ (1 / 8 : ℝ) ∂P ≤ ENNReal.ofReal ((n1 / n0) ^ (1 / 8 : ℝ) * ((1 + K) / 2)) := by
  set t : ℝ := (n1 * n0) ^ (-(1 / 8) : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos (mul_pos h1 h0) _
  set c1 : ℝ := t / 2 * n1 ^ (1 / 4 : ℝ) / (8 * n1 ^ 2) with hc1
  set c2 : ℝ := t / 2 * n1 ^ (1 / 4 : ℝ) * (7 / 8) with hc2
  set c3 : ℝ := t⁻¹ / 2 with hc3
  have hn4 : 0 < n1 ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos h1 _
  have c10 : 0 ≤ c1 := by positivity
  have c20 : 0 ≤ c2 := by positivity
  have c30 : 0 ≤ c3 := by positivity
  have pt : ∀ x, (f x / g x) ^ (1 / 8 : ℝ) ≤
      ENNReal.ofReal c1 * f x ^ (2 : ℝ) + ENNReal.ofReal c2 + ENNReal.ofReal c3 * g x ^ (-(1 / 4) : ℝ) := by
    intro x
    obtain ⟨a, ha, hfa⟩ : ∃ a : ℝ, 0 ≤ a ∧ f x = ENNReal.ofReal a :=
      ⟨(f x).toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (hft x)).symm⟩
    obtain ⟨b, hb, hgb⟩ : ∃ b : ℝ, 0 < b ∧ g x = ENNReal.ofReal b :=
      ⟨(g x).toReal, ENNReal.toReal_pos (hg0 x) (hgt x), (ENNReal.ofReal_toReal (hgt x)).symm⟩
    rw [hfa, hgb, ← ENNReal.ofReal_div_of_pos hb, ENNReal.ofReal_rpow_of_nonneg (div_nonneg ha hb.le) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg ha (by norm_num), ENNReal.ofReal_rpow_of_pos hb, ← ENNReal.ofReal_mul c10,
      ← ENNReal.ofReal_mul c30, ← ENNReal.ofReal_add (mul_nonneg c10 (Real.rpow_nonneg ha _)) c20,
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg c10 (Real.rpow_nonneg ha _)) c20)
        (mul_nonneg c30 (Real.rpow_nonneg hb.le _))]
    refine ENNReal.ofReal_le_ofReal ?_
    set y : ℝ := a ^ (1 / 8 : ℝ) with hy
    set z : ℝ := b ^ (-(1 / 8) : ℝ) with hz
    have hy0 : 0 ≤ y := Real.rpow_nonneg ha _
    have e1 : (a / b) ^ (1 / 8 : ℝ) = y * z := by
      rw [Real.div_rpow ha hb.le, hy, hz, Real.rpow_neg hb.le, div_eq_mul_inv]
    have e2 : b ^ (-(1 / 4) : ℝ) = z ^ 2 := by
      rw [hz, ← Real.rpow_mul_natCast hb.le]
      norm_num
    have e3 : y * z ≤ t / 2 * y ^ 2 + t⁻¹ / 2 * z ^ 2 := by
      have h : 0 ≤ (t * y - z) ^ 2 / (2 * t) := by positivity
      have e : (t * y - z) ^ 2 / (2 * t) = t / 2 * y ^ 2 + t⁻¹ / 2 * z ^ 2 - y * z := by
        field_simp
        ring
      linarith
    have e4 : y ^ 2 ≤ n1 ^ (1 / 4 : ℝ) * ((a / n1) ^ 2 / 8 + 7 / 8) := by
      set u := (a / n1) ^ (1 / 4 : ℝ) with hu
      have hu0 : 0 ≤ u := Real.rpow_nonneg (div_nonneg ha h1.le) _
      have hu8 : u ^ 8 = (a / n1) ^ 2 := by
        rw [hu, ← Real.rpow_mul_natCast (div_nonneg ha h1.le)]
        norm_num
      have hyu : y ^ 2 = n1 ^ (1 / 4 : ℝ) * u := by
        rw [hu, Real.div_rpow ha h1.le, mul_div_cancel₀ _ hn4.ne', hy, ← Real.rpow_mul_natCast ha]
        norm_num
      rw [hyu, ← hu8]
      refine mul_le_mul_of_nonneg_left ?_ hn4.le
      have h2 : 1 + (8 : ℕ) * (u - 1) ≤ (1 + (u - 1)) ^ 8 := one_add_mul_le_pow (by linarith) 8
      rw [add_sub_cancel] at h2
      push_cast at h2
      linarith
    have e5 : (a : ℝ) ^ (2 : ℝ) = a ^ 2 := Real.rpow_two a
    rw [e1, e2, e5]
    refine e3.trans (add_le_add_left ?_ _)
    refine (mul_le_mul_of_nonneg_left e4 (by positivity)).trans (le_of_eq ?_)
    rw [hc1, hc2, div_pow]
    field_simp
  refine (lintegral_mono pt).trans ?_
  have m1 : Measurable fun x => ENNReal.ofReal c1 * f x ^ (2 : ℝ) := (hf.pow_const _).const_mul _
  rw [lintegral_add_left (f := fun x => ENNReal.ofReal c1 * f x ^ (2 : ℝ) + ENNReal.ofReal c2)
    (m1.add measurable_const), lintegral_add_left m1,
    lintegral_const_mul _ (hf.pow_const _), lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ (hg.pow_const _), hf2]
  refine (add_le_add_right (mul_le_mul_right hgi _) _).trans ?_
  rw [ENNReal.ofReal_rpow_of_pos h0, ← ENNReal.ofReal_mul c10, ← ENNReal.ofReal_add (by positivity) c20,
    ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul c30,
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg c30 (mul_nonneg hK (Real.rpow_nonneg h0.le _)))]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have k1 : t * n1 ^ (1 / 4 : ℝ) = (n1 / n0) ^ (1 / 8 : ℝ) := by
    have e : n1 ^ (1 / 4 : ℝ) = n1 ^ (1 / 8 : ℝ) * n1 ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add h1]
      norm_num
    rw [ht, Real.mul_rpow h1.le h0.le, Real.rpow_neg h1.le, Real.rpow_neg h0.le, e, Real.div_rpow h1.le h0.le]
    have := (Real.rpow_pos_of_pos h1 (1 / 8 : ℝ)).ne'
    field_simp
  have k2 : t⁻¹ * n0 ^ (-(1 / 4) : ℝ) = (n1 / n0) ^ (1 / 8 : ℝ) := by
    have e : n0 ^ (-(1 / 4) : ℝ) = (n0 ^ (1 / 8 : ℝ))⁻¹ * (n0 ^ (1 / 8 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg h0.le, ← Real.rpow_add h0]
      norm_num
    rw [ht, Real.rpow_neg (mul_pos h1 h0).le, inv_inv, Real.mul_rpow h1.le h0.le, e, Real.div_rpow h1.le h0.le]
    have := (Real.rpow_pos_of_pos h0 (1 / 8 : ℝ)).ne'
    field_simp
  have e6 : c1 * n1 ^ 2 + c2 = t * n1 ^ (1 / 4 : ℝ) / 2 := by
    rw [hc1, hc2]
    field_simp
    ring
  have e7 : c3 * (K * n0 ^ (-(1 / 4) : ℝ)) = K * (t⁻¹ * n0 ^ (-(1 / 4) : ℝ)) / 2 := by
    rw [hc3]
    ring
  rw [e6, e7, k1, k2]
  ring

end Logs

end QD.M5Minors
