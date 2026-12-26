module

public import QD.Statements.M1.M1Majorization
public import QD.Statements.M1.M1Ward
public import QD.Statements.M1.Stability
public import QD.Statements.M1.M1ContinuationClaim
public import QD.Statements.M1.WardPairClaim
public import QD.Lib.Walk
public import QD.Lib.SiteTrace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Lemma 5.7: majorization of the continuation

The series `∑ (δXS)^k X` is dominated entrywise by the geometric mean of the series of the two conjugate pairs, which
converge because `δ X⁺ S` is strictly subinvariant for the weight `Im g`.
-/

@[expose] public section

open scoped Matrix
open Filter Topology

namespace QD.M1Majorization

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A nonnegative matrix with `A v < v` for a positive weight `v` has a convergent power series. -/
lemma summable_pow_of_mulVec_lt {A : Matrix n n ℝ} {v : n → ℝ} (hA : ∀ x y, 0 ≤ A x y) (hv : ∀ x, 0 < v x)
    (h : ∀ x, (A *ᵥ v) x < v x) : (∀ k x y, 0 ≤ (A ^ k) x y) ∧ ∀ x y, Summable fun k => (A ^ k) x y := by
  have hpos : ∀ k x y, 0 ≤ (A ^ k) x y := by
    intro k
    induction k with
    | zero =>
      intro x y
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ k ih =>
      intro x y
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hA z y)
  refine ⟨hpos, fun x y => ?_⟩
  have : Nonempty n := ⟨x⟩
  set q : ℝ := Finset.univ.sup' Finset.univ_nonempty fun z => (A *ᵥ v) z / v z with hq
  have hq1 : q < 1 := by
    rw [hq, Finset.sup'_lt_iff]
    exact fun z _ => (div_lt_one (hv z)).mpr (h z)
  have hAv : ∀ z, (A *ᵥ v) z ≤ q * v z := fun z =>
    (div_le_iff₀ (hv z)).mp (Finset.le_sup' (fun z => (A *ᵥ v) z / v z) (Finset.mem_univ z))
  have hq0 : 0 ≤ q := by
    refine le_trans (div_nonneg ?_ (hv x).le) (Finset.le_sup' (fun z => (A *ᵥ v) z / v z) (Finset.mem_univ x))
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hA x z) (hv z).le
  have hiter : ∀ k z, (A ^ k *ᵥ v) z ≤ q ^ k * v z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro z
      rw [pow_succ, ← Matrix.mulVec_mulVec]
      calc (A ^ k *ᵥ (A *ᵥ v)) z ≤ (A ^ k *ᵥ (q • v)) z :=
            Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hAv w) (hpos k z w)
        _ = q * (A ^ k *ᵥ v) z := by rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        _ ≤ q * (q ^ k * v z) := mul_le_mul_of_nonneg_left (ih z) hq0
        _ = q ^ (k + 1) * v z := by ring
  refine Summable.of_nonneg_of_le (fun k => hpos k x y) (fun k => ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_right (v x / v y))
  rw [← mul_div_assoc, le_div_iff₀ (hv y)]
  refine le_trans ?_ (hiter k x)
  exact Finset.single_le_sum (f := fun w => (A ^ k) x w * v w) (fun w _ => mul_nonneg (hpos k x w) (hv w).le)
    (Finset.mem_univ y)

/-- `P` is dominated entrywise by the geometric mean of the nonnegative matrices `A` and `B`. -/
def Dom (P : Matrix n n ℂ) (A B : Matrix n n ℝ) : Prop :=
  (∀ x y, 0 ≤ A x y) ∧ (∀ x y, 0 ≤ B x y) ∧ ∀ x y, ‖P x y‖ ≤ √(A x y) * √(B x y)

omit [DecidableEq n] in
lemma Dom.mul {P Q : Matrix n n ℂ} {A B C D : Matrix n n ℝ} (h : Dom P A B) (h' : Dom Q C D) :
    Dom (P * Q) (A * C) (B * D) := by
  have h1 : ∀ x y, 0 ≤ (A * C) x y := fun x y => Finset.sum_nonneg fun z _ => mul_nonneg (h.1 x z) (h'.1 z y)
  have h2 : ∀ x y, 0 ≤ (B * D) x y := fun x y => Finset.sum_nonneg fun z _ => mul_nonneg (h.2.1 x z) (h'.2.1 z y)
  refine ⟨h1, h2, fun x y => ?_⟩
  calc ‖(P * Q) x y‖ ≤ ∑ z, ‖P x z * Q z y‖ := norm_sum_le _ _
    _ ≤ ∑ z, √(A x z * C z y) * √(B x z * D z y) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [norm_mul, Real.sqrt_mul (h.1 x z), Real.sqrt_mul (h.2.1 x z), mul_mul_mul_comm]
        exact mul_le_mul (h.2.2 x z) (h'.2.2 z y) (norm_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ ≤ √((A * C) x y) * √((B * D) x y) :=
        Real.sum_sqrt_mul_sqrt_le _ (fun z => mul_nonneg (h.1 x z) (h'.1 z y))
          (fun z => mul_nonneg (h.2.1 x z) (h'.2.1 z y))

lemma Dom.pow {P : Matrix n n ℂ} {A B : Matrix n n ℝ} (h : Dom P A B) (k : ℕ) : Dom (P ^ k) (A ^ k) (B ^ k) := by
  induction k with
  | zero =>
    have h1 : ∀ x y : n, (0 : ℝ) ≤ (1 : Matrix n n ℝ) x y := fun x y => by
      rw [Matrix.one_apply]
      split_ifs <;> norm_num
    refine ⟨h1, h1, fun x y => ?_⟩
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ]
    exact ih.mul h

/-- The Neumann series of a matrix with summable powers. -/
lemma neumann {T : Matrix n n ℂ} (hs : ∀ x y, Summable fun k => (T ^ k) x y) (X : Matrix n n ℂ) :
    IsUnit (1 - T) ∧ ∀ x y, HasSum (fun k => (T ^ k * X) x y) (((1 - T)⁻¹ * X) x y) := by
  have hT : Summable fun k => T ^ k := Pi.summable.mpr fun x => Pi.summable.mpr fun y => hs x y
  have h1 : (1 - T) * ∑' k, T ^ k = 1 := hT.one_sub_mul_tsum_pow
  have h2 : (∑' k, T ^ k) * (1 - T) = 1 := hT.tsum_pow_mul_one_sub
  refine ⟨⟨⟨1 - T, _, h1, h2⟩, rfl⟩, fun x y => ?_⟩
  rw [Matrix.inv_eq_right_inv h1]
  have h3 : HasSum (fun k => T ^ k * X) ((∑' k, T ^ k) * X) := hT.hasSum.mul_right X
  exact Pi.hasSum.mp (Pi.hasSum.mp h3 x) y

/-- The data of one conjugate pair: `Q ≥ 0` and the Ward identity `v = Q (η + τ S v)`. -/
def Pair (S Q : Matrix n n ℝ) (η τ : ℝ) (v : n → ℝ) : Prop :=
  (∀ x y, 0 ≤ Q x y) ∧ ∀ x, v x = ∑ y, Q x y * (η + τ * (S *ᵥ v) y)

omit [DecidableEq n] in
lemma Pair.mulVec_lt {S Q : Matrix n n ℝ} {η τ δ : ℝ} {v : n → ℝ} (h : Pair S Q η τ v) (hS : ∀ x y, 0 ≤ S x y)
    (hrow : ∀ x, ∑ y, S x y = 1) (hv : ∀ x, 0 < v x) (hη : 0 ≤ η) (hδτ : δ ≤ τ) (hpos : 0 < η + (τ - δ)) :
    ∀ x, ((δ • (Q * S)) *ᵥ v) x < v x := by
  have hSv : ∀ y, 0 < (S *ᵥ v) y := fun y => by
    obtain ⟨w, -, hw⟩ : ∃ w ∈ Finset.univ, (0 : ℝ) < S y w :=
      Finset.exists_lt_of_sum_lt (by rw [Finset.sum_const_zero, hrow y]; exact one_pos)
    exact Finset.sum_pos' (fun z _ => mul_nonneg (hS y z) (hv z).le) ⟨w, Finset.mem_univ _, mul_pos hw (hv w)⟩
  have hfac : ∀ y, 0 < η + (τ - δ) * (S *ᵥ v) y := fun y => by
    rcases hη.lt_or_eq with h0 | h0
    · exact add_pos_of_pos_of_nonneg h0 (mul_nonneg (sub_nonneg.mpr hδτ) (hSv y).le)
    · rw [← h0, zero_add] at hpos ⊢
      exact mul_pos hpos (hSv y)
  intro x
  obtain ⟨w, hw⟩ : ∃ w, 0 < Q x w := by
    by_contra hc
    push Not at hc
    have : v x = 0 := by
      rw [h.2 x]
      exact Finset.sum_eq_zero fun y _ => by rw [le_antisymm (hc y) (h.1 x y), zero_mul]
    exact (hv x).ne' this
  have hdiff : v x - ((δ • (Q * S)) *ᵥ v) x = ∑ y, Q x y * (η + (τ - δ) * (S *ᵥ v) y) := by
    have e : ((δ • (Q * S)) *ᵥ v) x = δ * ∑ y, Q x y * (S *ᵥ v) y := by
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
      rfl
    conv_lhs => arg 1; rw [h.2 x]
    rw [e, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have : 0 < ∑ y, Q x y * (η + (τ - δ) * (S *ᵥ v) y) :=
    Finset.sum_pos' (fun y _ => mul_nonneg (h.1 x y) (hfac y).le) ⟨w, Finset.mem_univ _, mul_pos hw (hfac w)⟩
  linarith

lemma cplx_pow (A : Matrix n n ℝ) (k : ℕ) : cplx A ^ k = cplx (A ^ k) :=
  (map_pow Complex.ofRealHom.mapMatrix A k).symm

omit [DecidableEq n] in
lemma cplx_mul' (A B : Matrix n n ℝ) : cplx A * cplx B = cplx (A * B) :=
  (Matrix.map_mul (f := Complex.ofRealHom)).symm

omit [Fintype n] [DecidableEq n] in
lemma cplx_smul' (δ : ℝ) (A : Matrix n n ℝ) : (δ : ℂ) • cplx A = cplx (δ • A) := by
  ext x y
  simp [cplx]

/-- The series for the conjugate pair: the continuation of `Q` is its sum, with real nonnegative entries. -/
lemma continuation_pair {S Q : Matrix n n ℝ} {δ : ℝ} (hs : ∀ x y, Summable fun k => ((δ • (Q * S)) ^ k) x y) :
    IsUnit (1 - (δ : ℂ) • (cplx Q * cplx S)) ∧
      ∀ x y, HasSum (fun k => ((((δ • (Q * S)) ^ k * Q) x y : ℝ) : ℂ)) (continuation S δ (cplx Q) x y) := by
  have e : (δ : ℂ) • (cplx Q * cplx S) = cplx (δ • (Q * S)) := by rw [cplx_mul', cplx_smul']
  have hsc : ∀ x y, Summable fun k => (cplx (δ • (Q * S)) ^ k) x y := fun x y => by
    simp only [cplx_pow]
    exact Complex.summable_ofReal.mpr (hs x y)
  obtain ⟨hu, hsum⟩ := neumann hsc (cplx Q)
  refine ⟨e ▸ hu, fun x y => ?_⟩
  have h := hsum x y
  simp only [cplx_pow, cplx_mul'] at h
  rw [continuation, e]
  exact h

/-- Existence of the continuation and the majorization (5.23). -/
lemma majorization {S Qa Qb : Matrix n n ℝ} {X : Matrix n n ℂ} {δ : ℝ} {va vb : n → ℝ} (hδ : 0 ≤ δ)
    (hS : ∀ x y, 0 ≤ S x y) (hX : Dom X Qa Qb) (hva : ∀ x, 0 < va x) (hvb : ∀ x, 0 < vb x)
    (ha : ∀ x, ((δ • (Qa * S)) *ᵥ va) x < va x) (hb : ∀ x, ((δ • (Qb * S)) *ᵥ vb) x < vb x) :
    IsUnit (1 - (δ : ℂ) • (X * cplx S)) ∧ IsUnit (1 - (δ : ℂ) • (cplx Qa * cplx S)) ∧
      IsUnit (1 - (δ : ℂ) • (cplx Qb * cplx S)) ∧
      (∀ x y, (continuation S δ (cplx Qa) x y).im = 0 ∧ 0 ≤ (continuation S δ (cplx Qa) x y).re ∧
        (continuation S δ (cplx Qb) x y).im = 0 ∧ 0 ≤ (continuation S δ (cplx Qb) x y).re) ∧
      ∀ x y, ‖continuation S δ X x y‖
        ≤ √((continuation S δ (cplx Qa) x y).re * (continuation S δ (cplx Qb) x y).re) := by
  have hnn : ∀ Q : Matrix n n ℝ, (∀ x y, 0 ≤ Q x y) → ∀ x y, 0 ≤ (δ • (Q * S)) x y := fun Q hQ x y =>
    mul_nonneg hδ (Finset.sum_nonneg fun z _ => mul_nonneg (hQ x z) (hS z y))
  obtain ⟨hApos, hAs⟩ := summable_pow_of_mulVec_lt (hnn Qa hX.1) hva ha
  obtain ⟨hBpos, hBs⟩ := summable_pow_of_mulVec_lt (hnn Qb hX.2.1) hvb hb
  have hT : Dom ((δ : ℂ) • (X * cplx S)) (δ • (Qa * S)) (δ • (Qb * S)) := by
    have hcS : Dom (cplx S) S S := ⟨hS, hS, fun x y => by
      rw [Real.mul_self_sqrt (hS x y)]
      simp [cplx, abs_of_nonneg (hS x y)]⟩
    have hδX : Dom ((δ : ℂ) • X) (δ • Qa) (δ • Qb) :=
      ⟨fun x y => mul_nonneg hδ (hX.1 x y), fun x y => mul_nonneg hδ (hX.2.1 x y), fun x y => by
        simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ]
        rw [Real.sqrt_mul hδ, Real.sqrt_mul hδ, mul_mul_mul_comm, Real.mul_self_sqrt hδ]
        exact mul_le_mul_of_nonneg_left (hX.2.2 x y) hδ⟩
    have h := hδX.mul hcS
    rwa [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul] at h
  have hTs : ∀ x y, Summable fun k => (((δ : ℂ) • (X * cplx S)) ^ k) x y := fun x y => by
    refine Summable.of_norm_bounded ((hAs x y).add (hBs x y)) fun k => ?_
    have h := hT.pow k
    refine (h.2.2 x y).trans ?_
    have h1 := two_mul_le_add_sq (√(((δ • (Qa * S)) ^ k) x y)) (√(((δ • (Qb * S)) ^ k) x y))
    rw [Real.sq_sqrt (h.1 x y), Real.sq_sqrt (h.2.1 x y)] at h1
    have h2 := mul_nonneg (Real.sqrt_nonneg (((δ • (Qa * S)) ^ k) x y))
      (Real.sqrt_nonneg (((δ • (Qb * S)) ^ k) x y))
    linarith
  obtain ⟨hu, hsum⟩ := neumann hTs X
  obtain ⟨hua, hsa⟩ := continuation_pair hAs
  obtain ⟨hub, hsb⟩ := continuation_pair hBs
  have hreal : ∀ (Q : Matrix n n ℝ), (∀ x y, 0 ≤ Q x y) → (∀ k x y, 0 ≤ ((δ • (Q * S)) ^ k) x y) →
      (∀ x y, HasSum (fun k => ((((δ • (Q * S)) ^ k * Q) x y : ℝ) : ℂ)) (continuation S δ (cplx Q) x y)) →
      ∀ x y, (continuation S δ (cplx Q) x y).im = 0 ∧ 0 ≤ (continuation S δ (cplx Q) x y).re ∧
        HasSum (fun k => ((δ • (Q * S)) ^ k * Q) x y) (continuation S δ (cplx Q) x y).re := by
    intro Q hQ hpos h x y
    have hre := Complex.hasSum_re (h x y)
    have him := Complex.hasSum_im (h x y)
    simp only [Complex.ofReal_re] at hre
    simp only [Complex.ofReal_im] at him
    refine ⟨him.unique hasSum_zero, hre.nonneg fun k => ?_, hre⟩
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hpos k x z) (hQ z y)
  have Ra := hreal Qa hX.1 hApos hsa
  have Rb := hreal Qb hX.2.1 hBpos hsb
  refine ⟨hu, hua, hub, fun x y => ⟨(Ra x y).1, (Ra x y).2.1, (Rb x y).1, (Rb x y).2.1⟩, fun x y => ?_⟩
  rw [Real.sqrt_mul (Ra x y).2.1]
  have hk : ∀ k, Dom (((δ : ℂ) • (X * cplx S)) ^ k * X) ((δ • (Qa * S)) ^ k * Qa) ((δ • (Qb * S)) ^ k * Qb) :=
    fun k => (hT.pow k).mul hX
  refine le_of_tendsto' (hsum x y).tendsto_sum_nat.norm fun N => ?_
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => (hk k).2.2 x y).trans ?_)
  refine (Real.sum_sqrt_mul_sqrt_le _ (fun k => (hk k).1 x y) fun k => (hk k).2.1 x y).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt (sum_le_hasSum _ (fun k _ => (hk k).1 x y) (Ra x y).2.2))
    (Real.sqrt_le_sqrt (sum_le_hasSum _ (fun k _ => (hk k).2.1 x y) (Rb x y).2.2))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- At `s' = 1` the rows of the continuation of a conjugate pair sum to `v / η`. -/
lemma sum_row {S Q : Matrix n n ℝ} {η τ : ℝ} {v : n → ℝ} (h : Pair S Q η τ v) (hη : 0 < η)
    (hu : IsUnit (1 - (τ : ℂ) • (cplx Q * cplx S))) (x : n) :
    ∑ y, continuation S τ (cplx Q) x y = ((v x / η : ℝ) : ℂ) := by
  have hr : (1 - τ • (Q * S)) *ᵥ (fun y => v y / η) = Q *ᵥ fun _ => 1 := by
    have e : (1 - τ • (Q * S)) *ᵥ v = η • (Q *ᵥ fun _ => (1 : ℝ)) := by
      funext z
      have e1 : ((τ • (Q * S)) *ᵥ v) z = τ * ∑ y, Q z y * (S *ᵥ v) y := by
        rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
        rfl
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, e1, h.2 z, Pi.smul_apply, smul_eq_mul]
      change _ = η * ∑ y, Q z y * 1
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    have e2 : (fun y => v y / η) = η⁻¹ • v := by
      funext y
      rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [e2, Matrix.mulVec_smul, e, smul_smul, inv_mul_cancel₀ hη.ne', one_smul]
  have hc : (1 - (τ : ℂ) • (cplx Q * cplx S)) *ᵥ (fun y => ((v y / η : ℝ) : ℂ)) = cplx Q *ᵥ fun _ => 1 := by
    have e : (1 : Matrix n n ℂ) - (τ : ℂ) • (cplx Q * cplx S)
        = Complex.ofRealHom.mapMatrix (1 - τ • (Q * S)) := by
      rw [map_sub, map_one, cplx_mul', cplx_smul']
      rfl
    funext z
    have h1 := (RingHom.map_mulVec Complex.ofRealHom (1 - τ • (Q * S)) (fun y => v y / η) z).symm
    have h2 := RingHom.map_mulVec Complex.ofRealHom Q (fun _ => 1) z
    rw [hr, h2] at h1
    rw [e]
    simp only [Function.comp_def, RingHom.mapMatrix_apply, map_one] at h1 ⊢
    exact h1
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have : continuation S τ (cplx Q) *ᵥ (fun _ => 1) = fun y => ((v y / η : ℝ) : ℂ) := by
    rw [continuation, ← Matrix.mulVec_mulVec, ← hc, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec]
  have := congrFun this x
  simpa [Matrix.mulVec, dotProduct] using this

/-- The continuation commutes with transposition. -/
lemma continuation_transpose {S : Matrix n n ℝ} (hS : Sᵀ = S) {τ : ℝ} {X : Matrix n n ℂ}
    (hu : IsUnit (1 - (τ : ℂ) • (X * cplx S))) :
    IsUnit (1 - (τ : ℂ) • (Xᵀ * cplx S)) ∧ continuation S τ Xᵀ = (continuation S τ X)ᵀ := by
  have hcS : (cplx S)ᵀ = cplx S := by
    unfold cplx
    rw [← Matrix.transpose_map, hS]
  have hB : (1 - (τ : ℂ) • (X * cplx S))ᵀ = 1 - (τ : ℂ) • (cplx S * Xᵀ) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul, hcS]
  have hdB : IsUnit (1 - (τ : ℂ) • (cplx S * Xᵀ)).det := by
    rw [← hB, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hdA : IsUnit (1 - (τ : ℂ) • (Xᵀ * cplx S)).det := by
    rw [← Matrix.smul_mul, Matrix.det_one_sub_mul_comm, Matrix.mul_smul]
    exact hdB
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hdA, ?_⟩
  have hcomm : (1 - (τ : ℂ) • (Xᵀ * cplx S)) * Xᵀ = Xᵀ * (1 - (τ : ℂ) • (cplx S * Xᵀ)) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
  unfold continuation
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hB]
  calc (1 - (τ : ℂ) • (Xᵀ * cplx S))⁻¹ * Xᵀ
      = (1 - (τ : ℂ) • (Xᵀ * cplx S))⁻¹ * (Xᵀ * (1 - (τ : ℂ) • (cplx S * Xᵀ)))
          * (1 - (τ : ℂ) • (cplx S * Xᵀ))⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc Xᵀ, Matrix.mul_nonsing_inv _ hdB, Matrix.mul_one]
    _ = Xᵀ * (1 - (τ : ℂ) • (cplx S * Xᵀ))⁻¹ := by
        rw [← hcomm, ← Matrix.mul_assoc (1 - (τ : ℂ) • (Xᵀ * cplx S))⁻¹, Matrix.nonsing_inv_mul _ hdA,
          Matrix.one_mul]

/-! ### The two-resolvent matrices -/

variable {M : ℕ}

/-- `M⁻¹ ∑ |G_{(x,a)(y,b)}|²`. -/
noncomputable def sqBlock (G : Matrix (n × Fin M) (n × Fin M) ℂ) : Matrix n n ℝ :=
  fun x y => (M : ℝ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, ‖G (x, a) (y, b)‖ ^ 2

omit [Fintype n] [DecidableEq n] in
lemma sqBlock_nonneg (G : Matrix (n × Fin M) (n × Fin M) ℂ) (x y : n) : 0 ≤ sqBlock G x y :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [Fintype n] [DecidableEq n] in
lemma sqBlock_conjTranspose (G : Matrix (n × Fin M) (n × Fin M) ℂ) : sqBlock Gᴴ = (sqBlock G)ᵀ := by
  ext x y
  simp only [sqBlock, Matrix.transpose_apply, Matrix.conjTranspose_apply, norm_star]
  rw [Finset.sum_comm]

omit [Fintype n] [DecidableEq n] in
lemma twoRes_self_adjoint (G : Matrix (n × Fin M) (n × Fin M) ℂ) : twoRes G Gᴴ = cplx (sqBlock G) := by
  ext x y
  simp only [twoRes, cplx, sqBlock, Matrix.map_apply, Matrix.conjTranspose_apply, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_pow, Complex.star_def,
    Complex.mul_conj']

omit [Fintype n] [DecidableEq n] in
lemma twoRes_adjoint_self (G : Matrix (n × Fin M) (n × Fin M) ℂ) : twoRes Gᴴ G = cplx (sqBlock G)ᵀ := by
  rw [QD.Lib.twoRes_swap, twoRes_self_adjoint]
  rfl

omit [Fintype n] [DecidableEq n] in
lemma dom_twoRes (G₁ G₂ : Matrix (n × Fin M) (n × Fin M) ℂ) :
    Dom (twoRes G₁ G₂) (sqBlock G₁) (sqBlock G₂)ᵀ := by
  refine ⟨sqBlock_nonneg G₁, fun x y => sqBlock_nonneg G₂ y x, fun x y => ?_⟩
  have hM : (0 : ℝ) ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have h2 : sqBlock G₂ y x = (M : ℝ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, ‖G₂ (y, b) (x, a)‖ ^ 2 := by
    rw [sqBlock, Finset.sum_comm]
  rw [Matrix.transpose_apply, h2, sqBlock, Real.sqrt_mul hM, Real.sqrt_mul hM, mul_mul_mul_comm,
    Real.mul_self_sqrt hM, twoRes, norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ hM
  simp only [← Fintype.sum_prod_type']
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- **Lemma 5.7**. -/
theorem proof : QD.M1Ward.Stmt → QD.Stability.Stmt → QD.M1ContinuationClaim.Stmt → QD.WardPairClaim.Stmt →
    QD.M1Majorization.Stmt := by
  intro hW hSt _ _ cstar hc0 hc1 Λ hΛ c hc hdeg M hM H' hH η hη s s' hs0 hss' hs'1 hpos E₁ E₂ up₁ up₂ g₁ g₂ S OnBranch hb₁ hb₂ R₁ R₂ G₁ G₂ δ X X₁ X₂
  have hcnn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hS : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg hcnn hdeg
  have hrow : ∀ x, ∑ y, S x y = 1 := QD.Lib.Walk.walkMatrix_row_sum
  have hsymm : Sᵀ = S := Matrix.ext fun x y => QD.Lib.Walk.walkMatrix_symm y x
  have hs1 : s ≤ 1 := hss'.trans hs'1
  have hbranch : ∀ (E : ℝ) (g : Λ → ℂ), OnBranch E g → (∀ x, 0 < (g x).im) ∧
      Pair S (sqBlock (shiftedResolvent H' S s ⟨E, η⟩ g)) η (1 - s) (fun x => (g x).im) ∧
      Pair S (sqBlock (shiftedResolvent H' S s ⟨E, η⟩ g))ᵀ η (1 - s) (fun x => (g x).im) := by
    intro E g hb
    have hdata : SolvesShifted H' S s ⟨E, η⟩ g ∧ (∀ x, 0 < (g x).im) ∧
        ∀ x, 0 < η + (1 - s) * (S *ᵥ fun y => (g y).im) x := by
      have st := hSt cstar hc0 hc1 Λ hΛ c hc hdeg M hM H' hH s hs0 hs1
      rcases hb with ⟨h0, hup⟩ | ⟨h0, hbr⟩
      · have him : ∀ x, 0 < (g x).im := (st.2.1 _ g hup).2.1
        refine ⟨hup.2.1, him, fun x => add_pos_of_pos_of_nonneg h0 (mul_nonneg (sub_nonneg.mpr hs1) ?_)⟩
        exact Finset.sum_nonneg fun y _ => mul_nonneg (hS x y) (him y).le
      · have hτ : 0 < 1 - s := sub_pos.mpr hbr.1
        have him : ∀ x, 0 < (g x).im := (st.2.2 hτ E g hbr).2.1
        have e : (⟨E, η⟩ : ℂ) = (E : ℂ) := by rw [h0]; rfl
        refine ⟨e ▸ hbr.2.1, him, fun x => ?_⟩
        rw [h0, zero_add]
        exact mul_pos hτ (hbr.2.2.1 x)
    obtain ⟨hsol, him, hw⟩ := hdata
    have W := hW cstar hc0 hc1 Λ hΛ c hc hdeg M hM H' hH s hs0 hs1 ⟨E, η⟩ hη g hsol hw
    have W1 := W.2.2.2.1
    have W2 := W.2.2.2.2
    rw [twoRes_self_adjoint] at W1 W2
    refine ⟨him, ⟨sqBlock_nonneg _, fun x => ?_⟩, ⟨fun x y => sqBlock_nonneg _ y x, fun x => ?_⟩⟩
    · exact Complex.ofReal_injective ((W1 x).trans (by push_cast; rfl))
    · exact Complex.ofReal_injective ((W2 x).trans (by push_cast; rfl))
  obtain ⟨hv₁, P₁, P₁'⟩ := hbranch E₁ g₁ hb₁
  obtain ⟨hv₂, P₂, P₂'⟩ := hbranch E₂ g₂ hb₂
  set v₁ : Λ → ℝ := fun x => (g₁ x).im
  set v₂ : Λ → ℝ := fun x => (g₂ x).im
  have Q₁ : Pair S (sqBlock G₁) η (1 - s) v₁ ∧ Pair S (sqBlock G₁)ᵀ η (1 - s) v₁ := by
    cases up₁
    · have e : sqBlock G₁ = (sqBlock R₁)ᵀ := sqBlock_conjTranspose R₁
      rw [e, Matrix.transpose_transpose]
      exact ⟨P₁', P₁⟩
    · exact ⟨P₁, P₁'⟩
  have Q₂ : Pair S (sqBlock G₂)ᵀ η (1 - s) v₂ := by
    cases up₂
    · have e : sqBlock G₂ = (sqBlock R₂)ᵀ := sqBlock_conjTranspose R₂
      rw [e, Matrix.transpose_transpose]
      exact P₂
    · exact P₂'
  have hX₁ : X₁ = cplx (sqBlock G₁) := twoRes_self_adjoint G₁
  have hX₂ : X₂ = cplx (sqBlock G₂)ᵀ := twoRes_adjoint_self G₂
  have hδ : 0 ≤ δ := sub_nonneg.mpr hss'
  have hδτ : δ ≤ 1 - s := by
    change s' - s ≤ 1 - s
    linarith
  have hpos' : 0 < η + (1 - s - δ) := by
    have : 1 - s - δ = 1 - s' := by
      change 1 - s - (s' - s) = 1 - s'
      ring
    rwa [this]
  obtain ⟨u, ua, ub, hre, hmaj⟩ := majorization (S := S) hδ hS (dom_twoRes G₁ G₂) hv₁ hv₂
    (Q₁.1.mulVec_lt hS hrow hv₁ hη hδτ hpos') (Q₂.mulVec_lt hS hrow hv₂ hη hδτ hpos')
  rw [← hX₁] at ua hre hmaj
  rw [← hX₂] at ub hre hmaj
  refine ⟨u, ua, ub, hre, hmaj, fun h1 h0 => ?_⟩
  have hδ1 : δ = 1 - s := by
    change s' - s = 1 - s
    rw [h1]
  rw [hX₁] at ua ⊢
  rw [hδ1] at ua ⊢
  have ht := continuation_transpose hsymm ua
  refine ⟨fun x => sum_row Q₁.1 h0 ua x, fun x => ?_⟩
  have hc' : (cplx (sqBlock G₁))ᵀ = cplx (sqBlock G₁)ᵀ := rfl
  rw [hc'] at ht
  have h := sum_row Q₁.2 h0 ht.1 x
  rw [ht.2] at h
  exact h

end QD.M1Majorization
