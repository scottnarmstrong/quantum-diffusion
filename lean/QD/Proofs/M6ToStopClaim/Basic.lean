module

public import QD.Statements.M6.M6ToStopClaim
public import QD.Proofs.M6ToStopClaim.Kernel
public import QD.Lib.Cplx
public import QD.Lib.Eigenbasis
public import QD.Lib.Resolvent
public import QD.Lib.ShiftedArg
public import QD.Lib.Semicircle
public import QD.Lib.WardIdentity
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Elementary facts and Ward bounds for the resolvent (§10.2)
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder Topology
open Finset

namespace QD.M6ToStopClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Elementary facts -/

lemma eventually_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M ∧ (M : ℝ) ^ (-0.49 : ℝ) ≤ δ := by
  have h : Filter.Tendsto (fun M : ℕ => (M : ℝ) ^ (-0.49 : ℝ)) Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.49)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h.eventually_le_const hδ)
  exact ⟨N + 1, fun M hM => ⟨by omega, hN M (by omega)⟩⟩

lemma height_facts {s η : ℝ} (hs0 : 0 ≤ s) (_hs1 : s ≤ 1) (hη1 : η ≤ 1)
    (hpos : 0 < 1 - s + η) :
    1 / √2 ≤ heightLength (1 - s) η ∧ heightLength (1 - s) η ^ 2 = (1 - s + η)⁻¹ ∧
      heightLength (1 - s) η ^ (-2 : ℝ) = 1 - s + η := by
  have e : heightLength (1 - s) η = (√(1 - s + η))⁻¹ := by
    unfold heightLength
    rw [Real.rpow_neg hpos.le, Real.sqrt_eq_rpow]
  have hsq : 0 < √(1 - s + η) := Real.sqrt_pos.2 hpos
  have h2 : heightLength (1 - s) η ^ 2 = (1 - s + η)⁻¹ := by
    rw [e, inv_pow, Real.sq_sqrt hpos.le]
  refine ⟨?_, h2, ?_⟩
  · rw [e, one_div]
    exact inv_anti₀ hsq (Real.sqrt_le_sqrt (by linarith))
  · have h0 : 0 ≤ heightLength (1 - s) η := by
      rw [e]
      positivity
    rw [Real.rpow_neg h0, Real.rpow_two, h2, inv_inv]

lemma root_facts {a b' E η κ : ℝ} (ha : -2 < a) (hab : a ≤ b') (hb : b' < 2)
    (hκ : κ = √((4 - (max |a| |b'|) ^ 2) / 64)) (haE : a ≤ E) (hEb : E ≤ b') (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) :
    let z : ℂ := ⟨E, η⟩
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    0 < κ ∧ κ ^ 2 ≤ 1 / 16 ∧ m * m + z * m + 1 = 0 ∧ ‖m‖ ≤ 1 ∧ κ ≤ m.im ∧ (η = 0 → ‖m‖ = 1) := by
  intro z m
  set A := max |a| |b'| with hA
  have hA2 : A < 2 := by
    refine max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (le_max_left _ _)
  have hEA : |E| ≤ A := by
    have h1 : -|a| ≤ a := neg_abs_le a
    have h2 : b' ≤ |b'| := le_abs_self b'
    have h3 : |a| ≤ A := le_max_left _ _
    have h4 : |b'| ≤ A := le_max_right _ _
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hpos : 0 < (4 - A ^ 2) / 64 := by nlinarith only [hA2, hA0]
  have hE2 : |E| < 2 := hEA.trans_lt hA2
  obtain ⟨hroot, hsign, hm0, hup⟩ := QD.Lib.Semicircle.param_root (E := E) (η := η) hE2 hη0 true z m
    rfl rfl
  have hzim : z.im = η := rfl
  obtain ⟨hm1, hinv, hlow⟩ := QD.Lib.Semicircle.root_bounds (z := z) (m := m) (A := A) hroot hEA
    hA2 (by rw [hzim, abs_of_nonneg hη0]; exact hη1) hsign hm0
  have hκ2 : κ ^ 2 = (4 - A ^ 2) / 64 := by rw [hκ, Real.sq_sqrt hpos.le]
  have hκ0 : 0 < κ := hκ ▸ Real.sqrt_pos.2 hpos
  have hmim : 0 < m.im := hup
  refine ⟨hκ0, ?_, hroot, hm1, ?_, fun h0 => ?_⟩
  · rw [hκ2]
    nlinarith only [sq_nonneg A]
  · exact le_of_pow_le_pow_left₀ two_ne_zero hmim.le (hκ2 ▸ hlow)
  · rw [hzim, h0] at hinv
    simp only [abs_zero, zero_div, add_zero, inv_eq_one] at hinv
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hinv

/-- The properties of the walk matrix that are used. -/
structure WalkData (S : Matrix Λ Λ ℝ) (B : Matrix Λ Λ ℂ) : Prop where
  nonneg : ∀ x y, 0 ≤ S x y
  symm : ∀ x y, S x y = S y x
  row : ∀ x, ∑ y, S x y = 1
  range : ∀ x y : Λ, S x y ≠ 0 → dist3 x y ≤ 1
  repr : cplx S = (2⁻¹ : ℂ) • (1 + B)
  Bnorm : ‖B‖ ≤ 1
  Brange : ∀ x y : Λ, B x y ≠ 0 → supDist x.1 y.1 ≤ 1
  norm : ‖cplx S‖ ≤ 1

lemma walkData {cd : Cond} {cstar : ℝ} (hc : 0 < cstar) (hcd : ∀ x j, cstar ≤ cd x j)
    (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (Λ : Finset (Fin 3 → ℤ)) :
    ∃ B : Matrix Λ Λ ℂ, WalkData (walkMatrix cd Λ) B := by
  have h0 : ∀ x j, 0 ≤ cd x j := fun x j => hc.le.trans (hcd x j)
  obtain ⟨B, hB, hBn, hn, -, -, hBr⟩ := QD.Lib.Walk.walkMatrix_facts (cf := cd) (Λ := Λ) h0 hdeg
  exact ⟨B, ⟨QD.Lib.Walk.walkMatrix_nonneg h0 hdeg, QD.Lib.Walk.walkMatrix_symm,
    QD.Lib.Walk.walkMatrix_row_sum, QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero, hB, hBn, hBr,
    hn⟩⟩

lemma mulVec_bounds {S : Matrix Λ Λ ℝ} {B : Matrix Λ Λ ℂ} (hS : WalkData S B)
    {v : Λ → ℝ} {l u : ℝ} (hl : ∀ x, l ≤ v x) (hu : ∀ x, v x ≤ u) (x : Λ) :
    l ≤ (S *ᵥ v) x ∧ (S *ᵥ v) x ≤ u := by
  have e : ∀ c : ℝ, ∑ y, S x y * c = c := fun c => by rw [← sum_mul, hS.row, one_mul]
  constructor
  · refine (e l).symm.le.trans (sum_le_sum fun y _ => ?_)
    exact mul_le_mul_of_nonneg_left (hl y) (hS.nonneg x y)
  · refine le_trans (sum_le_sum fun y _ => ?_) (e u).le
    exact mul_le_mul_of_nonneg_left (hu y) (hS.nonneg x y)

/-! ### The resolvent with a positive imaginary floor -/

lemma resolvent_floor (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hH : H'.IsHermitian)
    (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (g : Λ → ℂ) {d : ℝ} (hd : 0 < d)
    (hfl : ∀ x, d ≤ z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x) :
    let D : Λ → ℂ := fun x => ((z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x : ℝ) : ℂ)
    let G := shiftedResolvent H' S s z g
    IsUnit (shiftedArg H' S s z g) ∧ matImPart G = Gᴴ * orbDiag D * G ∧
      matImPart G = G * orbDiag D * Gᴴ ∧ ‖G‖ ≤ d⁻¹ := by
  intro D G
  have hunit := QD.Lib.Resolvent.isUnit_arg (H' := H') (S := S) hH s z g fun x => hd.trans_le (hfl x)
  obtain ⟨w1, w2⟩ := QD.Lib.ward_matrix (shiftedArg H' S s z g)
    (fun x => z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x) hunit (QD.Lib.ShiftedArg.arg_sub_conj H' hH S s z g)
  refine ⟨hunit, w1, w2, ?_⟩
  have hIm : ‖matImPart G‖ ≤ ‖G‖ := by
    unfold matImPart
    rw [norm_smul]
    have h1 : ‖(2 * Complex.I)⁻¹‖ = 2⁻¹ := by simp
    have h2 : ‖G - Gᴴ‖ ≤ ‖G‖ + ‖G‖ :=
      (norm_sub_le _ _).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose])
    rw [h1]
    linarith
  have key : ∀ v : EuclideanSpace ℂ (Λ × Fin M),
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) G v‖ ^ 2 ≤ ‖G‖ * d⁻¹ * ‖v‖ ^ 2 := by
    intro v
    set f : Λ × Fin M → ℂ := WithLp.ofLp v with hf
    set u : Λ × Fin M → ℂ := G *ᵥ f with hu
    have hL : d * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) G v‖ ^ 2
        ≤ (star f ⬝ᵥ (matImPart G *ᵥ f)).re := by
      have e : star f ⬝ᵥ (matImPart G *ᵥ f) = star u ⬝ᵥ (orbDiag D *ᵥ u) := by
        have e1 : matImPart G = Gᴴ * orbDiag D * G := w1
        rw [e1, hu, Matrix.star_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec]
      have e2 : (star u ⬝ᵥ (orbDiag D *ᵥ u)).re
          = ∑ p, (z.im + (1 - s) * (S *ᵥ fun y => (g y).im) p.1) * ‖u p‖ ^ 2 := by
        simp only [dotProduct, orbDiag, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
        refine sum_congr rfl fun p _ => ?_
        have : star (u p) * (D p.1 * u p)
            = (((z.im + (1 - s) * (S *ᵥ fun y => (g y).im) p.1) * ‖u p‖ ^ 2 : ℝ) : ℂ) := by
          rw [← starRingEnd_apply, mul_left_comm, Complex.conj_mul']
          simp only [D]
          push_cast
          ring
        rw [this, Complex.ofReal_re]
      rw [e, e2, EuclideanSpace.norm_sq_eq, mul_sum]
      refine sum_le_sum fun p _ => ?_
      rw [Matrix.ofLp_toEuclideanCLM]
      exact mul_le_mul_of_nonneg_right (hfl p.1) (sq_nonneg _)
    have hR : (star f ⬝ᵥ (matImPart G *ᵥ f)).re ≤ ‖G‖ * ‖v‖ ^ 2 := by
      refine (Complex.re_le_norm _).trans ((QD.Lib.dot_le _ f f).trans ?_)
      have : QD.Lib.nv f = ‖v‖ := by
        unfold QD.Lib.nv
        rw [hf, WithLp.toLp_ofLp]
      rw [this, mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right hIm (sq_nonneg _)
    have := hL.trans hR
    rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hd, mul_comm]
    exact this
  have hsq : ‖G‖ ^ 2 ≤ ‖G‖ * d⁻¹ := by
    have h1 : ‖G‖ ≤ √(‖G‖ * d⁻¹) := by
      rw [Matrix.cstar_norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
      rw [← Matrix.cstar_norm_def]
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact key v
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (Real.sq_sqrt (by positivity))
  rcases (norm_nonneg G).eq_or_lt with h0 | h0
  · rw [← h0]
    exact (inv_pos.2 hd).le
  · rw [sq] at hsq
    exact le_of_mul_le_mul_left hsq h0

lemma norm_siteTrace_le (hM : 0 < M) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    ‖siteTrace G x‖ ≤ ‖G‖ := by
  unfold siteTrace
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by exact_mod_cast hM)]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun a _ => QD.Lib.Walk.norm_entry_le_norm G (x, a) (x, a)).trans_eq ?_
  simp

/-- The two Ward identities of the two-resolvent matrix. -/
lemma ward_pair (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (D : Λ → ℝ)
    (w1 : matImPart G = Gᴴ * orbDiag (fun x => ((D x : ℝ) : ℂ)) * G)
    (w2 : matImPart G = G * orbDiag (fun x => ((D x : ℝ) : ℂ)) * Gᴴ) (x : Λ) :
    ∑ y, twoRes G Gᴴ x y * (D y : ℂ) = ((siteTrace G x).im : ℂ) ∧
      ∑ y, twoRes G Gᴴ y x * (D y : ℂ) = ((siteTrace G x).im : ℂ) := by
  have hdiag : ∀ p, matImPart G p p = ((G p p).im : ℂ) := by
    intro p
    have h := Complex.sub_conj (G p p)
    simp only [matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
      smul_eq_mul, ← starRingEnd_apply, h]
    push_cast
    field_simp
  have htr : ∑ a : Fin M, (M : ℂ)⁻¹ * matImPart G (x, a) (x, a) = ((siteTrace G x).im : ℂ) := by
    have e : (siteTrace G x).im = (M : ℝ)⁻¹ * ∑ a, (G (x, a) (x, a)).im := by
      unfold siteTrace
      rw [← Complex.im_sum, ← Complex.im_ofReal_mul]
      push_cast
      rfl
    simp only [e, hdiag, ← mul_sum]
    push_cast
    rfl
  constructor
  · rw [← htr, w2]
    simp only [Matrix.mul_apply (M := G * _), orbDiag, Matrix.mul_diagonal, twoRes,
      Fintype.sum_prod_type, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => sum_congr rfl fun b _ => ?_
    ring
  · rw [← htr, w1]
    simp only [Matrix.mul_apply (M := Gᴴ * _), orbDiag, Matrix.mul_diagonal, twoRes,
      Fintype.sum_prod_type, mul_sum, sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring

lemma norm_twoRes_le_of_ward (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (D v : Λ → ℝ)
    {d u : ℝ} (hd : 0 < d) (hu : 0 ≤ u) (hD : ∀ x, d ≤ D x) (hv : ∀ x, v x ≤ u)
    (h1 : ∀ x, ∑ y, twoRes G Gᴴ x y * (D y : ℂ) = (v x : ℂ))
    (h2 : ∀ x, ∑ y, twoRes G Gᴴ y x * (D y : ℂ) = (v x : ℂ)) :
    ‖twoRes G Gᴴ‖ ≤ u / d := by
  set r : Λ → Λ → ℝ := fun x y => (M : ℝ)⁻¹ * ∑ a, ∑ b, ‖G (x, a) (y, b)‖ ^ 2 with hr
  have hr0 : ∀ x y, 0 ≤ r x y := fun x y => by positivity
  have he : ∀ x y, twoRes G Gᴴ x y = (r x y : ℂ) := fun x y =>
    QD.Lib.Resolvent.twoRes_conjTranspose G x y
  have hn : ∀ x y, ‖twoRes G Gᴴ x y‖ = r x y := fun x y => by
    rw [he, Complex.norm_real, Real.norm_of_nonneg (hr0 x y)]
  have key : ∀ (w : Λ → ℝ) (x : Λ), (∀ y, 0 ≤ w y) → ∑ y, (w y : ℂ) * (D y : ℂ) = (v x : ℂ) →
      ∑ y, w y ≤ u / d := by
    intro w x hw h
    have h' : ∑ y, w y * D y = v x := by exact_mod_cast h
    rw [le_div_iff₀ hd, sum_mul]
    refine le_trans (sum_le_sum fun y _ => ?_) (h'.le.trans (hv x))
    exact mul_le_mul_of_nonneg_left (hD y) (hw y)
  refine QD.Lib.Schur.norm_le_of_row_col_sum _ (div_nonneg hu hd.le) (fun x => ?_) fun y => ?_
  · simp only [hn]
    refine key (r x) x (hr0 x) ?_
    simp only [← he]
    exact h1 x
  · simp only [hn]
    refine key (fun x => r x y) y (fun x => hr0 x y) ?_
    simp only [← he]
    exact h2 y

end QD.M6ToStopClaim
