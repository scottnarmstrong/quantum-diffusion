module

public import QD.Statements.P1.FormsFactsClaim
public import QD.Lib.Walk
public import QD.Lib.Cplx
public import QD.Lib.CellAverage
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Proof of the text claim `FormsFactsClaim`

§3.1. Positivity of `v = Im g` comes from the quadratic form of the shifted matrix on a column of
its inverse. `T` is invertible because an element `f` of its kernel has cell averages `h` with `h (1 - cμ + c 𝒬v) = 0`. The minimum in
(2.7) is the normal equation. The facts `S ≥ 0` and `0 ⪯ 1 - S` come from `QD.Lib.Walk`.
-/

public section

open MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace QD.FormsFactsClaim

open QD.Lib QD.Lib.Cplx

/-! ### Real matrices inside complex matrices -/

section Real

variable {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ)

omit [Fintype n] [DecidableEq n] in
lemma cplx_conjTranspose : (cplx A)ᴴ = cplx Aᵀ := by
  ext
  simp [cplx]

omit [DecidableEq n] in
/-- A real matrix which is positive semidefinite as a complex matrix is positive semidefinite. -/
lemma posSemidef_of_cplx {A : Matrix n n ℝ} (hA : (cplx A).PosSemidef) : A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext i j
    simpa [cplx] using congrArg Complex.re (hA.isHermitian.apply i j)
  · have h := hA.dotProduct_mulVec_nonneg fun i => (v i : ℂ)
    have e : star (fun i => (v i : ℂ)) ⬝ᵥ (cplx A *ᵥ fun i => (v i : ℂ)) = ((v ⬝ᵥ (A *ᵥ v) : ℝ) : ℂ) := by
      simp [dotProduct, Matrix.mulVec, cplx]
    rw [e] at h
    rw [star_trivial]
    exact Complex.zero_le_real.mp h

end Real

/-! ### Positivity of the imaginary part of the trace field -/

section Resolvent

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- If `Im z + τ (S Im g) > 0` at every site, then a solution of the shifted equation has `Im g > 0`. -/
lemma im_pos_of_solvesShifted {H' : Matrix (σ × Fin M) (σ × Fin M) ℂ} (hH : H'.IsHermitian) (hM : 0 < M)
    {S : Matrix σ σ ℝ} {s : ℝ} {z : ℂ} {g : σ → ℂ} (hg : SolvesShifted H' S s z g)
    (hd : ∀ x, 0 < z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x) (x : σ) : 0 < (g x).im := by
  set A := shiftedArg H' S s z g with hA
  have key : ∀ p, 0 < (A⁻¹ p p).im := by
    intro p
    set w : σ × Fin M → ℂ := A⁻¹ *ᵥ Pi.single p 1 with hw
    have hAw : A *ᵥ w = Pi.single p 1 := by
      rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hg.1),
        Matrix.one_mulVec]
    have hwp : w p = A⁻¹ p p := by rw [hw, Matrix.mulVec_single_one, Matrix.col_apply]
    set d : σ × Fin M → ℂ := fun q => z + ((1 - s : ℝ) : ℂ) * (cplx S *ᵥ g) q.1 with hdd
    have hdim : ∀ q, (d q).im = z.im + (1 - s) * (S *ᵥ fun y => (g y).im) q.1 := by
      intro q
      have him : ((cplx S *ᵥ g) q.1).im = (S *ᵥ fun y => (g y).im) q.1 := by
        simp [cplx, Matrix.mulVec, dotProduct, Complex.im_sum]
      simp only [hdd, Complex.add_im, Complex.im_ofReal_mul, him]
    have hsplit : A = H' - Matrix.diagonal d := by
      ext a b
      rcases eq_or_ne a b with rfl | hab
      · simp [hA, shiftedArg, orbDiag, hdd, sub_sub]
      · simp [hA, shiftedArg, orbDiag, hab]
    have h1 : star w ⬝ᵥ (A *ᵥ w) = conj (A⁻¹ p p) := by
      rw [hAw, dotProduct_single, mul_one, Pi.star_apply, hwp, Complex.star_def]
    have h2 : star w ⬝ᵥ (A *ᵥ w) = star w ⬝ᵥ (H' *ᵥ w) - ∑ q, d q * (Complex.normSq (w q) : ℂ) := by
      rw [hsplit, Matrix.sub_mulVec, dotProduct_sub]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def, Complex.normSq_eq_conj_mul_self]
      ring
    have h0 : (star w ⬝ᵥ (H' *ᵥ w)).im = 0 := hH.im_star_dotProduct_mulVec_self w
    have h3 : (A⁻¹ p p).im = ∑ q, (d q).im * Complex.normSq (w q) := by
      have := congrArg Complex.im (h1.symm.trans h2)
      simpa only [Complex.conj_im, Complex.sub_im, h0, zero_sub, neg_inj, Complex.im_sum, Complex.im_mul_ofReal]
        using this
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, Matrix.mulVec_zero] at hAw
      have := congrFun hAw p
      simp at this
    obtain ⟨q, hq⟩ := Function.ne_iff.mp hw0
    have hpos : ∀ r, 0 < (d r).im := fun r => by
      rw [hdim]
      exact hd r.1
    rw [h3]
    exact Finset.sum_pos' (fun r _ => mul_nonneg (hpos r).le (Complex.normSq_nonneg _))
      ⟨q, Finset.mem_univ _, mul_pos (hpos q) (Complex.normSq_pos.mpr hq)⟩
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have htr : g x = (((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ a : Fin M, A⁻¹ (x, a) (x, a) := by
    rw [hg.2 x, Complex.ofReal_inv, Complex.ofReal_natCast]
    rfl
  rw [htr, Complex.im_ofReal_mul, Complex.im_sum]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hM)) (Finset.sum_pos (fun a _ => key (x, a)) Finset.univ_nonempty)

end Resolvent

/-- `Im msc(z) ≥ 0` in the upper half-plane. -/
lemma im_scStieltjes_nonneg {z : ℂ} (hz : 0 < z.im) : 0 ≤ (scStieltjes z).im := by
  unfold scStieltjes
  by_cases h : Integrable (fun s : ℝ => ((s : ℂ) - z)⁻¹) semicircleLaw
  · rw [← RCLike.im_eq_complex_im, ← integral_im h]
    refine integral_nonneg fun s => ?_
    simp only [Pi.zero_apply, RCLike.im_eq_complex_im, Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub,
      neg_neg]
    exact div_nonneg hz.le (Complex.normSq_nonneg _)
  · simp [integral_undef h]

/-! ### The transform at a conjugate pair -/

section Transform

variable {Λ : Finset (Fin 3 → ℤ)} (𝒢 : Finpartition Λ)

/-- A function which is constant on cells comes out of the average. -/
lemma realAverage_mulVec_mul (a h : Λ → ℝ) (hh : ∀ x y : Λ, 𝒢.part x.1 = 𝒢.part y.1 → h y = h x) (x : Λ) :
    (realAverage 𝒢 *ᵥ fun y => a y * h y) x = (realAverage 𝒢 *ᵥ a) x * h x := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : 𝒢.part x.1 = 𝒢.part y.1
  · rw [hh x y hxy, mul_assoc]
  · simp [realAverage, hxy]

lemma realAverage_mulVec_eq_of_part_eq (f : Λ → ℝ) (x y : Λ) (h : 𝒢.part x.1 = 𝒢.part y.1) :
    (realAverage 𝒢 *ᵥ f) y = (realAverage 𝒢 *ᵥ f) x := by
  simp only [Matrix.mulVec, dotProduct, realAverage, h]

/-- `1 + c diag(u - μ) 𝒬` is invertible for `u > 0`, `c > 0` and `c μ ≤ 1`. -/
lemma isUnit_one_add_average {u : Λ → ℝ} {μ c : ℝ} (hu : ∀ x, 0 < u x) (hc : 0 < c) (hcμ : c * μ ≤ 1) :
    IsUnit (1 + c • (Matrix.diagonal (fun x => u x - μ) * realAverage 𝒢)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨f, hf0, hf⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set h := realAverage 𝒢 *ᵥ f with hh
  have hfx : ∀ x, f x = (-c * u x + c * μ) * h x := by
    intro x
    have := congrFun hf x
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← hh] at this
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul, Pi.zero_apply] at this
    linear_combination this
  have hzero : ∀ x, h x = 0 := by
    intro x
    have havg : h x = (realAverage 𝒢 *ᵥ fun y => -c * u y + c * μ) x * h x := by
      rw [← realAverage_mulVec_mul 𝒢 _ h (fun a b hab => realAverage_mulVec_eq_of_part_eq 𝒢 f a b hab) x]
      exact congrFun (congrArg (realAverage 𝒢 *ᵥ ·) (funext hfx)) x
    have hsum : (realAverage 𝒢 *ᵥ fun y => -c * u y + c * μ) x = -c * (realAverage 𝒢 *ᵥ u) x + c * μ := by
      simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, realAverage_row_sum,
        one_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun y _ => by ring
    have hpos : 0 < (realAverage 𝒢 *ᵥ u) x := by
      refine Finset.sum_pos' (fun y _ => mul_nonneg (realAverage_nonneg 𝒢 x y) (hu y).le)
        ⟨x, Finset.mem_univ _, mul_pos ?_ (hu x)⟩
      simp only [realAverage, ite_true]
      exact inv_pos.mpr (card_part_pos 𝒢 x)
    rw [hsum] at havg
    have hprod : (1 - c * μ + c * (realAverage 𝒢 *ᵥ u) x) * h x = 0 := by linear_combination havg
    have hfac : 0 < 1 - c * μ + c * (realAverage 𝒢 *ᵥ u) x := by
      have := mul_pos hc hpos
      linarith
    exact (mul_eq_zero.mp hprod).resolve_left hfac.ne'
  exact hf0 (funext fun x => by rw [hfx x, hzero x, mul_zero, Pi.zero_apply])

/-- At a conjugate pair or a real energy, `T` has real entries and is invertible. -/
lemma exists_real_transformT {τ δ μ : ℝ} {u : Λ → ℝ} (hτ : 0 < τ) (hδ : 0 ≤ δ) (hden : 0 < δ + τ * μ)
    (hu : ∀ x, 0 < u x) :
    ∃ TR : Matrix Λ Λ ℝ, transformT (cellAverage 𝒢) τ (δ : ℂ) (μ : ℂ) (fun x => (u x : ℂ)) = cplx TR ∧ IsUnit TR := by
  refine ⟨1 + (τ / (δ + τ * μ)) • (Matrix.diagonal (fun x => u x - μ) * realAverage 𝒢), ?_,
    isUnit_one_add_average 𝒢 hu (div_pos hτ hden) ?_⟩
  · have hdiag : (Matrix.diagonal fun x => (u x : ℂ) - μ) = cplx (Matrix.diagonal fun x => u x - μ) := by
      rw [cplx, Matrix.diagonal_map Complex.ofReal_zero]
      simp only [Complex.ofReal_sub]
    have hc : (τ : ℂ) / ((δ : ℂ) + τ * μ) = ((τ / (δ + τ * μ) : ℝ) : ℂ) := by push_cast; rfl
    rw [transformT, cplx_add, cplx_one, cplx_smul, cplx_mul, ← cellAverage_eq_cplx, hdiag, hc]
  · rw [div_mul_eq_mul_div, div_le_one hden]
    linarith

end Transform

/-! ### The forms of a real invertible transform -/

section Forms

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {S TR : Matrix σ σ ℝ} {τ : ℝ}

lemma posDef_add_formP (hL : (1 - cplx S).PosSemidef) (hτ : 0 < τ) (hT : IsUnit TR) :
    (1 - S + τ • (TRᵀ * TR)).PosDef := by
  have h := Matrix.PosDef.conjTranspose_mul_self TR (Matrix.mulVec_injective_of_isUnit hT)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [← cplx_one, ← cplx_sub] at hL
  exact Matrix.PosDef.posSemidef_add (posSemidef_of_cplx hL) (h.smul hτ)

lemma posDef_add_formP_cplx (hL : (1 - cplx S).PosSemidef) (hτ : 0 < τ) (hT : IsUnit TR) :
    (1 - cplx S + (τ : ℂ) • formP (cplx TR)).PosDef := by
  have h := Matrix.PosDef.conjTranspose_mul_self (cplx TR) (Matrix.mulVec_injective_of_isUnit (isUnit_cplx hT))
  rw [cplx_conjTranspose, cplx_transpose] at h
  exact Matrix.PosDef.posSemidef_add hL (h.smul (Complex.zero_lt_real.mpr hτ))

lemma formU_cplx : formU S τ (cplx TR) =
    cplx (TRᵀ * TR - τ • (TRᵀ * TR * (1 - S + τ • (TRᵀ * TR))⁻¹ * (TRᵀ * TR))) := by
  have hP : formP (cplx TR) = cplx (TRᵀ * TR) := by rw [formP, cplx_mul, cplx_transpose]
  have hB : 1 - cplx S + (τ : ℂ) • cplx (TRᵀ * TR) = cplx (1 - S + τ • (TRᵀ * TR)) := by
    rw [cplx_add, cplx_sub, cplx_one, cplx_smul]
  rw [formU, generalMinForm, hP, hB, cplx_inv, cplx_sub, cplx_smul, cplx_mul _ (TRᵀ * TR),
    cplx_mul (TRᵀ * TR) (1 - S + τ • (TRᵀ * TR))⁻¹]

lemma exists_transfer_eq_cplx (XR : Matrix σ σ ℝ) : ∃ F : Matrix σ σ ℝ, transfer S τ (cplx XR) = cplx F := by
  refine ⟨1 - (1 + τ • (XR * (1 - S)))⁻¹ * (τ • XR), ?_⟩
  have h : 1 + (τ : ℂ) • (cplx XR * (1 - cplx S)) = cplx (1 + τ • (XR * (1 - S))) := by
    rw [cplx_add, cplx_one, cplx_smul, cplx_mul, cplx_sub, cplx_one]
  rw [transfer, h, cplx_inv, cplx_sub, cplx_one, cplx_mul, cplx_smul]

omit [Fintype σ] [DecidableEq σ] in
lemma exists_twoRes_eq_cplx {M : ℕ} (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) :
    ∃ XR : Matrix σ σ ℝ, twoRes G Gᴴ = cplx XR := by
  refine ⟨Matrix.of fun x y => (M : ℝ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, Complex.normSq (G (x, a) (y, b)), ?_⟩
  ext x y
  simp only [twoRes, cplx, Matrix.map_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]

/-- The normal equation: `τ(1 - S + τΨ)⁻¹Ψf` minimizes the objective, with value `fᵗ(Ψ - τΨ(1 - S + τΨ)⁻¹Ψ)f`. -/
lemma generalMinimizer_spec {Ψ : Matrix σ σ ℝ} (hΨ : Ψᵀ = Ψ) (hτ : 0 < τ) (hB : (1 - S + τ • Ψ).PosDef) (f : σ → ℝ) :
    IsGeneralMinimizer S τ Ψ f (generalMinimizer S τ Ψ f) ∧
      f ⬝ᵥ ((Ψ - τ • (Ψ * (1 - S + τ • Ψ)⁻¹ * Ψ)) *ᵥ f) = generalMinObjective S τ Ψ f (generalMinimizer S τ Ψ f) := by
  set B := 1 - S + τ • Ψ with hBdef
  set w₀ := generalMinimizer S τ Ψ f with hw₀
  have hsymm : ∀ (A : Matrix σ σ ℝ), Aᵀ = A → ∀ a b : σ → ℝ, a ⬝ᵥ (A *ᵥ b) = b ⬝ᵥ (A *ᵥ a) := by
    intro A hA a b
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, dotProduct_comm]
  have hBt : Bᵀ = B := by
    have := hB.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hBw : B *ᵥ w₀ = τ • (Ψ *ᵥ f) := by
    rw [hw₀, generalMinimizer, ← hBdef, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit), Matrix.one_mulVec]
  have hobj : ∀ w, generalMinObjective S τ Ψ f w =
      f ⬝ᵥ (Ψ *ᵥ f) - 2 * (w ⬝ᵥ (Ψ *ᵥ f)) + τ⁻¹ * (w ⬝ᵥ (B *ᵥ w)) := by
    intro w
    have h1 : w ⬝ᵥ (B *ᵥ w) = w ⬝ᵥ ((1 - S) *ᵥ w) + τ * (w ⬝ᵥ (Ψ *ᵥ w)) := by
      rw [hBdef, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [generalMinObjective, h1, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsymm Ψ hΨ f w,
      mul_add, inv_mul_cancel_left₀ hτ.ne']
    ring
  have hval : generalMinObjective S τ Ψ f w₀ = f ⬝ᵥ (Ψ *ᵥ f) - w₀ ⬝ᵥ (Ψ *ᵥ f) := by
    rw [hobj, hBw, dotProduct_smul, smul_eq_mul, inv_mul_cancel_left₀ hτ.ne']
    ring
  refine ⟨fun w => ?_, ?_⟩
  · have hsq : 0 ≤ (w - w₀) ⬝ᵥ (B *ᵥ (w - w₀)) := by
      have := hB.posSemidef.dotProduct_mulVec_nonneg (w - w₀)
      rwa [star_trivial] at this
    have hdiff : generalMinObjective S τ Ψ f w - generalMinObjective S τ Ψ f w₀ =
        τ⁻¹ * ((w - w₀) ⬝ᵥ (B *ᵥ (w - w₀))) := by
      rw [hobj w, hobj w₀, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsymm B hBt w₀ w, hBw,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      linear_combination (2 * (w ⬝ᵥ (Ψ *ᵥ f)) - 2 * (w₀ ⬝ᵥ (Ψ *ᵥ f))) * inv_mul_cancel₀ hτ.ne'
    have := mul_nonneg (inv_nonneg.mpr hτ.le) hsq
    linarith
  · have hw : w₀ ⬝ᵥ (Ψ *ᵥ f) = f ⬝ᵥ ((τ • (Ψ * B⁻¹ * Ψ)) *ᵥ f) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsymm Ψ hΨ f,
        dotProduct_comm (B⁻¹ *ᵥ (Ψ *ᵥ f)), hw₀, generalMinimizer, ← hBdef, smul_dotProduct, dotProduct_comm]
    rw [hval, hw, Matrix.sub_mulVec, dotProduct_sub]

end Forms

/-! ### The claim -/

/-- The body of `QD.FormsFactsClaim.Stmt` for a matrix `S` with `S ≥ 0` entrywise and `1 - S ⪰ 0`. -/
private theorem of_walk {Λ : Finset (Fin 3 → ℤ)} {S : Matrix Λ Λ ℝ} (hnn : ∀ x y, 0 ≤ S x y) (hL : (1 - cplx S).PosSemidef)
    {M : ℕ} (hM : 0 < M) {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H'.IsHermitian) (𝒢 : Finpartition Λ)
    {s : ℝ} (hs : s < 1) :
    let 𝒬 := cellAverage 𝒢
    let τ : ℝ := 1 - s
    (∀ z : ℂ, ∀ g : Λ → ℂ, IsUpperSolution H' S s z g →
      let T := pairT 𝒬 s z (conj z) (scStieltjes z) (conj (scStieltjes z)) g (fun x => conj (g x))
      (∀ x, 0 < (g x).im) ∧ IsUnit T ∧ (1 - cplx S + (τ : ℂ) • formP T).PosDef) ∧
    ∀ E : ℝ, -2 < E → E < 2 → ∀ g : Λ → ℂ, IsPositiveBranch H' S s E g →
      let T := realT 𝒬 s E g
      let TR : Matrix Λ Λ ℝ := T.map Complex.re
      T = cplx TR ∧ (∀ x y, (realU S 𝒬 s E g x y).im = 0) ∧
      (∀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, ∀ x y,
        (transfer S τ (twoRes G Gᴴ) x y).im = 0 ∧ (realC S 𝒬 s E g G x y).im = 0) ∧
      (∀ x, 0 < (g x).im) ∧ IsUnit T ∧ (1 - cplx S + (τ : ℂ) • formP T).PosDef ∧
      ∀ f : Λ → ℝ, ∃ w : Λ → ℝ, IsGeneralMinimizer S τ (TRᵀ * TR) f w ∧
        (fun x => (f x : ℂ)) ⬝ᵥ (realU S 𝒬 s E g *ᵥ fun x => (f x : ℂ)) =
          ((generalMinObjective S τ (TRᵀ * TR) f w : ℝ) : ℂ) := by
  intro 𝒬 τ
  have hτ : 0 < τ := sub_pos.mpr hs
  have hgap : ∀ a : ℂ, (a - conj a) / (2 * Complex.I) = (a.im : ℂ) := fun a => by
    rw [Complex.sub_conj]
    push_cast
    field_simp
  have htrace : ∀ g : Λ → ℂ, traceGap g (fun x => conj (g x)) = fun x => ((g x).im : ℂ) := fun g =>
    funext fun x => hgap (g x)
  constructor
  · intro z g hg T
    obtain ⟨hz, hsol, hg0⟩ := hg
    have hv : ∀ x, 0 < (g x).im := im_pos_of_solvesShifted hH hM hsol fun x =>
      add_pos_of_pos_of_nonneg hz (mul_nonneg hτ.le (Finset.sum_nonneg fun y _ => mul_nonneg (hnn x y) (hg0 y)))
    have hden : 0 < z.im + τ * (scStieltjes z).im :=
      add_pos_of_pos_of_nonneg hz (mul_nonneg hτ.le (im_scStieltjes_nonneg hz))
    obtain ⟨TR, hTR, hU⟩ := exists_real_transformT 𝒢 hτ hz.le hden hv
    have hT : T = cplx TR := by
      rw [← hTR]
      simp only [T, 𝒬, τ, pairT, specGap, vStarPair, htrace, hgap]
    rw [hT]
    exact ⟨hv, isUnit_cplx hU, posDef_add_formP_cplx hL hτ hU⟩
  · intro E hE1 hE2 g hg T TR
    obtain ⟨-, hsol, hSv, -⟩ := hg
    have hv : ∀ x, 0 < (g x).im := im_pos_of_solvesShifted hH hM hsol fun x =>
      add_pos_of_nonneg_of_pos (by rw [Complex.ofReal_im]) (mul_pos hτ (hSv x))
    have hμ : 0 < (mscBoundary E).im := by
      have h4 : 0 < 4 - E ^ 2 := by nlinarith
      have h : (mscBoundary E).im = √(4 - E ^ 2) / 2 := by
        simp [mscBoundary]
        ring
      rw [h]
      exact div_pos (Real.sqrt_pos.mpr h4) two_pos
    have hden : 0 < (0 : ℝ) + τ * (mscBoundary E).im := by
      rw [zero_add]
      exact mul_pos hτ hμ
    obtain ⟨R, hR, hU⟩ := exists_real_transformT 𝒢 hτ le_rfl hden hv
    have hT : T = cplx R := by
      rw [← hR]
      simp only [T, 𝒬, τ, realT, pairT, specGap, vStarPair, htrace, hgap, sub_self, zero_div, Complex.ofReal_zero]
    have hTR : TR = R := by
      ext x y
      simp [TR, hT, cplx]
    have hUform : realU S 𝒬 s E g =
        cplx (Rᵀ * R - τ • (Rᵀ * R * (1 - S + τ • (Rᵀ * R))⁻¹ * (Rᵀ * R))) := by
      rw [← formU_cplx, ← hT]
      rfl
    have hreal : ∀ (A : Matrix Λ Λ ℝ) (x y : Λ), (cplx A x y).im = 0 := fun A x y => Complex.ofReal_im _
    rw [hTR, hT]
    refine ⟨rfl, fun x y => ?_, fun G x y => ?_, hv, isUnit_cplx hU, posDef_add_formP_cplx hL hτ hU, fun f => ?_⟩
    · rw [hUform]
      exact hreal _ x y
    · obtain ⟨XR, hXR⟩ := exists_twoRes_eq_cplx G
      obtain ⟨F, hF⟩ := exists_transfer_eq_cplx (S := S) (τ := τ) XR
      have hC : realC S 𝒬 s E g G = cplx (Rᵀ * F * R) := by
        change Tᵀ * transfer S τ (twoRes G Gᴴ) * T = _
        rw [hXR, hF, hT, cplx_mul, cplx_mul, cplx_transpose]
      rw [hXR, hF, hC]
      exact ⟨hreal _ x y, hreal _ x y⟩
    · have hΨ : (Rᵀ * R)ᵀ = Rᵀ * R := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      obtain ⟨hmin, hval⟩ := generalMinimizer_spec hΨ hτ (posDef_add_formP hL hτ hU) f
      refine ⟨_, hmin, ?_⟩
      rw [hUform, ← hval]
      simp only [dotProduct, Matrix.mulVec, cplx, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]

theorem proof : Stmt := by
  intro cstar hc _ Λ _ c hcell hdeg M hM H' hH 𝒢 s _ hs
  have h0 : ∀ x j, 0 ≤ c x j := fun x j => hc.le.trans (hcell x j)
  obtain ⟨-, -, -, -, -, hL, -⟩ := Lib.Walk.walkMatrix_facts (Λ := Λ) h0 hdeg
  exact of_walk (Lib.Walk.walkMatrix_nonneg h0 hdeg) hL hM hH 𝒢 hs

end QD.FormsFactsClaim
