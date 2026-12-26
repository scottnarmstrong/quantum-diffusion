module

public import QD.Statements.M2.M2Boxes
public import QD.Lib.Walk

/-!
# Proposition 11.5, Steps 2 and 4: the cube gap off the constants

Source: ("the cube Poincaré inequality bounds the inverse by `1 + Cn²`") and ("excluding the
constant mode"). The Poincaré inequality (6.25) of Lemma 6.8 for the one box `Λ`, with the form `ℰ = 1 - S` (it has
the floor `min(1, 1 - S)`, `r = c₁ = 1`), gives `‖f‖² ≤ C n² Re⟨f, (1 - S) f⟩` for every complex `f` with zero sum
(`cube_gap`), through the real and imaginary parts (`re_form_of_real`).
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

namespace QD.FContinuation

/-- The form of a matrix with real entries splits over the real and imaginary parts of the vector. -/
lemma re_form_of_real {n : Type*} [Fintype n] {L : Matrix n n ℂ} (hL : ∀ x y, (L x y).im = 0) (f : n → ℂ) :
    (star f ⬝ᵥ (L *ᵥ f)).re =
      (star (fun x => ((f x).re : ℂ)) ⬝ᵥ (L *ᵥ fun x => ((f x).re : ℂ))).re +
      (star (fun x => ((f x).im : ℂ)) ⬝ᵥ (L *ᵥ fun x => ((f x).im : ℂ))).re := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, hL x y]
  ring

/-- The walk form `1 - S` has the energy floor with `r = c₁ = 1`. -/
lemma isEnergyFloor_one_sub {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} (hS : S.IsSymm)
    (hL : (1 - cplx S).PosSemidef) : IsEnergyFloor S (1 - cplx S) 1 1 := by
  set L := 1 - cplx S with hLdef
  have hsa : IsSelfAdjoint L := hL.isHermitian
  have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ L) := fun g =>
    (Matrix.finite_real_spectrum (A := L)).continuousOn g
  refine ⟨hS, ⟨fun x => x, (cfc_id' ℝ L hsa).symm⟩, ?_⟩
  rw [← Matrix.le_iff, Complex.coe_smul, one_smul]
  conv_rhs => rw [← cfc_id' ℝ L hsa]
  refine cfc_mono (fun x _ => ?_) (hcont _) (hcont _)
  rw [one_pow, one_mul]
  exact min_le_right _ _

/-- **The cube gap off the constants**: `∑ₓ |fₓ|² ≤ C n² Re⟨f, (1 - S) f⟩` for `∑ₓ fₓ = 0`. -/
theorem cube_gap (hboxes : QD.M2Boxes.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → 1 ≤ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ f : Λ → ℂ, ∑ x, f x = 0 →
      ∑ x, ‖f x‖ ^ 2 ≤ C * (n : ℝ) ^ 2 * (star f ⬝ᵥ ((1 - cplx (walkMatrix c Λ)) *ᵥ f)).re := by
  obtain ⟨C, hC, hB⟩ := hboxes cstar 1 hc0 hc1 one_pos
  refine ⟨C, hC, fun n Λ hΛ hn c hc hdeg f hf => ?_⟩
  set S := walkMatrix c Λ with hSdef
  have hnn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  obtain ⟨-, -, -, -, -, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hnn hdeg
  have hS : S.IsSymm := Matrix.IsSymm.ext fun x y => QD.Lib.Walk.walkMatrix_symm y x
  have hfloor := isEnergyFloor_one_sub hS hL
  have hbox : IsBoxWithSidesAtMost n Λ := by
    obtain ⟨a, rfl⟩ := hΛ
    refine ⟨_, _, fun i => ?_, rfl, fun i => ?_⟩
    · have : (1 : ℤ) ≤ n := by exact_mod_cast hn
      simp only
      linarith
    · simp only [boxSide]
      push_cast
      linarith
  have hov : HasOverlapAtMost 1 (fun _ : Unit => Λ) := fun x =>
    (Finset.card_filter_le _ _).trans (by simp)
  have hP := (hB n Λ hΛ c hc hdeg (1 - cplx S) 1 one_pos hfloor n (by exact_mod_cast hn) 1 Unit (fun _ => Λ)
    (fun _ => ⟨hbox, subset_rfl⟩) hov).1
  have hfil : (Finset.univ.filter fun x : Λ => x.1 ∈ Λ) = Finset.univ :=
    Finset.filter_true_of_mem fun x _ => x.2
  have key : ∀ g : Λ → ℝ, ∑ x, g x = 0 →
      ∑ x, g x ^ 2 ≤ C * (n : ℝ) ^ 2 * (star (fun x => (g x : ℂ)) ⬝ᵥ ((1 - cplx S) *ᵥ fun x => (g x : ℂ))).re := by
    intro g hg
    have h := hP g
    have hmean : boxMean Λ g = 0 := by rw [boxMean, hfil, hg, zero_div]
    simpa only [hmean, sub_zero, hfil, Finset.univ_unique, Finset.sum_singleton, Nat.cast_one, mul_one,
      div_one] using h
  have hre : ∀ x y, ((1 - cplx S) x y).im = 0 := fun x y => by
    simp only [Matrix.sub_apply, Matrix.one_apply, cplx, Matrix.map_apply, Complex.sub_im, Complex.ofReal_im, sub_zero]
    split_ifs <;> simp
  have hsre : ∑ x, (f x).re = 0 := by rw [← Complex.re_sum, hf, Complex.zero_re]
  have hsim : ∑ x, (f x).im = 0 := by rw [← Complex.im_sum, hf, Complex.zero_im]
  have e : ∑ x, ‖f x‖ ^ 2 = ∑ x, (f x).re ^ 2 + ∑ x, (f x).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [e, re_form_of_real hre, mul_add]
  exact add_le_add (key _ hsre) (key _ hsim)

end QD.FContinuation
