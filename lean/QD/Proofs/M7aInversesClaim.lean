module

public import QD.Statements.M7.M7aInversesClaim
public import QD.Lib.Walk
public import QD.Lib.PairBounds
public import QD.Lib.Semicircle
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# Proof of `M7aInversesClaim`: bounds on the inverses on a doubling interval

The walk is `S = (1 + B)/2` with `‖B‖ ≤ 1`. Equal signs: `λ = (m₁ m₂)⁻¹` stays away from the disc `|λ - s/2| ≤ s/2` in the
bulk. Opposite signs: `|λ| ≥ 1 + η`. The inverses of the continuation at the reference are `1 + (s' - s) K_{s'} S`, and a
perturbation of size `ε₂` keeps them bounded. At a real parameter `λ = 1`, and the functional calculus of `S` gives the two
bounds with `1 - S`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.M7aInversesClaim

open QD.Lib.PairBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A small perturbation of a matrix with a bounded inverse has a bounded inverse. -/
lemma perturb {A P : Matrix n n ℂ} {M r : ℝ} (hA : IsUnit A) (hM : ‖A⁻¹‖ ≤ M) (hP : ‖P‖ ≤ r) (h : M * r ≤ 1 / 2) :
    IsUnit (A - P) ∧ ‖(A - P)⁻¹‖ ≤ 2 * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hq : ‖A⁻¹ * P‖ ≤ 1 / 2 :=
    (norm_mul_le _ _).trans ((mul_le_mul hM hP (norm_nonneg _) hM0).trans h)
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  obtain ⟨hu, hn⟩ := Lib.Walk.isUnit_and_norm_inv_le (a := 1) hq (by rw [h1]; norm_num)
  rw [one_smul] at hu hn
  have hn2 : ‖(1 - A⁻¹ * P)⁻¹‖ ≤ 2 := hn.trans (by rw [h1]; norm_num)
  have e : A - P = A * (1 - A⁻¹ * P) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det A).1 hA)]
  refine ⟨e ▸ hA.mul hu, ?_⟩
  rw [e, Matrix.mul_inv_rev]
  exact (norm_mul_le _ _).trans (mul_le_mul hn2 hM (norm_nonneg _) zero_le_two)

/-- The inverse of `λ - s S` commutes with `S`. -/
lemma inv_comm {S : Matrix n n ℂ} {l s : ℂ} (h : IsUnit (l • (1 : Matrix n n ℂ) - s • S)) :
    (l • (1 : Matrix n n ℂ) - s • S)⁻¹ * S = S * (l • (1 : Matrix n n ℂ) - s • S)⁻¹ := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 h
  have hc : Commute (l • (1 : Matrix n n ℂ) - s • S) S :=
    ((Commute.one_left S).smul_left l).sub_left ((Commute.refl S).smul_left s)
  calc (l • (1 : Matrix n n ℂ) - s • S)⁻¹ * S
      = (l • (1 : Matrix n n ℂ) - s • S)⁻¹ * (S * (l • (1 : Matrix n n ℂ) - s • S)) *
          (l • (1 : Matrix n n ℂ) - s • S)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc S, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]
    _ = S * (l • (1 : Matrix n n ℂ) - s • S)⁻¹ := by
        rw [← hc.eq, Matrix.nonsing_inv_mul_cancel_left _ _ hd]

/-- The inverses of the continuation of the walk resolvent: `(1 - (s' - s) K_s S)⁻¹ = 1 + (s' - s) K_{s'} S`. -/
lemma reference {S K K' : Matrix n n ℂ} {l : ℂ} {s s' : ℝ} (h : IsUnit (l • (1 : Matrix n n ℂ) - (s : ℂ) • S))
    (h' : IsUnit (l • (1 : Matrix n n ℂ) - (s' : ℂ) • S)) (hK : K = (l • (1 : Matrix n n ℂ) - (s : ℂ) • S)⁻¹)
    (hK' : K' = (l • (1 : Matrix n n ℂ) - (s' : ℂ) • S)⁻¹) :
    (1 - ((s' - s : ℝ) : ℂ) • (K * S)) * (1 + ((s' - s : ℝ) : ℂ) • (K' * S)) = 1 ∧ S * K = K * S ∧
      (1 - ((s' - s : ℝ) : ℂ) • (K * S)) * K' = K := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 h
  have hd' := (Matrix.isUnit_iff_isUnit_det _).1 h'
  have hcomm : S * K = K * S := by rw [hK]; exact (inv_comm h).symm
  have e : 1 - ((s' - s : ℝ) : ℂ) • (K * S) = K * (l • (1 : Matrix n n ℂ) - (s' : ℂ) • S) := by
    have h1 : K * (l • (1 : Matrix n n ℂ) - (s : ℂ) • S) = 1 := by rw [hK]; exact Matrix.nonsing_inv_mul _ hd
    have e1 : l • (1 : Matrix n n ℂ) - (s' : ℂ) • S =
        (l • (1 : Matrix n n ℂ) - (s : ℂ) • S) - ((s' - s : ℝ) : ℂ) • S := by
      push_cast
      module
    rw [e1, Matrix.mul_sub, h1, Matrix.mul_smul]
  have h3 : (1 - ((s' - s : ℝ) : ℂ) • (K * S)) * K' = K := by
    rw [e, hK', Matrix.mul_nonsing_inv_cancel_right _ _ hd']
  refine ⟨?_, hcomm, h3⟩
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, h3]
  module

/-- A point `λ` outside the unit disc and away from the positive axis is away from the discs `|w - x| ≤ x`, `x ≤ 1/2`. -/
lemma dist_disc {l : ℂ} {x κ : ℝ} (hl : 1 ≤ ‖l‖) (hre : l.re ≤ (1 - 2 * κ ^ 2) * ‖l‖) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 4)
    (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) : x + κ ^ 2 / 2 ≤ ‖l - (x : ℂ)‖ := by
  have hk : κ ^ 2 ≤ 1 / 16 := by nlinarith
  have hk0 : 0 < κ ^ 2 := by positivity
  have hsq : ‖l - (x : ℂ)‖ ^ 2 = ‖l‖ ^ 2 - 2 * x * l.re + x ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
  rw [hsq]
  have h1 : 2 * x * l.re ≤ 2 * x * ((1 - 2 * κ ^ 2) * ‖l‖) := mul_le_mul_of_nonneg_left hre (by positivity)
  have h2 : 2 * x * ((1 - 2 * κ ^ 2) * ‖l‖) ≤ (1 - 2 * κ ^ 2) * ‖l‖ :=
    mul_le_of_le_one_left (mul_nonneg (by linarith) (norm_nonneg _)) (by linarith)
  have h3 : 2 * κ ^ 2 ≤ ‖l‖ * (‖l‖ - 1 + 2 * κ ^ 2) :=
    (show 2 * κ ^ 2 ≤ ‖l‖ - 1 + 2 * κ ^ 2 by linarith).trans
      (le_mul_of_one_le_left (by linarith) hl)
  have h4 : x * κ ^ 2 ≤ κ ^ 2 / 2 := by nlinarith
  have h5 : (κ ^ 2 / 2) ^ 2 ≤ κ ^ 2 / 2 := by nlinarith
  nlinarith

/-- The bulk bound for equal signs. -/
lemma bulk {S B : Matrix n n ℂ} (hS : S = (2⁻¹ : ℂ) • (1 + B)) (hB : ‖B‖ ≤ 1) {l : ℂ} {t κ : ℝ} (hl : 1 ≤ ‖l‖)
    (hre : l.re ≤ (1 - 2 * κ ^ 2) * ‖l‖) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 4) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsUnit (l • (1 : Matrix n n ℂ) - (t : ℂ) • S) ∧ ‖(l • (1 : Matrix n n ℂ) - (t : ℂ) • S)⁻¹‖ ≤ 2 / κ ^ 2 := by
  have hk0 : 0 < κ ^ 2 := by positivity
  have hd := dist_disc (x := t / 2) hl hre hκ hκ1 (by linarith) (by linarith)
  have e : l • (1 : Matrix n n ℂ) - (t : ℂ) • S =
      (l - ((t / 2 : ℝ) : ℂ)) • (1 : Matrix n n ℂ) - ((t / 2 : ℝ) : ℂ) • B := by
    rw [hS]
    push_cast
    module
  have hA : ‖((t / 2 : ℝ) : ℂ) • B‖ ≤ t / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) hB
  obtain ⟨hu, hn⟩ := Lib.Walk.isUnit_and_norm_inv_le (a := l - ((t / 2 : ℝ) : ℂ)) hA (by linarith)
  rw [e]
  refine ⟨hu, hn.trans ?_⟩
  rw [show 2 / κ ^ 2 = (κ ^ 2 / 2)⁻¹ by rw [inv_div]]
  exact inv_anti₀ (by positivity) (by linarith)

/-- At `λ = 1` and `t < 1`: `‖(1 - t S)⁻¹ (1 - S)‖ ≤ 1`, and `1 + (1 - t) (1 - t S)⁻¹ (1 - S)` has an inverse of norm at
most one. -/
lemma real_param {S : Matrix n n ℂ} (hS : S.PosSemidef) (hS1 : ‖S‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    ‖(1 - (t : ℂ) • S)⁻¹ * (1 - S)‖ ≤ 1 ∧
      IsUnit (1 + ((1 - t : ℝ) : ℂ) • ((1 - (t : ℂ) • S)⁻¹ * (1 - S))) ∧
      ‖(1 + ((1 - t : ℝ) : ℂ) • ((1 - (t : ℂ) • S)⁻¹ * (1 - S)))⁻¹‖ ≤ 1 := by
  have hsa : IsSelfAdjoint S := hS.isHermitian
  have hspec : ∀ x ∈ spectrum ℝ S, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [hS.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact hS.eigenvalues_nonneg i
    · cases subsingleton_or_nontrivial (Matrix n n ℂ)
      · exact absurd hx (by simp [spectrum.of_subsingleton])
      · exact (Real.le_norm_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans hS1)
  have hden : ∀ x ∈ spectrum ℝ S, 0 < 1 - t * x := fun x hx => by
    have := mul_le_of_le_one_right ht (hspec x hx).2
    linarith
  set g : ℝ → ℝ := fun x => (1 - t * x)⁻¹ * (1 - x) with hg
  have hg01 : ∀ x ∈ spectrum ℝ S, 0 ≤ g x ∧ g x ≤ 1 := by
    intro x hx
    have h0 := hden x hx
    have h1 := (hspec x hx).2
    refine ⟨mul_nonneg (inv_nonneg.2 h0.le) (by linarith), ?_⟩
    rw [hg]
    simp only
    rw [inv_mul_le_iff₀ h0, mul_one]
    have := mul_le_of_le_one_left (hspec x hx).1 ht1.le
    linarith
  have hfin : (spectrum ℝ S).Finite := Matrix.finite_real_spectrum
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ S) := fun f => hfin.continuousOn f
  have hid : cfc (fun x : ℝ => x) S = S := cfc_id' ℝ S hsa
  have hsub : cfc (fun x : ℝ => 1 - x) S = 1 - S := by
    rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun x : ℝ => x) S (hc _) (hc _), cfc_const_one ℝ S hsa, hid]
  have hlin : cfc (fun x : ℝ => 1 - t * x) S = 1 - (t : ℂ) • S := by
    rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun x : ℝ => t * x) S (hc _) (hc _), cfc_const_one ℝ S hsa,
      cfc_const_mul t (fun x : ℝ => x) S (hc _), hid, Complex.coe_smul]
  have hinv : cfc (fun x : ℝ => (1 - t * x)⁻¹) S = (1 - (t : ℂ) • S)⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [← hlin, ← cfc_mul _ _ S (hc _) (hc _), ← cfc_const_one ℝ S hsa]
    exact cfc_congr fun x hx => inv_mul_cancel₀ (hden x hx).ne'
  have hcg : cfc g S = (1 - (t : ℂ) • S)⁻¹ * (1 - S) := by
    rw [hg, cfc_mul _ _ S (hc _) (hc _), hinv, hsub]
  have hpos : ∀ x ∈ spectrum ℝ S, 1 ≤ 1 + (1 - t) * g x := fun x hx =>
    le_add_of_nonneg_right (mul_nonneg (by linarith) (hg01 x hx).1)
  have hA : cfc (fun x => 1 + (1 - t) * g x) S =
      1 + ((1 - t : ℝ) : ℂ) • ((1 - (t : ℂ) • S)⁻¹ * (1 - S)) := by
    rw [cfc_add (a := S) (fun _ : ℝ => (1 : ℝ)) (fun x => (1 - t) * g x) (hc _) (hc _), cfc_const_one ℝ S hsa,
      cfc_const_mul (1 - t) g S (hc _), hcg]
    simp only [Complex.coe_smul]
  have hAi : cfc (fun x => (1 + (1 - t) * g x)⁻¹) S * cfc (fun x => 1 + (1 - t) * g x) S = 1 := by
    rw [← cfc_mul _ _ S (hc _) (hc _), ← cfc_const_one ℝ S hsa]
    exact cfc_congr fun x hx => inv_mul_cancel₀ (zero_lt_one.trans_le (hpos x hx)).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [← hcg]
    refine norm_cfc_le zero_le_one fun x hx => ?_
    rw [Real.norm_of_nonneg (hg01 x hx).1]
    exact (hg01 x hx).2
  · rw [← hA]
    exact IsUnit.of_mul_eq_one_right _ hAi
  · rw [← hA, Matrix.inv_eq_left_inv hAi]
    refine norm_cfc_le zero_le_one fun x hx => ?_
    rw [Real.norm_of_nonneg (inv_nonneg.2 (zero_le_one.trans (hpos x hx)))]
    exact inv_le_one_of_one_le₀ (hpos x hx)

/-- The facts on `msc` at an upper parameter or a real energy of the bulk. -/
lemma msc_facts {z : ℂ} {η A κ : ℝ} (hzim : z.im = η) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hre : |z.re| ≤ A) (hA : A < 2)
    (hκ : κ = √(4 - A ^ 2) / 8) {m : ℂ} (hm : m = if 0 < z.im then scStieltjes z else mscBoundary z.re) :
    ‖m‖ ≤ 1 ∧ (‖m‖ ^ 2)⁻¹ = 1 + η / m.im ∧ κ ≤ m.im := by
  have hz : z = ⟨z.re, if true then η else -η⟩ := by
    apply Complex.ext <;> simp [hzim]
  obtain ⟨hroot, hsign, hm0, hpos⟩ := Lib.Semicircle.param_root (E := z.re) (η := η) (hre.trans_lt hA) hη true z m hz
    (by rw [← hzim]; simpa using hm)
  simp only [ite_true] at hpos
  obtain ⟨h1, h2, h3⟩ := Lib.Semicircle.root_bounds hroot hre hA (by rw [hzim, abs_of_nonneg hη]; exact hη1) hsign hm0
  refine ⟨h1, by rw [h2, hzim, abs_of_nonneg hη, abs_of_pos hpos], ?_⟩
  have h4 : 0 ≤ 4 - A ^ 2 := by
    have := (abs_nonneg z.re).trans hre
    nlinarith
  have h5 : κ ^ 2 ≤ m.im ^ 2 := by
    rw [hκ, div_pow, Real.sq_sqrt h4]
    linarith
  exact (sq_le_sq₀ (by rw [hκ]; positivity) hpos.le).1 h5

/-- The product of two points of the closed unit disc in the bulk of the upper half plane. -/
lemma product_facts {m₁ m₂ : ℂ} {κ : ℝ} (h1 : ‖m₁‖ ≤ 1) (h2 : ‖m₂‖ ≤ 1) (hk1 : κ ≤ m₁.im) (hk2 : κ ≤ m₂.im)
    (hκ : 0 < κ) : 1 ≤ ‖walkLambda m₁ m₂‖ ∧
      (walkLambda m₁ m₂).re ≤ (1 - 2 * κ ^ 2) * ‖walkLambda m₁ m₂‖ := by
  have hb1 : 0 < m₁.im := hκ.trans_le hk1
  have hb2 : 0 < m₂.im := hκ.trans_le hk2
  have n1 : 0 < ‖m₁‖ := hb1.trans_le (Complex.im_le_norm _)
  have n2 : 0 < ‖m₂‖ := hb2.trans_le (Complex.im_le_norm _)
  have hn : 0 < ‖m₁ * m₂‖ := by rw [norm_mul]; positivity
  have hn1 : ‖m₁ * m₂‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hre : (m₁ * m₂).re ≤ (1 - 2 * κ ^ 2) * ‖m₁ * m₂‖ := by
    have cs : |m₁.re * m₂.re| + m₁.im * m₂.im ≤ ‖m₁ * m₂‖ := by
      refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
      rw [norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, abs_mul]
      nlinarith [sq_nonneg (|m₁.re| * m₂.im - |m₂.re| * m₁.im), sq_abs m₁.re, sq_abs m₂.re]
    have h3 : κ ^ 2 ≤ m₁.im * m₂.im := by
      rw [sq]
      exact mul_le_mul hk1 hk2 hκ.le hb1.le
    have h4 : κ ^ 2 * ‖m₁ * m₂‖ ≤ κ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hn1
    have h5 := le_abs_self (m₁.re * m₂.re)
    rw [Complex.mul_re]
    nlinarith
  unfold walkLambda
  rw [norm_inv]
  refine ⟨(one_le_inv₀ hn).2 hn1, ?_⟩
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq, div_le_iff₀ (by positivity)]
  refine hre.trans_eq ?_
  field_simp

/-- The inverses of the continuation at a perturbation `X` of the walk resolvent `K`, and the inverse difference formula. -/
lemma continuation_bounds {S : Matrix n n ℝ} {T : Matrix n n ℂ} (hT : T = cplx S) {η s s' M ε₂ : ℝ} (hSn : ‖T‖ ≤ 1)
    (hδ0 : 0 ≤ s' - s) (ha' : s' - s ≤ 3 * (1 - s + η) / 4) (hMε : M * ε₂ ≤ 1 / 4)
    {K K' X : Matrix n n ℂ} {l : ℂ} (hu : IsUnit (l • (1 : Matrix n n ℂ) - (s : ℂ) • T))
    (hu' : IsUnit (l • (1 : Matrix n n ℂ) - (s' : ℂ) • T)) (hK : K = (l • (1 : Matrix n n ℂ) - (s : ℂ) • T)⁻¹)
    (hK' : K' = (l • (1 : Matrix n n ℂ) - (s' : ℂ) • T)⁻¹) (hbd : (s' - s) * ‖K'‖ ≤ M - 1)
    (hX : (1 - s + η) * ‖X - K‖ ≤ ε₂) :
    (IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * T)) ∧ ‖(1 - ((s' - s : ℝ) : ℂ) • (X * T))⁻¹‖ ≤ 2 * M) ∧
      (IsUnit (1 - ((s' - s : ℝ) : ℂ) • (T * X)) ∧ ‖(1 - ((s' - s : ℝ) : ℂ) • (T * X))⁻¹‖ ≤ 2 * M) ∧
      continuation S (s' - s) X - K' =
        (1 - ((s' - s : ℝ) : ℂ) • (X * T))⁻¹ * (X - K) * (1 - ((s' - s : ℝ) : ℂ) • (T * K))⁻¹ ∧
      ‖(1 - ((s' - s : ℝ) : ℂ) • (T * K))⁻¹‖ ≤ M := by
  have hε : 0 ≤ ε₂ := le_trans (mul_nonneg (by linarith) (norm_nonneg _)) hX
  have hδn : ‖((s' - s : ℝ) : ℂ)‖ = s' - s := by rw [Complex.norm_real, Real.norm_of_nonneg hδ0]
  obtain ⟨hinv, hcomm, hK1⟩ := reference hu hu' hK hK'
  set N := 1 - ((s' - s : ℝ) : ℂ) • (K * T) with hN
  have hNu : IsUnit N := IsUnit.of_mul_eq_one _ hinv
  have hNd := (Matrix.isUnit_iff_isUnit_det _).1 hNu
  have hNi : ‖N⁻¹‖ ≤ M := by
    rw [Matrix.inv_eq_right_inv hinv]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => norm_one.le
    have h2 : ‖((s' - s : ℝ) : ℂ) • (K' * T)‖ ≤ M - 1 := by
      rw [norm_smul, hδn]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hδ0) hbd
      exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hSn)
    linarith
  have hE : (s' - s) * ‖X - K‖ ≤ ε₂ :=
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans hX
  have hP : ∀ P : Matrix n n ℂ, ‖P‖ ≤ ‖X - K‖ → ‖((s' - s : ℝ) : ℂ) • P‖ ≤ ε₂ := fun P hP => by
    rw [norm_smul, hδn]
    exact (mul_le_mul_of_nonneg_left hP hδ0).trans hE
  have hPl : ‖(X - K) * T‖ ≤ ‖X - K‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hSn)
  have hPr : ‖T * (X - K)‖ ≤ ‖X - K‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hSn)
  have el : 1 - ((s' - s : ℝ) : ℂ) • (X * T) = N - ((s' - s : ℝ) : ℂ) • ((X - K) * T) := by
    rw [hN, Matrix.sub_mul]
    module
  have er : 1 - ((s' - s : ℝ) : ℂ) • (T * X) = N - ((s' - s : ℝ) : ℂ) • (T * (X - K)) := by
    rw [hN, Matrix.mul_sub, hcomm]
    module
  have L := perturb hNu hNi (hP _ hPl) (by linarith)
  have R := perturb hNu hNi (hP _ hPr) (by linarith)
  rw [← el] at L
  rw [← er] at R
  rw [show (1 : Matrix n n ℂ) - ((s' - s : ℝ) : ℂ) • (T * K) = N by rw [hN, hcomm]]
  refine ⟨L, R, ?_, hNi⟩
  have hLd := (Matrix.isUnit_iff_isUnit_det _).1 L.1
  have hK' : K' = N⁻¹ * K := by rw [← hK1, Matrix.nonsing_inv_mul_cancel_left _ _ hNd]
  have hKN : K * (1 - ((s' - s : ℝ) : ℂ) • (T * K)) = N * K := by
    rw [hN, hcomm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc K T K, hcomm]
  have hpush : K' * N = K := by
    have e : 1 - ((s' - s : ℝ) : ℂ) • (T * K) = N := by rw [hN, hcomm]
    rw [hK', Matrix.mul_assoc, ← e, hKN, e, Matrix.nonsing_inv_mul_cancel_left _ _ hNd]
  rw [continuation, ← hT]
  set Q := 1 - ((s' - s : ℝ) : ℂ) • (X * T) with hQ
  have key : X * N - Q * K = X - K := by
    rw [hN, hQ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc X T K, hcomm]
    abel
  rw [← key, Matrix.mul_sub, Matrix.nonsing_inv_mul_cancel_left _ _ hLd, Matrix.sub_mul,
    ← Matrix.mul_assoc Q⁻¹ X N, Matrix.mul_nonsing_inv_cancel_right _ _ hNd, ← hpush,
    Matrix.mul_nonsing_inv_cancel_right _ _ hNd]

/-- The bounds at a real parameter, where the reference is `(1 - s' S)⁻¹`. -/
lemma real_bounds {T B K Y : Matrix n n ℂ} (hSpsd : T.PosSemidef) (hSn : ‖T‖ ≤ 1) (hTB : T = (2⁻¹ : ℂ) • (1 + B))
    (hBn : ‖B‖ ≤ 1) {s' M ε₂ : ℝ} (hs' : 0 ≤ s') (hs'1 : s' < 1) (hu' : IsUnit (1 - (s' : ℂ) • T)) (hM4 : 4 ≤ M)
    (hεM : ε₂ * (4 * M ^ 2) ≤ 1) (hK' : K = (1 - (s' : ℂ) • T)⁻¹)
    (hF : (1 - s') * ‖Y - K‖ ≤ 2 * M ^ 2 * ε₂) :
    matOpNorm ((((1 - s' : ℝ)) : ℂ) • (K * (1 - T))) ≤ 1 - s' ∧
      IsUnit (1 + ((1 - s' : ℝ) : ℂ) • (Y * (1 - T))) ∧ IsUnit (1 + ((1 - s' : ℝ) : ℂ) • ((1 - T) * Y)) ∧
      matOpNorm (1 + ((1 - s' : ℝ) : ℂ) • (Y * (1 - T)))⁻¹ ≤ 2 * M ^ 2 ∧
      matOpNorm (1 + ((1 - s' : ℝ) : ℂ) • ((1 - T) * Y))⁻¹ ≤ 2 * M ^ 2 := by
  obtain ⟨hg, hAu, hAi⟩ := real_param hSpsd hSn hs' hs'1
  rw [← hK'] at hg hAu hAi
  have hτ' : 0 ≤ 1 - s' := by linarith
  have hcomm : (1 - T) * K = K * (1 - T) := by
    have h := inv_comm (S := T) (l := 1) (s := (s' : ℂ)) (by rwa [one_smul])
    rw [one_smul, ← hK'] at h
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h]
  have h1T : ‖1 - T‖ ≤ 1 := by
    have e : 1 - T = (2⁻¹ : ℂ) • ((1 : ℂ) • (1 : Matrix n n ℂ) - B) := by
      rw [hTB]
      module
    have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => norm_one.le
    rw [e, one_smul, norm_smul, norm_inv, Complex.norm_two]
    have := norm_sub_le (1 : Matrix n n ℂ) B
    linarith
  generalize hτs : 1 - s' = τ' at hτ' hF hAu hAi ⊢
  have hτn : ‖(τ' : ℂ)‖ = τ' := by rw [Complex.norm_real, Real.norm_of_nonneg hτ']
  have hP : ∀ P : Matrix n n ℂ, ‖P‖ ≤ ‖Y - K‖ → ‖-((τ' : ℂ) • P)‖ ≤ 2 * M ^ 2 * ε₂ := fun P hP => by
    rw [norm_neg, norm_smul, hτn]
    exact (mul_le_mul_of_nonneg_left hP hτ').trans hF
  have hPl : ‖(Y - K) * (1 - T)‖ ≤ ‖Y - K‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) h1T)
  have hPr : ‖(1 - T) * (Y - K)‖ ≤ ‖Y - K‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h1T)
  have hsm : 1 * (2 * M ^ 2 * ε₂) ≤ 1 / 2 := by linarith only [hεM]
  have L : IsUnit (1 + (τ' : ℂ) • (K * (1 - T)) - -((τ' : ℂ) • ((Y - K) * (1 - T)))) ∧
      ‖(1 + (τ' : ℂ) • (K * (1 - T)) - -((τ' : ℂ) • ((Y - K) * (1 - T))))⁻¹‖ ≤ 2 * 1 :=
    perturb hAu hAi (hP _ hPl) hsm
  have R : IsUnit (1 + (τ' : ℂ) • (K * (1 - T)) - -((τ' : ℂ) • ((1 - T) * (Y - K)))) ∧
      ‖(1 + (τ' : ℂ) • (K * (1 - T)) - -((τ' : ℂ) • ((1 - T) * (Y - K))))⁻¹‖ ≤ 2 * 1 :=
    perturb hAu hAi (hP _ hPr) hsm
  have el : 1 + (τ' : ℂ) • (Y * (1 - T)) =
      1 + (τ' : ℂ) • (K * (1 - T)) - -((τ' : ℂ) • ((Y - K) * (1 - T))) := by
    rw [Matrix.sub_mul Y]
    module
  have er : 1 + (τ' : ℂ) • ((1 - T) * Y) =
      1 + (τ' : ℂ) • (K * (1 - T)) - -((τ' : ℂ) • ((1 - T) * (Y - K))) := by
    rw [Matrix.mul_sub (1 - T), hcomm]
    module
  rw [← el] at L
  rw [← er] at R
  have h2C : 2 * 1 ≤ 2 * M ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hM4 2
    linarith
  refine ⟨?_, L.1, R.1, L.2.trans h2C, R.2.trans h2C⟩
  change ‖(τ' : ℂ) • (K * (1 - T))‖ ≤ τ'
  rw [norm_smul, hτn]
  exact mul_le_of_le_one_right hτ' hg

theorem proof : QD.M7aInversesClaim.Stmt := by
  intro cstar hc0 _ a b ha hab hb
  set A : ℝ := max (-a) b with hAdef
  have hA2 : A < 2 := max_lt (by linarith) hb
  have hA0 : 0 ≤ A := by
    rcases le_total 0 b with h | h
    · exact h.trans (le_max_right _ _)
    · exact (show 0 ≤ -a by linarith).trans (le_max_left _ _)
  set κ : ℝ := √(4 - A ^ 2) / 8 with hκdef
  have hκ : 0 < κ := by
    have : 0 < 4 - A ^ 2 := by nlinarith
    rw [hκdef]
    positivity
  have hκ1 : κ ≤ 1 / 4 := by
    have : √(4 - A ^ 2) ≤ 2 := by
      rw [Real.sqrt_le_left zero_le_two]
      nlinarith
    rw [hκdef]
    linarith
  set Cb : ℝ := 2 / κ ^ 2 with hCb
  have hCb0 : 0 < Cb := by positivity
  have hCb1 : 1 ≤ Cb := by
    rw [hCb, one_le_div (by positivity)]
    nlinarith
  set M : ℝ := 4 + 2 * Cb with hMdef
  have hM4 : 4 ≤ M := by linarith
  have hMM : M ≤ M ^ 2 := by nlinarith
  refine ⟨κ / (κ + 2), 2 * M ^ 2, 1 / (4 * M ^ 2), 1 / (4 * Cb), by positivity, by positivity, by positivity,
    by positivity, ?_⟩
  intro ε₂ hε hε0 m Λ _ cf hcf hdeg η z₁ z₂ hη hη1 hz1 hz2 hr1 hr2 S msc hgt Kp Kpp
  have hεM : ε₂ * (4 * M ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).1 hε0
  have hMε : M * ε₂ ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hMM hε.le
    nlinarith
  have hε4 : ε₂ ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ M by linarith) hε.le
    linarith
  have hreA : ∀ x ∈ Set.Icc a b, |x| ≤ A := fun x hx =>
    abs_le.2 ⟨by linarith [hx.1, le_max_left (-a) b], hx.2.trans (le_max_right _ _)⟩
  obtain ⟨n1, q1, k1⟩ := msc_facts hz1 hη hη1 (hreA _ hr1) hA2 hκdef (m := msc z₁) rfl
  obtain ⟨n2, q2, k2⟩ := msc_facts hz2 hη hη1 (hreA _ hr2) hA2 hκdef (m := msc z₂) rfl
  obtain ⟨B, hsplit, hBn, hSn, hSpsd, _, _⟩ :=
    Lib.Walk.walkMatrix_facts (Λ := Λ) (cf := cf) (fun x j => hc0.le.trans (hcf x j)) hdeg
  set T : Matrix Λ Λ ℂ := cplx S with hT
  have hTB : T = (2⁻¹ : ℂ) • (1 + B) := hsplit
  refine ⟨?_, ?_⟩
  · exact fun τ' hτ' => trace_bound hκ hη hz1 hz2 n1 n2 k1 k2 hτ'
  intro s₀ s s' hs0 hs0s hss hs1 hpos hdbl
  have hs : 0 ≤ s := hs0.trans hs0s
  have hs' : 0 ≤ s' := hs.trans hss
  have hτe : 0 < 1 - s + η := by linarith
  have hτ0 : 0 < 1 - s₀ + η := by linarith
  have hh2 : ∀ t, 0 < 1 - t + η → hgt t ^ 2 = (1 - t + η)⁻¹ := fun t ht => by
    change ((1 - t + η) ^ (-(1 / 2 : ℝ))) ^ 2 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num [Real.rpow_neg_one]
  have hfour : 1 - s + η ≤ 4 * (1 - s' + η) := by
    have h0 : 0 ≤ hgt s' := Real.rpow_nonneg hpos.le _
    have h := pow_le_pow_left₀ h0 hdbl 2
    rw [mul_pow, hh2 _ hpos, hh2 _ hτ0, show (2 : ℝ) ^ 2 * (1 - s₀ + η)⁻¹ = ((1 - s₀ + η) / 4)⁻¹ by
      rw [inv_div]; ring, inv_le_inv₀ hpos (by positivity)] at h
    linarith
  have ha' : s' - s ≤ 3 * (1 - s + η) / 4 := by linarith
  -- opposite signs
  have hopp : 1 + η ≤ ‖walkLambda (msc z₁) (conj (msc z₂))‖ := by
    have key : ∀ w : ℂ, ‖w‖ ≤ 1 → (‖w‖ ^ 2)⁻¹ = 1 + η / w.im → κ ≤ w.im → 1 + η ≤ (‖w‖ ^ 2)⁻¹ := by
      intro w hw hq hk
      have h0 : 0 < w.im := hκ.trans_le hk
      have := le_div_self hη h0 ((Complex.im_le_norm w).trans hw)
      linarith
    have h1 := key _ n1 q1 k1
    have h2 := key _ n2 q2 k2
    have e : ‖walkLambda (msc z₁) (conj (msc z₂))‖ ^ 2 = (‖msc z₁‖ ^ 2)⁻¹ * (‖msc z₂‖ ^ 2)⁻¹ := by
      rw [walkLambda, norm_inv, norm_mul, Complex.norm_conj, inv_pow, mul_pow, mul_inv]
    refine (sq_le_sq₀ (by linarith) (norm_nonneg _)).1 ?_
    rw [e, sq]
    exact mul_le_mul h1 h2 (by linarith) (by positivity)
  have hKo : ∀ t, 0 ≤ t → 0 < 1 - t + η →
      IsUnit (walkLambda (msc z₁) (conj (msc z₂)) • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • T) ∧
        ‖Kp t‖ ≤ (1 - t + η)⁻¹ := by
    intro t ht ht'
    have hn : ‖(t : ℂ) • T‖ ≤ t := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
      exact mul_le_of_le_one_right ht hSn
    obtain ⟨hu, h⟩ := Lib.Walk.isUnit_and_norm_inv_le (a := walkLambda (msc z₁) (conj (msc z₂))) hn (by linarith)
    exact ⟨hu, h.trans (inv_anti₀ ht' (by linarith))⟩
  -- equal signs
  obtain ⟨hl, hlre⟩ := product_facts n1 n2 k1 k2 hκ
  have hKe : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      IsUnit (walkLambda (msc z₁) (msc z₂) • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • T) ∧ ‖Kpp t‖ ≤ Cb :=
    fun t ht ht1 => bulk hTB hBn hl hlre hκ hκ1 ht ht1
  have hs1' : s ≤ 1 := hss.trans hs1
  have hδ0 : 0 ≤ s' - s := by linarith
  have hδ1 : s' - s ≤ 1 := by linarith
  have hδn : ‖((s' - s : ℝ) : ℂ)‖ = s' - s := by rw [Complex.norm_real, Real.norm_of_nonneg hδ0]
  have hopp' : (s' - s) * ‖Kp s'‖ ≤ M - 1 := by
    have h1 : (s' - s) * ‖Kp s'‖ ≤ (s' - s) * (1 - s' + η)⁻¹ :=
      mul_le_mul_of_nonneg_left (hKo s' hs' hpos).2 hδ0
    have h2 : (s' - s) * (1 - s' + η)⁻¹ ≤ 3 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hpos]
      linarith
    linarith
  have heq' : (s' - s) * ‖Kpp s'‖ ≤ M - 1 := by
    have := (mul_le_of_le_one_left (norm_nonneg _) hδ1).trans (hKe s' hs' hs1).2
    linarith
  have hXb : ∀ X K : Matrix Λ Λ ℂ, (hgt s ^ 2)⁻¹ * ‖X - K‖ ≤ ε₂ → (1 - s + η) * ‖X - K‖ ≤ ε₂ := fun X K h => by
    rwa [hh2 s hτe, inv_inv] at h
  have hco := fun (X : Matrix Λ Λ ℂ) (h : (hgt s ^ 2)⁻¹ * ‖X - Kp s‖ ≤ ε₂) =>
    continuation_bounds (S := S) (T := T) rfl hSn hδ0 ha' hMε (K := Kp s) (K' := Kp s') (hKo s hs hτe).1 (hKo s' hs' hpos).1 rfl rfl hopp' (hXb _ _ h)
  have hce := fun (X : Matrix Λ Λ ℂ) (h : (hgt s ^ 2)⁻¹ * ‖X - Kpp s‖ ≤ ε₂) =>
    continuation_bounds (S := S) (T := T) rfl hSn hδ0 ha' hMε (K := Kpp s) (K' := Kpp s') (hKe s hs hs1').1 (hKe s' hs' hs1).1 rfl rfl heq' (hXb _ _ h)
  have hC2 : 2 * M ≤ 2 * M ^ 2 := by linarith
  have hCbC : Cb ≤ 2 * M ^ 2 := by linarith
  refine ⟨ha', (hKo s hs hτe).1, ?_, (hKe s hs hs1').1, (hKe s hs hs1').2.trans hCbC, ?_, ?_, ?_⟩
  · rw [hh2 s hτe]
    exact (hKo s hs hτe).2
  · -- (c)
    intro X hX
    have h : (IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * T)) ∧ ‖(1 - ((s' - s : ℝ) : ℂ) • (X * T))⁻¹‖ ≤ 2 * M) ∧
        (IsUnit (1 - ((s' - s : ℝ) : ℂ) • (T * X)) ∧ ‖(1 - ((s' - s : ℝ) : ℂ) • (T * X))⁻¹‖ ≤ 2 * M) := by
      rcases hX with hX | hX
      · exact ⟨(hco X hX).1, (hco X hX).2.1⟩
      · exact ⟨(hce X hX).1, (hce X hX).2.1⟩
    exact ⟨h.1.1, h.2.1, h.1.2.trans hC2, h.2.2.trans hC2⟩
  · -- (e)
    intro hsmall X hX
    change (hgt s ^ 2)⁻¹ * ‖X - Kpp s‖ ≤ ε₂ at hX
    rw [hh2 s hτe, inv_inv] at hX
    have hτ : 0 ≤ 1 - s := by linarith
    have h1 : (1 - s) * ‖X - Kpp s‖ ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans (hX.trans hε4)
    have h2 : (1 - s) * ‖Kpp s‖ ≤ 1 / 4 := by
      refine (mul_le_mul hsmall (hKe s hs hs1').2 (norm_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    have h3 : ‖X‖ ≤ ‖Kpp s‖ + ‖X - Kpp s‖ := by
      have := norm_add_le (Kpp s) (X - Kpp s)
      rwa [add_sub_cancel] at this
    have hq : ‖((1 - s : ℝ) : ℂ) • (X * T)‖ ≤ 1 / 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ]
      have h4 := (norm_mul_le X T).trans ((mul_le_of_le_one_right (norm_nonneg _) hSn).trans h3)
      have := mul_le_mul_of_nonneg_left h4 hτ
      linarith
    have hone : ‖(1 : ℂ)‖ = 1 := norm_one
    obtain ⟨hu, hn⟩ := Lib.Walk.isUnit_and_norm_inv_le (a := 1) hq (by rw [hone]; norm_num)
    rw [one_smul] at hu hn
    exact ⟨hu, hn.trans (by rw [hone]; norm_num)⟩
  · -- (d)
    intro hη0 hz X hX τ' 𝒴
    have hs'1 : s' < 1 := by linarith
    have hτ' : 0 ≤ τ' := by change 0 ≤ 1 - s'; linarith
    obtain ⟨hL, _, hdiff', hNi'⟩ := hco X hX
    have hXK := hXb _ _ hX
    change 𝒴 - Kp s' = _ at hdiff'
    have hF : τ' * ‖𝒴 - Kp s'‖ ≤ 2 * M ^ 2 * ε₂ := by
      have h1 : ‖𝒴 - Kp s'‖ ≤ 2 * M * ‖X - Kp s‖ * M := by
        rw [hdiff']
        refine (norm_mul_le _ _).trans (mul_le_mul ?_ hNi' (norm_nonneg _) (by positivity))
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hL.2 (norm_nonneg _))
      have h2 : τ' * ‖X - Kp s‖ ≤ ε₂ :=
        (mul_le_mul_of_nonneg_right (by change 1 - s' ≤ 1 - s + η; linarith) (norm_nonneg _)).trans hXK
      refine (mul_le_mul_of_nonneg_left h1 hτ').trans ?_
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * M ^ 2 by positivity)
      linarith
    have hlam : walkLambda (msc z₁) (conj (msc z₂)) = 1 := by
      have h1 : ‖msc z₁‖ ^ 2 = 1 := by
        rw [← inv_eq_one, q1, hη0]
        simp
      rw [walkLambda, ← hz, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
      simp
    have hK' : Kp s' = (1 - (s' : ℂ) • T)⁻¹ := by
      change (walkLambda (msc z₁) (conj (msc z₂)) • (1 : Matrix Λ Λ ℂ) - (s' : ℂ) • T)⁻¹ = _
      rw [hlam, one_smul]
    have hu' : IsUnit (1 - (s' : ℂ) • T) := by
      have := (hKo s' hs' hpos).1
      rwa [hlam, one_smul] at this
    have h := real_bounds hSpsd hSn hTB hBn hs' hs'1 hu' (M := M) (ε₂ := ε₂) hM4 hεM (Y := 𝒴) (K := Kp s') hK'
      (by change (1 - s') * _ ≤ _ at hF; exact hF)
    exact ⟨hF, h⟩

end QD.M7aInversesClaim
