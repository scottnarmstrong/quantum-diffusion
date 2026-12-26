module

public import QD.Statements.M1.MixedReferenceClaim
public import QD.Lib.Semicircle
public import QD.Lib.Walk
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Proof of the claim `MixedReferenceClaim`

The symbol of `ℰ^Δ_τ` is comparable to that of `ℰ_{τ,|Δ|}`; both matrices are functions of `1 - S`, which is diagonalized.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder ENNReal

namespace QD.MixedReferenceClaim

/-- A parameter value of the semicircle transform: modulus in `[1/4, 1]` and imaginary part bounded away from zero. -/
lemma root_bounds {m z : ℂ} {E η k : ℝ} (hz : z.re = E ∧ |z.im| = η) (hη : η ≤ 1) (hE : |E| ≤ 2 * k) (hk : k < 1)
    (hroot : m * m + z * m + 1 = 0) (hsign : 0 ≤ z.im * m.im) (hm : m.im ≠ 0) :
    1 / 4 ≤ ‖m‖ ∧ ‖m‖ ≤ 1 ∧ |m.re| ≤ k * ‖m‖ ∧ √(1 - k ^ 2) * ‖m‖ ≤ |m.im| := by
  have hk0 : 0 ≤ k := by linarith [abs_nonneg E]
  have hm0 : m ≠ 0 := fun h => hm (by rw [h, Complex.zero_im])
  set n := Complex.normSq m with hn
  have hn0 : 0 < n := Complex.normSq_pos.2 hm0
  have hnm : ‖m‖ ^ 2 = n := Complex.sq_norm m
  have h1 : z * (n : ℂ) = -(m * n + conj m) := by
    have h := Complex.mul_conj m
    rw [← hn] at h
    linear_combination (conj m) * hroot - (m + z) * h
  have hre : E * n = -(m.re * (n + 1)) := by
    have h := congrArg Complex.re h1
    simp only [Complex.re_mul_ofReal, Complex.neg_re, Complex.add_re, Complex.conj_re] at h
    rw [← hz.1, h]
    ring
  have him : z.im * n = m.im * (1 - n) := by
    have h := congrArg Complex.im h1
    simp only [Complex.im_mul_ofReal, Complex.neg_im, Complex.add_im, Complex.conj_im] at h
    rw [h]
    ring
  have hn1 : n ≤ 1 := by
    have h2 : 0 ≤ m.im ^ 2 * (1 - n) := by
      have e : m.im ^ 2 * (1 - n) = z.im * m.im * n := by linear_combination (-m.im) * him
      rw [e]
      exact mul_nonneg hsign hn0.le
    have h3 : 0 < m.im ^ 2 := by positivity
    linarith [nonneg_of_mul_nonneg_right h2 h3]
  have hm1 : ‖m‖ ≤ 1 := by nlinarith [norm_nonneg m]
  have hzn : ‖z‖ ≤ 3 := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [hz.1, hz.2]
    linarith
  have hm4 : 1 / 4 ≤ ‖m‖ := by
    have h2 : m * (m + z) = -1 := by linear_combination hroot
    have h3 : ‖m‖ * ‖m + z‖ = 1 := by rw [← norm_mul, h2, norm_neg, norm_one]
    have h4 : ‖m + z‖ ≤ 4 := (norm_add_le _ _).trans (by linarith)
    have h5 := mul_le_mul_of_nonneg_left h4 (norm_nonneg m)
    linarith
  have hre2 : m.re ^ 2 ≤ k ^ 2 * n := by
    have h2 : m.re ^ 2 * (n + 1) ^ 2 = E ^ 2 * n ^ 2 := by
      rw [← mul_pow, ← mul_pow, hre, neg_sq]
    have h3 : E ^ 2 ≤ (2 * k) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hE 2
    have h4 : m.re ^ 2 * (4 * n) ≤ (2 * k) ^ 2 * n ^ 2 := by
      refine (mul_le_mul_of_nonneg_left (show 4 * n ≤ (n + 1) ^ 2 by nlinarith [sq_nonneg (n - 1)]) (sq_nonneg _)).trans ?_
      rw [h2]
      exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 4 * n)
    refine h4.trans_eq ?_
    ring
  refine ⟨hm4, hm1, ?_, ?_⟩
  · refine abs_le_of_sq_le_sq ?_ (by positivity)
    rwa [mul_pow, hnm]
  · have h2 : 0 ≤ 1 - k ^ 2 := by nlinarith
    rw [← sq_le_sq₀ (by positivity) (abs_nonneg _), mul_pow, Real.sq_sqrt h2, hnm, sq_abs]
    have h3 : n = m.re ^ 2 + m.im ^ 2 := by
      rw [hn, Complex.normSq_apply]
      ring
    linarith

/-- The two symbol estimates, from `‖λ‖ ≥ 1` and the lower bound for `λ + a`. -/
lemma symbol_bounds {lam v : ℂ} {σ κ u τ s : ℝ} (hlam : 1 ≤ ‖lam‖) (hfar : ∀ a : ℝ, 0 ≤ a → σ ≤ ‖lam + a‖)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hv : κ ≤ ‖v‖) (hv1 : ‖v‖ ≤ 1)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hτ : 0 < τ) (hsτ : s = 1 - τ) (hs : 0 ≤ s) :
    (u : ℂ) + τ + (lam - 1) ≠ 0 ∧
      κ / 3 * ((u + ‖(lam - 1) * v‖) / (u + ‖(lam - 1) * v‖ + τ)) ≤
        ‖((u : ℂ) + (lam - 1)) / ((u : ℂ) + τ + (lam - 1))‖ ∧
      ‖((u : ℂ) + (lam - 1)) / ((u : ℂ) + τ + (lam - 1))‖ ≤
        5 / (κ * σ) * ((u + ‖(lam - 1) * v‖) / (u + ‖(lam - 1) * v‖ + τ)) := by
  set D := ‖lam - 1‖ with hD
  set d := ‖(lam - 1) * v‖ with hd
  set N : ℂ := (u : ℂ) + (lam - 1) with hN
  set Q : ℂ := (u : ℂ) + τ + (lam - 1) with hQ
  have hD0 : 0 ≤ D := norm_nonneg _
  have hd0 : 0 ≤ d := norm_nonneg _
  have hdD : d ≤ D := by
    rw [hd, norm_mul]
    exact mul_le_of_le_one_right hD0 hv1
  have hDd : κ * D ≤ d := by
    rw [hd, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hv hD0
  have real_norm : ∀ x : ℝ, 0 ≤ x → ‖(x : ℂ)‖ = x := fun x hx => by
    rw [Complex.norm_real, Real.norm_of_nonneg hx]
  have low : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 1 - x ≤ ‖lam - x‖ := fun x hx hx1 => by
    have h := norm_sub_norm_le lam x
    rw [real_norm x hx] at h
    linarith
  have hNu : N = lam - ((1 - u : ℝ) : ℂ) := by
    rw [hN]
    push_cast
    ring
  have hNup : ‖N‖ ≤ u + D := (norm_add_le _ _).trans_eq (by rw [real_norm u hu])
  have hNlow : u + D ≤ 3 * ‖N‖ := by
    have h1 : u ≤ ‖N‖ := by
      have h := low (1 - u) (by linarith) (by linarith)
      rw [← hNu] at h
      linarith
    have h2 : D ≤ ‖N‖ + u := by
      have e : lam - 1 = N - u := by rw [hN]; ring
      rw [hD, e]
      exact (norm_sub_le _ _).trans_eq (by rw [real_norm u hu])
    linarith
  have hw : ‖(u : ℂ) + τ‖ = u + τ := by
    rw [← Complex.ofReal_add, real_norm _ (by linarith)]
  have hQup : ‖Q‖ ≤ u + τ + D := (norm_add_le _ _).trans_eq (by rw [hw])
  have hQD : D ≤ ‖Q‖ + (u + τ) := by
    have e : lam - 1 = Q - ((u : ℂ) + τ) := by rw [hQ]; ring
    rw [hD, e]
    exact (norm_sub_le _ _).trans_eq (by rw [hw])
  have hQlow : σ / 5 * (u + τ + D) ≤ ‖Q‖ := by
    rcases le_or_gt u s with h | h
    · have e : Q = lam - ((s - u : ℝ) : ℂ) := by
        rw [hQ, hsτ]
        push_cast
        ring
      have h1 := low (s - u) (by linarith) (by linarith)
      rw [← e] at h1
      have h2 : σ / 5 * (u + τ + D) ≤ 1 / 5 * (u + τ + D) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    · have e : Q = lam + ((u - s : ℝ) : ℂ) := by
        rw [hQ, hsτ]
        push_cast
        ring
      have h1 := hfar (u - s) (by linarith)
      rw [← e] at h1
      have h2 : σ / 5 * (u + τ + D) ≤ σ / 5 * (‖Q‖ + 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : σ * ‖Q‖ ≤ ‖Q‖ := mul_le_of_le_one_left (norm_nonneg _) hσ1
      linarith
  have hsum : 0 < u + d + τ := by linarith
  have hQpos : 0 < ‖Q‖ := lt_of_lt_of_le (mul_pos (by positivity) (by linarith)) hQlow
  have hscale : κ * (u + τ + D) ≤ u + d + τ := by
    have h1 : κ * (u + τ) ≤ u + τ := mul_le_of_le_one_left (by linarith) hκ1
    linarith
  refine ⟨norm_pos_iff.1 hQpos, ?_, ?_⟩
  · rw [norm_div, le_div_iff₀ hQpos, div_mul_div_comm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : κ * ‖Q‖ ≤ u + d + τ := (mul_le_mul_of_nonneg_left hQup hκ.le).trans hscale
    have h2 : u + d ≤ 3 * ‖N‖ := by linarith
    have h3 := mul_le_mul h2 h1 (by positivity) (by positivity)
    nlinarith
  · rw [norm_div, div_le_iff₀ hQpos]
    have h1 : κ * ‖N‖ ≤ u + d := by
      have h : κ * u ≤ u := mul_le_of_le_one_left hu hκ1
      refine (mul_le_mul_of_nonneg_left hNup hκ.le).trans ?_
      linarith
    have h2 : σ / 5 * (u + d + τ) ≤ ‖Q‖ :=
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hQlow
    have e : 5 / (κ * σ) * ((u + d) / (u + d + τ)) * ‖Q‖ = (u + d) / κ * (‖Q‖ / (σ / 5 * (u + d + τ))) := by
      field_simp
    rw [e]
    have h3 : ‖N‖ ≤ (u + d) / κ := by
      rw [le_div_iff₀ hκ, mul_comm]
      exact h1
    refine h3.trans (le_mul_of_one_le_right (by positivity) ?_)
    rwa [one_le_div (by positivity)]

section Diagonal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A relative norm bound for two matrices diagonal in the same unitary basis. -/
lemma relNorm_le_of_unitary (U : Matrix n n ℂ) (e : n → ℝ) (g : n → ℂ) {C : ℝ} (hC : 0 ≤ C) (he : ∀ k, 0 ≤ e k)
    (hg : ∀ k, ‖g k‖ ≤ C * e k) :
    relNorm (U * Matrix.diagonal (fun k => (e k : ℂ)) * Uᴴ) (U * Matrix.diagonal g * Uᴴ) ≤ ENNReal.ofReal C := by
  refine sInf_le fun f w => ?_
  have key : ∀ (d : n → ℂ) (f w : n → ℂ), star f ⬝ᵥ ((U * Matrix.diagonal d * Uᴴ) *ᵥ w) =
      ∑ k, conj ((Uᴴ *ᵥ f) k) * d k * (Uᴴ *ᵥ w) k := by
    intro d f w
    have h : star f ᵥ* U = star (Uᴴ *ᵥ f) := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_diagonal, ← mul_assoc]
    rfl
  have form : ∀ f : n → ℂ, (star f ⬝ᵥ ((U * Matrix.diagonal (fun k => (e k : ℂ)) * Uᴴ) *ᵥ f)).re =
      ∑ k, (√(e k) * ‖(Uᴴ *ᵥ f) k‖) ^ 2 := by
    intro f
    rw [key, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_right_comm, Complex.conj_mul', mul_pow, Real.sq_sqrt (he k), mul_comm (e k),
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [form, form, key]
  set x : n → ℝ := fun k => √(e k) * ‖(Uᴴ *ᵥ f) k‖ with hx
  set y : n → ℝ := fun k => √(e k) * ‖(Uᴴ *ᵥ w) k‖ with hy
  have hb : ‖∑ k, conj ((Uᴴ *ᵥ f) k) * g k * (Uᴴ *ᵥ w) k‖ ≤ C * (√(∑ k, x k ^ 2) * √(∑ k, y k ^ 2)) := by
    refine (norm_sum_le _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y) hC))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have e1 : C * (x k * y k) = ‖(Uᴴ *ᵥ f) k‖ * (C * e k) * ‖(Uᴴ *ᵥ w) k‖ := by
      have h := Real.mul_self_sqrt (he k)
      simp only [hx, hy]
      linear_combination C * ‖(Uᴴ *ᵥ f) k‖ * ‖(Uᴴ *ᵥ w) k‖ * h
    rw [norm_mul, norm_mul, RCLike.norm_conj, e1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg k) (norm_nonneg _)) (norm_nonneg _)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (mul_nonneg hC (Real.sqrt_nonneg _))]
  refine ENNReal.ofReal_le_ofReal (hb.trans_eq ?_)
  ring

end Diagonal

theorem proof : QD.MixedReferenceClaim.Stmt := by
  intro a b ha hab hb
  set k : ℝ := max |a| |b| / 2 with hk
  have hk1 : k < 1 := by
    have h : max |a| |b| < 2 :=
      max_lt (abs_lt.2 ⟨ha, lt_of_le_of_lt hab hb⟩) (abs_lt.2 ⟨lt_of_lt_of_le ha hab, hb⟩)
    linarith
  have hk0 : 0 ≤ k := by positivity
  set σ : ℝ := √(1 - k ^ 2) with hσ
  have hk2 : 0 < 1 - k ^ 2 := by nlinarith
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hk2
  have hσ1 : σ ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  have hσ2 : σ ^ 2 = 1 - k ^ 2 := Real.sq_sqrt hk2.le
  set κ : ℝ := σ / 4 with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by linarith
  refine ⟨κ / 3, 5 / (κ * σ), by positivity, by positivity, ?_⟩
  intro E₁ E₂ η hE₁ hE₂ hη hη1 s hs0 hs1 z₁ z₂ m₁ m₂ Δ vs τ
  have hEk : ∀ E ∈ Set.Icc a b, |E| ≤ 2 * k := by
    intro E hE
    have h1 := le_max_left |a| |b|
    have h2 := le_max_right |a| |b|
    have h3 := neg_abs_le a
    have h4 := le_abs_self b
    exact abs_le.2 ⟨by linarith [hE.1], by linarith [hE.2]⟩
  have hE2 : ∀ E ∈ Set.Icc a b, |E| < 2 := fun E hE => lt_of_le_of_lt (hEk E hE) (by linarith)
  obtain ⟨hr1, hs1', hi1, hp1⟩ := QD.Lib.Semicircle.param_root (hE2 E₁ hE₁) hη true z₁ m₁ rfl rfl
  obtain ⟨hr2, hs2', hi2, hp2⟩ := QD.Lib.Semicircle.param_root (hE2 E₂ hE₂) hη false z₂ m₂ rfl rfl
  replace hp1 : 0 < m₁.im := hp1
  replace hp2 : m₂.im < 0 := hp2
  obtain ⟨h14, h11, h1re, h1im⟩ := root_bounds (m := m₁) (z := z₁) (E := E₁) (η := η) (k := k)
    ⟨rfl, abs_of_nonneg hη⟩ hη1 (hEk E₁ hE₁) hk1 hr1 hs1' hi1
  obtain ⟨h24, h21, h2re, h2im⟩ := root_bounds (m := m₂) (z := z₂) (E := E₂) (η := η) (k := k)
    ⟨rfl, (abs_neg η).trans (abs_of_nonneg hη)⟩ hη1 (hEk E₂ hE₂) hk1 hr2 hs2' hi2
  rw [← hσ] at h1im h2im
  have hm1 : m₁ ≠ 0 := fun h => hi1 (by rw [h, Complex.zero_im])
  have hm2 : m₂ ≠ 0 := fun h => hi2 (by rw [h, Complex.zero_im])
  set p : ℂ := m₁ * m₂ with hp
  have hp0 : p ≠ 0 := mul_ne_zero hm1 hm2
  have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp0
  have hp1n : ‖p‖ ≤ 1 := by
    rw [hp, norm_mul]
    exact (mul_le_mul h11 h21 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  set lam : ℂ := p⁻¹ with hlam
  have hlam1 : 1 ≤ ‖lam‖ := by
    rw [hlam, norm_inv]
    exact one_le_inv_iff₀.2 ⟨hpn, hp1n⟩
  have hpre : -(k ^ 2 * ‖p‖) ≤ p.re := by
    have h1 : |m₁.re * m₂.re| ≤ k ^ 2 * ‖p‖ := by
      rw [abs_mul, hp, norm_mul]
      refine (mul_le_mul h1re h2re (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    have h2 : m₁.im * m₂.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp1.le hp2.le
    rw [hp, Complex.mul_re, ← hp]
    linarith [neg_abs_le (m₁.re * m₂.re)]
  have hfar : ∀ x : ℝ, 0 ≤ x → σ ≤ ‖lam + x‖ := by
    intro x hx
    have h1 : σ ≤ ‖1 + (x : ℂ) * p‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      have e : ‖1 + (x : ℂ) * p‖ ^ 2 = 1 + 2 * x * p.re + x ^ 2 * ‖p‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.re_ofReal_mul,
          Complex.im_ofReal_mul]
        ring
      have h2 := mul_le_mul_of_nonneg_left hpre (by positivity : 0 ≤ 2 * x)
      have h3 : k ^ 4 ≤ k ^ 2 := pow_le_pow_of_le_one hk0 hk1.le (by norm_num)
      rw [e, hσ2]
      nlinarith [sq_nonneg (x * ‖p‖ - k ^ 2)]
    have e : lam + x = (1 + (x : ℂ) * p) * lam := by
      rw [hlam, add_mul, one_mul, mul_assoc, mul_inv_cancel₀ hp0, mul_one]
    rw [e, norm_mul]
    exact h1.trans (le_mul_of_one_le_right (norm_nonneg _) hlam1)
  have hvre : κ ≤ vs.re := by
    have e : vs.re = (m₁.im - m₂.im) / 2 := by
      change ((m₁ - m₂) / (2 * Complex.I)).re = _
      rw [mul_comm, ← div_div, Complex.div_ofNat_re, Complex.div_I]
      simp
    have h1 : σ / 4 ≤ m₁.im := by
      rw [← abs_of_pos hp1]
      exact le_trans (by nlinarith) h1im
    have h2 : σ / 4 ≤ -m₂.im := by
      rw [← abs_of_neg hp2]
      exact le_trans (by nlinarith) h2im
    rw [e, hκ]
    linarith
  have hvn : κ ≤ ‖vs‖ := hvre.trans (Complex.re_le_norm _)
  have hvn1 : ‖vs‖ ≤ 1 := by
    change ‖(m₁ - m₂) / (2 * Complex.I)‖ ≤ 1
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, RCLike.norm_ofNat]
    linarith [norm_sub_le m₁ m₂]
  have hvs : vs ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hκ0 hvn)
  have hz : ∀ m z : ℂ, m ≠ 0 → m * m + z * m + 1 = 0 → z = -(m + m⁻¹) := by
    intro m z hm h
    field_simp
    linear_combination h
  have hΔv : Δ = (lam - 1) * vs := by
    change (z₁ - z₂) / (2 * Complex.I) = (lam - 1) * ((m₁ - m₂) / (2 * Complex.I))
    rw [← mul_div_assoc, hz m₁ z₁ hm1 hr1, hz m₂ z₂ hm2 hr2, hlam, hp]
    congr 1
    field_simp
    ring
  have hratio : Δ / vs = lam - 1 := by rw [hΔv, mul_div_cancel_right₀ _ hvs]
  have hτ : 0 < τ := sub_pos.2 hs1
  have hsym : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      (u : ℂ) + τ + Δ / vs ≠ 0 ∧
      κ / 3 * ((u + ‖Δ‖) / (u + ‖Δ‖ + τ)) ≤ ‖((u : ℂ) + Δ / vs) / ((u : ℂ) + τ + Δ / vs)‖ ∧
      ‖((u : ℂ) + Δ / vs) / ((u : ℂ) + τ + Δ / vs)‖ ≤ 5 / (κ * σ) * ((u + ‖Δ‖) / (u + ‖Δ‖ + τ)) := by
    intro u hu hu1
    rw [hratio, hΔv]
    exact symbol_bounds hlam1 hfar hσ0 hσ1 hκ0 hκ1 hvn hvn1 hu hu1 hτ (show s = 1 - (1 - s) by ring) hs0
  refine ⟨hsym, ?_⟩
  intro cstar hc0 _ Λ _ cf hcf hdeg S K
  obtain ⟨_, -, -, -, hSpos, hLpos, -⟩ :=
    QD.Lib.Walk.walkMatrix_facts (cf := cf) (Λ := Λ) (fun x j => hc0.le.trans (hcf x j)) hdeg
  change (cplx S).PosSemidef at hSpos
  change (1 - cplx S).PosSemidef at hLpos
  have hL := hLpos.isHermitian
  set U := hL.eigenvectorUnitary with hU
  set ev := hL.eigenvalues with hev
  let Φ : AlgHom ℂ (Λ → ℂ) (Matrix Λ Λ ℂ) :=
    (Unitary.conjStarAlgAut ℂ (Matrix Λ Λ ℂ) U).toAlgEquiv.toAlgHom.comp (Matrix.diagonalAlgHom ℂ)
  have hΦ : ∀ d : Λ → ℂ, Φ d = (U : Matrix Λ Λ ℂ) * Matrix.diagonal d * (U : Matrix Λ Λ ℂ)ᴴ := fun d => rfl
  have hLΦ : 1 - cplx S = Φ fun i => (ev i : ℂ) := hL.spectral_theorem
  have hSΦ : cplx S = Φ fun i => 1 - (ev i : ℂ) := by
    have e : (fun i => 1 - (ev i : ℂ)) = 1 - fun i => (ev i : ℂ) := rfl
    rw [e, map_sub, map_one, ← hLΦ, sub_sub_cancel]
  have hscal : ∀ c : ℂ, c • (1 : Matrix Λ Λ ℂ) = Φ fun _ => c := by
    intro c
    have e : (fun _ : Λ => c) = c • (1 : Λ → ℂ) := by
      funext i
      simp
    rw [e, map_smul, map_one]
  have hinv : ∀ d : Λ → ℂ, (∀ i, d i ≠ 0) → IsUnit (Φ d) ∧ (Φ d)⁻¹ = Φ fun i => (d i)⁻¹ := by
    intro d hd
    have h : Φ d * Φ (fun i => (d i)⁻¹) = 1 := by
      rw [← map_mul, ← map_one Φ]
      congr 1
      funext i
      exact mul_inv_cancel₀ (hd i)
    exact ⟨IsUnit.of_mul_eq_one _ h, Matrix.inv_eq_right_inv h⟩
  have hev0 : ∀ i, 0 ≤ ev i := hLpos.eigenvalues_nonneg
  have hev1 : ∀ i, ev i ≤ 1 := by
    have h1 : (Φ fun i => 1 - (ev i : ℂ)).PosSemidef := hSΦ ▸ hSpos
    have h2 := h1.conjTranspose_mul_mul_same (U : Matrix Λ Λ ℂ)
    have hUU : (U : Matrix Λ Λ ℂ)ᴴ * (U : Matrix Λ Λ ℂ) = 1 := Unitary.coe_star_mul_self U
    have e : (U : Matrix Λ Λ ℂ)ᴴ * (Φ fun i => 1 - (ev i : ℂ)) * (U : Matrix Λ Λ ℂ) =
        Matrix.diagonal fun i => 1 - (ev i : ℂ) := by
      rw [hΦ]
      simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]
      rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
    rw [e, Matrix.posSemidef_diagonal_iff] at h2
    intro i
    have h3 := h2 i
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.zero_le_real] at h3
    linarith
  set L : ℂ := Δ / vs with hLdef
  have hwl : walkLambda m₁ m₂ = 1 + L := by
    rw [hratio, add_sub_cancel]
    rfl
  set A : Λ → ℂ := fun i => walkLambda m₁ m₂ - (s : ℂ) * (1 - (ev i : ℂ)) with hA
  have hA0 : ∀ i, A i ≠ 0 := by
    intro i h
    have h1 : walkLambda m₁ m₂ = ((s * (1 - ev i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
      exact sub_eq_zero.1 h
    have h2 : ‖walkLambda m₁ m₂‖ < 1 := by
      have h3 : 0 ≤ s * (1 - ev i) := mul_nonneg hs0 (by linarith [hev1 i])
      rw [h1, Complex.norm_real, Real.norm_of_nonneg h3]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hs0 (by linarith [hev0 i])) hs1
    exact absurd hlam1 (not_le.2 h2)
  have hAΦ : walkLambda m₁ m₂ • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S = Φ A := by
    rw [hscal, hSΦ, ← map_smul, ← map_sub]
    rfl
  have hKΦ : K = Φ fun i => (A i)⁻¹ := by
    change (walkLambda m₁ m₂ • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S)⁻¹ = _
    rw [hAΦ, (hinv A hA0).2]
  set B : Λ → ℂ := fun i => (ev i : ℂ) + τ + L with hB
  have hB0 : ∀ i, B i ≠ 0 := fun i => (hsym (ev i) (hev0 i) (hev1 i)).1
  have hBΦ : 1 - cplx S + ((τ : ℂ) + L) • (1 : Matrix Λ Λ ℂ) = Φ B := by
    rw [hLΦ, hscal, ← map_add]
    congr 1
    funext i
    simp only [hB, Pi.add_apply, add_assoc]
  have hAB : ∀ i, 1 + (τ : ℂ) * ((A i)⁻¹ * (ev i : ℂ)) = (A i)⁻¹ * B i := by
    intro i
    have h : B i = A i + (τ : ℂ) * ev i := by
      have hτs : (τ : ℂ) = 1 - s := by
        change ((1 - s : ℝ) : ℂ) = _
        push_cast
        rfl
      simp only [hA, hB, hwl, hτs]
      ring
    rw [h, mul_add, inv_mul_cancel₀ (hA0 i)]
    ring
  have hTΦ : 1 + (τ : ℂ) • (K * (1 - cplx S)) = Φ fun i => (A i)⁻¹ * B i := by
    rw [hKΦ, hLΦ, ← map_mul, ← map_smul, ← map_one Φ, ← map_add]
    congr 1
    funext i
    exact hAB i
  have hT0 : ∀ i, (A i)⁻¹ * B i ≠ 0 := fun i => mul_ne_zero (inv_ne_zero (hA0 i)) (hB0 i)
  set g : Λ → ℂ := fun i => ((ev i : ℂ) + L) / ((ev i : ℂ) + τ + L) with hg
  have hMΦ : mixedEnergy S τ Δ vs = Φ g := by
    change (1 - cplx S + L • (1 : Matrix Λ Λ ℂ)) * (1 - cplx S + ((τ : ℂ) + L) • (1 : Matrix Λ Λ ℂ))⁻¹ = Φ g
    rw [hBΦ, (hinv B hB0).2, hLΦ, hscal, ← map_add, ← map_mul]
    congr 1
  have htr : transfer S τ K = mixedEnergy S τ Δ vs := by
    rw [hMΦ]
    change 1 - (1 + (τ : ℂ) • (K * (1 - cplx S)))⁻¹ * ((τ : ℂ) • K) = Φ g
    rw [hTΦ, (hinv _ hT0).2, hKΦ, ← map_smul, ← map_mul, ← map_one Φ, ← map_sub]
    congr 1
    funext i
    have h1 := hA0 i
    have h2 : (ev i : ℂ) + τ + L ≠ 0 := hB0 i
    simp only [Pi.sub_apply, Pi.one_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hg, hB]
    field_simp
    ring
  refine ⟨hAΦ ▸ (hinv A hA0).1, hTΦ ▸ (hinv _ hT0).1, hBΦ ▸ (hinv B hB0).1, htr, ?_⟩
  set e : Λ → ℝ := fun i => (ev i + ‖Δ‖) / (ev i + ‖Δ‖ + τ) with he
  have he0 : ∀ i, 0 ≤ e i := fun i => by
    have h1 := hev0 i
    have h2 := norm_nonneg Δ
    exact div_nonneg (by linarith) (by linarith)
  have hEΦ : energyForm S τ ‖Δ‖ = Φ fun i => (e i : ℂ) := by
    have hd : ∀ i, (ev i : ℂ) + ((‖Δ‖ + τ : ℝ) : ℂ) ≠ 0 := by
      intro i h
      rw [← Complex.ofReal_add, Complex.ofReal_eq_zero] at h
      linarith [hev0 i, norm_nonneg Δ]
    have h1 : 1 - cplx S + ((‖Δ‖ + τ : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) =
        Φ fun i => (ev i : ℂ) + ((‖Δ‖ + τ : ℝ) : ℂ) := by
      rw [hLΦ, hscal, ← map_add]
      rfl
    unfold energyForm
    rw [h1, (hinv _ hd).2, hLΦ, hscal, ← map_add, ← map_mul]
    congr 1
    funext i
    simp only [he, Pi.mul_apply, Pi.add_apply]
    push_cast
    ring
  rw [hEΦ, hMΦ, hΦ, hΦ]
  exact relNorm_le_of_unitary _ e g (by positivity) he0 fun i => (hsym (ev i) (hev0 i) (hev1 i)).2.2

end QD.MixedReferenceClaim
