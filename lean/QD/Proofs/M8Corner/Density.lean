module

public import QD.Proofs.M8Corner.Gauss
public import QD.Statements.M5.M5Clipping
public import QD.Defs.M8.Count
public import QD.Defs.M8.Setup
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.Order
public import QD.Lib.CornerShared

/-!
# Lemma 13.14, step 1: the sites of large density ((13.39))

Clipping removes `K' Φ^* P' Φ` from the starting estimate; many sites then keep a block of `(1 - P') Φ` of size `M / K'`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M8Corner

lemma re_conjTranspose_mul_self_diag {m n : Type*} [Fintype m] (B : Matrix m n ℂ) (i : n) :
    ((Bᴴ * B) i i).re = ∑ r, ‖B r i‖ ^ 2 := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma posSemidef_orbProjSet (Q : Finset (Fin 3 → ℤ)) :
    (orbProjSet M Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ).PosSemidef := by
  rw [orbProjSet, Matrix.posSemidef_diagonal_iff]
  intro q
  split_ifs <;> simp

/-- Cauchy-Schwarz count: sites with `t x ≥ a / 4` carry half of the trace. -/
lemma card_good_sites {σ : Type*} (s : Finset σ) (t T : σ → ℝ) {a C M : ℝ} (ha : 0 < a) (hM : 0 < M)
    (htT : ∀ x ∈ s, t x ≤ T x) (hsum : 3 / 4 * (a * M * s.card) ≤ ∑ x ∈ s, t x)
    (hT : ∑ x ∈ s, T x ^ 2 ≤ C * M ^ 2 * s.card) :
    a ^ 2 * s.card ≤ 4 * C * (s.filter fun x => a * M / 4 ≤ t x).card := by
  classical
  set g := s.filter fun x => a * M / 4 ≤ t x with hg
  have h1 : a * M * s.card / 2 ≤ ∑ x ∈ g, t x := by
    have h2 := Finset.sum_filter_add_sum_filter_not s (fun x => a * M / 4 ≤ t x) t
    have h3 : ∑ x ∈ s.filter (fun x => ¬ a * M / 4 ≤ t x), t x ≤ (a * M / 4) * s.card := by
      refine (Finset.sum_le_card_nsmul _ _ (a * M / 4) fun x hx => ?_).trans ?_
      · exact (not_le.1 (Finset.mem_filter.1 hx).2).le
      rw [nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
    rw [← hg] at h2
    linarith
  have h4 : ∑ x ∈ g, t x ≤ ∑ x ∈ g, T x :=
    Finset.sum_le_sum fun x hx => htT x (Finset.mem_filter.1 hx).1
  have h5 : (∑ x ∈ g, T x) ^ 2 ≤ g.card * ∑ x ∈ g, T x ^ 2 := sq_sum_le_card_mul_sum_sq
  have h6 : ∑ x ∈ g, T x ^ 2 ≤ C * M ^ 2 * s.card :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _).trans hT
  have h7 : (a * M * s.card / 2) ^ 2 ≤ g.card * (C * M ^ 2 * s.card) :=
    (pow_le_pow_left₀ (by positivity) (h1.trans h4) 2).trans
      (h5.trans (mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg _)))
  rcases Nat.eq_zero_or_pos s.card with h0 | h0
  · have : g.card = 0 := Nat.le_zero.1 (h0 ▸ Finset.card_filter_le _ _)
    simp [h0, this]
  have h8 : (0 : ℝ) < s.card := by exact_mod_cast h0
  have h9 : 0 < M ^ 2 * (s.card : ℝ) := by positivity
  refine le_of_mul_le_mul_right ?_ h9
  nlinarith [h7]

/-- **Step 1, (13.39)**: at least `2 c_many |Λ'|` sites of `Λ'` away from a given set of at most `p` sites keep a
component of `(1 - U Uᴴ) Φ` of squared size `c_tr / (5 Θ)`. -/
lemma exists_dense_sites (clip : QD.M5Clipping.Stmt) {ctr Ctr Θ E η : ℝ} (hctr : 0 < ctr) (hCtr : 0 < Ctr)
    (hM : 0 < M) {Λ' : Finset (Fin 3 → ℤ)} (hΛ : Λ' ⊆ Λ) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hstart : M8.StartEstimate ctr Ctr Θ E η Λ' H) (Φ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hΦ : matImPart (matResolvent H ((E : ℂ) + Complex.I * (η : ℂ))) = Φᴴ * Φ) {p : ℕ}
    (U : Matrix (Λ × Fin M) (Fin p) ℂ) (hU : Uᴴ * U = 1) (piv : Finset Λ) (hpiv : piv.card ≤ p)
    (h1 : √(p * (Ctr * ((M : ℝ) * Λ'.card) ^ 2 * Θ ^ (-(1 / 2 : ℝ)))) ≤ ctr * M * Λ'.card / 4)
    (h2 : (p : ℝ) ≤ ctr ^ 2 / (16 * Ctr) * Λ'.card) :
    ∃ (D : Finset Λ) (o : Λ → Fin M), 2 * M8.cMany ctr Ctr * Λ'.card ≤ D.card ∧ (∀ x ∈ D, x.1 ∈ Λ' ∧ x ∉ piv) ∧
      ∀ x ∈ D, ctr / (5 * Θ) ≤
        ∑ r, ‖(((1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) - U * Uᴴ) * Φ) r (x, o x)‖ ^ 2 := by
  classical
  obtain ⟨K', η', hK1, hKΘ, hη0, hηc, Y, hPY, hY, hle, htr, hblk, htr2⟩ := hstart
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hK0 : 0 < K' := by linarith
  set P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbProjSet M Λ' with hP
  have hPh : Pᴴ = P := QD.Lib.orbProjSet_conjTranspose Λ'
  set Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := 1 - U * Uᴴ with hQ
  have hQh : Qᴴ = Q := by
    rw [hQ, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hQQ : Qᴴ * Q = Q := by
    have h3 : U * Uᴴ * (U * Uᴴ) = U * Uᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]
    rw [hQh, hQ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h3, sub_self, sub_zero]
  set A := Q * Φ * P with hA
  set B := Uᴴ * Φ * P with hB
  set Φc : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := (K' : ℂ) • (Aᴴ * A) + (η' : ℂ) • P with hΦc
  set Υ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := (K' : ℂ) • (Bᴴ * B) with hΥ
  have hKc : (0 : ℂ) ≤ (K' : ℂ) := Complex.zero_le_real.2 hK0.le
  have hηc' : (0 : ℂ) ≤ (η' : ℂ) := Complex.zero_le_real.2 hη0
  have hΦp : Φc.PosSemidef :=
    ((Matrix.posSemidef_conjTranspose_mul_self A).smul hKc).add ((posSemidef_orbProjSet Λ').smul hηc')
  have hΥp : Υ.PosSemidef := (Matrix.posSemidef_conjTranspose_mul_self B).smul hKc
  have hsum : Φc + Υ = (K' : ℂ) • (P * (Φᴴ * Φ) * P) + (η' : ℂ) • P := by
    have e : Aᴴ * A + Bᴴ * B = P * (Φᴴ * Φ) * P := by
      have e1 : Aᴴ * A = Pᴴ * Φᴴ * (Qᴴ * Q) * Φ * P := by
        simp only [hA, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have e2 : Bᴴ * B = Pᴴ * Φᴴ * (U * Uᴴ) * Φ * P := by
        simp only [hB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [e1, e2, hQQ, hPh, ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add,
        show Q + U * Uᴴ = 1 by rw [hQ, sub_add_cancel], Matrix.mul_one, Matrix.mul_assoc P Φᴴ]
    rw [hΦc, hΥ, add_right_comm, ← smul_add, e]
  have hrank : Υ.rank ≤ p := by
    have e : Υ = ((K' : ℂ) • Bᴴ) * B := by rw [hΥ, Matrix.smul_mul]
    rw [e]
    exact (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_le_card_height B).trans (by simp))
  rw [hΦ, ← hsum] at hle
  obtain ⟨Ψ, hΨ, hΨΦ, hYΨ, -, htrΨ⟩ := clip (Λ × Fin M) Φc Y Υ p hΦp.isHermitian hY.isHermitian hΥp.isHermitian
    hΦp hY hle hrank
  have hΨtr : 3 / 4 * (ctr * M * Λ'.card) ≤ (Ψ.trace).re := by
    have h3 : √(p * ((Y * Y).trace).re) ≤ ctr * M * Λ'.card / 4 :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htr2 (Nat.cast_nonneg _))).trans h1
    rw [Matrix.trace_sub, Complex.sub_re] at htrΨ
    linarith
  -- the site traces
  set t : Λ → ℝ := fun x => ∑ o, (Ψ (x, o) (x, o)).re with ht
  set T : Λ → ℝ := fun x => (block Y x x).trace.re with hTd
  have hdiag : ∀ {Z W : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}, (Z - W).PosSemidef → ∀ q, (W q q).re ≤ (Z q q).re := by
    intro Z W h q
    have h3 := (Complex.le_def.1 (h.diag_nonneg (i := q))).1
    rw [Matrix.sub_apply, Complex.sub_re, Complex.zero_re] at h3
    linarith
  have hΨ0 : ∀ q, 0 ≤ (Ψ q q).re := fun q => (Complex.le_def.1 (hΨ.diag_nonneg (i := q))).1
  have ht0 : ∀ x, 0 ≤ t x := fun x => Finset.sum_nonneg fun o _ => hΨ0 _
  have htT : ∀ x, t x ≤ T x := by
    intro x
    have e : T x = ∑ o, (Y (x, o) (x, o)).re := by
      rw [hTd]
      simp only [Matrix.trace, Matrix.diag, block, Complex.re_sum]
    rw [e]
    exact Finset.sum_le_sum fun o _ => hdiag hYΨ _
  have htout : ∀ x : Λ, x.1 ∉ Λ' → t x = 0 := by
    intro x hx
    refine le_antisymm ((htT x).trans (le_of_eq ?_)) (ht0 x)
    rw [hTd]
    refine (congrArg Complex.re (Finset.sum_eq_zero fun o _ => ?_)).trans Complex.zero_re
    change Y (x, o) (x, o) = 0
    rw [← hPY, hP, orbProjSet, Matrix.mul_diagonal]
    simp [hx]
  set s := Finset.univ.filter fun x : Λ => x.1 ∈ Λ' with hs
  have hscard : s.card = Λ'.card := QD.Lib.card_filter_mem hΛ
  have htsum : ∑ x ∈ s, t x = (Ψ.trace).re := by
    have e : (Ψ.trace).re = ∑ x, t x := by
      rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
      rfl
    rw [e, hs]
    refine Finset.sum_filter_of_ne fun x _ hx => ?_
    by_contra hc
    exact hx (htout x hc)
  have hcount := card_good_sites s t T hctr hM0 (fun x _ => htT x)
    (by rw [hscard, htsum]; exact hΨtr) (by rw [hscard]; exact hblk)
  rw [hscard] at hcount
  set g := s.filter fun x => ctr * M / 4 ≤ t x with hg
  have hex : ∀ x ∈ g, ∃ o : Fin M, ctr / (5 * Θ) ≤ ∑ r, ‖(Q * Φ) r (x, o)‖ ^ 2 := by
    intro x hx
    have hxg := Finset.mem_filter.1 hx
    have hxΛ : x.1 ∈ Λ' := (Finset.mem_filter.1 hxg.1).2
    have h3 : t x ≤ ∑ o : Fin M, (K' * ∑ r, ‖(Q * Φ) r (x, o)‖ ^ 2 + η') := by
      refine Finset.sum_le_sum fun o _ => (hdiag hΨΦ _).trans (le_of_eq ?_)
      have e : (Aᴴ * A) (x, o) (x, o) = ((Q * Φ)ᴴ * (Q * Φ)) (x, o) (x, o) := by
        have e1 : Aᴴ * A = Pᴴ * ((Q * Φ)ᴴ * (Q * Φ)) * P := by
          simp only [hA, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [e1, hPh, hP, orbProjSet, Matrix.mul_diagonal, Matrix.diagonal_mul]
        simp [hxΛ]
      have e2 : P (x, o) (x, o) = 1 := by
        rw [hP, orbProjSet, Matrix.diagonal_apply_eq]
        exact ite_eq_left hxΛ
      rw [hΦc, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, e, e2, smul_eq_mul, smul_eq_mul, mul_one,
        Complex.add_re, Complex.re_ofReal_mul, re_conjTranspose_mul_self_diag, Complex.ofReal_re]
    have h4 : ∑ o : Fin M, ctr / (5 * K') ≤ ∑ o : Fin M, ∑ r, ‖(Q * Φ) r (x, o)‖ ^ 2 := by
      have h5 : ∑ o : Fin M, (K' * ∑ r, ‖(Q * Φ) r (x, o)‖ ^ 2 + η') =
          K' * (∑ o : Fin M, ∑ r, ‖(Q * Φ) r (x, o)‖ ^ 2) + M * η' := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc',
        div_le_iff₀ (by positivity)]
      have h6 := hxg.2.trans (h3.trans_eq h5)
      have h7 : (M : ℝ) * η' ≤ M * (ctr / 100) := mul_le_mul_of_nonneg_left hηc hM0.le
      nlinarith [mul_pos hM0 hctr]
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    obtain ⟨o, -, ho⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h4
    exact ⟨o, (div_le_div_of_nonneg_left hctr.le (by positivity) (by linarith)).trans ho⟩
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  choose! o ho using hex
  refine ⟨g \ piv, o, ?_, fun x hx => ?_, fun x hx => ho x (Finset.mem_sdiff.1 hx).1⟩
  · have h3 : (g.card : ℝ) ≤ (g \ piv).card + p := by
      exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := g) (t := piv)).trans (Nat.add_le_add_left hpiv _)
    have h4 : M8.cMany ctr Ctr * Λ'.card ≤ ctr ^ 2 / (32 * Ctr) * Λ'.card :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
    have h5 : ctr ^ 2 / (4 * Ctr) * Λ'.card ≤ g.card := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    have e1 : ctr ^ 2 / (32 * Ctr) * (Λ'.card : ℝ) = ctr ^ 2 / Ctr * Λ'.card / 32 := by ring
    have e2 : ctr ^ 2 / (16 * Ctr) * (Λ'.card : ℝ) = ctr ^ 2 / Ctr * Λ'.card / 16 := by ring
    have e3 : ctr ^ 2 / (4 * Ctr) * (Λ'.card : ℝ) = ctr ^ 2 / Ctr * Λ'.card / 4 := by ring
    have h6 : (0 : ℝ) ≤ ctr ^ 2 / Ctr * Λ'.card := by positivity
    rw [e1] at h4
    rw [e2] at h2
    rw [e3] at h5
    linarith
  · obtain ⟨hxg, hxp⟩ := Finset.mem_sdiff.1 hx
    exact ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hxg).1).2, hxp⟩

end QD.M8Corner
