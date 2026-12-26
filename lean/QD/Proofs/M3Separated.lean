module

public import QD.Statements.M3.M3Separated
public import QD.Statements.M1.M1Walk
public import QD.Statements.M2.M2Interp
public import QD.Lib.Displacement
public import QD.Lib.MatrixNorms
public import QD.Lib.Semicircle
public import QD.Lib.Schur
public import QD.Lib.MatrixBasics

/-!
# Proof of Lemma 7.11

At distance at most `h` the norm bound; otherwise a coordinate realising the distance, the
walk moments of Lemma 5.5 with Schur's test ((7.45)), and the separation estimate (6.15).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M3Separated

section Norms

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma norm_diagonal_indicator_le {Λ : Finset (Fin 3 → ℤ)} (Q : Finset (Fin 3 → ℤ)) :
    ‖(Matrix.diagonal (indicator Q) : Matrix Λ Λ ℂ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => ?_
  unfold indicator
  split_ifs <;> simp

end Norms

/-- Two boxes at `ℓ^∞` distance at least `d` are at distance at least `d` in one coordinate. -/
lemma exists_coordinate {Q Q' : Finset (Fin 3 → ℤ)} (hQ : IsBox Q) (hQ' : IsBox Q') {d : ℝ}
    (h : ∀ x ∈ Q, ∀ y ∈ Q', d ≤ supDist x y) : ∃ i : Fin 3, ∀ x ∈ Q, ∀ y ∈ Q', d ≤ |((x i - y i : ℤ) : ℝ)| := by
  by_contra hc
  push Not at hc
  obtain ⟨lo, hi, _, rfl⟩ := hQ
  obtain ⟨lo', hi', _, rfl⟩ := hQ'
  choose x hx y hy hxy using hc
  have mx : (fun i => x i i) ∈ box lo hi := by
    refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
    · exact (Finset.mem_Icc.1 (hx i)).1 i
    · exact (Finset.mem_Icc.1 (hx i)).2 i
  have my : (fun i => y i i) ∈ box lo' hi' := by
    refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
    · exact (Finset.mem_Icc.1 (hy i)).1 i
    · exact (Finset.mem_Icc.1 (hy i)).2 i
  have h1 := h _ mx _ my
  obtain ⟨i, _, hi2⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i : Fin 3 => (x i i - y i i).natAbs)
  rw [supDist, hi2, Nat.cast_natAbs, Int.cast_abs] at h1
  exact absurd (hxy i) (not_lt.2 h1)

/-- (7.45) from the moments of Lemma 5.5 and Schur's test. -/
lemma norm_siteDisplace_le {Λ : Finset (Fin 3 → ℤ)} (K : Matrix Λ Λ ℂ) {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    (i : Fin 3) (j : ℕ)
    (hrow : ∀ x : Λ, ∑ y : Λ, ((supDist x.1 y.1 : ℝ) / h) ^ (j : ℝ) * ‖K x y‖ ≤ B * h ^ 2)
    (hcol : ∀ y : Λ, ∑ x : Λ, ((supDist x.1 y.1 : ℝ) / h) ^ (j : ℝ) * ‖K x y‖ ≤ B * h ^ 2) :
    ‖siteDisplace (Pi.single i j) K‖ ≤ B * h ^ (j + 2) := by
  have entry : ∀ x y : Λ, ‖siteDisplace (Pi.single i j) K x y‖ ≤
      h ^ j * (((supDist x.1 y.1 : ℝ) / h) ^ (j : ℝ) * ‖K x y‖) := by
    intro x y
    have hc : ‖(((x.1 - y.1) i : ℤ) : ℂ)‖ ≤ (supDist x.1 y.1 : ℝ) := by
      rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, Nat.cast_le]
      exact Finset.le_sup (f := fun k => (x.1 k - y.1 k).natAbs) (Finset.mem_univ i)
    have e : h ^ j * (((supDist x.1 y.1 : ℝ) / h) ^ (j : ℝ) * ‖K x y‖) = (supDist x.1 y.1 : ℝ) ^ j * ‖K x y‖ := by
      rw [Real.rpow_natCast, div_pow]
      field_simp
    rw [e, siteDisplace, Lib.displacementMonomial_single, Int.cast_pow, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc j) (norm_nonneg _)
  have e : B * h ^ (j + 2) = h ^ j * (B * h ^ 2) := by
    rw [pow_add]
    ring
  rw [e]
  refine Lib.Schur.norm_le_of_row_col_sum _ (mul_nonneg (pow_nonneg hh.le _) (mul_nonneg hB (sq_nonneg _)))
    (fun x => ?_) (fun y => ?_)
  · refine (Finset.sum_le_sum fun y _ => entry x y).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow x) (pow_nonneg hh.le _)
  · refine (Finset.sum_le_sum fun x _ => entry x y).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hcol y) (pow_nonneg hh.le _)

/-- The walk moments on a cube, in the form used by both parts of the lemma. -/
lemma walkmoments (hwalk : QD.M1Walk.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 → 0 < (1 - s) + η →
      let m : ℂ := if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E
      let h := heightLength (1 - s) η
      h ≤ C₀ * n → ∀ (i : Fin 3) (j : ℕ), j ≤ 200 →
        ‖siteDisplace (Pi.single i j) (walkKernel (walkMatrix c Λ) s m (starRingEnd ℂ m))‖ ≤ C₁ * h ^ (j + 2) := by
  obtain ⟨C, c', _, _, Cm, H⟩ := hwalk cstar hc0 hc1 a b ha hab hb 1 le_rfl C₀ hC₀
  set C₁ := 1 + ∑ j ∈ Finset.range 201, |Cm (j : ℝ)| with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁0, fun n Λ hΛ c hc hdeg s hs0 hs1 E η hE hη0 hη1 hτη => ?_⟩
  intro m h hhn i j hj
  have hh : 0 < h := Real.rpow_pos_of_pos hτη _
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hn, Nat.cast_zero, mul_zero] at hhn
      exact absurd hh (not_lt.2 hhn)
    · exact hn
  obtain ⟨o, rfl⟩ := hΛ
  have side : ∀ k, boxSide (fun i => o i + 1) (fun i => o i + n) k = (n : ℤ) := by
    intro k
    unfold boxSide
    ring
  have H' := H (cube o n) (fun i => o i + 1) (fun i => o i + n) n (fun k => by simp; omega) rfl
    (fun k => (side k).le) (fun k => by rw [side k, one_mul, Int.cast_natCast]) c hc hdeg
  obtain ⟨_, _, _, _, hK⟩ := H'
  have hK' := hK E E η hE hE hη0 hη1 true false s hs0 hs1 hτη
  simp only [ite_true, Bool.false_eq_true, ite_false] at hK'
  have hm : (if 0 < η then scStieltjes ⟨E, -η⟩ else conj (mscBoundary E)) = conj m := by
    have e : (⟨E, -η⟩ : ℂ) = conj (⟨E, η⟩ : ℂ) := rfl
    rw [e, Lib.Semicircle.scStieltjes_conj]
    exact (apply_ite (starRingEnd ℂ) _ _ _).symm
  rw [hm] at hK'
  obtain ⟨_, _, _, hmom⟩ := hK' hhn
  have hCm : Cm (j : ℝ) ≤ C₁ := by
    have := Finset.single_le_sum (f := fun j : ℕ => |Cm (j : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega : j < 201))
    exact (le_abs_self _).trans (this.trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨hr, hcl⟩ := hmom (j : ℝ) (Nat.cast_nonneg _)
  exact norm_siteDisplace_le _ hh hC₁0.le i j
    (fun x => (hr x).trans (mul_le_mul_of_nonneg_right hCm (sq_nonneg _)))
    (fun y => (hcl y).trans (mul_le_mul_of_nonneg_right hCm (sq_nonneg _)))

theorem proof : QD.M1Walk.Stmt → QD.M2Interp.Stmt → QD.M3Separated.Stmt := by
  intro hwalk hinterp cstar hc0 hc1 a b ha hab hb
  obtain ⟨CI, hCI, HI⟩ := hinterp 200 (by norm_num)
  obtain ⟨C₁, hC₁, HW⟩ := walkmoments hwalk hc0 hc1 ha hab hb (C₀ := 1) one_pos
  set C := 2 * (2 ^ 200 * (4 + CI * (1 + C₁))) with hC
  refine ⟨C, by positivity, ?_, fun C₀ hC₀ => ?_⟩
  swap
  · obtain ⟨C₂, hC₂, H⟩ := walkmoments hwalk hc0 hc1 ha hab hb (C₀ := C₀) (one_pos.trans_le hC₀)
    exact ⟨C₂, hC₂, H⟩
  intro n Λ hΛ c hc hdeg s hs0 hs1 E η hE hη0 hη1 hτη S z m K h X hhn hX hmom Λ' Λ'' hB' hB'' _ _ d hd0 hd
    P' P''
  have hh : 0 < h := Real.rpow_pos_of_pos hτη _
  -- the displaced matrix
  have hdisp : ∀ i : Fin 3, ‖siteDisplace (Pi.single i 200) X‖ ≤ (1 + C₁) * h ^ 202 := by
    intro i
    have hK : ‖siteDisplace (Pi.single i 200) K‖ ≤ C₁ * h ^ 202 :=
      HW n Λ hΛ c hc hdeg s hs0 hs1 E η hE hη0 hη1 hτη (by rwa [one_mul]) i 200 le_rfl
    set W : Matrix Λ Λ ℂ := Matrix.of fun x y : Λ =>
      ((((x.1 i - y.1 i : ℤ) : ℂ) / (h : ℂ)) ^ Numbers.displacementPower * (X - K) x y) with hW
    have hW1 : h ^ (-2 : ℝ) * ‖W‖ ≤ 1 := hmom i
    have hW2 : ‖W‖ ≤ h ^ 2 := by
      rw [Real.rpow_neg hh.le, Real.rpow_two, inv_mul_le_iff₀ (pow_pos hh 2), mul_one] at hW1
      exact hW1
    have e : siteDisplace (Pi.single i 200) X = ((h : ℂ) ^ 200) • W + siteDisplace (Pi.single i 200) K := by
      have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
      ext x y
      have p : Numbers.displacementPower = 200 := rfl
      simp only [hW, p, siteDisplace, Lib.displacementMonomial_single, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.sub_apply, Pi.sub_apply, Int.cast_pow, smul_eq_mul, div_pow]
      field_simp
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_pow, Complex.norm_of_nonneg hh.le]
    have h1 := mul_le_mul_of_nonneg_left hW2 (pow_nonneg hh.le 200)
    rw [← pow_add, show 200 + 2 = 202 from rfl] at h1
    rw [add_mul, one_mul]
    exact add_le_add h1 hK
  have main : ∀ Q Q' : Finset (Fin 3 → ℤ), IsBox Q → IsBox Q' → (∀ x ∈ Q, ∀ y ∈ Q', d ≤ supDist x y) →
      ‖(Matrix.diagonal (indicator Q) : Matrix Λ Λ ℂ) * X * Matrix.diagonal (indicator Q')‖ ≤
        2 ^ 200 * (4 + CI * (1 + C₁)) * h ^ 2 * (1 + d / h) ^ (-200 : ℤ) := by
    intro Q Q' hQ hQ' hQQ
    have hbase : 0 < 1 + d / h := by
      have := div_nonneg hd0 hh.le
      linarith
    rw [zpow_neg, ← div_eq_mul_inv, le_div_iff₀ (zpow_pos hbase _), zpow_ofNat]
    have hA : 0 ≤ CI * (1 + C₁) := by positivity
    rcases le_or_gt d h with hdh | hdh
    · have h1 : ‖(Matrix.diagonal (indicator Q) : Matrix Λ Λ ℂ) * X * Matrix.diagonal (indicator Q')‖ ≤
          4 * h ^ 2 := by
        refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          (norm_diagonal_indicator_le Q) (norm_nonneg _))) (norm_diagonal_indicator_le Q') (norm_nonneg _)
          (mul_nonneg zero_le_one (norm_nonneg _))).trans ?_)
        rw [one_mul, mul_one]
        exact hX
      have h2 : (1 + d / h) ^ 200 ≤ 2 ^ 200 := by
        refine pow_le_pow_left₀ hbase.le ?_ _
        have : d / h ≤ 1 := (div_le_one hh).2 hdh
        linarith
      refine (mul_le_mul h1 h2 (pow_nonneg hbase.le _) (by positivity)).trans ?_
      have h3 : 4 * h ^ 2 ≤ (4 + CI * (1 + C₁)) * h ^ 2 :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA) (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
      ring
    · have hdpos : 0 < d := hh.trans hdh
      obtain ⟨i, hi⟩ := exists_coordinate hQ hQ' hQQ
      have sep := ((HI Λ Λ (fun x => x.1) (fun x => x.1) X).2.2 Q Q' i d hQ hQ' hdpos hi).1
      have e : (Matrix.diagonal (indicator Q) : Matrix Λ Λ ℂ) * X * Matrix.diagonal (indicator Q') =
          Matrix.of fun p r : Λ => if p.1 ∈ Q ∧ r.1 ∈ Q' then X p r else 0 := by
        ext x y
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
        unfold indicator
        by_cases h1 : x.1 ∈ Q <;> by_cases h2 : y.1 ∈ Q' <;> simp [h1, h2]
      rw [e]
      have sep' := sep.trans (mul_le_mul_of_nonneg_left (hdisp i)
        (mul_nonneg hCI.le (Real.rpow_nonneg hdpos.le _)))
      rw [Real.rpow_neg hdpos.le, Real.rpow_natCast] at sep'
      have h2 : (1 + d / h) ^ 200 ≤ (2 * (d / h)) ^ 200 := by
        refine pow_le_pow_left₀ hbase.le ?_ _
        have : 1 ≤ d / h := (one_le_div hh).2 hdh.le
        linarith
      refine (mul_le_mul sep' h2 (pow_nonneg hbase.le _) (by positivity)).trans ?_
      have e2 : CI * (d ^ 200)⁻¹ * ((1 + C₁) * h ^ 202) * (2 * (d / h)) ^ 200 =
          2 ^ 200 * (CI * (1 + C₁)) * h ^ 2 := by
        have hd' := hdpos.ne'
        have hh' := hh.ne'
        rw [mul_pow, div_pow, show h ^ 202 = h ^ 200 * h ^ 2 from pow_add h 200 2]
        field_simp
      rw [e2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num)) (by positivity))
        (sq_nonneg _)
  have h1 := main Λ' Λ'' hB' hB'' hd
  have h2 := main Λ'' Λ' hB'' hB' (fun x hx y hy => by
    have e : supDist x y = supDist y x := by
      unfold supDist
      exact Finset.sup_congr rfl fun k _ => by omega
    rw [e]
    exact hd y hy x hx)
  have h3 : ‖P' * Xᵀ * P''‖ ≤ ‖(Matrix.diagonal (indicator Λ'') : Matrix Λ Λ ℂ) * X *
      Matrix.diagonal (indicator Λ')‖ := by
    have e : P' * Xᵀ * P'' = ((Matrix.diagonal (indicator Λ'') : Matrix Λ Λ ℂ) * X *
        Matrix.diagonal (indicator Λ'))ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    rw [e]
    exact QD.Lib.MatrixBasics.norm_transpose_le_self _
  change ‖P' * X * P''‖ + ‖P' * Xᵀ * P''‖ ≤ _
  refine (add_le_add h1 (h3.trans h2)).trans_eq ?_
  rw [hC]
  ring

end QD.M3Separated
