module

public import QD.Lib.WalkOps
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Pi.Interval

/-!
# Library: a Nash inequality on `ℤ³` and Nash's decay recursion

`nash`: for finitely supported `f` and every integer `R ≥ 1`,
`‖f‖₂² ≤ 6 R² G(f) + 2 R⁻³ ‖f‖₁²`, with `G(f) = ∑_x ∑_j (f(x+e_j) - f(x))²`.

Proof: compare `f` with its moving average `f_R(x) = R⁻³ ∑_{w ∈ [0,R)³} f(x+w)`. Telescoping along the coordinate
directions gives `‖f(·+w) - f‖₂² ≤ 3 |w|² G(f)`, hence `‖f - f_R‖₂² ≤ 3 R² G(f)`; and `‖f_R‖_∞ ≤ R⁻³ ‖f‖₁`,
`‖f_R‖₁ ≤ ‖f‖₁` give `‖f_R‖₂² ≤ R⁻³ ‖f‖₁²`.

`decay_seq`: a positive nonincreasing sequence with `a₀ = 1` and `a_n ≤ A R² (a_n - a_{n+1}) + 2R⁻³` for all integers
`R ≥ 1` satisfies `a_n ≤ (18A)^{3/2} n^{-3/2}` (with `a_n = v_n³`, `R = ⌈2/v_n⌉`: `v_{n+1}⁻² ≥ v_n⁻² + 1/(18A)`).
-/

@[expose] public section

open Function

open QD.Lib.WalkOps

namespace QD.Lib.Nash

/-- The squared gradient in the direction `j`: `∑_x (f(x+e_j) - f(x))²`. -/
noncomputable def gradj (f : Site → ℝ) (j : Fin 3) : ℝ :=
  ∑ᶠ x, (f (x + coordVec j) - f x) ^ 2

/-- The squared gradient `G(f) = ∑_x ∑_j (f(x+e_j) - f(x))²`. -/
noncomputable def grad (f : Site → ℝ) : ℝ :=
  ∑ᶠ x, ∑ j, (f (x + coordVec j) - f x) ^ 2

lemma grad_eq {f : Site → ℝ} (hf : f.HasFiniteSupport) : grad f = ∑ j, gradj f j := by
  unfold grad gradj
  exact finsum_sum_comm _ _ fun j _ => fs_sq (fs_sub (fs_shift hf _) hf)

lemma fs_shift2 {f : Site → ℝ} (hf : f.HasFiniteSupport) (a b : Site) :
    (fun x => f (x + a + b)).HasFiniteSupport := by
  simpa [add_assoc] using fs_shift hf (a + b)

lemma fs_shift3 {f : Site → ℝ} (hf : f.HasFiniteSupport) (a b d : Site) :
    (fun x => f (x + a + b + d)).HasFiniteSupport := by
  simpa [add_assoc] using fs_shift hf (a + (b + d))

lemma gradj_nonneg (f : Site → ℝ) (j : Fin 3) : 0 ≤ gradj f j :=
  finsum_nonneg fun _ => sq_nonneg _

/-- Telescoping in one direction: `∑_x (f(x + m e_j) - f(x))² ≤ m² ∑_x (f(x+e_j) - f(x))²`. -/
lemma finsum_sq_shift_le {f : Site → ℝ} (hf : f.HasFiniteSupport) (j : Fin 3) (m : ℕ) :
    ∑ᶠ x, (f (x + (m : ℤ) • coordVec j) - f x) ^ 2 ≤ (m : ℝ) ^ 2 * gradj f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsucc : ∀ x : Site, x + ((m + 1 : ℕ) : ℤ) • coordVec j = x + (m : ℤ) • coordVec j + coordVec j := by
      intro x
      push_cast
      rw [add_smul, one_smul, add_assoc]
    simp_rw [hsucc]
    have hA := fs_sq (fs_sub (fs_shift hf ((m : ℤ) • coordVec j)) hf)
    have hB : (fun x => (f (x + (m : ℤ) • coordVec j + coordVec j) - f (x + (m : ℤ) • coordVec j)) ^ 2).HasFiniteSupport :=
      fs_sq (fs_sub (fs_shift2 hf _ _) (fs_shift hf _))
    have hAB := fs_sq (fs_sub (fs_shift2 hf ((m : ℤ) • coordVec j) (coordVec j)) hf)
    have hBsum : ∑ᶠ x, (f (x + (m : ℤ) • coordVec j + coordVec j) - f (x + (m : ℤ) • coordVec j)) ^ 2 =
        gradj f j := by
      rw [gradj, ← finsum_shift (fun x => (f (x + coordVec j) - f x) ^ 2) ((m : ℤ) • coordVec j)]
    have hG := gradj_nonneg f j
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp only [Nat.cast_zero, zero_smul, add_zero, zero_add, Nat.cast_one, one_pow, one_mul] at hBsum ⊢
      exact hBsum.le
    · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      have hpt : ∀ x, (m : ℝ) * (f (x + (m : ℤ) • coordVec j + coordVec j) - f x) ^ 2 ≤
          (m + 1) * (f (x + (m : ℤ) • coordVec j) - f x) ^ 2 +
            m * (m + 1) * (f (x + (m : ℤ) • coordVec j + coordVec j) - f (x + (m : ℤ) • coordVec j)) ^ 2 := by
        intro x
        nlinarith [sq_nonneg ((f (x + (m : ℤ) • coordVec j) - f x) - m * (f (x + (m : ℤ) • coordVec j + coordVec j) -
          f (x + (m : ℤ) • coordVec j)))]
      have hsum : (m : ℝ) * ∑ᶠ x, (f (x + (m : ℤ) • coordVec j + coordVec j) - f x) ^ 2 ≤
          (m + 1) * ∑ᶠ x, (f (x + (m : ℤ) • coordVec j) - f x) ^ 2 + m * (m + 1) * gradj f j := by
        rw [mul_finsum, mul_finsum, ← hBsum, mul_finsum, ← finsum_add_distrib (fs_cmul hA _) (fs_cmul hB _)]
        exact finsum_le_finsum (fs_cmul hAB _) (fs_add (fs_cmul hA _) (fs_cmul hB _)) hpt
      have : (m : ℝ) * ∑ᶠ x, (f (x + (m : ℤ) • coordVec j + coordVec j) - f x) ^ 2 ≤
          m * (((m + 1 : ℕ) : ℝ) ^ 2 * gradj f j) := by
        push_cast
        nlinarith
      exact le_of_mul_le_mul_left this hmR

/-- The three-step path: `∑_x (f(x+w) - f(x))² ≤ 3 ∑_j w_j² G_j(f)` for `w ≥ 0`. -/
lemma finsum_sq_shift_le' {f : Site → ℝ} (hf : f.HasFiniteSupport) (w : Site) (hw : ∀ j, 0 ≤ w j) :
    ∑ᶠ x, (f (x + w) - f x) ^ 2 ≤ 3 * ∑ j, ((w j).toNat : ℝ) ^ 2 * gradj f j := by
  set p : Fin 3 → Site := fun j => ((w j).toNat : ℤ) • coordVec j with hp
  have hwp : w = p 0 + p 1 + p 2 := by
    funext i
    simp only [hp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordVec_apply]
    fin_cases i <;> simp [Int.toNat_of_nonneg (hw _)]
  have h0 := finsum_sq_shift_le hf 0 (w 0).toNat
  have h1 := finsum_sq_shift_le hf 1 (w 1).toNat
  have h2 := finsum_sq_shift_le hf 2 (w 2).toNat
  have e1 : ∑ᶠ x, (f (x + p 0 + p 1) - f (x + p 0)) ^ 2 = ∑ᶠ x, (f (x + p 1) - f x) ^ 2 := by
    rw [← finsum_shift (fun x => (f (x + p 1) - f x) ^ 2) (p 0)]
  have e2 : ∑ᶠ x, (f (x + p 0 + p 1 + p 2) - f (x + p 0 + p 1)) ^ 2 = ∑ᶠ x, (f (x + p 2) - f x) ^ 2 := by
    rw [← finsum_shift (fun x => (f (x + p 2) - f x) ^ 2) (p 0 + p 1)]
    exact finsum_congr fun x => by rw [← add_assoc]
  have hA := fs_sq (fs_sub (fs_shift hf (p 0)) hf)
  have hB := fs_sq (fs_sub (fs_shift2 hf (p 0) (p 1)) (fs_shift hf (p 0)))
  have hC := fs_sq (fs_sub (fs_shift3 hf (p 0) (p 1) (p 2)) (fs_shift2 hf (p 0) (p 1)))
  have hpt : ∀ x, (f (x + w) - f x) ^ 2 ≤ 3 * (f (x + p 0) - f x) ^ 2 +
      (3 * (f (x + p 0 + p 1) - f (x + p 0)) ^ 2 + 3 * (f (x + p 0 + p 1 + p 2) - f (x + p 0 + p 1)) ^ 2) := by
    intro x
    rw [hwp, ← add_assoc, ← add_assoc]
    nlinarith [sq_nonneg ((f (x + p 0) - f x) - (f (x + p 0 + p 1) - f (x + p 0))),
      sq_nonneg ((f (x + p 0) - f x) - (f (x + p 0 + p 1 + p 2) - f (x + p 0 + p 1))),
      sq_nonneg ((f (x + p 0 + p 1) - f (x + p 0)) - (f (x + p 0 + p 1 + p 2) - f (x + p 0 + p 1)))]
  calc ∑ᶠ x, (f (x + w) - f x) ^ 2
      ≤ ∑ᶠ x, (3 * (f (x + p 0) - f x) ^ 2 +
          (3 * (f (x + p 0 + p 1) - f (x + p 0)) ^ 2 + 3 * (f (x + p 0 + p 1 + p 2) - f (x + p 0 + p 1)) ^ 2)) :=
        finsum_le_finsum (fs_sq (fs_sub (fs_shift hf w) hf))
          (fs_add (fs_cmul hA _) (fs_add (fs_cmul hB _) (fs_cmul hC _))) hpt
    _ = 3 * (∑ᶠ x, (f (x + p 0) - f x) ^ 2 + ∑ᶠ x, (f (x + p 1) - f x) ^ 2 + ∑ᶠ x, (f (x + p 2) - f x) ^ 2) := by
        rw [finsum_add_distrib (fs_cmul hA _) (fs_add (fs_cmul hB _) (fs_cmul hC _)),
          finsum_add_distrib (fs_cmul hB _) (fs_cmul hC _), ← mul_finsum, ← mul_finsum, ← mul_finsum, e1, e2]
        ring
    _ ≤ 3 * ∑ j, ((w j).toNat : ℝ) ^ 2 * gradj f j := by
        rw [Fin.sum_univ_three]
        gcongr

/-- A finite sum of a nonnegative finitely supported function is at most its total sum. -/
lemma sum_le_finsum {F : Site → ℝ} (hF : F.HasFiniteSupport) (hF0 : ∀ x, 0 ≤ F x) (s : Finset Site) :
    ∑ x ∈ s, F x ≤ ∑ᶠ x, F x := by
  classical
  rw [finsum_eq_sum_of_support_subset F (s := s ∪ hF.toFinset) (by
    intro x hx
    simp only [Finset.coe_union, Set.mem_union]
    exact Or.inr ((Set.Finite.mem_toFinset hF).mpr hx))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun x _ _ => hF0 x

/-- The cube `[0, R)³`. -/
def cubeR (R : ℕ) : Finset Site :=
  Finset.Icc 0 (fun _ => (R : ℤ) - 1)

lemma card_cubeR (R : ℕ) : (cubeR R).card = R ^ 3 := by
  rw [cubeR, Pi.card_Icc]
  simp [Int.card_Icc]

lemma mem_cubeR {R : ℕ} {w : Site} (hw : w ∈ cubeR R) (j : Fin 3) : 0 ≤ w j ∧ w j ≤ (R : ℤ) - 1 := by
  simp only [cubeR, Finset.mem_Icc, Pi.le_def] at hw
  exact ⟨hw.1 j, hw.2 j⟩

/-- **Nash inequality on `ℤ³`.** -/
theorem nash {f : Site → ℝ} (hf : f.HasFiniteSupport) {R : ℕ} (hR : 1 ≤ R) :
    ∑ᶠ x, f x ^ 2 ≤ 6 * (R : ℝ) ^ 2 * grad f + 2 / (R : ℝ) ^ 3 * (∑ᶠ x, |f x|) ^ 2 := by
  set W := cubeR R
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hW : (W.card : ℝ) = (R : ℝ) ^ 3 := by rw [card_cubeR]; push_cast; ring
  set fR : Site → ℝ := fun x => 1 / (R : ℝ) ^ 3 * ∑ w ∈ W, f (x + w) with hfR
  set N : ℝ := ∑ᶠ x, |f x|
  have habs : (fun x => |f x|).HasFiniteSupport := hf.fun_comp (g := fun t : ℝ => |t|) (by simp)
  have hfRfs : fR.HasFiniteSupport := fs_cmul (fs_sum W fun w => fs_shift hf w) _
  -- (1) the oscillation part
  have hosc : ∑ᶠ x, (f x - fR x) ^ 2 ≤ 3 * (R : ℝ) ^ 2 * grad f := by
    have hpt : ∀ x, (f x - fR x) ^ 2 ≤ 1 / (R : ℝ) ^ 3 * ∑ w ∈ W, (f (x + w) - f x) ^ 2 := by
      intro x
      have e : f x - fR x = 1 / (R : ℝ) ^ 3 * ∑ w ∈ W, (f x - f (x + w)) := by
        rw [hfR, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hW]
        field_simp
      rw [e, mul_pow]
      have hcs := sq_sum_le_card_mul_sum_sq (s := W) (f := fun w => f x - f (x + w))
      rw [hW] at hcs
      have h2 : ∑ w ∈ W, (f x - f (x + w)) ^ 2 = ∑ w ∈ W, (f (x + w) - f x) ^ 2 :=
        Finset.sum_congr rfl fun w _ => by ring
      rw [h2] at hcs
      have : (1 / (R : ℝ) ^ 3) ^ 2 * (R : ℝ) ^ 3 = 1 / (R : ℝ) ^ 3 := by field_simp
      calc (1 / (R : ℝ) ^ 3) ^ 2 * (∑ w ∈ W, (f x - f (x + w))) ^ 2
          ≤ (1 / (R : ℝ) ^ 3) ^ 2 * ((R : ℝ) ^ 3 * ∑ w ∈ W, (f (x + w) - f x) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = 1 / (R : ℝ) ^ 3 * ∑ w ∈ W, (f (x + w) - f x) ^ 2 := by rw [← mul_assoc, this]
    have hfs : ∀ w, (fun x => (f (x + w) - f x) ^ 2).HasFiniteSupport := fun w =>
      fs_sq (fs_sub (fs_shift hf w) hf)
    have hshift : ∀ w ∈ W, ∑ᶠ x, (f (x + w) - f x) ^ 2 ≤ 3 * (R : ℝ) ^ 2 * grad f := by
      intro w hw
      refine (finsum_sq_shift_le' hf w fun j => (mem_cubeR hw j).1).trans ?_
      rw [grad_eq hf, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hj := mem_cubeR hw j
      have h1 : ((w j).toNat : ℝ) ≤ R := by
        have : ((w j).toNat : ℤ) ≤ R := by rw [Int.toNat_of_nonneg hj.1]; omega
        exact_mod_cast this
      have h2 : ((w j).toNat : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      nlinarith [gradj_nonneg f j]
    calc ∑ᶠ x, (f x - fR x) ^ 2 ≤ ∑ᶠ x, 1 / (R : ℝ) ^ 3 * ∑ w ∈ W, (f (x + w) - f x) ^ 2 :=
          finsum_le_finsum (fs_sq (fs_sub hf hfRfs)) (fs_cmul (fs_sum W hfs) _) hpt
      _ = 1 / (R : ℝ) ^ 3 * ∑ w ∈ W, ∑ᶠ x, (f (x + w) - f x) ^ 2 := by
          rw [← mul_finsum, finsum_sum_comm _ _ fun w _ => hfs w]
      _ ≤ 1 / (R : ℝ) ^ 3 * ∑ _w ∈ W, 3 * (R : ℝ) ^ 2 * grad f :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshift) (by positivity)
      _ = 3 * (R : ℝ) ^ 2 * grad f := by
          rw [Finset.sum_const, nsmul_eq_mul, hW]
          field_simp
  -- (2) the smooth part
  have hsup : ∀ x, |fR x| ≤ 1 / (R : ℝ) ^ 3 * N := by
    intro x
    rw [hfR, abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    have := sum_le_finsum (fs_shift habs x) (fun _ => abs_nonneg _) W
    refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => by rw [add_comm]) (this.trans (le_of_eq ?_))
    exact finsum_shift (fun y => |f y|) x
  have hL1 : ∑ᶠ x, |fR x| ≤ N := by
    have habsfR : (fun x => |fR x|).HasFiniteSupport := hfRfs.fun_comp (g := fun t : ℝ => |t|) (by simp)
    have hfs : ∀ w, (fun x => |f (x + w)|).HasFiniteSupport := fun w => fs_shift habs w
    calc ∑ᶠ x, |fR x| ≤ ∑ᶠ x, 1 / (R : ℝ) ^ 3 * ∑ w ∈ W, |f (x + w)| := by
          refine finsum_le_finsum habsfR (fs_cmul (fs_sum W hfs) _) fun x => ?_
          rw [hfR, abs_mul, abs_of_pos (by positivity)]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = 1 / (R : ℝ) ^ 3 * ∑ w ∈ W, ∑ᶠ x, |f (x + w)| := by
          rw [← mul_finsum, finsum_sum_comm _ _ fun w _ => hfs w]
      _ = N := by
          simp_rw [finsum_shift (fun y => |f y|)]
          rw [Finset.sum_const, nsmul_eq_mul, hW]
          field_simp
          rfl
  have hN0 : 0 ≤ N := finsum_nonneg fun _ => abs_nonneg _
  have hsmooth : ∑ᶠ x, fR x ^ 2 ≤ 1 / (R : ℝ) ^ 3 * N ^ 2 := by
    have habsfR : (fun x => |fR x|).HasFiniteSupport := hfRfs.fun_comp (g := fun t : ℝ => |t|) (by simp)
    calc ∑ᶠ x, fR x ^ 2 ≤ ∑ᶠ x, 1 / (R : ℝ) ^ 3 * N * |fR x| := by
          refine finsum_le_finsum (fs_sq hfRfs) (fs_cmul habsfR _) fun x => ?_
          rw [← sq_abs]
          nlinarith [hsup x, abs_nonneg (fR x)]
      _ = 1 / (R : ℝ) ^ 3 * N * ∑ᶠ x, |fR x| := (mul_finsum _ _).symm
      _ ≤ 1 / (R : ℝ) ^ 3 * N * N := mul_le_mul_of_nonneg_left hL1 (by positivity)
      _ = 1 / (R : ℝ) ^ 3 * N ^ 2 := by ring
  -- (3) combine
  have hpt : ∀ x, f x ^ 2 ≤ 2 * (f x - fR x) ^ 2 + 2 * fR x ^ 2 := fun x => by
    nlinarith [sq_nonneg (f x - 2 * fR x)]
  calc ∑ᶠ x, f x ^ 2 ≤ ∑ᶠ x, (2 * (f x - fR x) ^ 2 + 2 * fR x ^ 2) :=
        finsum_le_finsum (fs_sq hf) (fs_add (fs_cmul (fs_sq (fs_sub hf hfRfs)) _) (fs_cmul (fs_sq hfRfs) _)) hpt
    _ = 2 * ∑ᶠ x, (f x - fR x) ^ 2 + 2 * ∑ᶠ x, fR x ^ 2 := by
        rw [finsum_add_distrib (fs_cmul (fs_sq (fs_sub hf hfRfs)) _) (fs_cmul (fs_sq hfRfs) _), ← mul_finsum,
          ← mul_finsum]
    _ ≤ 6 * (R : ℝ) ^ 2 * grad f + 2 / (R : ℝ) ^ 3 * N ^ 2 := by
        have : 2 / (R : ℝ) ^ 3 * N ^ 2 = 2 * (1 / (R : ℝ) ^ 3 * N ^ 2) := by ring
        rw [this]
        linarith

/-! ### Nash's decay recursion -/

/-- `2q⁵ - 5q² + 3 = (q-1)²(2q³+4q²+6q+3) ≥ 0` for `q ≥ 0`. -/
lemma poly_ineq {q : ℝ} (hq : 0 ≤ q) : 5 * q ^ 2 - 2 * q ^ 5 ≤ 3 := by
  have : 0 ≤ (q - 1) ^ 2 * (2 * q ^ 3 + 4 * q ^ 2 + 6 * q + 3) := by positivity
  nlinarith

/-- One step of the Nash recursion in the variable `v = a^{1/3}`. -/
lemma decay_step {A v w : ℝ} (hA : 0 < A) (hv : 0 < v) (hv1 : v ≤ 1) (hw : 0 < w)
    (h : ∀ R : ℕ, 1 ≤ R → v ^ 3 ≤ A * R ^ 2 * (v ^ 3 - w ^ 3) + 2 / R ^ 3) :
    1 / v ^ 2 + 1 / (18 * A) ≤ 1 / w ^ 2 := by
  set R : ℕ := ⌈2 / v⌉₊ with hR
  have hRge : 2 / v ≤ R := Nat.le_ceil _
  have h2v : 2 ≤ 2 / v := by rw [le_div_iff₀ hv]; linarith
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ R := by linarith
    exact_mod_cast this
  have hRpos : (0 : ℝ) < R := by linarith
  have hRle : (R : ℝ) ≤ 3 / v := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 / v by positivity)
    have h3 : 2 / v + 1 ≤ 3 / v := by
      rw [div_add_one hv.ne', div_le_div_iff_of_pos_right hv]
      linarith
    linarith
  have hstep := h R hR1
  -- `2 / R³ ≤ v³ / 4`
  have hR3 : 2 / (R : ℝ) ^ 3 ≤ v ^ 3 / 4 := by
    have hvR : 2 ≤ v * R := by
      have := mul_le_mul_of_nonneg_left hRge hv.le
      rwa [mul_div_cancel₀ _ hv.ne'] at this
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (8 : ℝ) ≤ (v * R) ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hvR 3]
    nlinarith
  have hR2 : (R : ℝ) ^ 2 ≤ 9 / v ^ 2 := by
    have := pow_le_pow_left₀ hRpos.le hRle 2
    rwa [div_pow, show (3 : ℝ) ^ 2 = 9 by norm_num] at this
  -- `D = v³ - w³ ≥ v⁵/(12 A)`
  have hD : v ^ 5 / (12 * A) ≤ v ^ 3 - w ^ 3 := by
    have hDnn : 0 ≤ v ^ 3 - w ^ 3 := by
      by_contra hneg
      push Not at hneg
      have : A * (R : ℝ) ^ 2 * (v ^ 3 - w ^ 3) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
      nlinarith [pow_pos hv 3]
    have h1 : 3 / 4 * v ^ 3 ≤ A * (R : ℝ) ^ 2 * (v ^ 3 - w ^ 3) := by linarith
    have h2 : A * (R : ℝ) ^ 2 * (v ^ 3 - w ^ 3) ≤ A * (9 / v ^ 2) * (v ^ 3 - w ^ 3) := by gcongr
    have h3 : A * (9 / v ^ 2) * (v ^ 3 - w ^ 3) = 9 * A * (v ^ 3 - w ^ 3) / v ^ 2 := by ring
    rw [h3, le_div_iff₀ (by positivity)] at h2
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- the tangent inequality with `q = w / v`
  set q := w / v with hq
  have hq0 : 0 < q := div_pos hw hv
  have hwq : w = q * v := by rw [hq, div_mul_cancel₀ _ hv.ne']
  have hpoly := poly_ineq hq0.le
  rw [hwq] at hD ⊢
  have hv2 : v ^ 2 ≤ 12 * A * (1 - q ^ 3) := by
    have e : v ^ 3 - (q * v) ^ 3 = v ^ 3 * (1 - q ^ 3) := by ring
    rw [e, div_le_iff₀ (by positivity)] at hD
    have : v ^ 3 * v ^ 2 ≤ v ^ 3 * (12 * A * (1 - q ^ 3)) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  rw [mul_pow, div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have hq2 : 0 < q ^ 2 := by positivity
  -- `q² (18A + v²) ≤ 18A`
  have key : q ^ 2 * (18 * A + v ^ 2) ≤ 18 * A := by
    have : q ^ 2 * v ^ 2 ≤ q ^ 2 * (12 * A * (1 - q ^ 3)) := mul_le_mul_of_nonneg_left hv2 hq2.le
    nlinarith
  have hv2pos : 0 < v ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left key hv2pos.le]

/-- **The Nash recursion.** -/
lemma decay_seq {a : ℕ → ℝ} {A : ℝ} (hA : 0 < A) (h0 : a 0 = 1) (hpos : ∀ n, 0 < a n)
    (hmono : ∀ n, a (n + 1) ≤ a n)
    (hstep : ∀ n (R : ℕ), 1 ≤ R → a n ≤ A * R ^ 2 * (a n - a (n + 1)) + 2 / R ^ 3) {n : ℕ} (hn : 1 ≤ n) :
    a n ≤ (18 * A) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2) : ℝ) := by
  set v : ℕ → ℝ := fun n => a n ^ ((3 : ℕ) : ℝ)⁻¹ with hv
  have hv3 : ∀ n, v n ^ 3 = a n := fun n => Real.rpow_inv_natCast_pow (hpos n).le (by norm_num)
  have hvpos : ∀ n, 0 < v n := fun n => Real.rpow_pos_of_pos (hpos n) _
  have hle1 : ∀ n, a n ≤ 1 := by
    intro n
    induction n with
    | zero => rw [h0]
    | succ n ih => exact (hmono n).trans ih
  have hv1 : ∀ n, v n ≤ 1 := fun n => Real.rpow_le_one (hpos n).le (hle1 n) (by positivity)
  have hrec : ∀ n, 1 / v n ^ 2 + 1 / (18 * A) ≤ 1 / v (n + 1) ^ 2 := by
    intro n
    refine decay_step hA (hvpos n) (hv1 n) (hvpos (n + 1)) fun R hR => ?_
    rw [hv3, hv3]
    exact hstep n R hR
  have hlow : ∀ n : ℕ, 1 + n / (18 * A) ≤ 1 / v n ^ 2 := by
    intro n
    induction n with
    | zero =>
      have : v 0 = 1 := by rw [hv]; simp [h0]
      simp [this]
    | succ n ih =>
      have := hrec n
      push_cast
      have e : (1 : ℝ) + (n + 1) / (18 * A) = 1 + n / (18 * A) + 1 / (18 * A) := by ring
      linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hvn : v n ^ 2 ≤ 18 * A / n := by
    have h1 : (n : ℝ) / (18 * A) ≤ 1 / v n ^ 2 := by linarith [hlow n]
    have h2 := hvpos n
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h1
    rw [le_div_iff₀ hnR]
    nlinarith
  have hrp : a n = (v n ^ 2) ^ (3 / 2 : ℝ) := by
    rw [← hv3, ← Real.rpow_natCast (v n) 2, ← Real.rpow_mul (hvpos n).le]
    norm_num
  rw [hrp]
  calc (v n ^ 2) ^ (3 / 2 : ℝ) ≤ (18 * A / n) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hvn (by norm_num)
    _ = (18 * A) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2) : ℝ) := by
        rw [Real.div_rpow (by positivity) hnR.le, Real.rpow_neg hnR.le, div_eq_mul_inv]

end QD.Lib.Nash
