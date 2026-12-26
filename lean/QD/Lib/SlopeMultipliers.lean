module

public import QD.Lib.CellResiduals
public import QD.Lib.TriangleWave
public import QD.Lib.SupDist
public import QD.Lib.CoordDist

/-!
# Library: The multipliers and trial potentials (proof of Lemma 14.15)

With cutoffs of the constant `C` at scale `A`, and a profile `φ` with `|φ| ≤ Φ`, `|φ'| ≤ 1`, `φ'` `L`-Lipschitz: the Lipschitz
bound on the multipliers and the gradient estimate, the first sum of the first line of (14.24).
-/

@[expose] public section

open scoped Matrix

open QD.Lib.CoordDist

namespace QD.Lib.AltSlopes

open Finset

variable {ι : Type*} [Fintype ι] {a₀ : Fin 3 → ℤ} {n : ℕ} {A C Φ L : ℝ}
  {ψ : ι → (Fin 3 → ℤ) → ℝ} {cen : ι → Fin 3 → ℝ} {φ : ℝ → ℝ}

/-- The box `Q'ᵢ` of the active indices. -/
noncomputable def actBox (a₀ : Fin 3 → ℤ) (n : ℕ) (ψ : ι → (Fin 3 → ℤ) → ℝ) (cen : ι → Fin 3 → ℝ) (A : ℝ) (i : ι) :
    Finset (Fin 3 → ℤ) :=
  open Classical in
  if ∃ x ∈ cube a₀ n, ψ i x ≠ 0 then realBox (cen i) (5 * A) else ∅

lemma mem_realBox {c : Fin 3 → ℝ} {r : ℝ} {x : Fin 3 → ℤ} : x ∈ realBox c r ↔ ∀ j, |(x j : ℝ) - c j| ≤ r := by
  unfold realBox
  rw [mem_Icc, Pi.le_def, Pi.le_def, ← forall_and]
  refine forall_congr' fun j => ?_
  rw [Int.ceil_le, Int.le_floor, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

section Family

variable (hf : IsSquareCutoffFamily (cube a₀ n) A C ψ cen)
include hf

lemma abs_coord_le {i : ι} {x : Fin 3 → ℤ} (h : ψ i x ≠ 0) (j : Fin 3) : |(x j : ℝ) - cen i j| ≤ 2 * A :=
  (le_sup' (fun j => |(x j : ℝ) - cen i j|) (mem_univ j)).trans (hf.2.1 i x h)

lemma near_mem_realBox {i : ι} {x z : Fin 3 → ℤ} (h : ψ i x ≠ 0) (hd : (supDist z x : ℝ) ≤ 3 * A) :
    z ∈ realBox (cen i) (5 * A) := by
  rw [mem_realBox]
  intro j
  have h1 := abs_coord_le hf h j
  have h2 := (abs_coord_sub_le_supDist z x j).trans hd
  have h3 := abs_sub_le (z j : ℝ) (x j) (cen i j)
  linarith

lemma near_mem_actBox {i : ι} {x z : Fin 3 → ℤ} (hx : x ∈ cube a₀ n) (h : ψ i x ≠ 0)
    (hd : (supDist z x : ℝ) ≤ 3 * A) : z ∈ actBox a₀ n ψ cen A i := by
  unfold actBox
  rw [ite_eq_left ⟨x, hx, h⟩]
  exact near_mem_realBox hf h hd

lemma actBox_overlap : HasOverlapAtMost ⌊C⌋₊ (actBox a₀ n ψ cen A) := by
  classical
  intro x
  refine Nat.le_floor (le_trans ?_ (hf.2.2.2 x))
  refine Nat.cast_le.2 (card_le_card fun i hi => ?_)
  rw [mem_filter] at hi ⊢
  refine ⟨hi.1, ?_⟩
  have h := hi.2
  unfold actBox at h
  split_ifs at h
  · exact h
  · simp at h

lemma actBox_window (hA : 7 * A ≤ n) (i : ι) :
    actBox a₀ n ψ cen A i ⊆ box (fun j => a₀ j - n + 1) (fun j => a₀ j + 2 * n) := by
  intro y hy
  unfold actBox at hy
  split_ifs at hy with h
  swap
  · simp at hy
  obtain ⟨x, hx, hψ⟩ := h
  rw [cube, Lib.Box.mem_box_iff] at hx
  rw [Lib.Box.mem_box_iff]
  intro j
  have h1 := abs_le.1 (abs_coord_le hf hψ j)
  have h2 := abs_le.1 (mem_realBox.1 hy j)
  have h3 : (y j : ℝ) - x j ≤ n := by linarith [h1.1, h2.2]
  have h4 : (x j : ℝ) - y j ≤ n := by linarith [h1.2, h2.1]
  have h5 : y j - x j ≤ (n : ℤ) := by exact_mod_cast h3
  have h6 : x j - y j ≤ (n : ℤ) := by exact_mod_cast h4
  have := hx j
  omega

lemma actBox_box (hA : 1 ≤ A) (i : ι) :
    actBox a₀ n ψ cen A i = ∅ ∨ ∃ lo hi : Fin 3 → ℤ, lo ≤ hi ∧ actBox a₀ n ψ cen A i = box lo hi ∧
      ∀ k, (boxSide lo hi k : ℝ) ≤ 11 * A := by
  by_cases h : ∃ x ∈ cube a₀ n, ψ i x ≠ 0
  swap
  · left
    unfold actBox
    rw [ite_eq_right h]
  right
  refine ⟨fun j => ⌈cen i j - 5 * A⌉, fun j => ⌊cen i j + 5 * A⌋, ?_, ?_, fun k => ?_⟩
  · obtain ⟨x, -, hψ⟩ := h
    have hx : x ∈ realBox (cen i) (5 * A) := near_mem_realBox hf hψ (by
      rw [Lib.Walk.supDist_self, Nat.cast_zero]
      linarith)
    have := mem_Icc.1 hx
    exact this.1.trans this.2
  · unfold actBox
    rw [ite_eq_left h]
    rfl
  · have h1 := Int.floor_le (cen i k + 5 * A)
    have h2 := Int.le_ceil (cen i k - 5 * A)
    unfold boxSide
    push_cast
    linarith

lemma psi_abs_le {i : ι} {x : Fin 3 → ℤ} (hx : x ∈ cube a₀ n) : |ψ i x| ≤ 1 := by
  have h : ψ i x ^ 2 ≤ 1 := by
    rw [← hf.1 x hx]
    exact single_le_sum (f := fun i => ψ i x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  exact (sq_le_one_iff_abs_le_one _).1 h

lemma psi_lip (i : ι) (x y : Fin 3 → ℤ) (hA : 0 < A) : |ψ i x - ψ i y| ≤ |C| / A * supDist x y :=
  (hf.2.2.1 i x y).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self C) hA.le)
    (Nat.cast_nonneg _))

end Family

/-! ### The profile -/

/-- The argument `u·x/|u|`. -/
noncomputable def phase (u : Fin 3 → ℝ) (x : Fin 3 → ℤ) : ℝ :=
  (∑ j, u j * (x j : ℝ)) / eucNorm u

lemma abs_le_eucNorm (u : Fin 3 → ℝ) (j : Fin 3) : |u j| ≤ eucNorm u := by
  unfold eucNorm
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun j => u j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j))

lemma eucNorm_nonneg (u : Fin 3 → ℝ) : 0 ≤ eucNorm u := Real.sqrt_nonneg _

lemma eucNorm_sq (u : Fin 3 → ℝ) : eucNorm u ^ 2 = ∑ j, u j ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma eucNorm_pos {u : Fin 3 → ℝ} (hu : u ≠ 0) : 0 < eucNorm u := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hu
  exact (abs_pos.2 hj).trans_le (abs_le_eucNorm u j)

lemma abs_phase_sub_le (u : Fin 3 → ℝ) (x y : Fin 3 → ℤ) : |phase u x - phase u y| ≤ 3 * supDist x y := by
  by_cases hu : u = 0
  · simp [phase, hu]
  have hp := eucNorm_pos hu
  unfold phase
  rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ j, |u j * (x j : ℝ) - u j * (y j : ℝ)| ≤ eucNorm u * supDist x y := fun j => by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (abs_le_eucNorm u j) (abs_coord_sub_le_supDist x y j) (abs_nonneg _) (eucNorm_nonneg u)
  refine (sum_le_sum fun j _ => h j).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

section Profile

variable (hf : IsSquareCutoffFamily (cube a₀ n) A C ψ cen) (hφ1 : ∀ t, |deriv φ t| ≤ 1) (hL : 0 ≤ L)
  (hφL : ∀ s t, |deriv φ s - deriv φ t| ≤ L * |s - t|)
include hf hφ1 hL hφL

lemma mult_lip (hA : 0 < A) (i : ι) (u : Fin 3 → ℝ) (θ : ℝ) {x y : Fin 3 → ℤ} (hy : y ∈ cube a₀ n) :
    |slopeMultiplier φ (ψ i) u θ x - slopeMultiplier φ (ψ i) u θ y| ≤ (|C| / A + 3 * L) * supDist x y := by
  have hψ := psi_lip hf i x y hA
  have hd : (0 : ℝ) ≤ supDist x y := Nat.cast_nonneg _
  unfold slopeMultiplier
  split_ifs with hu
  · exact hψ.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by linarith)) hd)
  change |ψ i x * deriv φ (phase u x + θ) - ψ i y * deriv φ (phase u y + θ)| ≤ _
  set a := deriv φ (phase u x + θ) with ha
  set b := deriv φ (phase u y + θ) with hb
  have e : ψ i x * a - ψ i y * b = (ψ i x - ψ i y) * a + ψ i y * (a - b) := by ring
  have h1 : |(ψ i x - ψ i y) * a| ≤ |C| / A * supDist x y := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hφ1 _)).trans hψ
  have h2 : |ψ i y * (a - b)| ≤ 3 * L * supDist x y := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (psi_abs_le hf hy)).trans ((hφL _ _).trans ?_)
    rw [add_sub_add_right_eq_sub]
    refine (mul_le_mul_of_nonneg_left (abs_phase_sub_le u x y) hL).trans (le_of_eq (by ring))
  rw [e, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- `∑ᵢ (tᵢ(x) - tᵢ(y))²`. -/
lemma mult_sum (hA : 0 < A) (u : ι → Fin 3 → ℝ) (θ : ι → ℝ) (x y : cube a₀ n) :
    ∑ i, (slopeMultiplier φ (ψ i) (u i) (θ i) x.1 - slopeMultiplier φ (ψ i) (u i) (θ i) y.1) ^ 2 ≤
      2 * ⌊C⌋₊ * (|C| / A + 3 * L) ^ 2 * (supDist x.1 y.1 : ℝ) ^ 2 := by
  classical
  set t : ι → (Fin 3 → ℤ) → ℝ := fun i => slopeMultiplier φ (ψ i) (u i) (θ i) with ht
  set K := |C| / A + 3 * L with hK
  have hK0 : 0 ≤ K := add_nonneg (div_nonneg (abs_nonneg _) hA.le) (by linarith)
  have hcount : ∀ z : cube a₀ n, (univ.filter fun i => ψ i z.1 ≠ 0).card ≤ ⌊C⌋₊ := by
    intro z
    refine le_trans (card_le_card fun i hi => ?_) (actBox_overlap (a₀ := a₀) (n := n) hf z.1)
    rw [mem_filter] at hi ⊢
    refine ⟨hi.1, near_mem_actBox hf z.2 hi.2 ?_⟩
    rw [Lib.Walk.supDist_self, Nat.cast_zero]
    positivity
  set s := (univ.filter fun i => ψ i x.1 ≠ 0) ∪ (univ.filter fun i => ψ i y.1 ≠ 0) with hs
  have hsub : ∑ i, (t i x.1 - t i y.1) ^ 2 = ∑ i ∈ s, (t i x.1 - t i y.1) ^ 2 := by
    symm
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    simp only [hs, mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at hi
    have h0 : ∀ z, ψ i z = 0 → t i z = 0 := fun z hz => by
      simp only [ht, slopeMultiplier, hz, zero_mul, ite_self]
    rw [h0 _ hi.1, h0 _ hi.2]
    ring
  have hterm : ∀ i ∈ s, (t i x.1 - t i y.1) ^ 2 ≤ (K * supDist x.1 y.1) ^ 2 := by
    intro i _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (mult_lip hf hφ1 hL hφL hA i (u i) (θ i) y.2) 2
  have hcard : (s.card : ℝ) ≤ 2 * ⌊C⌋₊ := by
    have h1 := card_union_le (univ.filter fun i => ψ i x.1 ≠ 0) (univ.filter fun i => ψ i y.1 ≠ 0)
    have h2 : s.card ≤ 2 * ⌊C⌋₊ := by
      have := hcount x
      have := hcount y
      rw [hs]
      omega
    exact_mod_cast h2
  change ∑ i, (t i x.1 - t i y.1) ^ 2 ≤ _
  rw [hsub]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)).trans (le_of_eq (by ring))

/-- The three errors in `∇bᵢ - tᵢ∇w₁` on one edge. -/
lemma bump_grad (hA : 1 ≤ A) (hφd : Differentiable ℝ φ) (hφ : ∀ t, |φ t| ≤ Φ) (i : ι) (u : Fin 3 → ℝ) (θ g : ℝ)
    {x : Fin 3 → ℤ} {j : Fin 3} (hx : x ∈ cube a₀ n) (hy : x + coordVec j ∈ cube a₀ n) :
    |slopeBump φ (ψ i) u θ (x + coordVec j) - slopeBump φ (ψ i) u θ x - slopeMultiplier φ (ψ i) u θ x * g| ≤
      if x ∈ actBox a₀ n ψ cen A i then |u j - g| + (|C| / A * Φ + L) * eucNorm u else 0 := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hd : supDist x (x + coordVec j) ≤ 1 := by
    refine Finset.sup_le fun k _ => ?_
    rw [Pi.add_apply]
    unfold coordVec
    rw [Pi.single_apply]
    split_ifs <;> omega
  have hdR : (supDist x (x + coordVec j) : ℝ) ≤ 1 := by exact_mod_cast hd
  split_ifs with hQ
  swap
  · have h1 : ψ i x = 0 := by
      by_contra h
      refine hQ (near_mem_actBox hf hx h ?_)
      rw [Lib.Walk.supDist_self, Nat.cast_zero]
      linarith
    have h2 : ψ i (x + coordVec j) = 0 := by
      by_contra h
      exact hQ (near_mem_actBox hf hy h (by linarith))
    simp [slopeBump, slopeMultiplier, h1, h2]
  have hΦ : 0 ≤ Φ := (abs_nonneg _).trans (hφ 0)
  have he := eucNorm_nonneg u
  have hδ : 0 ≤ (|C| / A * Φ + L) * eucNorm u :=
    mul_nonneg (add_nonneg (mul_nonneg (div_nonneg (abs_nonneg _) hA0.le) hΦ) hL) he
  have htx : ∀ a : ℝ, |a| ≤ 1 → |ψ i x * a * (u j - g)| ≤ |u j - g| := fun a ha => by
    rw [abs_mul, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_right (abs_nonneg _) ha).trans (psi_abs_le hf hx))
  by_cases hu : u = 0
  · have h0 : u j = 0 := by rw [hu, Pi.zero_apply]
    have e : slopeBump φ (ψ i) u θ (x + coordVec j) - slopeBump φ (ψ i) u θ x -
        slopeMultiplier φ (ψ i) u θ x * g = ψ i x * 1 * (u j - g) := by
      simp only [slopeBump, slopeMultiplier, ite_eq_left hu, h0]
      ring
    rw [e]
    exact (htx 1 (by simp)).trans (le_add_of_nonneg_right hδ)
  have hp := eucNorm_pos hu
  set h := u j / eucNorm u with hh
  have hh1 : h ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, hh, abs_div, abs_of_pos hp, div_le_one hp]
    exact abs_le_eucNorm u j
  have hph : phase u (x + coordVec j) + θ = phase u x + θ + h := by
    have hs : ∑ k, u k * ((x + coordVec j) k : ℝ) = (∑ k, u k * (x k : ℝ)) + u j := by
      have : ∀ k, u k * ((x + coordVec j) k : ℝ) = u k * (x k : ℝ) + if k = j then u k else 0 := fun k => by
        rw [Pi.add_apply]
        unfold coordVec
        rw [Pi.single_apply]
        split_ifs
        · push_cast
          ring
        · rw [add_zero, add_zero]
      simp_rw [this]
      rw [sum_add_distrib, sum_ite_eq' univ j, ite_eq_left (mem_univ _)]
    unfold phase
    rw [hs, add_div, hh]
    ring
  set s := phase u x + θ with hs
  set R := φ (s + h) - φ s - h * deriv φ s with hR
  have hRle : |R| ≤ L := (abs_taylor_le hφd hL hφL s h).trans (mul_le_of_le_one_right hL hh1)
  have hhu : h * eucNorm u = u j := by
    rw [hh, div_mul_cancel₀ _ hp.ne']
  have e : slopeBump φ (ψ i) u θ (x + coordVec j) - slopeBump φ (ψ i) u θ x -
      slopeMultiplier φ (ψ i) u θ x * g =
      ψ i x * deriv φ s * (u j - g) + ((ψ i (x + coordVec j) - ψ i x) * eucNorm u * φ (s + h) +
        ψ i x * eucNorm u * R) := by
    have b1 : slopeBump φ (ψ i) u θ (x + coordVec j) = ψ i (x + coordVec j) * eucNorm u * φ (s + h) := by
      rw [slopeBump, ite_eq_right hu, ← hph]
      rfl
    have b2 : slopeBump φ (ψ i) u θ x = ψ i x * eucNorm u * φ s := by
      rw [slopeBump, ite_eq_right hu]
      rfl
    have b3 : slopeMultiplier φ (ψ i) u θ x = ψ i x * deriv φ s := by
      rw [slopeMultiplier, ite_eq_right hu]
      rfl
    rw [b1, b2, b3, hR, ← hhu]
    ring
  have h1 : |(ψ i (x + coordVec j) - ψ i x) * eucNorm u * φ (s + h)| ≤ |C| / A * eucNorm u * Φ := by
    rw [abs_mul, abs_mul, abs_of_nonneg he]
    have h2 : |ψ i (x + coordVec j) - ψ i x| ≤ |C| / A := by
      refine (psi_lip hf i _ _ hA0).trans (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hA0.le) ?_)
      rw [Lib.SupDist.supDist_comm]
      exact hdR
    exact mul_le_mul (mul_le_mul_of_nonneg_right h2 he) (hφ _) (abs_nonneg _)
      (mul_nonneg (div_nonneg (abs_nonneg _) hA0.le) he)
  have h3 : |ψ i x * eucNorm u * R| ≤ eucNorm u * L := by
    rw [abs_mul, abs_mul, abs_of_nonneg he]
    exact mul_le_mul (mul_le_of_le_one_left he (psi_abs_le hf hx)) hRle (abs_nonneg _) he
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add (htx _ (hφ1 _)) ((abs_add_le _ _).trans ?_))
  refine (add_le_add h1 h3).trans (le_of_eq (by ring))

end Profile

end QD.Lib.AltSlopes
