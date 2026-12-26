module

public import QD.Lib.ColumnParseval
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proposition 20.1: column sums of blocks and the weighted tail from dyadic shells

A column of blocks of a bounded operator is square summable with sum at most `M ‖T‖²`; the squared block norms of `T₁` are at
most twice those of `T₂` plus twice those of `T₁ - T₂`; and bounds `β (r/R)^{m+1}` on the dyadic shells `R < |x - x₀| ≤ 2R`,
`R = 2^j R₀`, give the weighted tail `∑_{|x-x₀|>R₀} (1 + |x - x₀|/r)^m ‖·‖² ≤ 2·3^m β` (proof of Proposition 20.1:
"Multiplying by `(1+2R/r)^m` and summing gives the desired bound").
-/

@[expose] public section

open scoped InnerProductSpace

namespace QD.Tails

variable {M : ℕ}

lemma norm_basisVec (x : Site) (o : Fin M) : ‖(basisVec x o : Hil M)‖ = 1 := by
  rw [basisVec, lp.norm_single (by norm_num), norm_one]

/-- A column of blocks is square summable, with sum at most `M ‖T‖²`. -/
lemma column_summable (T : Hil M →L[ℂ] Hil M) (y : Site) :
    Summable (fun x : Site => hsNorm (siteBlock M T x y) ^ 2) ∧
      ∑' x : Site, hsNorm (siteBlock M T x y) ^ 2 ≤ M * ‖T‖ ^ 2 := by
  have h := QD.Lib.ColumnParseval.hasSum_column T y
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq]
  calc ∑ o' : Fin M, ‖T (basisVec y o')‖ ^ 2 ≤ ∑ _o' : Fin M, ‖T‖ ^ 2 := by
        refine Finset.sum_le_sum fun o' _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        simpa [norm_basisVec] using T.le_opNorm (basisVec y o')
    _ = M * ‖T‖ ^ 2 := by simp

/-- The squared block norms of `T₁` are at most twice those of `T₂` plus twice those of `T₁ - T₂`. -/
lemma hsNorm_sq_le_two (T₁ T₂ : Hil M →L[ℂ] Hil M) (x y : Site) :
    hsNorm (siteBlock M T₁ x y) ^ 2 ≤ 2 * hsNorm (siteBlock M T₂ x y) ^ 2 + 2 * hsNorm (siteBlock M (T₁ - T₂) x y) ^ 2 := by
  simp only [QD.Lib.ColumnParseval.hsNorm_siteBlock_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun o' _ => ?_
  have e : ⟪basisVec x o, T₁ (basisVec y o')⟫_ℂ =
      ⟪basisVec x o, T₂ (basisVec y o')⟫_ℂ + ⟪basisVec x o, (T₁ - T₂) (basisVec y o')⟫_ℂ := by
    rw [sub_apply, inner_sub_right]
    ring
  rw [e]
  have k := norm_add_le (⟪basisVec x o, T₂ (basisVec y o')⟫_ℂ) (⟪basisVec x o, (T₁ - T₂) (basisVec y o')⟫_ℂ)
  nlinarith [norm_nonneg (⟪basisVec x o, T₂ (basisVec y o')⟫_ℂ),
    norm_nonneg (⟪basisVec x o, (T₁ - T₂) (basisVec y o')⟫_ℂ),
    norm_nonneg (⟪basisVec x o, T₂ (basisVec y o')⟫_ℂ + ⟪basisVec x o, (T₁ - T₂) (basisVec y o')⟫_ℂ),
    sq_nonneg (‖⟪basisVec x o, T₂ (basisVec y o')⟫_ℂ‖ - ‖⟪basisVec x o, (T₁ - T₂) (basisVec y o')⟫_ℂ‖)]

/-- The indicator of the dyadic shell `2^j R₀ < d ≤ 2^{j+1} R₀`. -/
noncomputable def shellPart {ι : Type*} (c d : ι → ℝ) (R₀ : ℝ) (j : ℕ) (x : ι) : ℝ :=
  if 2 ^ j * R₀ < d x ∧ d x ≤ 2 ^ (j + 1) * R₀ then c x else 0

lemma exists_shell {R₀ t : ℝ} (hR₀ : 0 < R₀) (ht : R₀ < t) : ∃ j : ℕ, 2 ^ j * R₀ < t ∧ t ≤ 2 ^ (j + 1) * R₀ := by
  have hex : ∃ n : ℕ, t ≤ 2 ^ (n + 1) * R₀ := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / R₀) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hR₀] at hn
    have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
    nlinarith
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero, one_mul]
    exact ht
  · have hmin := Nat.find_min hex (Nat.sub_lt hpos one_pos)
    have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    rw [e] at hmin
    exact lt_of_not_ge hmin

/-- **The weighted tail from the dyadic shells.** -/
lemma tail_of_shells {ι : Type*} (c d : ι → ℝ) (hc0 : ∀ x, 0 ≤ c x) (hcs : Summable c) {R₀ r m β : ℝ}
    (hR₀ : 0 < R₀) (hr : 0 < r) (hRr : r ≤ R₀) (hm : 0 ≤ m) (hβ : 0 ≤ β)
    (hsh : ∀ j : ℕ, ∑' x, shellPart c d R₀ j x ≤ β * (r / (2 ^ j * R₀)) ^ (m + 1)) :
    Summable (fun x => if R₀ < d x then (1 + d x / r) ^ m * c x else 0) ∧
      ∑' x, (if R₀ < d x then (1 + d x / r) ^ m * c x else 0) ≤ 2 * 3 ^ m * β := by
  set a : ι → ℝ := fun x => if R₀ < d x then (1 + d x / r) ^ m * c x else 0 with ha
  have ha0 : ∀ x, 0 ≤ a x := fun x => by
    rw [ha]
    dsimp only
    split_ifs with h
    · have : 0 ≤ 1 + d x / r := by have := hR₀.trans h; positivity
      exact mul_nonneg (Real.rpow_nonneg this m) (hc0 x)
    · exact le_rfl
  have hsp0 : ∀ j x, 0 ≤ shellPart c d R₀ j x := fun j x => by
    unfold shellPart
    split_ifs
    · exact hc0 x
    · exact le_rfl
  have hsps : ∀ j, Summable (shellPart c d R₀ j) := fun j =>
    Summable.of_nonneg_of_le (hsp0 j) (fun x => by
      unfold shellPart
      split_ifs
      · exact le_rfl
      · exact hc0 x) hcs
  -- the weight on the shell `j`
  set w : ℕ → ℝ := fun j => (1 + 2 ^ (j + 1) * R₀ / r) ^ m with hw
  have hw0 : ∀ j, 0 ≤ w j := fun j => Real.rpow_nonneg (by positivity) m
  have hwB : ∀ j, w j * (β * (r / (2 ^ j * R₀)) ^ (m + 1)) ≤ 3 ^ m * β * (1 / 2) ^ j := by
    intro j
    set X : ℝ := 2 ^ j * R₀ / r with hX
    have hX1 : (2 : ℝ) ^ j ≤ X := by
      rw [hX, le_div_iff₀ hr]
      exact mul_le_mul_of_nonneg_left hRr (by positivity)
    have hX0 : 0 < X := by positivity
    have h1 : w j ≤ (3 * X) ^ m := by
      refine Real.rpow_le_rpow (by positivity) ?_ hm
      have : (1 : ℝ) ≤ X := le_trans (one_le_pow₀ (by norm_num)) hX1
      have e : 2 ^ (j + 1) * R₀ / r = 2 * X := by rw [hX, pow_succ]; ring
      rw [e]
      linarith
    have h2 : r / (2 ^ j * R₀) = X⁻¹ := by rw [hX, inv_div]
    rw [h2]
    calc w j * (β * X⁻¹ ^ (m + 1)) ≤ (3 * X) ^ m * (β * X⁻¹ ^ (m + 1)) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg hβ (Real.rpow_nonneg (by positivity) _))
      _ = 3 ^ m * β * X⁻¹ := by
        rw [Real.mul_rpow (by norm_num) hX0.le, Real.inv_rpow hX0.le, Real.rpow_add_one hX0.ne']
        field_simp
      _ ≤ 3 ^ m * β * (1 / 2) ^ j := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [one_div_pow, one_div]
        exact inv_anti₀ (by positivity) hX1
  -- finite partial sums
  have hfin : ∀ s : Finset ι, ∑ x ∈ s, a x ≤ 2 * 3 ^ m * β := by
    intro s
    classical
    set jx : ι → ℕ := fun x => if h : R₀ < d x then Classical.choose (exists_shell hR₀ h) else 0 with hjx
    set J : ℕ := s.sup jx + 1 with hJ
    have hpt : ∀ x ∈ s, a x ≤ ∑ j ∈ Finset.range J, w j * shellPart c d R₀ j x := by
      intro x hx
      by_cases h : R₀ < d x
      · have hj := Classical.choose_spec (exists_shell hR₀ h)
        have hjlt : jx x ∈ Finset.range J := by
          rw [Finset.mem_range, hJ]
          exact Nat.lt_succ_of_le (Finset.le_sup (f := jx) hx)
        have hjx' : jx x = Classical.choose (exists_shell hR₀ h) := by rw [hjx]; exact dite_eq_left h
        rw [hjx'] at hjlt
        refine le_trans ?_ (Finset.single_le_sum (f := fun j => w j * shellPart c d R₀ j x)
          (fun j _ => mul_nonneg (hw0 j) (hsp0 j x)) hjlt)
        rw [ha]
        dsimp only
        rw [ite_eq_left h, shellPart, ite_eq_left hj]
        refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by have := hR₀.trans h; positivity) ?_ hm) (hc0 x)
        have := hj.2
        have : d x / r ≤ 2 ^ (Classical.choose (exists_shell hR₀ h) + 1) * R₀ / r :=
          div_le_div_of_nonneg_right this hr.le
        linarith
      · rw [ha]
        dsimp only
        rw [ite_eq_right h]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hw0 j) (hsp0 j x)
    calc ∑ x ∈ s, a x ≤ ∑ x ∈ s, ∑ j ∈ Finset.range J, w j * shellPart c d R₀ j x := Finset.sum_le_sum hpt
      _ = ∑ j ∈ Finset.range J, w j * ∑ x ∈ s, shellPart c d R₀ j x := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range J, w j * (β * (r / (2 ^ j * R₀)) ^ (m + 1)) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw0 j)
        exact ((hsps j).sum_le_tsum s (fun x _ => hsp0 j x)).trans (hsh j)
      _ ≤ ∑ j ∈ Finset.range J, 3 ^ m * β * (1 / 2) ^ j := Finset.sum_le_sum fun j _ => hwB j
      _ = 3 ^ m * β * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]
      _ ≤ 3 ^ m * β * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le J) (by positivity)
      _ = 2 * 3 ^ m * β := by ring
  have hsum : Summable a := summable_of_sum_le ha0 hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

end QD.Tails
