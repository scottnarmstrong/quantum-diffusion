module

public import QD.Lib.BulkInterval

/-!
# Library: the energies of `I_j` stay in the bulk (§3.1 to §3.2)
-/

public section

namespace QD.Lib.BulkStay

/-- `I_j` stays in the bulk `[-(3/2 + A₀/4), 3/2 + A₀/4]` for large `J₀`. -/
lemma energy_le {M : ℕ} {B Cbulk lo hi E : ℝ} {j : ℕ} (hB : 2 ≤ B) (hC : 0 ≤ Cbulk) (hlohi : lo ≤ hi)
    (hE : E ∈ intervalJ (Set.Icc lo hi) M B Cbulk j) (hA0 : max |lo| |hi| < 2)
    (hJ : max 100 (8 * Cbulk / (2 - max |lo| |hi|)) ≤ Real.exp ((M : ℝ) ^ Numbers.lengthExp)) :
    |E| ≤ 3 / 2 + max |lo| |hi| / 4 := by
  set A0 := max |lo| |hi| with hA
  set J0 := Real.exp ((M : ℝ) ^ Numbers.lengthExp) with hJ0
  have h100 : 100 ≤ J0 := (le_max_left _ _).trans hJ
  have h2 : 0 < 2 - A0 := by linarith
  have h3 : 8 * Cbulk ≤ J0 * (2 - A0) := (div_le_iff₀ h2).1 ((le_max_right _ _).trans hJ)
  have hr : J0 ^ (-2 : ℝ) = (J0 ^ 2)⁻¹ := by
    rw [Real.rpow_neg (Real.exp_pos _).le, Real.rpow_two]
  have h4 : J0 ≤ J0 ^ 2 := by
    rw [_root_.sq]
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  have hr2 : J0 ^ (-2 : ℝ) ≤ 1 / 2 := by
    rw [hr, one_div]
    exact inv_anti₀ two_pos (by linarith)
  have hb := QD.Lib.BulkInterval.bulkEnlargement_le hB hC j hr2
  have h5 : Cbulk * (2 * J0 ^ (-2 : ℝ)) ≤ (2 - A0) / 4 := by
    rw [hr, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h6 : J0 * (2 - A0) ≤ J0 ^ 2 * (2 - A0) := mul_le_mul_of_nonneg_right h4 h2.le
    linarith
  have hx : ∀ x ∈ Set.Icc lo hi, |x| ≤ A0 := fun x hx =>
    abs_le_max_abs_abs hx.1 hx.2
  refine (QD.Lib.BulkInterval.abs_le_of_mem_intervalJ hlohi hx hE).trans ?_
  linarith

end QD.Lib.BulkStay
