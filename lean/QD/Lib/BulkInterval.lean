module

public import QD.Defs.Setting.Lengths

/-!
# Library: the bulk intervals `I_j` lie near `I_sym` (§3.1)
-/

@[expose] public section

namespace QD.Lib.BulkInterval

variable {M : ℕ}

/-- `J_j = exp(M^{0.9} B^j)`. -/
lemma lengthJ_eq_exp (M : ℕ) (B : ℝ) (j : ℕ) : lengthJ M B j = Real.exp ((M : ℝ) ^ Numbers.lengthExp * B ^ j) := by
  induction j with
  | zero => simp [lengthJ]
  | succ j ih => rw [lengthJ, ih, ← Real.exp_mul, pow_succ, mul_assoc]

/-- `J₀ ≤ J_j` for `B ≥ 1`. -/
lemma lengthJ_zero_le {B : ℝ} (hB : 1 ≤ B) (j : ℕ) : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ≤ lengthJ M B j := by
  rw [lengthJ_eq_exp]
  exact Real.exp_le_exp.2 (le_mul_of_one_le_right (Real.rpow_nonneg (Nat.cast_nonneg M) _) (one_le_pow₀ hB))

/-- `J_{j+1+i}^{-2} ≤ (J₀^{-2})^{i+1}` for `B ≥ 2`. -/
lemma lengthJ_rpow_le {B : ℝ} (hB : 2 ≤ B) (j i : ℕ) :
    lengthJ M B (j + 1 + i) ^ (-2 : ℝ) ≤ (Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ)) ^ (i + 1) := by
  have hpow : ((i + 1 : ℕ) : ℝ) ≤ B ^ (j + 1 + i) := by
    have h1 : ((i + 1 : ℕ) : ℝ) ≤ 2 ^ (i + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
    exact h1.trans ((pow_le_pow_left₀ zero_le_two hB _).trans (pow_le_pow_right₀ (by linarith) (by omega)))
  rw [lengthJ_eq_exp, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (Nat.cast_nonneg M) Numbers.lengthExp)
  nlinarith

/-- The enlargement of the bulk interval at level `j` is at most `2 C_bulk J₀^{-2}`. -/
lemma bulkEnlargement_le {B Cbulk : ℝ} (hB : 2 ≤ B) (hC : 0 ≤ Cbulk) (j : ℕ)
    (h : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) ≤ 1 / 2) :
    bulkEnlargement M B Cbulk j ≤ Cbulk * (2 * Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ)) := by
  set r : ℝ := Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (Real.exp_pos _).le _
  have hr1 : r < 1 := by linarith
  have hg : Summable (fun i : ℕ => r ^ (i + 1)) := by
    simpa only [pow_succ'] using (summable_geometric_of_lt_one hr0 hr1).mul_left r
  have hle : ∀ i : ℕ, lengthJ M B (j + 1 + i) ^ (-2 : ℝ) ≤ r ^ (i + 1) := fun i => lengthJ_rpow_le hB j i
  have hf : Summable (fun i : ℕ => lengthJ M B (j + 1 + i) ^ (-2 : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg ?_ _) hle hg
    rw [lengthJ_eq_exp]
    exact (Real.exp_pos _).le
  refine mul_le_mul_of_nonneg_left ((hf.tsum_le_tsum hle hg).trans ?_) hC
  simp only [pow_succ']
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, mul_comm 2 r]
  refine mul_le_mul_of_nonneg_left ?_ hr0
  rw [inv_le_comm₀ (by linarith) two_pos]
  linarith

/-- The energies of `I_j` satisfy `|E| ≤ 1 + A/2 + enlargement`, `A` a bound for `I`. -/
lemma abs_le_of_mem_intervalJ {a b A E B Cbulk : ℝ} {j : ℕ} (hab : a ≤ b) (hA : ∀ x ∈ Set.Icc a b, |x| ≤ A)
    (hE : E ∈ intervalJ (Set.Icc a b) M B Cbulk j) : |E| ≤ 1 + A / 2 + bulkEnlargement M B Cbulk j := by
  have hsup : sSup ((fun x : ℝ => |x|) '' Set.Icc a b) ≤ A :=
    csSup_le ((Set.nonempty_Icc.2 hab).image _) (Set.forall_mem_image.2 hA)
  have h1 : bBulk (Set.Icc a b) ≤ 1 + A / 2 := by
    unfold bBulk
    linarith
  obtain ⟨h2, h3⟩ := hE
  exact abs_le.2 ⟨by linarith, by linarith⟩

end QD.Lib.BulkInterval
