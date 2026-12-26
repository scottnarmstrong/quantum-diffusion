module

public import QD.Defs.M2.Displacement
public import QD.Defs.M3.Data
public import QD.Lib.Split
public import Mathlib.Algebra.Order.Sub.Prod
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.Complex.Exponential

/-!
# The product rule for displacements and the lower bound for the denominators
-/

public section

open scoped Matrix

namespace QD.M3Drift

lemma multiIndexAbs_mono {j k : Fin 3 → ℕ} (h : j ≤ k) : multiIndexAbs j ≤ multiIndexAbs k :=
  Finset.sum_le_sum fun i _ => h i

/-- The splits with a vanishing third part are among all splits. -/
lemma sum_splitCoeff_two_le {γ : ℕ → ℝ} {Cq : ℝ} {qmax : ℕ} (hγ : IsDenominatorSeq γ) (h : QD.M3.SplitSumBound γ Cq qmax)
    {k : Fin 3 → ℕ} (hk : multiIndexAbs k ≤ qmax) :
    ∑ j ∈ Finset.Iic k, splitCoeff γ j (k - j) 0 ≤ Cq := by
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (h k hk)
  have h0 : (0 : Fin 3 → ℕ) = k - j - (k - j) := (tsub_self _).symm
  rw [h0]
  exact Finset.single_le_sum (f := fun j₂ => splitCoeff γ j j₂ (k - j - j₂))
    (fun _ _ => Lib.splitCoeff_nonneg hγ.1 _ _ _) (Finset.mem_Iic.2 le_rfl)

/-- The denominators are bounded below: `γ_n⁻¹ ≤ C_q^n / n!` through the order `q_max`. -/
lemma inv_denom_le {γ : ℕ → ℝ} {Cq h : ℝ} {qmax : ℕ} (hγ : IsDenominatorSeq γ) (hC : 0 ≤ Cq) (hh : 1 ≤ h)
    (h1 : 1 ≤ qmax → h ≤ γ 1) (hs : QD.M3.SplitSumBound γ Cq qmax) {n : ℕ} (hn : n ≤ qmax) :
    (γ n)⁻¹ ≤ Real.exp Cq := by
  have key : ∀ n, n ≤ qmax → (γ n)⁻¹ ≤ Cq ^ n / n.factorial := by
    intro n
    induction n with
    | zero => intro _; simp [hγ.2]
    | succ n ih =>
      intro hn
      have hγ1 : 1 ≤ γ 1 := hh.trans (h1 (by omega))
      set k : Fin 3 → ℕ := Pi.single 0 (n + 1) with hk
      set e : Fin 3 → ℕ := Pi.single 0 1 with he
      have habs : ∀ m, multiIndexAbs (Pi.single 0 m) = m := fun m => by
        simp [multiIndexAbs]
      have hek : e ≤ k := by
        intro i
        rcases eq_or_ne i 0 with rfl | hi
        · simp [he, hk]
        · simp [he, hk, hi]
      have hsub : k - e = Pi.single 0 n := by
        funext i
        rcases eq_or_ne i 0 with rfl | hi
        · simp [he, hk]
        · simp [he, hk, hi]
      have hch : Lib.multiChoose k e = n + 1 := by
        simp [Lib.multiChoose, Fin.prod_univ_three, he, hk]
      have hsplit : splitCoeff γ e (k - e) 0 = (n + 1 : ℝ) * (γ 1 * γ n / γ (n + 1)) := by
        have h0 : (0 : Fin 3 → ℕ) = k - e - (k - e) := (tsub_self _).symm
        rw [h0, Lib.splitCoeff_eq hek le_rfl, ← h0, hsub, hch]
        have hc : Lib.multiChoose (Pi.single 0 n) (Pi.single 0 n) = 1 := by
          simp [Lib.multiChoose]
        have h00 : multiIndexAbs (0 : Fin 3 → ℕ) = 0 := by simp [multiIndexAbs]
        rw [hc, h00, habs n, hγ.2, he, hk, habs, habs]
        push_cast
        ring
      have hle : splitCoeff γ e (k - e) 0 ≤ Cq := by
        refine le_trans ?_ (sum_splitCoeff_two_le hγ hs (k := k) (by rw [hk, habs]; exact hn))
        exact Finset.single_le_sum (f := fun j => splitCoeff γ j (k - j) 0)
          (fun _ _ => Lib.splitCoeff_nonneg hγ.1 _ _ _) (Finset.mem_Iic.2 hek)
      rw [hsplit] at hle
      have hn1 := hγ.1 (n + 1)
      have hnn := hγ.1 n
      have h2 : (n + 1 : ℝ) * γ n ≤ Cq * γ (n + 1) := by
        rw [mul_div_assoc', div_le_iff₀ hn1] at hle
        refine le_trans ?_ hle
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hnn.le hγ1) (by positivity)
      have h3 : (γ (n + 1))⁻¹ ≤ Cq / (n + 1) * (γ n)⁻¹ := by
        rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, inv_eq_one_div, div_le_div_iff₀ hn1 (by positivity)]
        linarith
      refine h3.trans ((mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans_eq ?_)
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
  refine (key n hn).trans ?_
  exact Real.pow_div_factorial_le_exp _ hC n

end QD.M3Drift
