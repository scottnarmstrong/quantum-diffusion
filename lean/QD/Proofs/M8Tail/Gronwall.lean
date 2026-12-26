module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Grönwall's inequality in integral form (proof of Lemma 13.9)

Step 1 of Lemma 13.9: "Apply Gronwall's inequality to the integral form of (13.23) in the maximum norm after division by
`Im g_{s₀}`, including the jumps in the inhomogeneous term. The factor is at most `(h̃(s')/h̃(s₁))⁴`."

The integral form `f(t) ≤ m + ∫_{t₀}^t a f` with a continuous rate `a ≥ 0`, `f` integrable and bounded above, gives
`f(t) ≤ m exp(∫_{t₀}^t a)`. The jumps make `f` only integrable, not continuous, so the proof iterates the inequality:
`f ≤ m∑_{k<n}A^k/k! + B A^n/n!` with `A(t) = ∫_{t₀}^t a`, and `A^n/n! → 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped Nat

namespace QD.M8Tail

variable {a f : ℝ → ℝ} {t₀ t₁ m B : ℝ}

lemma hasDerivAt_primitive (ha : Continuous a) (t₀ s : ℝ) :
    HasDerivAt (fun t => ∫ r in t₀..t, a r) (a s) s :=
  (ha.integral_hasStrictDerivAt t₀ s).hasDerivAt

lemma continuous_primitive (ha : Continuous a) (t₀ : ℝ) : Continuous fun t => ∫ r in t₀..t, a r :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_primitive ha t₀ s).continuousAt

/-- `∫_{t₀}^t a A^k/k! = A(t)^{k+1}/(k+1)!` for the primitive `A` of `a` from `t₀`. -/
lemma integral_mul_pow_primitive (ha : Continuous a) (t₀ t : ℝ) (k : ℕ) :
    ∫ s in t₀..t, a s * ((∫ r in t₀..s, a r) ^ k / k !) = (∫ r in t₀..t, a r) ^ (k + 1) / (k + 1)! := by
  have hd : ∀ s, HasDerivAt (fun s => (∫ r in t₀..s, a r) ^ (k + 1) / ((k + 1)! : ℝ))
      (a s * ((∫ r in t₀..s, a r) ^ k / k !)) s := by
    intro s
    have h := HasDerivAt.div_const (HasDerivAt.fun_pow (hasDerivAt_primitive ha t₀ s) (k + 1)) ((k + 1)! : ℝ)
    convert h using 1
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    field_simp
  have hc : Continuous fun s => a s * ((∫ r in t₀..s, a r) ^ k / k !) :=
    ha.mul (((continuous_primitive ha t₀).pow k).div_const _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
  simp

/-- The iterated bound `f ≤ m∑_{k<n}A^k/k! + B A^n/n!`. -/
lemma gronwall_iterate (ha : Continuous a) (ha0 : ∀ s, 0 ≤ a s) (hf : IntervalIntegrable f volume t₀ t₁)
    (hB : ∀ s ∈ Set.Icc t₀ t₁, f s ≤ B) (hle : ∀ t ∈ Set.Icc t₀ t₁, f t ≤ m + ∫ s in t₀..t, a s * f s) (n : ℕ) :
    ∀ t ∈ Set.Icc t₀ t₁, f t ≤ m * ∑ k ∈ range n, (∫ r in t₀..t, a r) ^ k / k ! +
      B * ((∫ r in t₀..t, a r) ^ n / n !) := by
  set A : ℝ → ℝ := fun t => ∫ r in t₀..t, a r with hA
  have hAc : Continuous A := continuous_primitive ha t₀
  induction n with
  | zero =>
    intro t ht
    simpa using hB t ht
  | succ n ih =>
    intro t ht
    have hfi : IntervalIntegrable f volume t₀ t :=
      hf.mono_set (by
        rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le (ht.1.trans ht.2)]
        exact Set.Icc_subset_Icc le_rfl ht.2)
    have hg : Continuous fun s => m * ∑ k ∈ range n, A s ^ k / k ! + B * (A s ^ n / n !) := by
      fun_prop
    have hmono : ∫ s in t₀..t, a s * f s ≤
        ∫ s in t₀..t, a s * (m * ∑ k ∈ range n, A s ^ k / k ! + B * (A s ^ n / n !)) :=
      intervalIntegral.integral_mono_on ht.1 (hfi.continuousOn_mul ha.continuousOn)
        ((ha.mul hg).intervalIntegrable _ _) fun s hs =>
          mul_le_mul_of_nonneg_left (ih s ⟨hs.1, hs.2.trans ht.2⟩) (ha0 s)
    have hk : ∀ k, IntervalIntegrable (fun s => a s * (A s ^ k / k !)) volume t₀ t := fun k =>
      (ha.mul ((hAc.pow k).div_const _)).intervalIntegrable _ _
    have e : (fun s => a s * (m * ∑ k ∈ range n, A s ^ k / k ! + B * (A s ^ n / n !))) =
        fun s => m * ∑ k ∈ range n, a s * (A s ^ k / k !) + B * (a s * (A s ^ n / n !)) := by
      funext s
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by ring
      · ring
    have heval : ∫ s in t₀..t, a s * (m * ∑ k ∈ range n, A s ^ k / k ! + B * (A s ^ n / n !)) =
        m * ∑ k ∈ range n, A t ^ (k + 1) / (k + 1)! + B * (A t ^ (n + 1) / (n + 1)!) := by
      have hsum : IntervalIntegrable (fun s => ∑ k ∈ range n, a s * (A s ^ k / k !)) volume t₀ t :=
        (by fun_prop : Continuous fun s => ∑ k ∈ range n, a s * (A s ^ k / k !)).intervalIntegrable _ _
      rw [e, intervalIntegral.integral_add (hsum.const_mul m) ((hk n).const_mul B), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum fun k _ => hk k]
      simp only [hA, integral_mul_pow_primitive ha]
    have h1 := hle t ht
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [heval] at hmono
    linarith

/-- **Grönwall's inequality in integral form.** -/
theorem gronwall (ha : Continuous a) (ha0 : ∀ s, 0 ≤ a s) (hf : IntervalIntegrable f volume t₀ t₁)
    (hB : ∀ s ∈ Set.Icc t₀ t₁, f s ≤ B) (hm : 0 ≤ m)
    (hle : ∀ t ∈ Set.Icc t₀ t₁, f t ≤ m + ∫ s in t₀..t, a s * f s) :
    ∀ t ∈ Set.Icc t₀ t₁, f t ≤ m * Real.exp (∫ s in t₀..t, a s) := by
  intro t ht
  have hA0 : 0 ≤ ∫ r in t₀..t, a r := intervalIntegral.integral_nonneg ht.1 fun s _ => ha0 s
  have hlim : Tendsto (fun n : ℕ => m * Real.exp (∫ r in t₀..t, a r) + B * ((∫ r in t₀..t, a r) ^ n / n !)) atTop
      (𝓝 (m * Real.exp (∫ r in t₀..t, a r) + B * 0)) :=
    tendsto_const_nhds.add ((FloorSemiring.tendsto_pow_div_factorial_atTop _).const_mul B)
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto' hlim fun n => (gronwall_iterate ha ha0 hf hB hle n t ht).trans ?_
  gcongr
  exact Real.sum_le_exp_of_nonneg hA0 n

end QD.M8Tail
