module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lemma 13.10, Step 3: the expectation of the chain of stretches and the absorption of `b_*`

proof of Lemma 13.10 ("Until `h` reaches `n_obs` use the operator bound ..., adding this jump estimate if the
comparison ends at a correction. Thereafter integrate the upper drift of Step 1 ... `b_* ≤ CR⁸n_obs⁵ + CR^{1100}υ(log ℓ_in)b_* +
ℓ_in^{-700}(n_obs⁵ + b_*)`"). One parameter and one sample; the stretches `i₀ ≤ i ≤ k` (stretch `i` from the correction or
refinement time `a_i` to `a_{i+1}`). `e i`: the right side of `a_i` is reached; `e' i`: moreover the clauses hold at `a_i⁺`, so
the comparison runs into stretch `i` (`e (i + 1) → e' i`). `x i`: the value of `φ = b + C_f Q_f` at `a_i⁺`, `l i`: at `a_i⁻`,
`y i`: at the end of stretch `i` or its stop (so `l (i + 1) = y i`).

`chainSum e e' x y l i₀ k = 1_{e i₀} x_{i₀} + ∑_{i₀ ≤ i ≤ k} 1_{e' i}(y_i - x_i) + ∑_{i₀ < i ≤ k} 1_{e i} 2|x_i - l_i|`.

* `le_chainSum`: if `m` is the last stretch reached, the stopped value (`y_m` if `e' m`, else `x_m`: the value after a correction
  that ends the comparison) is at most `chainSum`; `chainSum_nonneg`.
* `integral_chainSum_le`: `E chainSum ≤ E[1_{e i₀} x_{i₀}] + ∑ D_i + ∑ 2J_i` from the stretch bounds
  `E[1_{e' i} y_i] ≤ E[1_{e' i} x_i] + D_i` (`stretch_expect_patch`) and the jump bounds `E[1_{e i}|x_i - l_i|] ≤ J_i`.
* `le_two_mul_of_absorb`: if every bound `B` of a bounded set of reals gives the bound `Y + κB`, `κ ≤ 1/2`, then `2Y` bounds it.
-/

@[expose] public section

open MeasureTheory Finset

namespace QD.M8Square

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The chain total of one sample (see the module docstring). -/
noncomputable def chainSum (e e' : ℕ → Prop) [DecidablePred e] [DecidablePred e'] (x y l : ℕ → ℝ) (i₀ k : ℕ) : ℝ :=
  ((if e i₀ then x i₀ else 0) + ∑ i ∈ Ico i₀ (k + 1), if e' i then y i - x i else 0) +
    ∑ i ∈ Ioc i₀ k, if e i then 2 * |x i - l i| else 0

/-- The chain sum up to `m` without the last drift term, along a sample reaching stretch `m`. -/
noncomputable def chainPart (x y l : ℕ → ℝ) (i₀ m : ℕ) : ℝ :=
  (x i₀ + ∑ i ∈ Ico i₀ m, (y i - x i)) + ∑ i ∈ Ioc i₀ m, 2 * |x i - l i|

lemma le_chainPart {x y l : ℕ → ℝ} {i₀ m : ℕ} (h0m : i₀ ≤ m) (hlink : ∀ i, i₀ ≤ i → i < m → l (i + 1) = y i) :
    x m ≤ chainPart x y l i₀ m := by
  induction m, h0m using Nat.le_induction with
  | base => simp only [chainPart, Ico_self, sum_empty, add_zero, Ioc_self, le_refl]
  | succ m hm ih =>
    have ih' := ih fun i h1 h2 => hlink i h1 (h2.trans (Nat.lt_succ_self m))
    have hl : l (m + 1) = y m := hlink m hm (Nat.lt_succ_self m)
    have e1 : chainPart x y l i₀ (m + 1) = chainPart x y l i₀ m + (y m - x m) + 2 * |x (m + 1) - l (m + 1)| := by
      simp only [chainPart, sum_Ico_succ_top hm, sum_Ioc_succ_top hm]
      ring
    rw [e1, hl]
    have := le_abs_self (x (m + 1) - y m)
    linarith [abs_nonneg (x (m + 1) - y m)]

/-- **The stopped value is at most the chain sum** (`m` the last stretch reached). -/
theorem le_chainSum {e e' : ℕ → Prop} [DecidablePred e] [DecidablePred e'] {x y l : ℕ → ℝ} {i₀ k m : ℕ} (h0m : i₀ ≤ m)
    (hmk : m ≤ k) (hreach : ∀ i, i₀ ≤ i → i ≤ m → e i) (hstop : ∀ i, m < i → i ≤ k → ¬ e i)
    (hrun : ∀ i, i₀ ≤ i → i < m → e' i) (hee : ∀ i, e' i → e i) (hlink : ∀ i, i₀ ≤ i → i < m → l (i + 1) = y i) :
    (if e' m then y m else x m) ≤ chainSum e e' x y l i₀ k := by
  have h1 : ∑ i ∈ Ico i₀ (k + 1), (if e' i then y i - x i else 0) =
      ∑ i ∈ Ico i₀ m, (y i - x i) + if e' m then y m - x m else 0 := by
    rw [← sum_Ico_consecutive _ (h0m.trans (Nat.le_succ m)) (Nat.succ_le_succ hmk), sum_Ico_succ_top h0m]
    have h0 : ∑ i ∈ Ico (m + 1) (k + 1), (if e' i then y i - x i else 0) = 0 :=
      sum_eq_zero fun i hi => by
        rw [mem_Ico] at hi
        simp only [show ¬ e' i from fun h => hstop i (by omega) (by omega) (hee i h), ↓reduceIte]
    rw [h0, add_zero]
    congr 1
    exact sum_congr rfl fun i hi => by
      rw [mem_Ico] at hi
      simp only [hrun i hi.1 hi.2, ↓reduceIte]
  have h2 : ∑ i ∈ Ioc i₀ k, (if e i then 2 * |x i - l i| else 0) = ∑ i ∈ Ioc i₀ m, 2 * |x i - l i| := by
    rw [← sum_Ioc_consecutive _ h0m hmk]
    have h0 : ∑ i ∈ Ioc m k, (if e i then 2 * |x i - l i| else 0) = 0 :=
      sum_eq_zero fun i hi => by
        rw [mem_Ioc] at hi
        simp only [hstop i hi.1 hi.2, ↓reduceIte]
    rw [h0, add_zero]
    exact sum_congr rfl fun i hi => by
      rw [mem_Ioc] at hi
      simp only [hreach i hi.1.le hi.2, ↓reduceIte]
  have hp := le_chainPart (x := x) (y := y) (l := l) h0m hlink
  simp only [chainPart] at hp
  rw [chainSum, h1, h2]
  simp only [hreach i₀ le_rfl h0m, ↓reduceIte]
  split_ifs <;> linarith

/-- The last stretch reached by a decreasing family of events. -/
lemma exists_last {e : ℕ → Prop} {i₀ k : ℕ} (hanti : ∀ i, e (i + 1) → e i) (h0 : e i₀) (hk : i₀ ≤ k) :
    ∃ m, i₀ ≤ m ∧ m ≤ k ∧ (∀ i, i₀ ≤ i → i ≤ m → e i) ∧ ∀ i, m < i → i ≤ k → ¬ e i := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨i₀, le_rfl, le_rfl, fun i h1 h2 => le_antisymm h2 h1 ▸ h0, fun i h1 h2 => absurd h2 (not_le.2 h1)⟩
  | succ k hk ih =>
    obtain ⟨m, h1, h2, h3, h4⟩ := ih
    by_cases hk1 : e (k + 1)
    · have hm : m = k := by
        by_contra hne
        exact h4 k (lt_of_le_of_ne h2 (Ne.symm (Ne.symm hne))) le_rfl (hanti k hk1)
      subst hm
      refine ⟨m + 1, h1.trans (Nat.le_succ m), le_rfl, fun i hi1 hi2 => ?_, fun i hi1 hi2 => absurd hi2 (not_le.2 hi1)⟩
      rcases Nat.lt_or_ge i (m + 1) with h | h
      · exact h3 i hi1 (Nat.le_of_lt_succ h)
      · exact le_antisymm hi2 h ▸ hk1
    · refine ⟨m, h1, h2.trans (Nat.le_succ k), h3, fun i hi1 hi2 => ?_⟩
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · exact h4 i hi1 (Nat.le_of_lt_succ h)
      · exact le_antisymm hi2 h ▸ hk1

/-- **The chain sum is nonnegative** when the events decrease and the stopped values are nonnegative. -/
theorem chainSum_nonneg {e e' : ℕ → Prop} [DecidablePred e] [DecidablePred e'] {x y l : ℕ → ℝ} {i₀ k : ℕ} (hk : i₀ ≤ k)
    (hanti : ∀ i, e (i + 1) → e' i) (hee : ∀ i, e' i → e i) (hlink : ∀ i, i₀ ≤ i → i < k → l (i + 1) = y i)
    (hv : ∀ m, i₀ ≤ m → m ≤ k → e m → 0 ≤ if e' m then y m else x m) :
    0 ≤ chainSum e e' x y l i₀ k := by
  by_cases h0 : e i₀
  · obtain ⟨m, h1, h2, h3, h4⟩ := exists_last (e := e) (fun i h => hee i (hanti i h)) h0 hk
    exact (hv m h1 h2 (h3 m h1 le_rfl)).trans (le_chainSum h1 h2 h3 h4
      (fun i hi1 hi2 => hanti i (h3 (i + 1) (hi1.trans (Nat.le_succ i)) hi2)) hee fun i hi1 hi2 => hlink i hi1 (by omega))
  · have hnot : ∀ i, i₀ ≤ i → ¬ e i := fun i hi => by
      induction i, hi using Nat.le_induction with
      | base => exact h0
      | succ i _ ih => exact fun h => ih (hee i (hanti i h))
    have h1 : ∑ i ∈ Ico i₀ (k + 1), (if e' i then y i - x i else 0) = 0 := sum_eq_zero fun i hi => by
      simp only [show ¬ e' i from fun h => hnot i (mem_Ico.1 hi).1 (hee i h), ↓reduceIte]
    have h2 : ∑ i ∈ Ioc i₀ k, (if e i then 2 * |x i - l i| else 0) = 0 := sum_eq_zero fun i hi => by
      simp only [hnot i (mem_Ioc.1 hi).1.le, ↓reduceIte]
    rw [chainSum, h1, h2]
    simp only [h0, ↓reduceIte, add_zero, le_refl]

/-- **The expected chain sum** (see the module docstring). -/
theorem integral_chainSum_le {E E' : ℕ → Set Ω} {x y l : ℕ → Ω → ℝ} {i₀ k : ℕ} {D J : ℕ → ℝ}
    (hx : ∀ i, Integrable ((E i).indicator (x i)) P) (hx' : ∀ i, Integrable ((E' i).indicator (x i)) P)
    (hy : ∀ i, Integrable ((E' i).indicator (y i)) P)
    (hl : ∀ i, Integrable ((E i).indicator fun ω => |x i ω - l i ω|) P)
    (hstr : ∀ i, i₀ ≤ i → i ≤ k → ∫ ω, (E' i).indicator (y i) ω ∂P ≤ ∫ ω, (E' i).indicator (x i) ω ∂P + D i)
    (hjump : ∀ i, i₀ < i → i ≤ k → ∫ ω, (E i).indicator (fun ω => |x i ω - l i ω|) ω ∂P ≤ J i) :
    ∫ ω, (open Classical in chainSum (fun i => ω ∈ E i) (fun i => ω ∈ E' i) (fun i => x i ω) (fun i => y i ω)
      (fun i => l i ω) i₀ k) ∂P ≤
      ∫ ω, (E i₀).indicator (x i₀) ω ∂P + ∑ i ∈ Ico i₀ (k + 1), D i + ∑ i ∈ Ioc i₀ k, 2 * J i := by
  classical
  have hT1 : ∀ i, Integrable ((E' i).indicator (y i) - (E' i).indicator (x i)) P := fun i => (hy i).sub (hx' i)
  have hT2 : ∀ i, Integrable ((2 : ℝ) • (E i).indicator fun ω => |x i ω - l i ω|) P := fun i => (hl i).smul (2 : ℝ)
  have e : (fun ω => chainSum (fun i => ω ∈ E i) (fun i => ω ∈ E' i) (fun i => x i ω) (fun i => y i ω)
      (fun i => l i ω) i₀ k) = fun ω => ((E i₀).indicator (x i₀) ω +
        ∑ i ∈ Ico i₀ (k + 1), ((E' i).indicator (y i) - (E' i).indicator (x i)) ω) +
        ∑ i ∈ Ioc i₀ k, ((2 : ℝ) • (E i).indicator fun ω => |x i ω - l i ω|) ω := by
    funext ω
    simp only [chainSum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Set.indicator_apply]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (sum_congr rfl fun i _ => ?_)) (sum_congr rfl fun i _ => ?_) <;>
      split_ifs <;> ring
  rw [e, integral_add, integral_add, integral_finsetSum, integral_finsetSum, add_assoc, add_assoc]
  rotate_left
  all_goals first | exact fun i _ => hT1 i | exact fun i _ => hT2 i | exact hx i₀ |
    exact integrable_finsetSum _ fun i _ => hT1 i | exact integrable_finsetSum _ fun i _ => hT2 i |
    exact (hx i₀).add (integrable_finsetSum _ fun i _ => hT1 i) | skip
  refine add_le_add le_rfl (add_le_add (sum_le_sum fun i hi => ?_) (sum_le_sum fun i hi => ?_))
  · rw [mem_Ico] at hi
    rw [integral_sub' (hy i) (hx' i)]
    linarith [hstr i hi.1 (Nat.le_of_lt_succ hi.2)]
  · rw [mem_Ioc] at hi
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    linarith [hjump i hi.1 hi.2]

/-- **The absorption of `b_*`**: a bounded set of reals all of whose upper bounds `B` give the bound `Y + κ B` with
`0 ≤ κ ≤ 1/2` and `0 ≤ Y` is bounded by `2Y`. -/
theorem le_two_mul_of_absorb {V : Set ℝ} (hV : BddAbove V) {Y κ : ℝ} (hY : 0 ≤ Y) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2)
    (habs : ∀ B, (∀ v ∈ V, v ≤ B) → ∀ v ∈ V, v ≤ Y + κ * B) : ∀ v ∈ V, v ≤ 2 * Y := by
  set B := sSup (insert 0 V) with hB
  have hbdd : BddAbove (insert 0 V) := hV.insert 0
  have hvB : ∀ v ∈ V, v ≤ B := fun v hv => le_csSup hbdd (Set.mem_insert_of_mem _ hv)
  have h0B : 0 ≤ B := le_csSup hbdd (Set.mem_insert _ _)
  have hBle : B ≤ Y + κ * B := csSup_le (Set.insert_nonempty _ _) fun v hv => by
    rcases hv with rfl | hv
    · positivity
    · exact habs B hvB v hv
  intro v hv
  have := hvB v hv
  nlinarith
