module

public import QD.Proofs.M8Square.ChainPrefix

/-!
# Lemma 13.10, item (7) of "Left": the absorption of `b_*` over the grid

Source: ("Let `b_* = sup_{j,s} E'[b + C_f Q_f]` ... `b_* ≤ CR⁸n_obs⁵ + CR^{1100}υ(log ℓ_in)b_* +
ℓ_in^{-700}(n_obs⁵ + b_*)`. The coefficient of `b_*` on the right tends to zero."). Abstract form, all parameters `j ≤ j_f` and
stretches `k < K` at once. `Vset` is the set of the values `E[w_{j,k}(u); E'_k]` inside the stretches (`w` = the value at `u`
before the stop, `≤ z` = the stopped value). Every bound `B ≥ 0` of `Vset` gives the stretch bounds (`D + Bβ`), the jump bounds
(`ε(n₅ + B)`, `prevVal`: the value at `a_i⁻` is `y_{i-1}`) and the start bound (`X₀ + ε(n₅ + B)`, at `a_{i₀(j)}`, the start of
the chain of `j`); before `i₀(j)` the values are at most `K₀` (the operator bound). Then (`absorb_grid`) every element of
`Vset` is at most `2 max(K₀, X₀ + D_tot + (2K + 1)εn₅)` when `κ = β_tot + (2K + 1)ε ≤ 1/2` (`integral_prefix_le` on the
events cut after `k`, and `le_two_mul_of_absorb`).
-/

@[expose] public section

open MeasureTheory Finset
open scoped NNReal

namespace QD.M8Square

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The value at the left side of the grid point `a_i`: `y_{i-1}` (and `x_0` at `i = 0`, never read). -/
def prevVal (x y : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => x 0
  | i + 1 => y i

lemma integrable_cut {F : ℕ → Set Ω} {f : ℕ → Ω → ℝ} {k : ℕ} (h : ∀ i ≤ k, Integrable ((F i).indicator (f i)) P)
    (i : ℕ) : Integrable ((if i ≤ k then F i else ∅).indicator (f i)) P := by
  split_ifs with hi
  · exact h i hi
  · rw [Set.indicator_empty]
    exact integrable_zero _ _ _

/-- One element of `Vset` from a bound `B ≥ 0` of it (the chain up to stretch `k`, `integral_prefix_le`). -/
lemma absorb_one {E E' : ℕ → Set Ω} {x y : ℕ → Ω → ℝ} {z : Ω → ℝ} {i₀ k K : ℕ} {D β : ℕ → ℝ} {X0 Dtot βtot ε n5 B : ℝ}
    (hk : i₀ ≤ k) (hkK : k < K) (hE'E : ∀ i, E' i ⊆ E i) (hnext : ∀ i, E (i + 1) ⊆ E' i)
    (hx0 : ∀ i ω, ω ∈ E i → 0 ≤ x i ω) (hy0 : ∀ i ω, ω ∈ E' i → 0 ≤ y i ω)
    (hx : ∀ i ≤ k, Integrable ((E i).indicator (x i)) P) (hx' : ∀ i ≤ k, Integrable ((E' i).indicator (x i)) P)
    (hy : ∀ i ≤ k, Integrable ((E' i).indicator (y i)) P) (hz : Integrable ((E' k).indicator z) P)
    (hl : ∀ i ≤ k, Integrable ((E i).indicator fun ω => |x i ω - prevVal x y i ω|) P)
    (hD : ∀ i, 0 ≤ D i) (hβ : ∀ i, 0 ≤ β i) (hε : 0 ≤ ε) (hn5 : 0 ≤ n5) (hB : 0 ≤ B)
    (hDs : ∑ i ∈ range K, D i ≤ Dtot) (hβs : ∑ i ∈ range K, β i ≤ βtot)
    (hstr : ∀ i, i₀ ≤ i → i < k → ∫ ω, (E' i).indicator (y i) ω ∂P ≤ ∫ ω, (E' i).indicator (x i) ω ∂P + (D i + B * β i))
    (hzk : ∫ ω, (E' k).indicator z ω ∂P ≤ ∫ ω, (E' k).indicator (x k) ω ∂P + (D k + B * β k))
    (hjump : ∀ i, i₀ < i → i ≤ k → ∫ ω, (E i).indicator (fun ω => |x i ω - prevVal x y i ω|) ω ∂P ≤ ε * (n5 + B))
    (hinit : ∫ ω, (E i₀).indicator (x i₀) ω ∂P ≤ X0 + ε * (n5 + B)) :
    ∫ ω, (E' k).indicator z ω ∂P ≤ (X0 + Dtot + (2 * K + 1) * ε * n5) + (βtot + (2 * K + 1) * ε) * B := by
  classical
  set Ec : ℕ → Set Ω := fun i => if i ≤ k then E i else ∅ with hEc
  set Ec' : ℕ → Set Ω := fun i => if i ≤ k then E' i else ∅ with hEc'
  have hEk : ∀ i ≤ k, Ec i = E i := fun i hi => by simp only [hEc, hi, ↓reduceIte]
  have hEk' : ∀ i ≤ k, Ec' i = E' i := fun i hi => by simp only [hEc', hi, ↓reduceIte]
  have hle := integral_prefix_le (P := P) (E := Ec) (E' := Ec') (x := x) (y := y) (l := prevVal x y) (i₀ := i₀) (k := k)
    (D := fun i => D i + B * β i) (J := fun _ => ε * (n5 + B)) (z := z) (D' := D k + B * β k) hk
    (fun i => by
      simp only [hEc, hEc']
      split_ifs
      · exact hE'E i
      · exact le_rfl)
    (fun i => by
      simp only [hEc, hEc']
      split_ifs with h1 h2
      · exact hnext i
      · omega
      · exact Set.empty_subset _
      · exact Set.empty_subset _)
    (fun i ω => rfl)
    (fun i ω hω => by
      simp only [hEc] at hω
      split_ifs at hω
      · exact hx0 i ω hω
      · exact absurd hω (Set.notMem_empty ω))
    (fun i ω hω => by
      simp only [hEc'] at hω
      split_ifs at hω
      · exact hy0 i ω hω
      · exact absurd hω (Set.notMem_empty ω))
    (integrable_cut hx) (integrable_cut hx') (integrable_cut hy) (by rw [hEk' k le_rfl]; exact hz)
    (integrable_cut (f := fun i ω => |x i ω - prevVal x y i ω|) hl)
    (fun i h1 h2 => by rw [hEk' i h2.le]; exact hstr i h1 h2) (by rw [hEk' k le_rfl]; exact hzk)
    (fun i h1 h2 => by rw [hEk i h2]; exact hjump i h1 h2)
  rw [hEk' k le_rfl, hEk i₀ hk] at hle
  -- the three sums
  have hsum : ∑ i ∈ Ico i₀ k, (D i + B * β i) + (D k + B * β k) ≤ Dtot + B * βtot := by
    have e : ∑ i ∈ Ico i₀ k, (D i + B * β i) + (D k + B * β k) = ∑ i ∈ Ico i₀ (k + 1), (D i + B * β i) :=
      (sum_Ico_succ_top hk _).symm
    have hsub : Ico i₀ (k + 1) ⊆ range K := fun i hi => mem_range.2 (by have := (mem_Ico.1 hi).2; omega)
    have h1 : ∑ i ∈ Ico i₀ (k + 1), (D i + B * β i) ≤ ∑ i ∈ range K, (D i + B * β i) :=
      sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => add_nonneg (hD i) (mul_nonneg hB (hβ i))
    rw [e]
    refine h1.trans ?_
    rw [sum_add_distrib, ← mul_sum]
    exact add_le_add hDs (mul_le_mul_of_nonneg_left hβs hB)
  have hcard : ((Ioc i₀ k).card : ℝ) ≤ K := by
    rw [Nat.card_Ioc]
    exact_mod_cast (by omega : k - i₀ ≤ K)
  have hJs : ∑ i ∈ Ioc i₀ k, 2 * (ε * (n5 + B)) ≤ K * (2 * (ε * (n5 + B))) := by
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have : ε * (n5 + B) * 1 = ε * n5 + ε * B := by ring
  nlinarith [hle, hsum, hJs, hinit]

/-- **The absorption of `b_*`** (see the module docstring). -/
theorem absorb_grid {K jf : ℕ} {E E' : ℕ → Set Ω} {x y : ℕ → ℕ → Ω → ℝ} {i₀ : ℕ → ℕ} {a : ℕ → ℝ≥0}
    {w z : ℕ → ℕ → ℝ≥0 → Ω → ℝ} {D β : ℕ → ℕ → ℝ} {K₀ X0 Dtot βtot ε n5 : ℝ}
    (hE'E : ∀ i, E' i ⊆ E i) (hnext : ∀ i, E (i + 1) ⊆ E' i)
    (hx0 : ∀ j i ω, ω ∈ E i → 0 ≤ x j i ω) (hy0 : ∀ j i ω, ω ∈ E' i → 0 ≤ y j i ω)
    (hx : ∀ j i, i < K → Integrable ((E i).indicator (x j i)) P)
    (hx' : ∀ j i, i < K → Integrable ((E' i).indicator (x j i)) P)
    (hy : ∀ j i, i < K → Integrable ((E' i).indicator (y j i)) P)
    (hz : ∀ j k u, k < K → Integrable ((E' k).indicator (z j k u)) P)
    (hw : ∀ j k u, k < K → Integrable ((E' k).indicator (w j k u)) P)
    (hwz : ∀ j k u ω, ω ∈ E' k → w j k u ω ≤ z j k u ω)
    (hl : ∀ j i, i < K → Integrable ((E i).indicator fun ω => |x j i ω - prevVal (x j) (y j) i ω|) P)
    (hD : ∀ j i, 0 ≤ D j i) (hβ : ∀ j i, 0 ≤ β j i) (hε : 0 ≤ ε) (hn5 : 0 ≤ n5) (hK₀ : 0 ≤ K₀) (hβt : 0 ≤ βtot)
    (hDs : ∀ j ≤ jf, ∑ i ∈ range K, D j i ≤ Dtot) (hβs : ∀ j ≤ jf, ∑ i ∈ range K, β j i ≤ βtot)
    (hκ : βtot + (2 * K + 1) * ε ≤ 1 / 2)
    (hbdd : BddAbove {v | ∃ j ≤ jf, ∃ k < K, ∃ u ∈ Set.Icc (a k) (a (k + 1)), v = ∫ ω, (E' k).indicator (w j k u) ω ∂P})
    (hpre : ∀ j ≤ jf, ∀ k < K, k < i₀ j → ∀ u ∈ Set.Icc (a k) (a (k + 1)), ∫ ω, (E' k).indicator (w j k u) ω ∂P ≤ K₀)
    (hB : ∀ B, 0 ≤ B → (∀ j ≤ jf, ∀ k < K, ∀ u ∈ Set.Icc (a k) (a (k + 1)),
        ∫ ω, (E' k).indicator (w j k u) ω ∂P ≤ B) → ∀ j ≤ jf,
      (∀ i, i₀ j ≤ i → i < K →
        ∫ ω, (E' i).indicator (y j i) ω ∂P ≤ ∫ ω, (E' i).indicator (x j i) ω ∂P + (D j i + B * β j i)) ∧
      (∀ k, i₀ j ≤ k → k < K → ∀ u ∈ Set.Icc (a k) (a (k + 1)),
        ∫ ω, (E' k).indicator (z j k u) ω ∂P ≤ ∫ ω, (E' k).indicator (x j k) ω ∂P + (D j k + B * β j k)) ∧
      (∀ i, i₀ j < i → i < K →
        ∫ ω, (E i).indicator (fun ω => |x j i ω - prevVal (x j) (y j) i ω|) ω ∂P ≤ ε * (n5 + B)) ∧
      (i₀ j < K → ∫ ω, (E (i₀ j)).indicator (x j (i₀ j)) ω ∂P ≤ X0 + ε * (n5 + B))) :
    ∀ j ≤ jf, ∀ k < K, ∀ u ∈ Set.Icc (a k) (a (k + 1)),
      ∫ ω, (E' k).indicator (w j k u) ω ∂P ≤ 2 * max K₀ (X0 + Dtot + (2 * K + 1) * ε * n5) := by
  set V := {v | ∃ j ≤ jf, ∃ k < K, ∃ u ∈ Set.Icc (a k) (a (k + 1)), v = ∫ ω, (E' k).indicator (w j k u) ω ∂P}
  set Y := max K₀ (X0 + Dtot + (2 * K + 1) * ε * n5)
  set κ := βtot + (2 * K + 1) * ε
  have hκ0 : 0 ≤ κ := by positivity
  have hY : 0 ≤ Y := hK₀.trans (le_max_left _ _)
  have key : ∀ B, 0 ≤ B → (∀ v ∈ V, v ≤ B) → ∀ v ∈ V, v ≤ Y + κ * B := by
    rintro B hB0 hVB v ⟨j, hj, k, hk, u, hu, rfl⟩
    have hB' : ∀ j ≤ jf, ∀ k < K, ∀ u ∈ Set.Icc (a k) (a (k + 1)), ∫ ω, (E' k).indicator (w j k u) ω ∂P ≤ B :=
      fun j hj k hk u hu => hVB _ ⟨j, hj, k, hk, u, hu, rfl⟩
    rcases lt_or_ge k (i₀ j) with hki | hki
    · exact (hpre j hj k hk hki u hu).trans ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))
    obtain ⟨hstr, hzk, hjump, hinit⟩ := hB B hB0 hB' j hj
    have hwle : ∫ ω, (E' k).indicator (w j k u) ω ∂P ≤ ∫ ω, (E' k).indicator (z j k u) ω ∂P := by
      refine integral_mono (hw j k u hk) (hz j k u hk) fun ω => ?_
      by_cases hω : ω ∈ E' k
      · simp only [Set.indicator_of_mem hω]
        exact hwz j k u ω hω
      · simp only [Set.indicator_of_notMem hω, le_refl]
    have h := absorb_one (P := P) (E := E) (E' := E') (x := x j) (y := y j) (z := z j k u) (D := D j) (β := β j)
      (X0 := X0) (B := B) hki hk hE'E hnext (hx0 j) (hy0 j) (fun i hi => hx j i (by omega))
      (fun i hi => hx' j i (by omega)) (fun i hi => hy j i (by omega)) (hz j k u hk) (fun i hi => hl j i (by omega))
      (hD j) (hβ j) hε hn5 hB0 (hDs j hj) (hβs j hj) (fun i h1 h2 => hstr i h1 (by omega)) (hzk k hki hk u hu)
      (fun i h1 h2 => hjump i h1 (by omega)) (hinit (by omega))
    exact hwle.trans (h.trans (add_le_add_left (le_max_right _ _) _))
  have habs : ∀ B, (∀ v ∈ V, v ≤ B) → ∀ v ∈ V, v ≤ Y + κ * B := by
    intro B hVB v hv
    rcases le_or_gt 0 B with hB0 | hB0
    · exact key B hB0 hVB v hv
    · have h1 := hVB v hv
      nlinarith
  intro j hj k hk u hu
  exact le_two_mul_of_absorb hbdd hY hκ0 hκ habs _ ⟨j, hj, k, hk, u, hu, rfl⟩

end QD.M8Square
