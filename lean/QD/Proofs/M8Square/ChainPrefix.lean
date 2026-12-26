module

public import QD.Proofs.M8Square.Chain

/-!
# Lemma 13.10, Step 3: the chain up to a stretch, stopped inside it (the values entering `b_*`)

proof of Lemma 13.10. The upper expectations `E[φ_k(u); E'_k]` inside stretch `k` (the elements of the set `V`
absorbed by `le_two_mul_of_absorb`) are bounded by the chain of the stretches before `k`, with the last drift term replaced by
the one up to `u` (`integral_prefix_le`): replace `y_k` by the value `z` inside the stretch and use `le_chainSum` on `E'_k`
(where every earlier stretch ran to its end) and `chainSum_nonneg` off it. `chainSum_eq` writes the chain sum through
indicators (for its integrability).
-/

@[expose] public section

open MeasureTheory Finset

namespace QD.M8Square

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The chain sum through indicators. -/
lemma chainSum_eq (E E' : ℕ → Set Ω) (x y l : ℕ → Ω → ℝ) (i₀ k : ℕ) :
    (fun ω => open Classical in chainSum (fun i => ω ∈ E i) (fun i => ω ∈ E' i) (fun i => x i ω) (fun i => y i ω)
      (fun i => l i ω) i₀ k) = fun ω => ((E i₀).indicator (x i₀) ω +
        ∑ i ∈ Ico i₀ (k + 1), ((E' i).indicator (y i) - (E' i).indicator (x i)) ω) +
        ∑ i ∈ Ioc i₀ k, ((2 : ℝ) • (E i).indicator fun ω => |x i ω - l i ω|) ω := by
  classical
  funext ω
  simp only [chainSum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Set.indicator_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (sum_congr rfl fun i _ => ?_)) (sum_congr rfl fun i _ => ?_) <;>
    split_ifs <;> ring

lemma integrable_chainSum {E E' : ℕ → Set Ω} {x y l : ℕ → Ω → ℝ} {i₀ k : ℕ}
    (hx : ∀ i, Integrable ((E i).indicator (x i)) P) (hx' : ∀ i, Integrable ((E' i).indicator (x i)) P)
    (hy : ∀ i, Integrable ((E' i).indicator (y i)) P)
    (hl : ∀ i, Integrable ((E i).indicator fun ω => |x i ω - l i ω|) P) :
    Integrable (fun ω => open Classical in chainSum (fun i => ω ∈ E i) (fun i => ω ∈ E' i) (fun i => x i ω)
      (fun i => y i ω) (fun i => l i ω) i₀ k) P := by
  rw [chainSum_eq]
  exact ((hx i₀).add (integrable_finsetSum _ fun i _ => (hy i).sub (hx' i))).add
    (integrable_finsetSum _ fun i _ => (hl i).smul (2 : ℝ))

/-- **The chain up to stretch `k`, stopped inside it** (see the module docstring). -/
theorem integral_prefix_le {E E' : ℕ → Set Ω} {x y l : ℕ → Ω → ℝ} {i₀ k : ℕ} {D J : ℕ → ℝ} {z : Ω → ℝ} {D' : ℝ}
    (hk : i₀ ≤ k) (hE'E : ∀ i, E' i ⊆ E i) (hnext : ∀ i, E (i + 1) ⊆ E' i)
    (hlink : ∀ i ω, l (i + 1) ω = y i ω) (hx0 : ∀ i ω, ω ∈ E i → 0 ≤ x i ω) (hy0 : ∀ i ω, ω ∈ E' i → 0 ≤ y i ω)
    (hx : ∀ i, Integrable ((E i).indicator (x i)) P) (hx' : ∀ i, Integrable ((E' i).indicator (x i)) P)
    (hy : ∀ i, Integrable ((E' i).indicator (y i)) P) (hz : Integrable ((E' k).indicator z) P)
    (hl : ∀ i, Integrable ((E i).indicator fun ω => |x i ω - l i ω|) P)
    (hstr : ∀ i, i₀ ≤ i → i < k → ∫ ω, (E' i).indicator (y i) ω ∂P ≤ ∫ ω, (E' i).indicator (x i) ω ∂P + D i)
    (hzk : ∫ ω, (E' k).indicator z ω ∂P ≤ ∫ ω, (E' k).indicator (x k) ω ∂P + D')
    (hjump : ∀ i, i₀ < i → i ≤ k → ∫ ω, (E i).indicator (fun ω => |x i ω - l i ω|) ω ∂P ≤ J i) :
    ∫ ω, (E' k).indicator z ω ∂P ≤
      ∫ ω, (E i₀).indicator (x i₀) ω ∂P + (∑ i ∈ Ico i₀ k, D i + D') + ∑ i ∈ Ioc i₀ k, 2 * J i := by
  classical
  set y' : ℕ → Ω → ℝ := Function.update y k z with hy'
  have hy'k : y' k = z := Function.update_self _ _ _
  have hy'i : ∀ i, i ≠ k → y' i = y i := fun i hi => Function.update_of_ne hi _ _
  set D'' : ℕ → ℝ := Function.update D k D' with hD''
  have hyI : ∀ i, Integrable ((E' i).indicator (y' i)) P := fun i => by
    by_cases hi : i = k
    · subst hi; rw [hy'k]; exact hz
    · rw [hy'i i hi]; exact hy i
  -- pathwise: the stopped value is at most the chain sum
  have hpt : ∀ ω, (E' k).indicator z ω ≤ chainSum (fun i => ω ∈ E i) (fun i => ω ∈ E' i) (fun i => x i ω)
      (fun i => y' i ω) (fun i => l i ω) i₀ k := fun ω => by
    have hreach : ω ∈ E' k → ∀ i, i ≤ k → ω ∈ E i := fun hω i hi => by
      have key : ∀ n i, i + n = k → ω ∈ E i := fun n => by
        induction n with
        | zero => exact fun i hi => (add_zero i ▸ hi) ▸ hE'E _ hω
        | succ n ih => exact fun i hi => hE'E i (hnext i (ih (i + 1) (by omega)))
      exact key (k - i) i (by omega)
    by_cases hω : ω ∈ E' k
    · rw [Set.indicator_of_mem hω]
      have h := le_chainSum (e := fun i => ω ∈ E i) (e' := fun i => ω ∈ E' i) (x := fun i => x i ω)
        (y := fun i => y' i ω) (l := fun i => l i ω) hk le_rfl (fun i _ hi => hreach hω i hi)
        (fun i h1 h2 => absurd h2 (not_le.2 h1)) (fun i _ hi => hnext i (hreach hω (i + 1) hi)) (fun i h => hE'E i h)
        (fun i _ hi => by simp only [hlink, hy'i i (Nat.ne_of_lt hi)])
      simp only [hω, ↓reduceIte, hy'k] at h
      exact h
    · rw [Set.indicator_of_notMem hω]
      refine chainSum_nonneg hk (fun i h => hnext i h) (fun i h => hE'E i h)
        (fun i _ hi => by simp only [hlink, hy'i i (Nat.ne_of_lt hi)]) fun m _ hm hem => ?_
      by_cases he' : ω ∈ E' m
      · simp only [he', ↓reduceIte]
        by_cases hmk : m = k
        · subst hmk; exact absurd he' hω
        · rw [hy'i m hmk]; exact hy0 m ω he'
      · simp only [he', ↓reduceIte]
        exact hx0 m ω hem
  have hint := integrable_chainSum (P := P) (i₀ := i₀) (k := k) hx hx' hyI hl
  have hmono : ∫ ω, (E' k).indicator z ω ∂P ≤ ∫ ω, chainSum (fun i => ω ∈ E i) (fun i => ω ∈ E' i)
      (fun i => x i ω) (fun i => y' i ω) (fun i => l i ω) i₀ k ∂P :=
    integral_mono hz hint hpt
  have hchain := integral_chainSum_le (P := P) (E := E) (E' := E') (x := x) (y := y') (l := l) (i₀ := i₀) (k := k)
    (D := D'') (J := J) hx hx' hyI hl (fun i h1 h2 => ?_) hjump
  · have hsum : ∑ i ∈ Ico i₀ (k + 1), D'' i = ∑ i ∈ Ico i₀ k, D i + D' := by
      rw [sum_Ico_succ_top hk]
      congr 1
      · exact sum_congr rfl fun i hi => Function.update_of_ne (Nat.ne_of_lt (mem_Ico.1 hi).2) _ _
      · exact Function.update_self _ _ _
    rw [hsum] at hchain
    exact hmono.trans hchain
  · rcases h2.lt_or_eq with h2 | h2
    · rw [hy'i i (Nat.ne_of_lt h2), hD'', Function.update_of_ne (Nat.ne_of_lt h2)]
      exact hstr i h1 h2
    · subst h2
      rw [hy'k, hD'', Function.update_self]
      exact hzk

end QD.M8Square
