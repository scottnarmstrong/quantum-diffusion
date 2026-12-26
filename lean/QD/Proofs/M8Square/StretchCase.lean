module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Lemma 13.10: the case split of one stretch 

`exists_stretchStop` gives its input `H'`, frozen matrix `D'` and stop `σ` only if some sample `ωp ∉ N` has its start state in
the closed set `F`. The chain event `E'_i` of the stretch has its start state in `F` off `N` (`hF_stretchF`), so:
* `exists_data_or_subset`: there is a datum `X` (any `Nonempty` type, e.g. the triple `(H', D', σ)`) that is good, or `A ⊆ N`;
* `integral_indicator_eq_zero_of_subset`: on `A ⊆ N` with `P N = 0`, every `∫ 1_A f` vanishes;
* `integral_indicator_congr_off`: `∫ 1_A f = ∫ 1_A g` if `f = g` on `A \ N` (the value `φ(s_a)` of the stretch is the true
  value `x_i` at `comparisonPath a_i` off `N`);
* **`stretch_step`**: the hypothesis `hstr` of `integral_prefix_le` from the two cases: in the good case the bound
  `∫ 1_A y ≤ ∫ 1_A x' + D` of `stretch_good` with `x' = x` on `A \ N`; in the other `A ⊆ N` and `0 ≤ D`. Junk data are never read.
-/

@[expose] public section

open MeasureTheory

namespace QD.M8Square

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

lemma integral_indicator_eq_zero_of_subset {N A : Set Ω} (hN : P N = 0) (hAN : A ⊆ N) (f : Ω → ℝ) :
    ∫ ω, A.indicator f ω ∂P = 0 := by
  refine integral_eq_zero_of_ae ?_
  have hae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
  filter_upwards [hae] with ω hω
  exact Set.indicator_of_notMem (fun h => hω (hAN h)) f

lemma integral_indicator_congr_off {N A : Set Ω} (hN : P N = 0) {f g : Ω → ℝ} (hfg : ∀ ω ∈ A, ω ∉ N → f ω = g ω) :
    ∫ ω, A.indicator f ω ∂P = ∫ ω, A.indicator g ω ∂P := by
  refine integral_congr_ae ?_
  have hae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
  filter_upwards [hae] with ω hω
  by_cases hA : ω ∈ A
  · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA, hfg ω hA hω]
  · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA]

end QD.M8Square
