module

public import QD.Proofs.M8Tail.Step1Row

/-!
# The tests of (13.24) used by Steps 2–4 (proof of Lemma 13.9)

This file holds the data of the tests to which Step 4
applies it:
* `stepStart`: the paper's `s₁`, `h(s₁) = max(h(s₀), h(s')ℓ_in^{-4·10^{-8}})` with `h = (1 - s + η)^{-1/2}`, i.e.
  `s₁ = max(s₀, 1 + η - (1 - s' + η)ℓ_in^{8·10^{-8}})`; `stepStart_spec` is the last hypothesis of `RowBound`,
  `stepStart_ge`/`stepStart_le` place it in `[s₀, s']` (`s₁ = s'` is the paper's trivial case, left out of `RowBound`);
* `farInd y₀ r`: the indicator of the complement of the lattice ball `{|x - y₀|_∞ ≤ r}`; `norm_farInd_le` is the hypothesis
  `‖f‖_∞ ≤ 1` of `RowBound`;
* `orient`: the matrix (`false`) or its transpose (`true`), the `op` of `RowBound`.
-/

@[expose] public section

open scoped Matrix

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The starting time `s₁` of Step 1 (proof of Lemma 13.9):
`h(s₁) = max(h(s₀), h(s')ℓ_in^{-4·10^{-8}})`. -/
noncomputable def stepStart (ℓin η s' : ℝ) : ℝ :=
  max (M8.startTime ℓin) (1 + η - (1 - s' + η) * ℓin ^ (8 * (10 : ℝ) ^ (-8 : ℤ)))

lemma stepStart_ge (ℓin η s' : ℝ) : M8.startTime ℓin ≤ stepStart ℓin η s' :=
  le_max_left _ _

/-- The last hypothesis of `RowBound` for the paper's `s₁`: `1 - s₁ + η ≤ ℓ_in^{8·10^{-8}}(1 - s' + η)`. -/
lemma stepStart_spec (ℓin η s' : ℝ) :
    1 - stepStart ℓin η s' + η ≤ ℓin ^ (8 * (10 : ℝ) ^ (-8 : ℤ)) * (1 - s' + η) := by
  have h := le_max_right (M8.startTime ℓin) (1 + η - (1 - s' + η) * ℓin ^ (8 * (10 : ℝ) ^ (-8 : ℤ)))
  unfold stepStart
  linarith

/-- `s₁ ≤ s'` when `s₀ ≤ s'`, `1 - s' + η ≥ 0` and `ℓ_in ≥ 1`. -/
lemma stepStart_le {ℓin η s' : ℝ} (hℓ : 1 ≤ ℓin) (hs' : M8.startTime ℓin ≤ s') (hτ : 0 ≤ 1 - s' + η) :
    stepStart ℓin η s' ≤ s' := by
  have hL : 1 ≤ ℓin ^ (8 * (10 : ℝ) ^ (-8 : ℤ)) := Real.one_le_rpow hℓ (by positivity)
  have h := mul_le_mul_of_nonneg_left hL hτ
  refine max_le hs' ?_
  linarith

/-- The indicator `f` of the complement of the lattice ball `{x : |x - y₀|_∞ ≤ r}`. -/
def farInd (y₀ : Fin 3 → ℤ) (r : ℕ) : Λ → ℂ :=
  fun x => if r < supDist x.1 y₀ then 1 else 0

lemma norm_farInd_le (y₀ : Fin 3 → ℤ) (r : ℕ) (x : Λ) : ‖farInd y₀ r x‖ ≤ 1 := by
  unfold farInd
  split_ifs <;> simp

/-- `X` (`false`) or its transpose (`true`); the `op` of `RowBound`. -/
def orient (o : Bool) (A : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  if o = true then Aᵀ else A

lemma orient_sub (o : Bool) (A B : Matrix Λ Λ ℂ) : orient o (A - B) = orient o A - orient o B := by
  unfold orient
  split_ifs
  · exact Matrix.transpose_sub A B
  · rfl

end QD.M8Tail
