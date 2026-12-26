module

public import QD.Proofs.M8Tail.Step2
public import QD.Proofs.M8Tail.Step2Hyp

/-!
# Step 4 of Lemma 13.9, deterministic part: positivity gives the tail

"At a reached time the ball contains the ball at the preceding mesh point and `h` has increased. Positivity therefore gives
(13.22)."

* `mulVec_farInd`, `re_mulVec_farInd`: `(A f)_y = ∑_{x ∈ far(y₀, r)} A_{yx}` for the indicator `f = farInd y₀ r`, so its real
  part is the row mass over the far set.
* `realFar_subset`: the far set `{x : ρ < |x - y|_∞}` of the statement lies in the lattice far set of any radius `0 ≤ ρ' ≤ ρ`
  (the radius `⌊ρ'⌋₊` of the test at the preceding mesh point).
* `far_chain`: for `X ≥ 0`, the far row mass of `X` (at the reached time) is at most the far mass of `X̄` (Steps 2–3), plus the
  row-bound error `‖((Y - X̄)f)_y‖` ((13.24) at the mesh point, `Y = X_{s'}`), plus the oscillation `‖((X - Y)f)_y‖`.
  For the column sums apply it to the transposes (`isNonneg_transpose`, `orient`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)}

lemma mulVec_farInd (A : Matrix Λ Λ ℂ) (y₀ : Fin 3 → ℤ) (r : ℕ) (y : Λ) :
    (A *ᵥ farInd y₀ r) y = ∑ x ∈ (farSet y₀ r : Finset Λ), A y x := by
  rw [sum_farSet]
  simp only [Matrix.mulVec, dotProduct, farInd, mul_ite, mul_one, mul_zero]

lemma re_mulVec_farInd (A : Matrix Λ Λ ℂ) (y₀ : Fin 3 → ℤ) (r : ℕ) (y : Λ) :
    ((A *ᵥ farInd y₀ r) y).re = wMass A (fun _ => 1) y (farSet y₀ r) := by
  rw [mulVec_farInd, Complex.re_sum]
  simp only [wMass, mul_one]

lemma isNonneg_transpose {A : Matrix Λ Λ ℂ} (hA : IsNonneg A) : IsNonneg Aᵀ :=
  fun x y => hA y x

lemma isNonneg_orient {A : Matrix Λ Λ ℂ} (hA : IsNonneg A) (o : Bool) : IsNonneg (orient o A) := by
  unfold orient
  split_ifs
  · exact isNonneg_transpose hA
  · exact hA

/-- The far set of the statement, `{x : ρ < |x - y|_∞}`, lies in the lattice far set of radius `⌊ρ'⌋₊` for `0 ≤ ρ' ≤ ρ`. -/
lemma realFar_subset (y : Fin 3 → ℤ) {ρ ρ' : ℝ} (hρ' : 0 ≤ ρ') (hρ : ρ' ≤ ρ) :
    (Finset.univ.filter fun x : Λ => ρ < (supDist x.1 y : ℝ)) ⊆ farSet y ⌊ρ'⌋₊ := by
  intro x hx
  rw [Finset.mem_filter] at hx
  rw [mem_farSet]
  have h : (⌊ρ'⌋₊ : ℝ) < supDist x.1 y := (Nat.floor_le hρ').trans_lt (hρ.trans_lt hx.2)
  exact_mod_cast h

/-- **The chain of Step 4** at one row: for `X ≥ 0`, `0 ≤ ρ' ≤ ρ`, `f` the indicator of the complement of the lattice ball of
radius `⌊ρ'⌋₊` about `y`, the far row mass of `X` over `{ρ < |x - y|_∞}` is at most the far mass of `X̄` plus
`‖((Y - X̄)f)_y‖` plus `‖((X - Y)f)_y‖`. -/
lemma far_chain {X Y Xb : Matrix Λ Λ ℂ} (hX : IsNonneg X) (y : Λ) {ρ ρ' : ℝ} (hρ' : 0 ≤ ρ') (hρ : ρ' ≤ ρ) :
    ∑ x ∈ Finset.univ.filter (fun x : Λ => ρ < (supDist x.1 y.1 : ℝ)), (X y x).re ≤
      wMass Xb (fun _ => 1) y (farSet y.1 ⌊ρ'⌋₊) + ‖((Y - Xb) *ᵥ farInd y.1 ⌊ρ'⌋₊) y‖ +
        ‖((X - Y) *ᵥ farInd y.1 ⌊ρ'⌋₊) y‖ := by
  have h1 : ∑ x ∈ Finset.univ.filter (fun x : Λ => ρ < (supDist x.1 y.1 : ℝ)), (X y x).re ≤
      wMass X (fun _ => 1) y (farSet y.1 ⌊ρ'⌋₊) := by
    have h := wMass_mono hX (w := fun _ => 1) (fun _ => zero_le_one) y (realFar_subset (Λ := Λ) y.1 hρ' hρ)
    simpa only [wMass, mul_one] using h
  have e : X = Xb + (Y - Xb) + (X - Y) := by abel
  have h2 : wMass X (fun _ => 1) y (farSet y.1 ⌊ρ'⌋₊) = wMass Xb (fun _ => 1) y (farSet y.1 ⌊ρ'⌋₊) +
      (((Y - Xb) *ᵥ farInd y.1 ⌊ρ'⌋₊) y).re + (((X - Y) *ᵥ farInd y.1 ⌊ρ'⌋₊) y).re := by
    rw [re_mulVec_farInd, re_mulVec_farInd]
    conv_lhs => rw [e]
    rw [wMass_add, wMass_add]
  rw [h2] at h1
  linarith [Complex.re_le_norm (((Y - Xb) *ᵥ farInd y.1 ⌊ρ'⌋₊) y),
    Complex.re_le_norm (((X - Y) *ᵥ farInd y.1 ⌊ρ'⌋₊) y)]

end QD.M8Tail
