module

public import QD.Proofs.M8Distances.SegGroups
public import QD.Proofs.M8Distances.Step3LocGeom

/-!
# Lemma 13.8, Step 3, Step 3: the groups of the localized `C°` tail from the insertion boxes

`loc_groups`: the insertion boxes `B` (sides between `c₁h̃` and `C₁h̃`) enlarged by `d = ⌈C₁h̃ + D⌉` (`insertion_groups`)
give boxes `U k ∋ o k` of sides `≤ n₁ = C₁h̃ + 2d` and overlap `≤ m`, each `U (assign r)` containing the `D`-ball around the
site of `r` (`mem_of_near_root`), with `C₁h̃ ≤ n₁ ≤ Y` and `m ≤ (Y/(c₁h̃))³`, `Y = 4C₁h̃ + 2D + 3`.
-/

@[expose] public section

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)}

/-- **The groups from the insertion boxes.** See the module docstring. -/
lemma loc_groups {c₁ C₁ hT D : ℝ} (hc : 0 < c₁ * hT) (hC₁ : 0 ≤ C₁ * hT) (hD : 0 ≤ D) {N : ℕ}
    {B : Fin N → Finset (Fin 3 → ℤ)} {assign : Root Λ → Fin N} {xQ : Fin N → Fin 3 → ℤ}
    (hB : M8.IsInsertionBoxes Λ c₁ C₁ hT B assign xQ) :
    ∃ (o : Fin N → Λ) (U : Fin N → Finset (Fin 3 → ℤ)) (n₁ : ℝ) (m : ℕ),
      (∀ k, (o k).1 ∈ U k) ∧ (∀ k, IsBoxWithSidesAtMost n₁ (U k)) ∧ HasOverlapAtMost m U ∧
      (∀ (r : Root Λ) (x : Λ), (supDist x.1 (Root.site r).1 : ℝ) ≤ D → x.1 ∈ U (assign r)) ∧
      C₁ * hT ≤ n₁ ∧ n₁ ≤ 4 * (C₁ * hT) + 2 * D + 3 ∧
      (m : ℝ) ≤ ((4 * (C₁ * hT) + 2 * D + 3) / (c₁ * hT)) ^ 3 := by
  set d := ⌈C₁ * hT + D⌉₊ with hd
  obtain ⟨o, U, ho, hbox, hm, hlay, hU⟩ := insertion_groups hc hB d
  have hd1 : C₁ * hT + D ≤ d := Nat.le_ceil _
  have hd2 : (d : ℝ) < C₁ * hT + D + 1 := Nat.ceil_lt_add_one (by linarith)
  have hY : 2 * (C₁ * hT + d) + 1 ≤ 4 * (C₁ * hT) + 2 * D + 3 := by linarith
  refine ⟨o, U, C₁ * hT + 2 * d, _, ho, hbox, hm,
    fun r x hx => mem_of_near_root (site_mem_layerEnlarge hB) hlay hU hd1 r x hx,
    le_add_of_nonneg_right (by positivity), by linarith, ?_⟩
  have h0 : 0 ≤ (2 * (C₁ * hT + d) + 1) ^ 3 / (c₁ * hT) ^ 3 := by positivity
  refine (Nat.floor_le h0).trans ?_
  rw [div_pow]
  gcongr

end QD.M8Distances
