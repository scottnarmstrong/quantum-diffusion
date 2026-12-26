module

public import QD.Defs.M8.Insertion
public import QD.Defs.M8.Setup
public import QD.Lib.HeightLength

/-!
# Lemma 13.8: counting the insertion boxes, `h̃ ≥ ℓ_in` after `s₀` (proof of Lemma 13.6, proof of Lemma 13.8)

* `card_insertionBoxes_le`: the boxes of `M8.IsInsertionBoxes` are nonempty, lie in `Λ` and are disjoint, so there are at most
  `|Λ|` of them (the factor `N` of the far sums `ε₂ = N|Λ|²𝖶^{-p}`).
* `le_heightLength_of_startTime`: `h̃ = (1 - t)^{-1/2} ≥ ℓ_in` for `s₀ = 1 - ℓ_in^{-2} ≤ t < 1`.
-/

@[expose] public section

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)}

/-- **At most `|Λ|` insertion boxes.** -/
lemma card_insertionBoxes_le {c₁ C₁ hT : ℝ} {N : ℕ} {B : Fin N → Finset (Fin 3 → ℤ)} {assign : Root Λ → Fin N}
    {xQ : Fin N → Fin 3 → ℤ} (hB : M8.IsInsertionBoxes Λ c₁ C₁ hT B assign xQ) : N ≤ Λ.card := by
  obtain ⟨hsub, huniq, hbox, -, -⟩ := hB
  have hne : ∀ i, (B i).Nonempty := fun i => by
    obtain ⟨lo, hi, hle, he, -⟩ := hbox i
    exact ⟨lo, by rw [he, box, Finset.mem_Icc]; exact ⟨le_rfl, hle⟩⟩
  choose f hf using hne
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin N)) := fun i _ j _ hij => by
    obtain ⟨k, -, hk⟩ := huniq (f i) (hsub i (hf i))
    exact (hk i (hf i)).trans (hk j (by rw [hij]; exact hf j)).symm
  have h := Finset.card_le_card_of_injOn f (fun i _ => hsub i (hf i)) hinj
  simpa using h

/-- **`h̃ ≥ ℓ_in` after `s₀`.** -/
lemma le_heightLength_of_startTime {L t : ℝ} (hL : 0 < L) (ht : M8.startTime L ≤ t) (ht1 : t < 1) :
    L ≤ heightLength (1 - t) 0 := by
  have hτ : 0 < 1 - t := by linarith
  have hτL : 1 - t ≤ L ^ (-2 : ℝ) := by unfold M8.startTime at ht; linarith
  have h1 : (L ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ (1 - t) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hτ hτL (by norm_num)
  have h2 : (L ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) = L := by
    rw [← Real.rpow_mul hL.le]
    norm_num
  rw [heightLength, add_zero]
  linarith

end QD.M8Distances
