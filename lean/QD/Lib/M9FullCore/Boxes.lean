module

public import QD.Lib.M9FullCore.Grid
public import QD.Lib.ExcessLipschitz
public import QD.Defs.Setting.Inputs

/-!
# Lemma 14.20: boxes split into small boxes, and means on subcubes

"Divide each product box in (G2) exactly into products of intervals with lengths in
`[ℓ_J, 2ℓ_J]` … Adding the corresponding powers of the empirical norms with weights equal to the volume fractions". A mean
norm on a box is at most the largest of those on the parts of a partition; a mean norm on a box inside a subcube is the same
computed on the subcube.
-/

@[expose] public section

namespace QD.Lib.M9FullCore

open QD.Lib.LevelGrid

/-! ### Splitting a box -/

/-- A box with sides at least `ℓ` is split into boxes with sides in `[ℓ, 2ℓ]`. -/
lemma exists_small_boxes {lo hi : Fin 3 → ℤ} {ℓ : ℕ} (hℓ : 0 < ℓ) (hside : ∀ i, (ℓ : ℤ) ≤ boxSide lo hi i) :
    ∃ Pt : Finpartition (box lo hi), ∀ Q ∈ Pt.parts, ∃ lo' hi' : Fin 3 → ℤ, lo' ≤ hi' ∧ Q = box lo' hi' ∧
      ∀ i, (ℓ : ℤ) ≤ boxSide lo' hi' i ∧ boxSide lo' hi' i ≤ 2 * ℓ := by
  have hn : ∀ i, ℓ ≤ (boxSide lo hi i).toNat := fun i => by have := hside i; omega
  have heq : ∀ i, Finset.Icc (lo i - 1 + 1) (lo i - 1 + ((boxSide lo hi i).toNat : ℤ)) = Finset.Icc (lo i) (hi i) :=
    fun i => by
      have := hside i
      rw [boxSide] at this
      congr 1
      · ring
      · rw [boxSide]; omega
  set P : (i : Fin 3) → Finpartition (Finset.Icc (lo i) (hi i)) := fun i =>
    (sidePartition (lo i - 1) (boxSide lo hi i).toNat ℓ hℓ (hn i)).copy (heq i)
  obtain ⟨Pt, hparts, -⟩ := exists_prod_partition lo hi P
  refine ⟨Pt, fun Q hQ => ?_⟩
  rw [hparts] at hQ
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hQ
  have hI' : ∀ i, ∃ t, I i = QD.Lib.LevelGrid.block (lo i - 1) (boxSide lo hi i).toNat ℓ t := fun i => by
    have h := Fintype.mem_piFinset.1 hI i
    obtain ⟨t, -, ht⟩ := Finset.mem_image.1 h
    exact ⟨t, ht.symm⟩
  choose t ht using hI'
  have hcard : ∀ i, ℓ ≤ (I i).card ∧ (I i).card + 1 ≤ 2 * ℓ := fun i => by
    rw [ht i]
    exact card_block hℓ
  have hIcc : ∀ i, ∃ u v : ℤ, I i = Finset.Icc u v := fun i => ⟨_, _, ht i⟩
  choose u v huv using hIcc
  have hc : ∀ i, ((I i).card : ℤ) = v i + 1 - u i := fun i => by
    have h1 := (hcard i).1
    rw [huv i, Int.card_Icc] at h1 ⊢
    omega
  refine ⟨u, v, fun i => ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · have h1 := (hcard i).1
    have := hc i
    change (u i : ℤ) ≤ v i
    omega
  · rw [box]
    ext y
    simp only [Fintype.mem_piFinset, Finset.mem_Icc]
    constructor
    · intro hy
      exact ⟨fun i => (Finset.mem_Icc.1 ((huv i) ▸ hy i)).1, fun i => (Finset.mem_Icc.1 ((huv i) ▸ hy i)).2⟩
    · intro hy i
      rw [huv i]
      exact Finset.mem_Icc.2 ⟨hy.1 i, hy.2 i⟩
  · have h1 := (hcard i).1
    have := hc i
    rw [boxSide]
    omega
  · have h1 := (hcard i).2
    have := hc i
    rw [boxSide]
    omega

/-! ### Mean norms over the parts of a partition -/

variable {Λ : Finset (Fin 3 → ℤ)}

lemma sum_filter_eq_sum_parts {Q : Finset (Fin 3 → ℤ)} (Pt : Finpartition Q) (f : Λ → ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), f x =
      ∑ Q' ∈ Pt.parts, ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q'), f x := by
  have hbi : Finset.univ.filter (fun x : Λ => x.1 ∈ Q) =
      Pt.parts.biUnion fun Q' => Finset.univ.filter (fun x : Λ => x.1 ∈ Q') := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hx
      exact ⟨Pt.part x.1, Pt.part_mem.2 hx, Pt.mem_part hx⟩
    · rintro ⟨Q', hQ', hx⟩
      exact Pt.le hQ' hx
  rw [hbi, Finset.sum_biUnion]
  intro Q₁ h₁ Q₂ h₂ hne
  refine Finset.disjoint_left.2 fun x hx₁ hx₂ => ?_
  have := Pt.disjoint h₁ h₂ hne
  exact Finset.disjoint_left.1 this (Finset.mem_filter.1 hx₁).2 (Finset.mem_filter.1 hx₂).2

/-- A mean over a box is at most the bound of the means over the parts of a partition. -/
lemma boxMean_le_of_parts {Q : Finset (Fin 3 → ℤ)} (Pt : Finpartition Q) (f : Λ → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ Q' ∈ Pt.parts, boxMean Q' f ≤ a) : boxMean Q f ≤ a := by
  have hpart : ∀ Q' ∈ Pt.parts, ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q'), f x ≤ a * Q'.card := by
    intro Q' hQ'
    have hc : (0 : ℝ) < Q'.card := by exact_mod_cast (Pt.nonempty_of_mem_parts hQ').card_pos
    have h1 := h Q' hQ'
    rw [boxMean, div_le_iff₀ hc] at h1
    exact h1
  have htot : ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), f x ≤ a * Q.card := by
    rw [sum_filter_eq_sum_parts Pt, ← Pt.sum_card_parts, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum hpart
  rw [boxMean]
  rcases Nat.eq_zero_or_pos Q.card with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]
    exact ha
  · exact (div_le_iff₀ (by exact_mod_cast h0)).2 htot

lemma rmsDeviation_le_of_parts {Q : Finset (Fin 3 → ℤ)} (Pt : Finpartition Q) (g : Λ → ℂ) (m : ℂ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ Q' ∈ Pt.parts, rmsDeviation Q' g m ≤ a) : rmsDeviation Q g m ≤ a := by
  rw [rmsDeviation, Real.sqrt_le_left ha]
  refine boxMean_le_of_parts Pt _ (sq_nonneg a) fun Q' hQ' => ?_
  have h1 := h Q' hQ'
  rw [rmsDeviation, Real.sqrt_le_left ha] at h1
  exact h1

lemma excessNorm_le_of_parts {Q : Finset (Fin 3 → ℤ)} (Pt : Finpartition Q) (C : ℝ) (f : Λ → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ Q' ∈ Pt.parts, excessNorm Q' C f ≤ a) : excessNorm Q C f ≤ a := by
  have hp : (0 : ℝ) < Numbers.excessExp := by norm_num [Numbers.excessExp]
  have key : ∀ R : Finset (Fin 3 → ℤ), excessNorm R C f ≤ a ↔
      boxMean R (fun x => max (f x - C) 0 ^ Numbers.excessExp) ≤ a ^ (Numbers.excessExp : ℝ) := by
    intro R
    have h0 : 0 ≤ boxMean R (fun x => max (f x - C) 0 ^ Numbers.excessExp) := by
      rw [boxMean]
      exact div_nonneg (Finset.sum_nonneg fun x _ => pow_nonneg (le_max_right _ _) _) (Nat.cast_nonneg _)
    rw [excessNorm, ← Real.rpow_le_rpow_iff (Real.rpow_nonneg h0 _) ha hp, ← Real.rpow_mul h0,
      one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [key]
  exact boxMean_le_of_parts Pt _ (Real.rpow_nonneg ha _) fun Q' hQ' => (key Q').1 (h Q' hQ')

/-! ### Means on a subcube -/

/-- Sums over the sites of `Q ⊆ Λ₂ ⊆ Λ` computed on `Λ` or on `Λ₂`. -/
lemma sum_filter_restrict {Λ₂ : Finset (Fin 3 → ℤ)} (h : Λ₂ ⊆ Λ) {Q : Finset (Fin 3 → ℤ)} (hQ : Q ⊆ Λ₂)
    (f : Λ → ℝ) (f₂ : Λ₂ → ℝ) (hf : ∀ x : Λ₂, x.1 ∈ Q → f₂ x = f ⟨x.1, h x.2⟩) :
    ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), f x = ∑ x ∈ Finset.univ.filter (fun x : Λ₂ => x.1 ∈ Q), f₂ x := by
  symm
  refine Finset.sum_bij (fun y _ => ⟨y.1, h y.2⟩) ?_ ?_ ?_ ?_
  · intro y hy
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2⟩
  · intro y₁ _ y₂ _ e
    exact Subtype.ext (congrArg Subtype.val e :)
  · intro x hx
    exact ⟨⟨x.1, hQ (Finset.mem_filter.1 hx).2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩, rfl⟩
  · intro y hy
    exact hf y (Finset.mem_filter.1 hy).2

lemma boxMean_restrict {Λ₂ : Finset (Fin 3 → ℤ)} (h : Λ₂ ⊆ Λ) {Q : Finset (Fin 3 → ℤ)} (hQ : Q ⊆ Λ₂)
    (f : Λ → ℝ) (f₂ : Λ₂ → ℝ) (hf : ∀ x : Λ₂, x.1 ∈ Q → f₂ x = f ⟨x.1, h x.2⟩) : boxMean Q f = boxMean Q f₂ := by
  rw [boxMean, boxMean, sum_filter_restrict h hQ f f₂ hf]

lemma rmsDeviation_restrict {Λ₂ : Finset (Fin 3 → ℤ)} (h : Λ₂ ⊆ Λ) {Q : Finset (Fin 3 → ℤ)} (hQ : Q ⊆ Λ₂)
    (g : Λ → ℂ) (g₂ : Λ₂ → ℂ) (m : ℂ) (hg : ∀ x : Λ₂, x.1 ∈ Q → g₂ x = g ⟨x.1, h x.2⟩) :
    rmsDeviation Q g m = rmsDeviation Q g₂ m := by
  rw [rmsDeviation, rmsDeviation, boxMean_restrict h hQ _ (fun x => ‖g₂ x - m‖ ^ 2) fun x hx => by rw [hg x hx]]

lemma excessNorm_restrict {Λ₂ : Finset (Fin 3 → ℤ)} (h : Λ₂ ⊆ Λ) {Q : Finset (Fin 3 → ℤ)} (hQ : Q ⊆ Λ₂) (C : ℝ)
    (f : Λ → ℝ) (f₂ : Λ₂ → ℝ) (hf : ∀ x : Λ₂, x.1 ∈ Q → f₂ x = f ⟨x.1, h x.2⟩) :
    excessNorm Q C f = excessNorm Q C f₂ := by
  rw [excessNorm, excessNorm, boxMean_restrict h hQ _ (fun x => max (f₂ x - C) 0 ^ Numbers.excessExp) fun x hx => by
    rw [hf x hx]]

end QD.Lib.M9FullCore
