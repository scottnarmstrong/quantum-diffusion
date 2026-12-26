module

public import QD.Proofs.M8Transport.Geom

/-!
# Lemma 13.13, step 3: many parallel sequences of good pairs ending in `Λ'₀`

proof of Lemma 13.13, for an abstract quantile `u` on the cell indices: a subcube with its share of the good cells is
translated to the corner; few starting cells meet a failing pair; `m_cells` of the others are chosen far apart; (13.36) at
each step bounds the total decrease.
-/

public section

namespace QD.M8Transport

/-- The starting cells of `S` whose path of `L` steps towards `o` meets a failing pair are at most `L |F|`. -/
lemma card_bad_paths {o : Fin 3 → ℕ} {S F : Finset (Fin 3 → ℕ)} (hS : ∀ m ∈ S, ∀ i, o i ≤ m i)
    (Bad : (Fin 3 → ℕ) → (Fin 3 → ℕ) → Prop) [DecidableRel Bad] (L : ℕ)
    (hF : ∀ m ∈ S, ∀ s < L, Bad (m - shift o s) (m - shift o (s + 1)) → m - shift o s ∈ F) :
    (S.filter fun m => ∃ s ∈ Finset.range L, Bad (m - shift o s) (m - shift o (s + 1))).card ≤ L * F.card := by
  have h1 : (S.filter fun m => ∃ s ∈ Finset.range L, Bad (m - shift o s) (m - shift o (s + 1))) ⊆
      (Finset.range L).biUnion fun s => S.filter fun m => Bad (m - shift o s) (m - shift o (s + 1)) := by
    intro m hm
    obtain ⟨hm1, s, hs, h⟩ := Finset.mem_filter.1 hm
    exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨hm1, h⟩⟩
  refine (Finset.card_le_card h1).trans ?_
  refine (Finset.card_biUnion_le_card_mul _ _ F.card fun s hs => ?_).trans_eq (by rw [Finset.card_range])
  refine Finset.card_le_card_of_injOn (fun m => m - shift o s) (fun m hm => ?_) fun a ha b hb h => ?_
  · obtain ⟨hm1, h⟩ := Finset.mem_filter.1 hm
    exact hF m hm1 s (Finset.mem_range.1 hs) h
  · funext i
    have h1 := congrFun h i
    have h2 := hS a (Finset.mem_filter.1 ha).1 i
    have h3 := hS b (Finset.mem_filter.1 hb).1 i
    have h4 := shift_le o s i
    simp only [Pi.sub_apply] at h1
    omega

/-- The decrease of the quantiles along the paths is bounded by the sum of the drops, so one path loses at most the mean. -/
lemma exists_path_drop {mc L : ℕ} (hmc : 0 < mc) (v : Fin mc → ℕ → ℝ) {Δ : ℝ}
    (hΔ : ∀ s < L, ∑ j, max 0 (v j s - v j (s + 1)) ≤ Δ) : ∃ j, v j 0 - v j L ≤ L * Δ / mc := by
  have h1 : ∑ j, (v j 0 - v j L) ≤ L * Δ := by
    calc ∑ j, (v j 0 - v j L) = ∑ j, ∑ s ∈ Finset.range L, (v j s - v j (s + 1)) :=
          Finset.sum_congr rfl fun j _ => (Finset.sum_range_sub' (v j) L).symm
      _ ≤ ∑ j, ∑ s ∈ Finset.range L, max 0 (v j s - v j (s + 1)) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun s _ => le_max_right _ _
      _ = ∑ s ∈ Finset.range L, ∑ j, max 0 (v j s - v j (s + 1)) := Finset.sum_comm
      _ ≤ ∑ _s ∈ Finset.range L, Δ := Finset.sum_le_sum fun s hs => hΔ s (Finset.mem_range.1 hs)
      _ = L * Δ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : Nonempty (Fin mc) := ⟨⟨0, hmc⟩⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := fun j => v j 0 - v j L)
    (g := fun _ => L * Δ / mc) Finset.univ_nonempty (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hmc.ne')]
      exact h1)
  exact ⟨j, hj⟩

/-- A block with its share of the good cells, from which the paths meeting a failing pair have been removed. -/
lemma exists_good_block {n n0 NF : ℕ} {c : ℝ} (hn0 : 1 ≤ n0) (hn : n0 ≤ n) (G F : Finset (Fin 3 → ℕ))
    (hG : G ⊆ idxBox n) (hGc : c * (n : ℝ) ^ 3 ≤ G.card) (hF : F.card ≤ NF) (h1 : 6 * (n0 : ℝ) ≤ c * n)
    (h2 : 3 * (n : ℝ) * NF ≤ c * (n0 : ℝ) ^ 3 / 4) (Bad : (Fin 3 → ℕ) → (Fin 3 → ℕ) → Prop)
    (hBF : ∀ a b, a ∈ idxBox n → b ∈ idxBox n → M8.CellsAdjacent a b → Bad a b → a ∈ F) :
    ∃ (o : Fin 3 → ℕ) (S : Finset (Fin 3 → ℕ)), (∀ i, o i + n0 ≤ n) ∧ S ⊆ G ∧
      (∀ m ∈ S, ∀ i, o i ≤ m i ∧ m i < o i + n0) ∧
      (∀ m ∈ S, ∀ s < o 0 + o 1 + o 2, ¬ Bad (m - shift o s) (m - shift o (s + 1))) ∧
      c * (n0 : ℝ) ^ 3 / 4 ≤ S.card := by
  classical
  obtain ⟨o, ho, hcard⟩ := exists_block hn0 hn G hG
  set T := G.filter fun m => ∀ i, o i ≤ m i ∧ m i < o i + n0 with hT
  set L := o 0 + o 1 + o 2 with hL
  have hn' : (0 : ℝ) < n := by exact_mod_cast (hn0.trans hn)
  have hTc : c * (n0 : ℝ) ^ 3 / 2 ≤ T.card := by
    have e1 : c * (n0 : ℝ) ^ 3 / 2 * (n : ℝ) ^ 3 ≤
        ((G.card : ℝ) - 3 * n0 * (n : ℝ) ^ 2) * (n0 : ℝ) ^ 3 := by
      have e2 : c * (n : ℝ) ^ 3 / 2 ≤ (G.card : ℝ) - 3 * n0 * (n : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (n : ℝ))
        nlinarith
      have := mul_le_mul_of_nonneg_right e2 (pow_nonneg (Nat.cast_nonneg (α := ℝ) n0) 3)
      linarith
    exact le_of_mul_le_mul_right (e1.trans hcard) (pow_pos hn' 3)
  have hTb : ∀ m ∈ T, ∀ i, o i ≤ m i ∧ m i < o i + n0 := fun m hm => (Finset.mem_filter.1 hm).2
  set B := T.filter fun m => ∃ s ∈ Finset.range L, Bad (m - shift o s) (m - shift o (s + 1)) with hB
  have hBc : B.card ≤ L * F.card := by
    refine card_bad_paths (fun m hm i => (hTb m hm i).1) Bad L fun m hm s hs hbad => ?_
    have hmn : ∀ t i, (m - shift o t) i < n := fun t i => by
      have h3 := (hTb m hm i).2
      have h4 := ho i
      rw [Pi.sub_apply]
      omega
    exact hBF _ _ (mem_idxBox.2 (hmn s)) (mem_idxBox.2 (hmn (s + 1)))
      (adjacent_shift (fun i => (hTb m hm i).1) hs) hbad
  refine ⟨o, T \ B, ho, Finset.sdiff_subset.trans (Finset.filter_subset _ _),
    fun m hm => hTb m (Finset.mem_sdiff.1 hm).1, fun m hm s hs hbad => ?_, ?_⟩
  · obtain ⟨hmT, hmB⟩ := Finset.mem_sdiff.1 hm
    exact hmB (Finset.mem_filter.2 ⟨hmT, s, Finset.mem_range.2 hs, hbad⟩)
  · have h3 : L ≤ 3 * n := by
      have := ho 0
      have := ho 1
      have := ho 2
      omega
    have h4 : (B.card : ℝ) ≤ 3 * n * NF := by exact_mod_cast hBc.trans (Nat.mul_le_mul h3 hF)
    have h5 : (T.card : ℝ) ≤ (T \ B).card + B.card := by exact_mod_cast Finset.card_le_card_sdiff_add_card
    linarith

/-- The end of step 3: a cell of the corner subcube whose quantile has lost at most `3 n Δ / m_c`. -/
lemma exists_corner_cell {n n0 ρ mc NF : ℕ} {c t Δ : ℝ} (hn0 : 1 ≤ n0) (hn : n0 ≤ n) (hmc : 0 < mc) (hΔ : 0 ≤ Δ)
    (G F : Finset (Fin 3 → ℕ)) (u : (Fin 3 → ℕ) → ℝ) (hG : G ⊆ idxBox n) (hGc : c * (n : ℝ) ^ 3 ≤ G.card)
    (hGu : ∀ m ∈ G, t ≤ u m) (hF : F.card ≤ NF) (h1 : 6 * (n0 : ℝ) ≤ c * n)
    (h2 : 3 * (n : ℝ) * NF ≤ c * (n0 : ℝ) ^ 3 / 4) (h3 : (mc : ℝ) * (2 * ρ + 1) ^ 3 ≤ c * (n0 : ℝ) ^ 3 / 4)
    (Bad : (Fin 3 → ℕ) → (Fin 3 → ℕ) → Prop)
    (hBF : ∀ a b, a ∈ idxBox n → b ∈ idxBox n → M8.CellsAdjacent a b → Bad a b → a ∈ F)
    (hdrop : ∀ pr : Fin mc → (Fin 3 → ℕ) × (Fin 3 → ℕ),
      (∀ j, (pr j).1 ∈ idxBox n ∧ (pr j).2 ∈ idxBox n ∧ M8.CellsAdjacent (pr j).1 (pr j).2 ∧ ¬ Bad (pr j).1 (pr j).2) →
      (∀ j j', j ≠ j' → ¬ Near ρ (pr j).1 (pr j').1) → ∑ j, max 0 (u (pr j).1 - u (pr j).2) ≤ Δ) :
    ∃ m ∈ idxBox n0, t - 3 * n * Δ / mc ≤ u m := by
  obtain ⟨o, S, ho, hSG, hSb, hSgood, hSc⟩ := exists_good_block hn0 hn G F hG hGc hF h1 h2 Bad hBF
  have hsep : mc * (2 * ρ + 1) ^ 3 ≤ S.card := by exact_mod_cast h3.trans hSc
  obtain ⟨f, hfS, hfar⟩ := exists_separated S ρ mc hsep
  set L := o 0 + o 1 + o 2 with hL
  have hmn : ∀ j s i, (f j - shift o s) i < n := fun j s i => by
    have h4 := (hSb _ (hfS j) i).2
    have h5 := ho i
    rw [Pi.sub_apply]
    omega
  have hstep : ∀ s < L, ∑ j, max 0 (u (f j - shift o s) - u (f j - shift o (s + 1))) ≤ Δ := by
    intro s hs
    refine hdrop (fun j => (f j - shift o s, f j - shift o (s + 1))) (fun j => ?_) fun j j' hjj hnear => ?_
    · exact ⟨mem_idxBox.2 (hmn j s), mem_idxBox.2 (hmn j (s + 1)),
        adjacent_shift (fun i => (hSb _ (hfS j) i).1) hs, hSgood _ (hfS j) s hs⟩
    · refine hfar j j' hjj fun i => ?_
      have h4 := hnear i
      have h5 := shift_le o s i
      have h6 := (hSb _ (hfS j) i).1
      have h7 := (hSb _ (hfS j') i).1
      simp only [Pi.sub_apply] at h4
      omega
  obtain ⟨j, hj⟩ := exists_path_drop (L := L) hmc (fun j s => u (f j - shift o s)) hstep
  have e0 : f j - (0 : Fin 3 → ℕ) = f j := funext fun i => Nat.sub_zero _
  rw [shift_zero, hL, shift_last, ← hL, e0] at hj
  refine ⟨f j - o, mem_idxBox.2 fun i => ?_, ?_⟩
  · have h4 := hSb _ (hfS j) i
    rw [Pi.sub_apply]
    omega
  have h4 : (L : ℝ) * Δ / mc ≤ 3 * n * Δ / mc := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hΔ) (Nat.cast_nonneg _)
    have : L ≤ 3 * n := by
      have := ho 0
      have := ho 1
      have := ho 2
      omega
    exact_mod_cast this
  have h5 := hGu _ (hSG (hfS j))
  linarith

end QD.M8Transport
