module

public import QD.Proofs.M8Distances.LocEntries
public import QD.Defs.M8.Insertion
public import QD.Lib.TruncatedPart
public import Mathlib.Order.Interval.Finset.Box

/-!
# Lemma 13.8: the groups of the insertion and their enlargements (proof of Lemma 13.8)

"Group the insertion boxes … Their enlargements as in Step 1 have bounded overlap". We take one group per insertion box
`B i` of an admissible choice (`M8.IsInsertionBoxes`, sides between `c₁h̃` and `C₁h̃`). Its part `part i` is embedded on the
enlarged box `layerEnlarge Λ (B i)`, whose sites lie within `C₁h̃` of a site `o i ∈ B i` (`insertion_groups`); the root of the
group for `M3LocderivClaim` is `.inl (o i)`. The enlargement `U i` of `B i` by `d` contains the ball of radius `d` around `o i`,
has
sides `≤ C₁h̃ + 2d`, and the family `U` has overlap `≤ (2(C₁h̃ + d) + 1)³/(c₁h̃)³` (the boxes `B i` are disjoint, each has at least
`(c₁h̃)³` sites, and those whose enlargement contains a site lie in one box of side `2(C₁h̃ + d) + 1` around it).
-/

@[expose] public section

open scoped Matrix

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The number of sites of a box is the product of its sides. -/
lemma card_box_eq {lo hi : Fin 3 → ℤ} (hlo : lo ≤ hi) : ((box lo hi).card : ℝ) = ∏ i, (boxSide lo hi i : ℝ) := by
  rw [box, Pi.card_Icc]
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := Int.card_Icc_of_le (a := lo i) (b := hi i) (by linarith [hlo i])
  rw [boxSide]
  exact_mod_cast (by rw [h]; ring : ((Finset.Icc (lo i) (hi i)).card : ℤ) = hi i - lo i + 1)

/-- The blocks of an embedded box matrix vanish off the box. -/
lemma block_boxEmbed_ne_zero {Q : Finset (Fin 3 → ℤ)} {X : Matrix (M8.BoxSites Λ Q × Fin M) (M8.BoxSites Λ Q × Fin M) ℂ}
    {x y : Λ} (h : block (M8.boxEmbed Q X) x y ≠ 0) : x.1 ∈ Q ∧ y.1 ∈ Q := by
  by_contra hn
  refine h (Matrix.ext fun a b => ?_)
  simp only [block, M8.boxEmbed]
  by_cases hx : x.1 ∈ Q
  · have hy : y.1 ∉ Q := fun hy => hn ⟨hx, hy⟩
    simp [hx, hy]
  · simp [hx]

lemma supDist_le_of_coord {x y : Fin 3 → ℤ} {R : ℕ} (h : ∀ i, |x i - y i| ≤ R) : supDist x y ≤ R := by
  refine Finset.sup_le fun i _ => ?_
  have := h i
  rw [← Int.natCast_natAbs] at this
  exact_mod_cast this

/-- The boxes of an admissible choice are disjoint. -/
lemma insertion_disjoint {c₁ C₁ hT : ℝ} {N : ℕ} {B : Fin N → Finset (Fin 3 → ℤ)} {assign : Root Λ → Fin N}
    {xQ : Fin N → Fin 3 → ℤ} (hB : M8.IsInsertionBoxes Λ c₁ C₁ hT B assign xQ) :
    (Set.univ : Set (Fin N)).PairwiseDisjoint B := by
  intro i _ j _ hij
  refine Finset.disjoint_left.2 fun x hi hj => hij ?_
  obtain ⟨k, -, hk⟩ := hB.2.1 x (hB.1 i hi)
  exact (hk i hi).trans (hk j hj).symm

/-- **Bounded overlap** of the enlargements by `d` of the boxes of an admissible choice. -/
lemma insertion_overlap {c₁ C₁ hT : ℝ} (hc : 0 < c₁ * hT) {N : ℕ} {B : Fin N → Finset (Fin 3 → ℤ)}
    {assign : Root Λ → Fin N} {xQ : Fin N → Fin 3 → ℤ} (hB : M8.IsInsertionBoxes Λ c₁ C₁ hT B assign xQ) (d : ℕ)
    (lo hi : Fin N → Fin 3 → ℤ) (hlh : ∀ i, lo i ≤ hi i ∧ B i = box (lo i) (hi i) ∧
      ∀ k, c₁ * hT ≤ (boxSide (lo i) (hi i) k : ℝ) ∧ (boxSide (lo i) (hi i) k : ℝ) ≤ C₁ * hT) :
    HasOverlapAtMost ⌊(2 * (C₁ * hT + d) + 1) ^ 3 / (c₁ * hT) ^ 3⌋₊
      fun i => box (lo i - fun _ => (d : ℤ)) (hi i + fun _ => (d : ℤ)) := by
  intro y
  set I := Finset.univ.filter fun i => y ∈ box (lo i - fun _ => (d : ℤ)) (hi i + fun _ => (d : ℤ))
  rcases I.eq_empty_or_nonempty with hI | ⟨i₀, hi₀⟩
  · rw [hI, Finset.card_empty]
    exact Nat.zero_le _
  set R : ℤ := ⌊C₁ * hT⌋ + d
  have hside : ∀ i k, boxSide (lo i) (hi i) k ≤ ⌊C₁ * hT⌋ := fun i k => Int.le_floor.2 ((hlh i).2.2 k).2
  have hR : 0 ≤ R := by
    have h1 := hside i₀ 0
    have h2 : lo i₀ 0 ≤ hi i₀ 0 := (hlh i₀).1 0
    simp only [boxSide] at h1
    have : (0 : ℤ) ≤ d := Int.natCast_nonneg d
    omega
  have hsub : I.biUnion B ⊆ box (y - fun _ => R) (y + fun _ => R) := by
    intro w hw
    obtain ⟨i, hi, hwi⟩ := Finset.mem_biUnion.1 hw
    have hy := (Finset.mem_filter.1 hi).2
    rw [(hlh i).2.1, box, Finset.mem_Icc] at hwi
    rw [box, Finset.mem_Icc] at hy ⊢
    refine ⟨fun k => ?_, fun k => ?_⟩ <;> have h1 := hside i k <;> have a1 := hwi.1 k <;> have a2 := hwi.2 k <;>
      have b1 := hy.1 k <;> have b2 := hy.2 k <;> simp only [boxSide, Pi.sub_apply, Pi.add_apply] at h1 a1 a2 b1 b2 ⊢ <;>
      omega
  have hcard : ((I.biUnion B).card : ℝ) ≤ (2 * (C₁ * hT + d) + 1) ^ 3 := by
    have h1 := Finset.card_le_card hsub
    have hle : y - (fun _ => R) ≤ y + fun _ => R := fun k => by simp only [Pi.sub_apply, Pi.add_apply]; omega
    have h2 := card_box_eq hle
    have h3 : ∀ k, (boxSide (y - fun _ => R) (y + fun _ => R) k : ℝ) = 2 * R + 1 := fun k => by
      simp only [boxSide, Pi.sub_apply, Pi.add_apply]; push_cast; ring
    simp only [h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
    have h0 : (0 : ℝ) ≤ 2 * R + 1 := by
      have : (0 : ℝ) ≤ R := by exact_mod_cast hR
      linarith
    have hRle : (2 * (R : ℝ) + 1) ≤ 2 * (C₁ * hT + d) + 1 := by
      have := Int.floor_le (C₁ * hT)
      simp only [R]; push_cast; linarith
    calc ((I.biUnion B).card : ℝ) ≤ (box (y - fun _ => R) (y + fun _ => R)).card := by exact_mod_cast h1
      _ = (2 * R + 1) ^ 3 := h2
      _ ≤ _ := pow_le_pow_left₀ h0 hRle 3
  have hlow : ∀ i, (c₁ * hT) ^ 3 ≤ ((B i).card : ℝ) := fun i => by
    rw [(hlh i).2.1, card_box_eq (hlh i).1]
    have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin 3))) (f := fun _ => c₁ * hT)
      (g := fun k => (boxSide (lo i) (hi i) k : ℝ)) (fun _ _ => hc.le) (fun k _ => ((hlh i).2.2 k).1)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using this
  have hsum : (I.card : ℝ) * (c₁ * hT) ^ 3 ≤ ((I.biUnion B).card : ℝ) := by
    rw [Finset.card_biUnion ((insertion_disjoint hB).subset (Set.subset_univ _))]
    push_cast
    calc (I.card : ℝ) * (c₁ * hT) ^ 3 = ∑ _i ∈ I, (c₁ * hT) ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hlow i
  refine Nat.le_floor ?_
  rw [le_div_iff₀ (by positivity)]
  exact hsum.trans hcard

/-- **The groups of the insertion** (proof of Lemma 13.8): for an admissible choice of boxes and every `d`, a site `o i ∈ B i` and the
enlargement `U i` of `B i` by `d`: the sites of `layerEnlarge Λ (B i)` lie within `C₁h̃` of `o i`, the ball of radius `d` around `o i`
lies in `U i`, its sides are at most `C₁h̃ + 2d`, and the overlap is at most `(2(C₁h̃ + d) + 1)³/(c₁h̃)³`. -/
theorem insertion_groups {c₁ C₁ hT : ℝ} (hc : 0 < c₁ * hT) {N : ℕ} {B : Fin N → Finset (Fin 3 → ℤ)}
    {assign : Root Λ → Fin N} {xQ : Fin N → Fin 3 → ℤ} (hB : M8.IsInsertionBoxes Λ c₁ C₁ hT B assign xQ) (d : ℕ) :
    ∃ (o : Fin N → Λ) (U : Fin N → Finset (Fin 3 → ℤ)),
      (∀ i, (o i).1 ∈ U i) ∧ (∀ i, IsBoxWithSidesAtMost (C₁ * hT + 2 * d) (U i)) ∧
      HasOverlapAtMost ⌊(2 * (C₁ * hT + d) + 1) ^ 3 / (c₁ * hT) ^ 3⌋₊ U ∧
      (∀ i, ∀ w ∈ M8.layerEnlarge Λ (B i), (supDist w (o i).1 : ℝ) ≤ C₁ * hT) ∧
      (∀ i (x : Λ), (supDist x.1 (o i).1 : ℝ) ≤ d → x.1 ∈ U i) := by
  choose lo hi hlh using fun i => (hB.2.2.1 i)
  have hlh' : ∀ i, lo i ≤ hi i ∧ B i = box (lo i) (hi i) ∧
      ∀ k, c₁ * hT ≤ (boxSide (lo i) (hi i) k : ℝ) ∧ (boxSide (lo i) (hi i) k : ℝ) ≤ C₁ * hT := hlh
  have hmem : ∀ i, lo i ∈ B i := fun i => by
    rw [(hlh' i).2.1, box, Finset.mem_Icc]; exact ⟨le_rfl, (hlh' i).1⟩
  let o : Fin N → Λ := fun i => ⟨lo i, hB.1 i (hmem i)⟩
  refine ⟨o, fun i => box (lo i - fun _ => (d : ℤ)) (hi i + fun _ => (d : ℤ)), fun i => ?_, fun i => ?_,
    insertion_overlap hc hB d lo hi hlh', fun i w hw => ?_, fun i x hx => ?_⟩
  · exact mem_box_enlarge (by rw [← (hlh' i).2.1]; exact hmem i) (by change supDist (lo i) (lo i) ≤ d; simp [supDist])
  · exact isBoxWithSidesAtMost_enlarge (hlh' i).1 (fun k => ((hlh' i).2.2 k).2) d
  · rw [(hlh' i).2.1] at hw
    have hside : ∀ k, boxSide (lo i) (hi i) k ≤ ⌊C₁ * hT⌋ := fun k => Int.le_floor.2 ((hlh' i).2.2 k).2
    have hR : 0 ≤ ⌊C₁ * hT⌋ := by
      have h1 := hside 0
      have h2 : lo i 0 ≤ hi i 0 := (hlh' i).1 0
      simp only [boxSide] at h1
      omega
    have h := supDist_le_of_coord (x := w) (y := lo i) (R := ⌊C₁ * hT⌋.toNat) fun k => by
      have h1 := hside k
      have a : lo i k - 1 ≤ w k ∧ w k ≤ hi i k + 1 := QD.Lib.TruncatedPart.mem_layerEnlarge_bounds hw k
      have : lo i k ≤ hi i k := (hlh' i).1 k
      simp only [boxSide] at h1
      rw [Int.toNat_of_nonneg hR, abs_le]
      omega
    calc (supDist w (o i).1 : ℝ) ≤ (⌊C₁ * hT⌋.toNat : ℝ) := by exact_mod_cast h
      _ = (⌊C₁ * hT⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hR
      _ ≤ C₁ * hT := Int.floor_le _
  · exact mem_box_enlarge (by rw [← (hlh' i).2.1]; exact hmem i) (by exact_mod_cast hx)

end QD.M8Distances
