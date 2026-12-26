module

public import QD.Lib.M8TailShared
public import QD.Lib.SupDist
public import QD.Defs.M9.Replacement

/-!
# The enlarged boxes of Lemma 14.13

"the enlarged boxes have sides at most `CJ_-^{1+γ₄}` and bounded overlap".
-/

@[expose] public section

namespace QD.M9Relative

variable {Λ Q : Finset (Fin 3 → ℤ)}

/-- The enlargement in the cube of a box of the cube is a box, with controlled sides. -/
lemma isBoxWithSidesAtMost_enlarge {n : ℕ} (hΛ : IsCubeOfSide Λ n) (hQ : IsBox Q) (hQΛ : Q ⊆ Λ) {d r L : ℝ}
    (hd : ∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ d) (hr : 0 ≤ r) (hL : d + 2 * r + 1 ≤ L) :
    IsBoxWithSidesAtMost L (enlargeSites Λ Q r) := by
  obtain ⟨a, rfl⟩ := hΛ
  obtain ⟨lo, hi, hle, rfl⟩ := hQ
  set p : Fin 3 → ℤ := fun i => a i + 1 with hp
  set q : Fin 3 → ℤ := fun i => a i + n with hq
  have hcube : cube a n = Finset.Icc p q := rfl
  have hlo : lo ∈ box lo hi := Finset.mem_Icc.2 ⟨le_rfl, hle⟩
  have hhi : hi ∈ box lo hi := Finset.mem_Icc.2 ⟨hle, le_rfl⟩
  have hplo : p ≤ lo ∧ lo ≤ q := Finset.mem_Icc.1 (hcube.subset (hQΛ hlo))
  have hphi : p ≤ hi ∧ hi ≤ q := Finset.mem_Icc.1 (hcube.subset (hQΛ hhi))
  set k := ⌊r⌋₊ with hk
  have hkr : (k : ℝ) ≤ r := Nat.floor_le hr
  refine ⟨fun i => max (p i) (lo i - k), fun i => min (q i) (hi i + k), fun i => ?_, ?_, fun i => ?_⟩
  · have h1 : p i ≤ lo i := hplo.1 i
    have h2 : lo i ≤ q i := hplo.2 i
    have h3 : lo i ≤ hi i := hle i
    change max (p i) (lo i - k) ≤ min (q i) (hi i + k)
    omega
  · refine Finset.ext fun y => ?_
    have hsup : ∀ x : Fin 3 → ℤ, (supDist x y : ℝ) ≤ r ↔ ∀ i, (x i - y i).natAbs ≤ k := by
      intro x
      rw [← Nat.le_floor_iff hr, ← hk, QD.Lib.M8TailShared.supDist_le_iff]
    unfold enlargeSites box
    rw [Finset.mem_filter, hcube]
    simp only [Finset.mem_Icc, Pi.le_def, hsup]
    constructor
    · rintro ⟨⟨h1, h2⟩, x, ⟨h3, h4⟩, h5⟩
      refine ⟨fun i => max_le (h1 i) ?_, fun i => le_min (h2 i) ?_⟩
      all_goals
        have := h3 i
        have := h4 i
        have := h5 i
        omega
    · rintro ⟨h1, h2⟩
      have hl : ∀ i, p i ≤ y i ∧ lo i - k ≤ y i := fun i => max_le_iff.1 (h1 i)
      have hu : ∀ i, y i ≤ q i ∧ y i ≤ hi i + k := fun i => le_min_iff.1 (h2 i)
      refine ⟨⟨fun i => (hl i).1, fun i => (hu i).1⟩, fun i => max (lo i) (min (hi i) (y i)),
        ⟨fun i => le_max_left _ _, fun i => max_le (hle i) (min_le_left _ _)⟩, fun i => ?_⟩
      change (max (lo i) (min (hi i) (y i)) - y i).natAbs ≤ k
      have h3 : lo i ≤ hi i := hle i
      have h4 := (hl i).2
      have h5 := (hu i).2
      rcases le_total (y i) (lo i) with h6 | h6
      · rw [max_eq_left ((min_le_right _ _).trans h6)]
        omega
      rcases le_total (hi i) (y i) with h7 | h7
      · rw [min_eq_left h7, max_eq_right h3]
        omega
      · rw [min_eq_right h7, max_eq_right h6]
        omega
  · have h1 : (hi i - lo i).natAbs ≤ supDist hi lo :=
      Finset.le_sup (f := fun j => (hi j - lo j).natAbs) (Finset.mem_univ i)
    have h2 : ((hi i - lo i : ℤ) : ℝ) ≤ d := by
      refine le_trans ?_ ((Nat.cast_le.2 h1).trans (hd hi hhi lo hlo))
      rw [Nat.cast_natAbs]
      exact_mod_cast le_abs_self (hi i - lo i)
    have h3 : boxSide (fun i => max (p i) (lo i - k)) (fun i => min (q i) (hi i + k)) i ≤
        hi i - lo i + 2 * (k : ℤ) + 1 := by
      unfold boxSide
      dsimp only
      omega
    refine (Int.cast_le.2 h3).trans ?_
    push_cast at h2 ⊢
    linarith only [h2, hkr, hL]

/-- Disjoint boxes of bounded diameter and volume at least `V`: their enlargements have bounded overlap. -/
lemma overlap_enlarge_le (Pg : Finpartition Λ) {d r V : ℝ} (hd0 : 0 ≤ d) (hr : 0 ≤ r) (hV : 0 < V)
    (hd : ∀ Q ∈ Pg.parts, ∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ d) (hcard : ∀ Q ∈ Pg.parts, V ≤ (Q.card : ℝ))
    {m : ℕ} (hm : (2 * (d + r) + 1) ^ 3 ≤ m * V) {K : ℕ} (e : Fin K → Finset (Fin 3 → ℤ))
    (he : ∀ k, e k ∈ Pg.parts) (hinj : Function.Injective e) :
    HasOverlapAtMost m fun k => enlargeSites Λ (e k) r := by
  intro x
  set F := Finset.univ.filter fun k => x ∈ enlargeSites Λ (e k) r with hF
  set k := ⌊d + r⌋₊ with hk
  have hdr : 0 ≤ d + r := add_nonneg hd0 hr
  have hkr : (k : ℝ) ≤ d + r := Nat.floor_le hdr
  set B : Finset (Fin 3 → ℤ) := Finset.Icc (fun i => x i - k) (fun i => x i + k) with hB
  have hsub : F.biUnion e ⊆ B := by
    intro y hy
    obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨-, z, hz, hzx⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hj).2
    have hyz := hd _ (he j) y hyj z hz
    have h1 : ∀ i, (y i - x i).natAbs ≤ k := by
      intro i
      refine Nat.le_floor ?_
      have a1 : (y i - z i).natAbs ≤ supDist y z :=
        Finset.le_sup (f := fun l => (y l - z l).natAbs) (Finset.mem_univ i)
      have a2 : (z i - x i).natAbs ≤ supDist z x :=
        Finset.le_sup (f := fun l => (z l - x l).natAbs) (Finset.mem_univ i)
      have a3 : (y i - x i).natAbs ≤ supDist y z + supDist z x := by omega
      have a4 : (((y i - x i).natAbs : ℕ) : ℝ) ≤ (supDist y z : ℝ) + (supDist z x : ℝ) := by exact_mod_cast a3
      linarith only [a4, hyz, hzx]
    refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
    · have := h1 i
      change x i - (k : ℤ) ≤ y i
      omega
    · have := h1 i
      change y i ≤ x i + (k : ℤ)
      omega
  have hdisj : (F : Set (Fin K)).PairwiseDisjoint e := fun i _ j _ hij =>
    Pg.disjoint (he i) (he j) (hinj.ne hij)
  have hBc : B.card = (2 * k + 1) ^ 3 := by
    have h1 : ∀ i : Fin 3, (x i + k + 1 - (x i - k)).toNat = 2 * k + 1 := fun i => by omega
    rw [hB, Pi.card_Icc]
    simp only [Int.card_Icc, h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : (F.card : ℝ) * V ≤ (m : ℝ) * V := by
    calc (F.card : ℝ) * V = ∑ _j ∈ F, V := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ F, ((e j).card : ℝ) := Finset.sum_le_sum fun j _ => hcard _ (he j)
      _ = ((F.biUnion e).card : ℝ) := by rw [Finset.card_biUnion hdisj, Nat.cast_sum]
      _ ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ (2 * (d + r) + 1) ^ 3 := by
        rw [hBc]
        push_cast
        exact pow_le_pow_left₀ (by positivity) (by linarith only [hkr]) 3
      _ ≤ m * V := hm
  exact_mod_cast le_of_mul_le_mul_right h1 hV

end QD.M9Relative
