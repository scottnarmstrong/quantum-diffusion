module

public import QD.Statements.M11.M11Reconstruction
public import QD.Statements.M11.MeansClaim
import QD.Lib.ReconSides
import QD.Proofs.M11Reconstruction.Core

/-!
# Lemma 16.6: the offset forms of the reconstruction

The square sums of `u_Q°` (Poincaré and the contraction of the projections) and of
`b_{Q,Q+k}` (adjacent differences along a path, disjointness of the boxes) and Cauchy–Schwarz are `abs_polarize_le` in
`Core.lean`, for any system of boxes. Here: the merged partition of a cube and the partition of `ℤ³` are such systems.
The input `MeansClaim` is not used.
-/

public section

namespace QD.M11Reconstruction

open Lib.ReconBoxes Lib.ReconLinear Lib.ReconSides

/-! ### The two systems of boxes -/

/-- If two boxes of sides at most `S` make up a box, its sides are at most `2 S`. -/
private lemma side_union_le {lo hi l₁ h₁ l₂ h₂ : Site} (hle : lo ≤ hi) (hU : box l₁ h₁ ∪ box l₂ h₂ = box lo hi)
    {S : ℤ} (hS : 0 ≤ S) (hs₁ : ∀ i, boxSide l₁ h₁ i ≤ S) (hs₂ : ∀ i, boxSide l₂ h₂ i ≤ S) (i : Fin 3) :
    boxSide lo hi i ≤ 2 * S := by
  have hsub : Finset.Icc (lo i) (hi i) ⊆ Finset.Icc (l₁ i) (h₁ i) ∪ Finset.Icc (l₂ i) (h₂ i) := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    have hmem : Function.update lo i x ∈ box lo hi := by
      change _ ∈ Finset.Icc lo hi
      rw [Finset.mem_Icc, le_update_iff, update_le_iff]
      exact ⟨⟨hx.1, fun _ _ => le_rfl⟩, hx.2, fun j _ => hle j⟩
    rw [← hU, Finset.mem_union] at hmem
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    refine hmem.imp (fun h => ?_) fun h => ?_
    all_goals
      change _ ∈ Finset.Icc _ _ at h
      rw [Finset.mem_Icc] at h
      have h3 := h.1 i
      have h4 := h.2 i
      rw [Function.update_self] at h3 h4
      exact ⟨h3, h4⟩
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simp only [Int.card_Icc] at h
  have e1 := hs₁ i
  have e2 := hs₂ i
  unfold boxSide at e1 e2 ⊢
  omega

private lemma cubeSystem (a t : Site) (n L : ℕ) (hL : 0 < L) : BoxSystem (cubeBox a n t L) L := by
  have hbox : ∀ m, (cubeBox a n t L m).Nonempty →
      ∃ lo hi : Site, lo ≤ hi ∧ cubeBox a n t L m = box lo hi ∧ ∀ i, boxSide lo hi i ≤ 3 * L := by
    rintro m ⟨x, hx⟩
    obtain ⟨hn, hm⟩ := good_of_mem a t n L hL hx
    refine ⟨_, _, fun i => low_le_upp _ _ n L hL hn (hm i).1 (hm i).2, cubeBox_eq_box a t n L hm, fun i => ?_⟩
    have := interval_le (a i) (t i) n L hL (m i)
    unfold boxSide
    dsimp only
    omega
  refine ⟨hbox, fun m m' x h h' => ?_, fun m k c h h' hc => ?_, fun m i h h' => ?_⟩
  · exact ((mem_cubeBox a t n L hL m x).1 h).2.trans ((mem_cubeBox a t n L hL m' x).1 h').2.symm
  · obtain ⟨x, hx⟩ := h
    obtain ⟨y, hy⟩ := h'
    obtain ⟨hn, hm⟩ := good_of_mem a t n L hL hx
    obtain ⟨-, hm'⟩ := good_of_mem a t n L hL hy
    refine nonempty_cubeBox a t n L hL hn fun i => ?_
    have h1 := hm i
    have h2 := hm' i
    have h3 := hc i
    simp only [Pi.add_apply] at h2 ⊢
    omega
  · have hb := hbox m h
    have hb' := hbox _ h'
    obtain ⟨x, hx⟩ := h
    obtain ⟨y, hy⟩ := h'
    obtain ⟨hn, hm⟩ := good_of_mem a t n L hL hx
    obtain ⟨-, hm'⟩ := good_of_mem a t n L hL hy
    have hei : (m + coordVec i) i = m i + 1 := by simp [coordVec]
    have hej : ∀ j, j ≠ i → (m + coordVec i) j = m j := fun j hj => by simp [coordVec, hj]
    have hLn : L ≤ n := by
      have h1 := (hm i).1
      have h2 := (hm' i).2
      rw [hei] at h2
      have h3 : sideLo (a i) (t i) n L < sideHi (a i) (t i) n L := by omega
      have he := interval_ends (a i) (t i) n L hL h3
      have h4 : (L : ℤ) * (sideLo (a i) (t i) n L + 1) ≤ L * sideHi (a i) (t i) n L :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg L)
      rw [mul_add, mul_one] at h4
      omega
    have hcard : ∀ m' : Site, Good a t n L m' → L ^ 3 ≤ (cubeBox a n t L m').card := by
      intro m' hg
      rw [cubeBox_eq_box a t n L hg]
      change _ ≤ (Finset.Icc _ _).card
      rw [Pi.card_Icc]
      have e : L ^ 3 = ∏ _j : Fin 3, L := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [e]
      refine Finset.prod_le_prod fun j _ => ?_
      have := le_interval (a j) (t j) n L hL hLn (hg j).1 (hg j).2
      rw [Int.card_Icc]
      omega
    refine ⟨hcard _ hm, hcard _ hm', ?_⟩
    obtain ⟨lo, hi, hle, hU⟩ := isBox_union a t n L hL hn hm hm' hei hej
    refine ⟨lo, hi, hle, hU, fun j => ?_⟩
    obtain ⟨l₁, h₁, -, e₁, s₁⟩ := hb
    obtain ⟨l₂, h₂, -, e₂, s₂⟩ := hb'
    rw [e₁, e₂] at hU
    have := side_union_le hle hU (by positivity) s₁ s₂ j
    omega

private lemma latticeSystem (t : Site) (L : ℕ) (hL : 0 < L) :
    BoxSystem (latticeBox t L) L ∧ (∀ m, (latticeBox t L m).Nonempty) ∧
      ∀ m x, x ∈ latticeBox t L m → m = fun i => (x i - t i) / (L : ℤ) := by
  have hL' : (0 : ℤ) < L := Int.natCast_pos.2 hL
  have hmem : ∀ m x, x ∈ latticeBox t L m ↔ ∀ i, t i + L * m i ≤ x i ∧ x i ≤ t i + L * m i + L - 1 := by
    intro m x
    change x ∈ Finset.Icc _ _ ↔ _
    simp only [Finset.mem_Icc, Pi.le_def, forall_and]
  have hle : ∀ m : Site, (fun i => t i + L * m i) ≤ fun i => t i + L * m i + L - 1 := fun m i => by
    change t i + L * m i ≤ t i + L * m i + L - 1
    omega
  have hne : ∀ m, (latticeBox t L m).Nonempty := fun m =>
    ⟨fun i => t i + L * m i, (hmem _ _).2 fun i => ⟨le_rfl, hle m i⟩⟩
  have hidx : ∀ m x, x ∈ latticeBox t L m → m = fun i => (x i - t i) / (L : ℤ) := by
    intro m x hx
    funext i
    have h := (hmem _ _).1 hx i
    exact ((Int.ediv_emod_unique hL' (r := x i - t i - L * m i)).2
      ⟨by ring, by omega, by omega⟩).1.symm
  have hcard : ∀ m, (latticeBox t L m).card = L ^ 3 := by
    intro m
    change (Finset.Icc _ _).card = _
    rw [Pi.card_Icc]
    refine (Finset.prod_congr rfl fun i _ => ?_).trans
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    rw [Int.card_Icc]
    omega
  refine ⟨⟨fun m _ => ⟨_, _, hle m, rfl, fun i => ?_⟩, fun m m' x h h' => (hidx m x h).trans (hidx m' x h').symm,
    fun m _ c _ _ _ => hne _, fun m i _ _ => ⟨(hcard _).ge, (hcard _).ge,
      fun j => t j + L * m j, fun j => t j + L * (m + coordVec i : Site) j + L - 1, ?_, ?_, fun j => ?_⟩⟩, hne, hidx⟩
  · unfold boxSide
    dsimp only
    omega
  all_goals
    have hei : ∀ j, (m + coordVec i : Site) j = m j + if j = i then 1 else 0 := fun j => by
      simp [coordVec, Pi.single_apply]
    have hmul : ∀ j, (L : ℤ) * (m + coordVec i : Site) j = L * m j + if j = i then (L : ℤ) else 0 := fun j => by
      rw [hei, mul_add, mul_ite, mul_one, mul_zero]
    have hite : ∀ j : Fin 3, 0 ≤ (if j = i then (L : ℤ) else 0) ∧ (if j = i then (L : ℤ) else 0) ≤ L := fun j => by
      split_ifs <;> omega
  · intro j
    change t j + L * m j ≤ t j + L * (m + coordVec i : Site) j + L - 1
    rw [hmul]
    have := hite j
    omega
  · ext x
    change _ ↔ x ∈ Finset.Icc _ _
    simp only [Finset.mem_union, hmem, Finset.mem_Icc, Pi.le_def, hmul]
    constructor
    · rintro (h | h)
      all_goals
        refine ⟨fun j => ?_, fun j => ?_⟩
        all_goals
          have := h j
          have := hite j
          omega
    · rintro ⟨h1, h2⟩
      rcases le_or_gt (x i) (t i + L * m i + L - 1) with h | h
      · refine Or.inl fun j => ⟨h1 j, ?_⟩
        rcases eq_or_ne j i with rfl | hj
        · exact h
        · have := h2 j
          rw [ite_eq_right hj] at this
          omega
      · refine Or.inr fun j => ?_
        have h3 := h1 j
        have h4 := h2 j
        rcases eq_or_ne j i with rfl | hj
        · rw [ite_eq_left rfl] at h4 ⊢
          omega
        · rw [ite_eq_right hj] at h4 ⊢
          omega
  · unfold boxSide
    dsimp only
    rw [hmul]
    have := hite j
    omega

/-! ### The two bounds -/

/-- A term whose box of index `m` and whose path from `m` to `m + k` see only zeros of the field vanishes. -/
private lemma meansTerm_eq_zero (J : ℝ) (boxes : Site → Finset Site) (R : Site → Site → ℝ) (q : EdgeScalarField Site)
    (m k : Site) (h : ∀ c, Between k c → ∀ x ∈ boxes (m + c), q x = 0) : meansTerm J boxes R q m (m + k) = 0 := by
  have hU : ∀ x, reconU J (boxes m) q x = 0 := by
    have h0 := h 0 fun i => ⟨min_le_left _ _, le_max_left _ _⟩
    rw [add_zero] at h0
    exact reconU_eq_zero J _ q h0
  have hb : reconB boxes q m (m + k) = 0 := by
    obtain ⟨κ, _, off, dir, -, hbet, hb⟩ := abs_reconB_le k
    refine abs_nonpos_iff.1 ((hb boxes q m).trans_eq (Finset.sum_eq_zero fun j _ => ?_))
    rw [adjacentB_eq_zero, abs_zero]
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact h _ (hbet j).1 x hx
    · rw [add_assoc] at hx
      exact h _ (hbet j).2 x hx
  simp [meansTerm, hU, hb]

/-- **Lemma 16.6**. -/
theorem proof : QD.MeansClaim.Stmt → QD.M11Reconstruction.Stmt := by
  intro _
  refine ⟨626 ^ 2, fun J hJ t k R K => ?_⟩
  intro L blockNorm qForm
  have hL : 0 < L := Nat.ceil_pos.2 (zero_lt_one.trans_le hJ)
  have hLJ : (L : ℝ) ≤ 2 * J := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans hJ)
    change (⌈J⌉₊ : ℝ) ≤ 2 * J
    linarith
  constructor
  · intro a n hK Λ cubeNorm p p'
    set F : Finset Site := Λ.image fun x i => sideIndex (a i) (t i) n L (x i) with hF
    have hsub : ∀ m, cubeBox a n t L m ⊆ Λ := cubeBox_subset a t n L hL
    have hzero : ∀ q, ∀ m ∉ F, meansTerm J (cubeBox a n t L) R q m (m + k) = 0 := by
      intro q m hm
      have h : cubeBox a n t L m = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun x hx => hm ?_
        exact Finset.mem_image.2 ⟨x, hsub m hx, ((mem_cubeBox a t n L hL m x).1 hx).2.symm⟩
      simp [meansTerm, h]
    exact abs_polarize_le (cubeSystem a t n L hL) hL hJ hLJ k R hK F Λ (fun m _ _ _ c _ => hsub _) p p'
      (hzero _) (hzero _)
  · intro hK p p' hp hp'
    obtain ⟨sys, hne, hidx⟩ := latticeSystem t L hL
    set S : Finset Site := hp.toFinset ∪ hp'.toFinset with hS
    set D : Finset Site := Fintype.piFinset fun i => Finset.Icc (min 0 (k i)) (max 0 (k i)) with hD
    have hDmem : ∀ c, c ∈ D ↔ Between k c := fun c => by
      simp only [hD, Fintype.mem_piFinset, Finset.mem_Icc, Between]
    set F : Finset Site := (S ×ˢ D).image fun sc => (fun i => (sc.1 i - t i) / (L : ℤ)) - sc.2 with hF
    set Ω : Finset Site := (F ×ˢ D).biUnion fun mc => latticeBox t L (mc.1 + mc.2) with hΩ
    have hvan : ∀ q : EdgeScalarField Site,
        (Function.support fun x => ∑ c, q x c ^ 2).Finite → ∀ x, (∑ c, q x c ^ 2) = 0 → q x = 0 := by
      intro q _ x hx
      funext c
      exact pow_eq_zero_iff two_ne_zero |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hx c (Finset.mem_univ _))
    have hout : ∀ x ∉ S, p x = 0 ∧ p' x = 0 := by
      intro x hx
      rw [hS, Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset,
        Function.notMem_support, Function.notMem_support] at hx
      exact ⟨hvan p hp x hx.1, hvan p' hp' x hx.2⟩
    have hzero : ∀ q : EdgeScalarField Site, (∀ x ∉ S, q x = 0) → ∀ m ∉ F,
        meansTerm J (latticeBox t L) R q m (m + k) = 0 := by
      intro q hq m hm
      refine meansTerm_eq_zero J _ R q m k fun c hc x hx => hq x fun hxS => hm ?_
      refine Finset.mem_image.2 ⟨(x, c), Finset.mem_product.2 ⟨hxS, (hDmem c).2 hc⟩, ?_⟩
      change (fun i => (x i - t i) / (L : ℤ)) - c = m
      rw [← hidx _ x hx, add_sub_cancel_right]
    have hcover : ∀ m ∈ F, (latticeBox t L m).Nonempty → (latticeBox t L (m + k)).Nonempty →
        ∀ c, Between k c → latticeBox t L (m + c) ⊆ Ω := by
      intro m hm _ _ c hc x hx
      rw [hΩ, Finset.mem_biUnion]
      exact ⟨(m, c), Finset.mem_product.2 ⟨hm, (hDmem c).2 hc⟩, hx⟩
    clear_value Ω
    have h := abs_polarize_le sys hL hJ hLJ k R hK F Ω hcover p p'
      (hzero _ fun x hx => by rw [Pi.add_apply, (hout x hx).1, (hout x hx).2, add_zero])
      (hzero _ fun x hx => by rw [Pi.sub_apply, (hout x hx).1, (hout x hx).2, sub_zero])
    have hnorm : ∀ q : EdgeScalarField Site, (Function.support fun x => ∑ c, q x c ^ 2).Finite →
        √(∑ x ∈ Ω, density Ω q x) ≤ √(∑ᶠ x : Site, ∑ c, q x c ^ 2) := by
      intro q hq
      refine Real.sqrt_le_sqrt ?_
      rw [finsum_eq_sum_of_support_subset (s := Ω ∪ hq.toFinset) _ (by
        rw [Finset.coe_union, Set.Finite.coe_toFinset]
        exact Set.subset_union_right)]
      refine (Finset.sum_le_sum fun x _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_left fun x _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [Fintype.sum_option]
      refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
      split_ifs
      exacts [le_rfl, sq_nonneg _]
    have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK 0)
    refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hnorm p hp) ?_) (hnorm p' hp') (Real.sqrt_nonneg _) ?_)
    · exact mul_nonneg (by positivity) hK0
    · exact mul_nonneg (mul_nonneg (by positivity) hK0) (Real.sqrt_nonneg _)

end QD.M11Reconstruction
