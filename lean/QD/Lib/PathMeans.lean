module

public import QD.Lib.CellResiduals

/-!
# Library: Mean differences along coordinate paths (proof of Lemma 14.15, the second line of (14.24))
-/

@[expose] public section

namespace QD.Lib.AltSlopes

open Finset

variable {ι : Type*} [Fintype ι] {a₀ : Fin 3 → ℤ} {n : ℕ} {J M E : ℝ}
  {P : (i : Fin 3) → Finpartition (Finset.Icc (a₀ i + 1) (a₀ i + n))}
  {t : ι → (Fin 3 → ℤ) → ℝ} {wt : ι → cube a₀ n → ℝ} {v : cube a₀ n → ℝ}

/-- The box at the rank `brank I + d`. -/
noncomputable def bshift (P : (i : Fin 3) → Finpartition (Finset.Icc (a₀ i + 1) (a₀ i + n))) (I : Fin 3 → Finset ℤ)
    (d : Fin 3 → ℤ) : Fin 3 → Finset ℤ :=
  if h : ∃ K ∈ auxBoxes P, brank P K = brank P I + d then h.choose else I

lemma sum_sub_sq_le (m : ℕ) (X Y : ℕ → ℝ) :
    (∑ s ∈ range m, (X s + Y s)) ^ 2 ≤ m * ∑ s ∈ range m, (2 * X s ^ 2 + 2 * Y s ^ 2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := range m) (f := fun s => X s + Y s)
  rw [card_range] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => ?_) (Nat.cast_nonneg _))
  nlinarith [sq_nonneg (X s - Y s)]

/-- The mean differences between boxes at the offset `k`. -/
lemma Data.mean_le (h : Data t wt v M E) (hP : IsAuxSidePartitions J a₀ n P) (hJ : 1 ≤ J)
    (xQ : (Fin 3 → Finset ℤ) → Fin 3 → ℤ) (hxQ : ∀ I ∈ auxBoxes P, xQ I ∈ productBox I) (k : Fin 3 → ℤ)
    [∀ I I', Decidable (IsBoxOffset P I I' k)] :
    ∑ i, ∑ I ∈ auxBoxes P, ∑ I' ∈ (auxBoxes P).filter (fun I' => IsBoxOffset P I I' k),
        J ^ 3 * (smean (productBox I') (wt i) - smean (productBox I) (wt i) -
          t i (xQ I) * (smean (Λ := cube a₀ n) (productBox I') v - smean (productBox I) v)) ^ 2 ≤
      (plen k : ℝ) ^ 4 * (96 * (4 * J + 4) ^ 2 * E + 144 * (M * (4 * J + 4) ^ 4) * gradSq v) := by
  set N := 4 * J + 4 with hN
  set m := plen k with hm
  have hJ0 : 0 ≤ J := zero_le_one.trans hJ
  have hN0 : 0 ≤ N := by positivity
  have hM := h.M_nonneg
  have hE := h.E_nonneg
  have hG := gradSq_nonneg v
  set D := (auxBoxes P).filter (fun I => ∃ I' ∈ auxBoxes P, IsBoxOffset P I I' k) with hD
  have hoff : ∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P,
      (IsBoxOffset P I I' k ↔ brank P I' = brank P I + k) := by
    intro I hI I' hI'
    constructor
    · intro hk
      exact funext fun i => (hk i).2.2
    · intro hk i
      exact ⟨mem_parts hI i, mem_parts hI' i, congrFun hk i⟩
  have hshift : ∀ I ∈ D, ∀ s, bshift P I (pstep k s) ∈ auxBoxes P ∧
      brank P (bshift P I (pstep k s)) = brank P I + pstep k s := by
    intro I hI s
    rw [hD, mem_filter] at hI
    obtain ⟨hI, I', hI', hk⟩ := hI
    rw [hoff I hI I' hI'] at hk
    have hex : ∃ K ∈ auxBoxes P, brank P K = brank P I + pstep k s := by
      refine box_of_between hP hI hI' _ fun i => ?_
      have h1 := pstep_between k s i
      have h2 := congrFun hk i
      rw [Pi.add_apply] at h2 ⊢
      omega
    unfold bshift
    rw [dite_eq_left hex]
    exact hex.choose_spec
  have h0 : ∀ I ∈ D, bshift P I (pstep k 0) = I := fun I hI => by
    have h1 := hshift I hI 0
    rw [pstep_zero, add_zero] at h1
    rw [pstep_zero]
    exact brank_inj hP h1.1 (mem_filter.1 hI).1 h1.2
  have hinj : ∀ s, Set.InjOn (fun I => bshift P I (pstep k s)) D := by
    intro s I hI I' hI' he
    have h1 := (hshift I hI s).2
    have h2 := (hshift I' hI' s).2
    simp only at he
    rw [he, h2] at h1
    exact brank_inj hP (mem_filter.1 hI).1 (mem_filter.1 hI').1 (add_right_cancel h1).symm
  set B : ℕ → (Fin 3 → Finset ℤ) → Fin 3 → Finset ℤ := fun s I => bshift P I (pstep k s) with hB
  have hstep : ∀ s, s < m → ∀ I, ∃ lo hi : Fin 3 → ℤ, I ∈ D →
      lo ≤ hi ∧ box lo hi ⊆ cube a₀ n ∧ productBox (B s I) ⊆ box lo hi ∧
        productBox (B (s + 1) I) ⊆ box lo hi ∧ (∀ i, (boxSide lo hi i : ℝ) ≤ N) ∧
        ∀ x ∈ box lo hi, x ∈ productBox (B s I) ∨ x ∈ productBox (B (s + 1) I) := by
    intro s hs I
    by_cases hI : I ∈ D
    swap
    · exact ⟨0, 0, fun c => absurd c hI⟩
    obtain ⟨j, σ, hσ, hr⟩ := pstep_succ k hs
    have h1 := hshift I hI s
    have h2 := hshift I hI (s + 1)
    obtain ⟨lo, hi, hh⟩ := adjacent_box hP h1.1 h2.1 j σ hσ (fun i => by
      rw [h1.2, h2.2, Pi.add_apply, Pi.add_apply, hr, add_assoc])
    exact ⟨lo, hi, fun _ => hh⟩
  have hsite : ∀ s, ∀ I ∈ D, xQ (B s I) ∈ productBox (B s I) ∧ xQ (B s I) ∈ cube a₀ n := by
    intro s I hI
    have h1 := (hshift I hI s).1
    have h2 := hxQ _ h1
    obtain ⟨lo, hi, -, hbox, hsub, -⟩ := box_data hP h1
    exact ⟨h2, hsub (hbox ▸ h2)⟩
  have hcard : ∀ s, ∀ I ∈ D, J ^ 3 ≤ ((sites (cube a₀ n) (productBox (B s I))).card : ℝ) := by
    intro s I hI
    have h1 := (hshift I hI s).1
    obtain ⟨lo, hi, -, hbox, hsub, -⟩ := box_data hP h1
    have h2 := box_card_ge hP hJ0 h1
    rw [hbox] at h2
    simp only [hB]
    rw [hbox, card_sites hsub]
    exact h2
  -- one step of the path
  have hone : ∀ s, s < m → ∑ I ∈ D, ∑ i,
      (J ^ 3 * (smean (productBox (B (s + 1) I)) (wt i - t i (xQ (B s I)) • v) -
          smean (productBox (B s I)) (wt i - t i (xQ (B s I)) • v)) ^ 2 +
        J ^ 3 * ((t i (xQ (B s I)) - t i (xQ I)) *
          (smean (Λ := cube a₀ n) (productBox (B (s + 1) I)) v - smean (productBox (B s I)) v)) ^ 2) ≤
      48 * N ^ 2 * (E + M * N ^ 2 * gradSq v) + 24 * (M * (m * N) ^ 2) * N ^ 2 * gradSq v := by
    intro s hs
    choose lo hi hh using hstep s hs
    set R : (Fin 3 → Finset ℤ) → Finset (Fin 3 → ℤ) := fun I => box (lo I) (hi I) with hR
    have hRsum : ∀ F : cube a₀ n → ℝ, (∀ x, 0 ≤ F x) →
        ∑ I ∈ D, ∑ x ∈ sites (cube a₀ n) (R I), F x ≤ 2 * ∑ x, F x := by
      intro F hF
      have h1 := sum_boxes_le D (B s) (fun I hI => (hshift I hI s).1) (hinj s) F hF
      have h2 := sum_boxes_le D (B (s + 1)) (fun I hI => (hshift I hI (s + 1)).1) (hinj (s + 1)) F hF
      have h3 : ∀ I ∈ D, ∑ x ∈ sites (cube a₀ n) (R I), F x ≤
          ∑ x ∈ sites (cube a₀ n) (productBox (B s I)), F x +
            ∑ x ∈ sites (cube a₀ n) (productBox (B (s + 1) I)), F x := by
        intro I hI
        have hsub : sites (cube a₀ n) (R I) ⊆
            sites (cube a₀ n) (productBox (B s I)) ∪ sites (cube a₀ n) (productBox (B (s + 1) I)) := by
          intro x hx
          rw [mem_union, mem_sites, mem_sites]
          exact (hh I hI).2.2.2.2.2 x.1 (mem_sites.1 hx)
        refine (sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hF x).trans ?_
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun x _ => hF x)
      have h4 := sum_le_sum h3
      rw [sum_add_distrib] at h4
      linarith
    have hd : ∀ I ∈ D, ∀ x ∈ sites (cube a₀ n) (R I), (supDist x.1 (xQ (B s I)) : ℝ) ≤ N := by
      intro I hI x hx
      exact supDist_le_of_box (hh I hI).2.2.2.2.1 (mem_sites.1 hx) ((hh I hI).2.2.1 (hsite s I hI).1)
    have hmd : ∀ I ∈ D, ∀ g : cube a₀ n → ℝ,
        J ^ 3 * (smean (productBox (B (s + 1) I)) g - smean (productBox (B s I)) g) ^ 2 ≤
          12 * N ^ 2 * ∑ x ∈ sites (cube a₀ n) (R I), ∑ j, edgeGrad g x j ^ 2 := by
      intro I hI g
      obtain ⟨hle, hsub, hQ, hQ', hsides, -⟩ := hh I hI
      exact mean_diff_le hle hsub (by positivity) hsides hQ hQ' (hcard s I hI) (hcard (s + 1) I hI) g
    have hX : ∑ I ∈ D, ∑ i, J ^ 3 * (smean (productBox (B (s + 1) I)) (wt i - t i (xQ (B s I)) • v) -
          smean (productBox (B s I)) (wt i - t i (xQ (B s I)) • v)) ^ 2 ≤
        48 * N ^ 2 * (E + M * N ^ 2 * gradSq v) := by
      have h1 := h.sum_grad_le D R (fun I => xQ (B s I)) N 2 zero_le_two (fun I hI => (hsite s I hI).2) hd hRsum
      have h2 := sum_le_sum fun I (hI : I ∈ D) => sum_le_sum fun i (_ : i ∈ univ) =>
        hmd I hI (wt i - t i (xQ (B s I)) • v)
      simp only [← mul_sum (a := 12 * N ^ 2)] at h2
      refine h2.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_))
      ring
    have hY : ∑ I ∈ D, ∑ i, J ^ 3 * ((t i (xQ (B s I)) - t i (xQ I)) *
          (smean (Λ := cube a₀ n) (productBox (B (s + 1) I)) v - smean (productBox (B s I)) v)) ^ 2 ≤
        24 * (M * (m * N) ^ 2) * N ^ 2 * gradSq v := by
      have hdist : ∀ I ∈ D, ∀ r, r ≤ m → (supDist (xQ (B r I)) (xQ (B 0 I)) : ℝ) ≤ r * N := by
        intro I hI r
        induction r with
        | zero => simp [Lib.Walk.supDist_self]
        | succ r ih =>
          intro hr
          choose lo' hi' hh' using hstep r (by omega)
          have h1 := supDist_le_of_box (hh' I hI).2.2.2.2.1 ((hh' I hI).2.2.2.1 (hsite (r + 1) I hI).1)
            ((hh' I hI).2.2.1 (hsite r I hI).1)
          have h2 := Lib.Walk.supDist_triangle (xQ (B (r + 1) I)) (xQ (B r I)) (xQ (B 0 I))
          have h3 : (supDist (xQ (B (r + 1) I)) (xQ (B 0 I)) : ℝ) ≤
              supDist (xQ (B (r + 1) I)) (xQ (B r I)) + supDist (xQ (B r I)) (xQ (B 0 I)) := by
            exact_mod_cast h2
          have h4 := ih (by omega)
          push_cast
          linarith
      have h1 : ∀ I ∈ D, ∑ i, J ^ 3 * ((t i (xQ (B s I)) - t i (xQ I)) *
            (smean (Λ := cube a₀ n) (productBox (B (s + 1) I)) v - smean (productBox (B s I)) v)) ^ 2 ≤
          M * (m * N) ^ 2 * (12 * N ^ 2 * ∑ x ∈ sites (cube a₀ n) (R I), ∑ j, edgeGrad v x j ^ 2) := by
        intro I hI
        have hB0 : B 0 I = I := h0 I hI
        have h2 : (supDist (xQ (B s I)) (xQ I) : ℝ) ≤ m * N := by
          have := hdist I hI s hs.le
          rw [hB0] at this
          exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs.le) hN0)
        have hxI : xQ I ∈ cube a₀ n := by
          have := (hsite 0 I hI).2
          rwa [hB0] at this
        have h3 := h.mult_le (hsite s I hI).2 hxI h2
        have e : ∀ i, J ^ 3 * ((t i (xQ (B s I)) - t i (xQ I)) *
              (smean (Λ := cube a₀ n) (productBox (B (s + 1) I)) v - smean (productBox (B s I)) v)) ^ 2 =
            (t i (xQ (B s I)) - t i (xQ I)) ^ 2 * (J ^ 3 *
              (smean (Λ := cube a₀ n) (productBox (B (s + 1) I)) v - smean (productBox (B s I)) v) ^ 2) :=
          fun i => by ring
        simp_rw [e]
        rw [← sum_mul]
        exact mul_le_mul h3 (hmd I hI v) (mul_nonneg (by positivity) (sq_nonneg _)) (by positivity)
      refine (sum_le_sum h1).trans ?_
      rw [← mul_sum, ← mul_sum]
      have h4 := hRsum (fun x => ∑ j, edgeGrad v x j ^ 2) (fun x => sum_nonneg fun _ _ => sq_nonneg _)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity)).trans
        (le_of_eq ?_)
      unfold gradSq
      ring
    simp only [sum_add_distrib]
    exact add_le_add hX hY
  -- the telescoping sum
  have htel : ∀ I ∈ D, ∀ i, ∑ I' ∈ (auxBoxes P).filter (fun I' => IsBoxOffset P I I' k),
        J ^ 3 * (smean (productBox I') (wt i) - smean (productBox I) (wt i) -
          t i (xQ I) * (smean (Λ := cube a₀ n) (productBox I') v - smean (productBox I) v)) ^ 2 ≤
      2 * m * ∑ s ∈ range m,
        (J ^ 3 * (smean (productBox (B (s + 1) I)) (wt i - t i (xQ (B s I)) • v) -
            smean (productBox (B s I)) (wt i - t i (xQ (B s I)) • v)) ^ 2 +
          J ^ 3 * ((t i (xQ (B s I)) - t i (xQ I)) *
            (smean (Λ := cube a₀ n) (productBox (B (s + 1) I)) v - smean (productBox (B s I)) v)) ^ 2) := by
    intro I hI i
    have hend := hshift I hI m
    rw [hm, pstep_end] at hend
    have hBm : B m I = bshift P I k := by
      simp only [hB]
      rw [hm, pstep_end]
    have hfil : (auxBoxes P).filter (fun I' => IsBoxOffset P I I' k) = {B m I} := by
      ext I'
      rw [mem_filter, mem_singleton, hBm]
      constructor
      · rintro ⟨hI', hk⟩
        rw [hoff I (mem_filter.1 hI).1 I' hI'] at hk
        exact brank_inj hP hI' hend.1 (hk.trans hend.2.symm)
      · rintro rfl
        exact ⟨hend.1, (hoff I (mem_filter.1 hI).1 _ hend.1).2 hend.2⟩
    rw [hfil, sum_singleton]
    set F : ℕ → ℝ := fun s => smean (productBox (B s I)) (wt i) -
      t i (xQ I) * smean (Λ := cube a₀ n) (productBox (B s I)) v with hF
    set X : ℕ → ℝ := fun s => smean (productBox (B (s + 1) I)) (wt i - t i (xQ (B s I)) • v) -
      smean (productBox (B s I)) (wt i - t i (xQ (B s I)) • v) with hX
    set Y : ℕ → ℝ := fun s => (t i (xQ (B s I)) - t i (xQ I)) *
      (smean (Λ := cube a₀ n) (productBox (B (s + 1) I)) v - smean (productBox (B s I)) v) with hY
    have hsm : ∀ (Q : Finset (Fin 3 → ℤ)) (c : ℝ), smean Q (wt i - c • v) = smean Q (wt i) - c * smean Q v := by
      intro Q c
      unfold smean
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum]
      ring
    have hFs : ∀ s, F (s + 1) - F s = X s + Y s := fun s => by
      simp only [hF, hX, hY, hsm]
      ring
    have e : smean (productBox (B m I)) (wt i) - smean (productBox I) (wt i) -
        t i (xQ I) * (smean (Λ := cube a₀ n) (productBox (B m I)) v - smean (productBox I) v) =
        ∑ s ∈ range m, (X s + Y s) := by
      simp_rw [← hFs]
      rw [sum_range_sub]
      have hB0 : B 0 I = I := h0 I hI
      simp only [hF, hB0]
      ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left (sum_sub_sq_le m X Y) (pow_nonneg hJ0 3)).trans (le_of_eq ?_)
    rw [mul_left_comm, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    ring
  have hempty : ∀ i, ∑ I ∈ auxBoxes P, ∑ I' ∈ (auxBoxes P).filter (fun I' => IsBoxOffset P I I' k),
        J ^ 3 * (smean (productBox I') (wt i) - smean (productBox I) (wt i) -
          t i (xQ I) * (smean (Λ := cube a₀ n) (productBox I') v - smean (productBox I) v)) ^ 2 =
      ∑ I ∈ D, ∑ I' ∈ (auxBoxes P).filter (fun I' => IsBoxOffset P I I' k),
        J ^ 3 * (smean (productBox I') (wt i) - smean (productBox I) (wt i) -
          t i (xQ I) * (smean (Λ := cube a₀ n) (productBox I') v - smean (productBox I) v)) ^ 2 := by
    intro i
    symm
    refine sum_subset (filter_subset _ _) fun I hI hID => ?_
    refine sum_eq_zero fun I' hI' => ?_
    rw [mem_filter] at hI'
    exact absurd (mem_filter.2 ⟨hI, I', hI'.1, hI'.2⟩) hID
  simp_rw [hempty]
  rw [sum_comm]
  refine (sum_le_sum fun I hI => sum_le_sum fun i (_ : i ∈ univ) => htel I hI i).trans ?_
  have e : ∀ (F : (Fin 3 → Finset ℤ) → ι → ℕ → ℝ),
      ∑ I ∈ D, ∑ i, 2 * (m : ℝ) * ∑ s ∈ range m, F I i s =
        2 * m * ∑ s ∈ range m, ∑ I ∈ D, ∑ i, F I i s := by
    intro F
    simp only [← mul_sum]
    congr 1
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun I _ => sum_comm
  rw [e]
  have h1 := sum_le_sum fun s (hs : s ∈ range m) => hone s (mem_range.1 hs)
  rw [sum_const, card_range, nsmul_eq_mul] at h1
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rcases Nat.eq_zero_or_pos m with h2 | h2
  · simp [h2]
  have h3 : (1 : ℝ) ≤ m := by exact_mod_cast h2
  have h4 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 4 := pow_le_pow_right₀ h3 (by norm_num)
  have h5 : 0 ≤ 96 * N ^ 2 * E + 96 * (M * N ^ 4) * gradSq v := by positivity
  have h6 : 0 ≤ 48 * (M * N ^ 4) * gradSq v := by positivity
  have h7 := mul_le_mul_of_nonneg_right h4 h5
  have e1 : 2 * (m : ℝ) * (m * (48 * N ^ 2 * (E + M * N ^ 2 * gradSq v) +
      24 * (M * (m * N) ^ 2) * N ^ 2 * gradSq v)) =
      (m : ℝ) ^ 2 * (96 * N ^ 2 * E + 96 * (M * N ^ 4) * gradSq v) +
        (m : ℝ) ^ 4 * (48 * (M * N ^ 4) * gradSq v) := by ring
  rw [e1]
  nlinarith [h7]

end QD.Lib.AltSlopes
