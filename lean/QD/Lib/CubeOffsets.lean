module

public import QD.Defs.M11.Forms
public import QD.Lib.ReconBoxes
public import QD.Lib.ReconSides
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.PSeries

/-!
# Library: the merged partitions of a cube and the sum over the offsets (Lemma 16.6, §16.3)

The operator norm of a real matrix read from the real parts of a larger matrix, the sum
`∑_k (1 + |k|)² min{a, (1 + |k|)^{-200}} ≤ S a^{487/500}`, the merged intervals of a cube as a product partition of the kind
read by (16.8), and the passage from a block of a site matrix on the cube to the block on the union of the two boxes.
-/

public section

open scoped Matrix

namespace QD.Lib.CubeOffsets

open QD.Lib.ReconBoxes QD.Lib.ReconSides

/-! ### Norms -/

lemma sum_extend_sq_le {α β γ : Type*} [Fintype α] [Fintype β] {i : α → γ} {j : β → γ}
    (hj : Function.Injective j) [DecidableEq γ] (f : α → ℝ) (g : β → ℝ)
    (hg : ∀ b, g b ^ 2 ≤ ∑ a, if i a = j b then f a ^ 2 else 0) : ∑ b, g b ^ 2 ≤ ∑ a, f a ^ 2 := by
  classical
  refine (Finset.sum_le_sum fun b _ => hg b).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_of_le_one_left (sq_nonneg _) (Nat.cast_le_one.2 (Finset.card_le_one.2 fun b hb c hc => hj ?_))
  rw [← (Finset.mem_filter.1 hb).2, ← (Finset.mem_filter.1 hc).2]

/-- A real matrix whose entries are the real parts of the entries of `A` on a common set of indices, and zero elsewhere, has at
most the operator norm of `A`. -/
lemma matOpNorm_le_of_re {𝕜 α β γ : Type*} [RCLike 𝕜] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [DecidableEq γ] {i : α → γ} {j : β → γ} (hi : Function.Injective i) (hj : Function.Injective j) (N : Matrix α α ℝ)
    (A : Matrix β β 𝕜) (h : ∀ x y a b, j a = i x → j b = i y → N x y = RCLike.re (A a b))
    (h0 : ∀ x y, (∀ a, j a ≠ i x) ∨ (∀ b, j b ≠ i y) → N x y = 0) : matOpNorm N ≤ matOpNorm A := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  set w : EuclideanSpace 𝕜 β := WithLp.toLp 2 fun b => ∑ y, if i y = j b then ((v y : ℝ) : 𝕜) else 0 with hw
  have hwv : ‖w‖ ≤ ‖v‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine sum_extend_sq_le (i := i) hj (fun y => v y) (fun b => ‖w b‖) fun b => ?_
    by_cases hb : ∃ y, i y = j b
    · obtain ⟨y, hy⟩ := hb
      have e : ∀ y', (i y' = j b) = (y' = y) := fun y' => by
        rw [← hy]
        exact propext hi.eq_iff
      simp only [hw, e, Finset.sum_ite_eq', Finset.mem_univ, ite_true, RCLike.norm_ofReal, sq_abs, le_refl]
    · have e : w b = 0 := Finset.sum_eq_zero fun y _ => ite_eq_right fun hy => hb ⟨y, hy⟩
      rw [e, norm_zero, zero_pow two_ne_zero]
      exact Finset.sum_nonneg fun y _ => by
        split_ifs
        exacts [sq_nonneg _, le_rfl]
  have hN : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) N v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) A w‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have key := sum_extend_sq_le (i := j) (j := i) hi (fun a => ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) A w a‖)
      (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) N v x) fun x => ?_
    · exact key
    by_cases hx : ∃ a, j a = i x
    · obtain ⟨a, ha⟩ := hx
      have e : ∀ a', (j a' = i x) = (a' = a) := fun a' => by
        rw [← ha]
        exact propext hj.eq_iff
      simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hval : Matrix.toEuclideanCLM (𝕜 := ℝ) N v x = RCLike.re (Matrix.toEuclideanCLM (𝕜 := 𝕜) A w a) := by
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, hw, Finset.mul_sum, mul_ite, mul_zero,
          map_sum, apply_ite RCLike.re, map_zero, RCLike.re_mul_ofReal]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : ∃ b, j b = i y
        · obtain ⟨b, hb⟩ := hy
          have e' : ∀ b', (i y = j b') = (b' = b) := fun b' => by
            rw [← hb]
            exact propext (eq_comm.trans hj.eq_iff)
          simp only [e', Finset.sum_ite_eq', Finset.mem_univ, ite_true, h x y a b ha hb]
        · rw [h0 x y (Or.inr fun b hb => hy ⟨b, hb⟩), zero_mul]
          exact (Finset.sum_eq_zero fun b _ => ite_eq_right fun hb => hy ⟨b, hb.symm⟩).symm
      rw [hval, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (RCLike.abs_re_le_norm _) 2
    · have e : Matrix.toEuclideanCLM (𝕜 := ℝ) N v x = 0 := by
        rw [Matrix.ofLp_toEuclideanCLM]
        refine Finset.sum_eq_zero fun y _ => ?_
        change N x y * v y = 0
        rw [h0 x y (Or.inl fun a ha => hx ⟨a, ha⟩), zero_mul]
      rw [e, zero_pow two_ne_zero]
      exact Finset.sum_nonneg fun a _ => by
        split_ifs
        exacts [sq_nonneg _, le_rfl]
  exact hN.trans ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hwv (norm_nonneg _)))

lemma matOpNorm_transpose {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) : matOpNorm Aᵀ = matOpNorm A := by
  unfold matOpNorm
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose, map_star,
    ContinuousLinearMap.star_eq_adjoint]
  exact ContinuousLinearMap.adjoint.norm_map _

/-! ### The sum over the offsets -/

lemma coord_le_norm (k : Site) (i : Fin 3) : |(k i : ℝ)| ≤ Site.norm k := by
  have h := PiLp.norm_apply_le (Site.toE k) i
  rwa [Real.norm_eq_abs] at h

lemma site_norm_nonneg (k : Site) : 0 ≤ Site.norm k :=
  norm_nonneg (Site.toE k)

noncomputable def weight (n : ℤ) : ℝ :=
  (1 + |(n : ℝ)|) ^ (-(16 / 15 : ℝ))

lemma weight_nonneg (n : ℤ) : 0 ≤ weight n :=
  Real.rpow_nonneg (add_nonneg zero_le_one (abs_nonneg _)) _

lemma summable_weight : Summable weight := by
  have h1 : Summable fun n : ℤ => |(n : ℝ)| ^ (-(16 / 15 : ℝ)) := Real.summable_abs_int_rpow (by norm_num)
  have h2 : Summable fun n : ℤ => if n = 0 then (1 : ℝ) else 0 := (hasSum_ite_eq 0 (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le weight_nonneg (fun n => ?_) (h1.add h2)
  by_cases hn : n = 0
  · subst hn
    rw [weight, Int.cast_zero, abs_zero, add_zero, Real.one_rpow, ite_eq_left rfl]
    exact le_add_of_nonneg_left (Real.rpow_nonneg le_rfl _)
  · rw [ite_eq_right hn, add_zero, weight]
    have h0 : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hn)
    exact Real.rpow_le_rpow_of_nonpos h0 (le_add_of_nonneg_left zero_le_one) (by norm_num)

lemma sum_decay_le : ∃ S : ℝ, 0 ≤ S ∧ ∀ K : Finset Site,
    ∑ k ∈ K, (1 + Site.norm k) ^ (-(16 / 5 : ℝ)) ≤ S := by
  refine ⟨(∑' n, weight n) ^ 3, pow_nonneg (tsum_nonneg weight_nonneg) _, fun K => ?_⟩
  have hterm : ∀ k : Site, (1 + Site.norm k) ^ (-(16 / 5 : ℝ)) ≤ ∏ i, weight (k i) := by
    intro k
    have h0 : 0 < 1 + Site.norm k := add_pos_of_pos_of_nonneg one_pos (site_norm_nonneg k)
    have e : (1 + Site.norm k) ^ (-(16 / 5 : ℝ)) = ∏ _i : Fin 3, (1 + Site.norm k) ^ (-(16 / 15 : ℝ)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_mul_natCast h0.le]
      norm_num
    rw [e]
    refine Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg h0.le _) fun i _ => ?_
    exact Real.rpow_le_rpow_of_nonpos (add_pos_of_pos_of_nonneg one_pos (abs_nonneg _))
      (by linarith only [coord_le_norm k i]) (by norm_num)
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  have hsub : K ⊆ Fintype.piFinset fun i => K.image fun k => k i := fun k hk =>
    Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hk
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
    Finset.prod_nonneg fun i _ => weight_nonneg _).trans ?_
  rw [← Finset.prod_univ_sum (fun i => K.image fun k => k i) fun _ n => weight n]
  refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun n _ => weight_nonneg n) fun i _ =>
    summable_weight.sum_le_tsum _ fun n _ => weight_nonneg n).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The sum over the offsets (§16.3). -/
lemma sum_offsets_le : ∃ S : ℝ, 0 ≤ S ∧ ∀ (K : Finset Site) (a : ℝ), 0 ≤ a →
    ∑ k ∈ K, (1 + Site.norm k) ^ 2 * min a ((1 + Site.norm k) ^ (-(200 : ℝ))) ≤ S * a ^ (487 / 500 : ℝ) := by
  obtain ⟨S, hS0, hS⟩ := sum_decay_le
  refine ⟨S, hS0, fun K a ha => ?_⟩
  have hterm : ∀ k : Site, (1 + Site.norm k) ^ 2 * min a ((1 + Site.norm k) ^ (-(200 : ℝ))) ≤
      a ^ (487 / 500 : ℝ) * (1 + Site.norm k) ^ (-(16 / 5 : ℝ)) := by
    intro k
    have h0 : 0 < 1 + Site.norm k := add_pos_of_pos_of_nonneg one_pos (site_norm_nonneg k)
    set b := (1 + Site.norm k) ^ (-(200 : ℝ)) with hb
    have hb0 : 0 ≤ b := Real.rpow_nonneg h0.le _
    have hm0 : 0 ≤ min a b := le_min ha hb0
    have h1 : min a b ≤ a ^ (487 / 500 : ℝ) * b ^ (13 / 500 : ℝ) := by
      have e : min a b = min a b ^ (487 / 500 : ℝ) * min a b ^ (13 / 500 : ℝ) := by
        rw [← Real.rpow_add_of_nonneg hm0 (by norm_num) (by norm_num)]
        norm_num
      refine e.trans_le (mul_le_mul (Real.rpow_le_rpow hm0 (min_le_left _ _) (by norm_num))
        (Real.rpow_le_rpow hm0 (min_le_right _ _) (by norm_num)) (Real.rpow_nonneg hm0 _) (Real.rpow_nonneg ha _))
    refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq ?_
    have e : (1 + Site.norm k) ^ 2 * b ^ (13 / 500 : ℝ) = (1 + Site.norm k) ^ (-(16 / 5 : ℝ)) := by
      rw [hb, ← Real.rpow_mul h0.le, ← Real.rpow_natCast, ← Real.rpow_add h0]
      norm_num
    rw [← e]
    ring
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  rw [← Finset.mul_sum, mul_comm S]
  exact mul_le_mul_of_nonneg_left (hS K) (Real.rpow_nonneg ha _)

/-! ### The merged partitions -/

/-- The merged intervals form a product partition of the cube of the kind read by (16.8). -/
lemma cube_partition {a t : Site} {n L : ℕ} {J : ℝ} (hL : 0 < L) (hJL : J ≤ L) (hLJ : (L : ℝ) ≤ J + 1)
    (hn : L ≤ n) :
    let π : Fin 3 → ℤ → Finset ℤ := fun i m => sideInterval (a i) (t i) n L m
    (∀ i m₁ m₂, m₁ ≠ m₂ → Disjoint (π i m₁) (π i m₂)) ∧
    (∀ i m, π i m = ∅ ∨ ∃ l h : ℤ, π i m = Finset.Icc l h ∧ J ≤ ((h - l + 1 : ℤ) : ℝ) ∧
      ((h - l + 1 : ℤ) : ℝ) ≤ 3 * J + 3) ∧
    (∀ i m, (π i m).Nonempty → (π i (m + 1)).Nonempty → ∃ l h l' h' : ℤ,
      π i m = Finset.Icc l h ∧ π i (m + 1) = Finset.Icc l' h' ∧ l' = h + 1) ∧
    (∀ i m m' m'', m ≤ m' → m' ≤ m'' → (π i m).Nonempty → (π i m'').Nonempty → (π i m').Nonempty) ∧
    (∀ x : Site, x ∈ cube a n ↔ ∀ i, ∃ m, x i ∈ π i m) := by
  intro π
  have hn1 : 1 ≤ n := le_trans hL hn
  have hrange : ∀ i m, (π i m).Nonempty → sideLo (a i) (t i) n L ≤ m ∧ m ≤ sideHi (a i) (t i) n L := by
    intro i m h
    by_contra hc
    refine h.ne_empty ?_
    change sideInterval (a i) (t i) n L m = ∅
    rw [sideInterval_eq, ite_eq_right hc]
  have heq : ∀ i m, sideLo (a i) (t i) n L ≤ m → m ≤ sideHi (a i) (t i) n L →
      π i m = Finset.Icc (low (a i) (t i) n L m) (upp (a i) (t i) n L m) := by
    intro i m h1 h2
    change sideInterval (a i) (t i) n L m = _
    rw [sideInterval_eq, ite_eq_left ⟨h1, h2⟩]
  have hne : ∀ i m, sideLo (a i) (t i) n L ≤ m → m ≤ sideHi (a i) (t i) n L → (π i m).Nonempty := by
    intro i m h1 h2
    rw [heq i m h1 h2, Finset.nonempty_Icc]
    exact low_le_upp (a i) (t i) n L hL hn1 h1 h2
  refine ⟨fun i m₁ m₂ h => ?_, fun i m => ?_, fun i m h h' => ?_, fun i m m' m'' h1 h2 h3 h4 => ?_, fun x => ?_⟩
  · refine Finset.disjoint_left.2 fun x h1 h2 => h ?_
    rw [((mem_sideInterval (a i) (t i) n L hL m₁ x).1 h1).2, ((mem_sideInterval (a i) (t i) n L hL m₂ x).1 h2).2]
  · by_cases h : sideLo (a i) (t i) n L ≤ m ∧ m ≤ sideHi (a i) (t i) n L
    · refine Or.inr ⟨_, _, heq i m h.1 h.2, ?_, ?_⟩
      · have h1 := le_interval (a i) (t i) n L hL hn h.1 h.2
        have h2 : ((L : ℤ) : ℝ) ≤ ((upp (a i) (t i) n L m - low (a i) (t i) n L m + 1 : ℤ) : ℝ) :=
          Int.cast_le.2 (by omega)
        rw [Int.cast_natCast] at h2
        exact hJL.trans h2
      · have h1 := interval_le (a i) (t i) n L hL m
        have h2 : ((upp (a i) (t i) n L m - low (a i) (t i) n L m + 1 : ℤ) : ℝ) ≤ ((3 * L : ℤ) : ℝ) :=
          Int.cast_le.2 (by omega)
        rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h2
        linarith only [h2, hLJ]
    · refine Or.inl ?_
      change sideInterval (a i) (t i) n L m = ∅
      rw [sideInterval_eq, ite_eq_right h]
  · obtain ⟨r1, r2⟩ := hrange i m h
    obtain ⟨r3, r4⟩ := hrange i (m + 1) h'
    exact ⟨_, _, _, _, heq i m r1 r2, heq i (m + 1) r3 r4, (upp_add_one (a i) (t i) n L r1 (by omega)).symm⟩
  · exact hne i m' ((hrange i m h3).1.trans h1) (h2.trans (hrange i m'' h4).2)
  · constructor
    · intro hx i
      unfold cube box at hx
      rw [Finset.mem_Icc] at hx
      exact ⟨_, (mem_sideInterval (a i) (t i) n L hL _ (x i)).2 ⟨Finset.mem_Icc.2 ⟨hx.1 i, hx.2 i⟩, rfl⟩⟩
    · intro h
      unfold cube box
      have h' : ∀ i, x i ∈ Finset.Icc (a i + 1) (a i + n) := fun i => by
        obtain ⟨m, hm⟩ := h i
        exact ((mem_sideInterval (a i) (t i) n L hL m (x i)).1 hm).1
      exact Finset.mem_Icc.2 ⟨fun i => (Finset.mem_Icc.1 (h' i)).1, fun i => (Finset.mem_Icc.1 (h' i)).2⟩

lemma block_of_cube {Λ : Finset Site} (A : Matrix Λ Λ ℂ) (Q Q' : Finset Site) {K : ℝ}
    (hK : matOpNorm (Matrix.of fun x y : Λ => if x.1 ∈ Q ∧ y.1 ∈ Q' then A x y else 0) ≤ K) :
    matOpNorm (Matrix.of fun x y : (Q ∪ Q' : Finset Site) =>
      if x.1 ∈ Q ∧ y.1 ∈ Q' then realOnSites A x.1 y.1 else 0) ≤ K := by
  refine le_trans (matOpNorm_le_of_re (i := Subtype.val) (j := Subtype.val) Subtype.val_injective Subtype.val_injective
    _ _ (fun x y a b ha hb => ?_) fun x y h => ?_) hK
  · rw [Matrix.of_apply, Matrix.of_apply, ha, hb]
    split_ifs
    · unfold realOnSites
      rw [← ha, ← hb, dite_eq_left a.2, dite_eq_left b.2]
      rfl
    · rw [map_zero]
  · rw [Matrix.of_apply]
    have e : realOnSites A x.1 y.1 = 0 := by
      unfold realOnSites
      rcases h with h | h
      · exact dite_eq_right fun hx => h ⟨_, hx⟩ rfl
      · split_ifs with hx hy
        exacts [absurd rfl (h ⟨_, hy⟩), rfl, rfl]
    rw [e, ite_self]

end QD.Lib.CubeOffsets
