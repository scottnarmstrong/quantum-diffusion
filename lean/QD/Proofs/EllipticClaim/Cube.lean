module

public import QD.Proofs.EllipticClaim.Pairs
public import QD.Statements.M11.M11Form
public import QD.Statements.M11.M11Reconstruction
public import QD.Lib.ReconBoxes
public import QD.Lib.ReconSides

/-!
# `EllipticClaim`: the bounds for `B^Λ` on the event of Lemma 16.5 (§16.3)

The blocks of the merged partition of the cube are bounded by (16.8); Lemma 16.6 and the sum over the
offsets give `‖B^Λ - diag(c, 1)‖ ≤ CM^{-0.389}`.
-/

public section

open scoped Matrix

namespace QD.EllipticClaim

open QD.Lib.MeansSeen

open QD.Lib.ReconBoxes QD.Lib.ReconSides

/-- The squared norm of a field over the components which the cube form reads. -/
@[expose] noncomputable def cubeNormSq (a : Site) (n : ℕ) (p : EdgeScalarField Site) : ℝ :=
  ∑ x ∈ cube a n, (p x none ^ 2 + ∑ i : Fin 3, if x + coordVec i ∈ cube a n then p x (some i) ^ 2 else 0)

private lemma cubeNormSq_nonneg (a : Site) (n : ℕ) (p : EdgeScalarField Site) : 0 ≤ cubeNormSq a n p :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => by
    split_ifs
    exacts [sq_nonneg _, le_rfl])

private lemma cubeDiag_bounds {cstar : ℝ} {cf : Cond} (hc0 : 0 ≤ cstar) (hc1 : cstar ≤ 1 / 2) (hlow : ∀ x i, cstar ≤ cf x i)
    (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (a : Site) (n : ℕ) (p : EdgeScalarField Site) :
    cstar * cubeNormSq a n p ≤ cubeDiagForm cf (cube a n) p ∧ cubeDiagForm cf (cube a n) p ≤ cubeNormSq a n p := by
  have hup : ∀ x i, cf x i ≤ 1 / 2 := by
    intro x i
    have h : cf x i + cf (x - coordVec i) i ≤ cf.degree x :=
      Finset.single_le_sum (f := fun j => cf x j + cf (x - coordVec j) j)
        (fun j _ => add_nonneg (hc0.trans (hlow _ _)) (hc0.trans (hlow _ _))) (Finset.mem_univ i)
    linarith only [h, hdeg x, hc0.trans (hlow (x - coordVec i) i)]
  unfold cubeNormSq cubeDiagForm
  rw [Finset.mul_sum]
  constructor
  all_goals refine Finset.sum_le_sum fun x _ => ?_
  · rw [mul_add, Finset.mul_sum, add_comm]
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (mul_le_of_le_one_left (sq_nonneg _) (hc1.trans (by norm_num)))
    split_ifs
    · exact mul_le_mul_of_nonneg_right (hlow x i) (sq_nonneg _)
    · rw [mul_zero]
  · rw [add_comm]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    split_ifs
    · exact mul_le_of_le_one_left (sq_nonneg _) ((hup x i).trans (by norm_num))
    · exact le_rfl

/-- The merged intervals form a product partition of the cube of the kind read by (16.8). -/
private lemma cube_partition {a t : Site} {n L : ℕ} {J : ℝ} (hL : 0 < L) (hJL : J ≤ L) (hLJ : (L : ℝ) ≤ J + 1)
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

private lemma block_of_cube {Λ : Finset Site} (A : Matrix Λ Λ ℂ) (Q Q' : Finset Site) {K : ℝ}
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

/-- `‖B^Λ - diag(c, 1)‖ ≤ CM^{-0.389}` from the block bounds of the merged partitions. -/
lemma cube_quad_bound (hR : QD.M11Reconstruction.Stmt) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ), 1 ≤ M → ∀ (J : ℝ), 1 ≤ J → ∀ (cf : Cond) (a : Site) (n : ℕ), ⌈J⌉₊ ≤ n →
      ∀ (CF : ℝ), 0 ≤ CF → ∀ (𝓡 : Matrix (cube a n) (cube a n) ℂ),
      (∀ π : Fin 3 → ℤ → Finset ℤ,
        (∀ i m₁ m₂, m₁ ≠ m₂ → Disjoint (π i m₁) (π i m₂)) →
        (∀ i m, π i m = ∅ ∨ ∃ l h : ℤ, π i m = Finset.Icc l h ∧ J ≤ ((h - l + 1 : ℤ) : ℝ) ∧
          ((h - l + 1 : ℤ) : ℝ) ≤ 3 * J + 3) →
        (∀ i m, (π i m).Nonempty → (π i (m + 1)).Nonempty → ∃ l h l' h' : ℤ,
          π i m = Finset.Icc l h ∧ π i (m + 1) = Finset.Icc l' h' ∧ l' = h + 1) →
        (∀ i m m' m'', m ≤ m' → m' ≤ m'' → (π i m).Nonempty → (π i m'').Nonempty → (π i m').Nonempty) →
        (∀ x : Site, x ∈ cube a n ↔ ∀ i, ∃ m, x i ∈ π i m) →
        let Q : Site → Finset Site := fun m => Fintype.piFinset fun i => π i (m i)
        ∀ m k : Site, (Q m).Nonempty → (Q (m + k)).Nonempty →
          matOpNorm (Matrix.of fun x y : cube a n => if x.1 ∈ Q m ∧ y.1 ∈ Q (m + k) then 𝓡 x y else 0) ≤
            CF * min ((M : ℝ) ^ (-(0.40 : ℝ))) ((1 + Site.norm k) ^ (-(200 : ℝ)))) →
      ∀ p : EdgeScalarField Site,
        |cubeQuadB cf a n J (realOnSites 𝓡) p - cubeDiagForm cf (cube a n) p| ≤
          C * CF * (M : ℝ) ^ (-(0.389 : ℝ)) * cubeNormSq a n p := by
  obtain ⟨CR, hCR⟩ := hR
  obtain ⟨S, hS0, hS⟩ := sum_clip_le
  refine ⟨|CR| * S, mul_nonneg (abs_nonneg _) hS0, fun M hM J hJ cf a n hn CF hCF 𝓡 h𝓡 p => ?_⟩
  set L := ⌈J⌉₊ with hL
  have hJ0 : (0 : ℝ) < J := zero_lt_one.trans_le hJ
  have hL0 : 0 < L := Nat.ceil_pos.2 hJ0
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM
  have hlog : 1 ≤ Real.log (Real.exp 1 * M) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (zero_lt_one.trans_le hM1).ne', Real.log_exp]
    exact le_add_of_nonneg_right (Real.log_nonneg hM1)
  set X := |CR| * CF * S * (M : ℝ) ^ (-(0.389 : ℝ)) * cubeNormSq a n p with hX
  set R := realOnSites 𝓡 with hRdef
  have hone : ∀ t : Site, |J ^ (-2 : ℝ) * ((pairSum J (cubeBox a n t L) (fun _ _ => R) (p + p) -
      pairSum J (cubeBox a n t L) (fun _ _ => R) (p - p)) / 4)| ≤ X := by
    intro t
    set π : Fin 3 → ℤ → Finset ℤ := fun i m => sideInterval (a i) (t i) n L m with hπ
    obtain ⟨π1, π2, π3, π4, π5⟩ := cube_partition (a := a) (t := t) (n := n) (L := L) (J := J) hL0 (Nat.le_ceil J)
      (Nat.ceil_lt_add_one hJ0.le).le hn
    have hbox : ∀ m, (Fintype.piFinset fun i => π i (m i)) = cubeBox a n t L m := fun _ => rfl
    have hb : ∀ k : Site, 0 ≤ min ((M : ℝ) ^ (-(0.40 : ℝ))) ((1 + Site.norm k) ^ (-(200 : ℝ))) := fun k =>
      le_min (Real.rpow_nonneg (Nat.cast_nonneg M) _)
        (Real.rpow_nonneg (add_nonneg zero_le_one (QD.Lib.ResponseWeight.site_norm_nonneg k)) _)
    have hblock : ∀ m k : Site, matOpNorm (Matrix.of fun x y : (cubeBox a n t L m ∪ cubeBox a n t L (m + k) : Finset Site) =>
        if x.1 ∈ cubeBox a n t L m ∧ y.1 ∈ cubeBox a n t L (m + k) then R x.1 y.1 else 0) ≤
        CF * min ((M : ℝ) ^ (-(0.40 : ℝ))) ((1 + Site.norm k) ^ (-(200 : ℝ))) := by
      intro m k
      refine block_of_cube 𝓡 _ _ ?_
      by_cases h : (cubeBox a n t L m).Nonempty ∧ (cubeBox a n t L (m + k)).Nonempty
      · exact h𝓡 π π1 π2 π3 π4 π5 m k h.1 h.2
      · have e : (Matrix.of fun x y : cube a n => if x.1 ∈ cubeBox a n t L m ∧ y.1 ∈ cubeBox a n t L (m + k) then
            𝓡 x y else 0) = 0 := by
          ext x y
          exact ite_eq_right fun h' => h ⟨⟨_, h'.1⟩, ⟨_, h'.2⟩⟩
        rw [e]
        have h0 : matOpNorm (0 : Matrix (cube a n) (cube a n) ℂ) = 0 := by
          unfold matOpNorm
          rw [map_zero, norm_zero]
        rw [h0]
        exact mul_nonneg hCF (hb k)
    -- the finitely many boxes
    set F : Finset Site := (cube a n).image (fun x i => sideIndex (a i) (t i) n L (x i)) with hF
    set K : Finset Site := (F ×ˢ F).image (fun mm => mm.2 - mm.1) with hK
    have hFmem : ∀ m, (cubeBox a n t L m).Nonempty → m ∈ F := by
      rintro m ⟨x, hx⟩
      have hx' : ∀ i, x i ∈ Finset.Icc (a i + 1) (a i + n) ∧ m i = sideIndex (a i) (t i) n L (x i) := fun i =>
        (mem_sideInterval (a i) (t i) n L hL0 (m i) (x i)).1 (Fintype.mem_piFinset.1 hx i)
      refine Finset.mem_image.2 ⟨x, ?_, funext fun i => (hx' i).2.symm⟩
      unfold cube box
      exact Finset.mem_Icc.2 ⟨fun i => (Finset.mem_Icc.1 (hx' i).1).1, fun i => (Finset.mem_Icc.1 (hx' i).1).2⟩
    have hsupp : ∀ (q : EdgeScalarField Site) (m m' : Site), m ∉ F ∨ m' - m ∉ K →
        meansTerm J (cubeBox a n t L) R q m m' = 0 := by
      intro q m m' h
      refine term_empty ?_
      by_contra hc
      rw [not_or] at hc
      have h1 := hFmem m (Finset.nonempty_iff_ne_empty.2 hc.1)
      have h2 := hFmem m' (Finset.nonempty_iff_ne_empty.2 hc.2)
      rcases h with h | h
      · exact h h1
      · exact h (Finset.mem_image.2 ⟨(m, m'), Finset.mem_product.2 ⟨h1, h2⟩, rfl⟩)
    refine (pair_polar_le (R := R) (F := F) (K := K) (fun _ _ _ _ _ _ => rfl) (fun q _ => hsupp q)
      (fun k => |CR| * CF * (1 + Site.norm k) ^ 2 * blockClipBound M k * cubeNormSq a n p) fun k _ => ?_).trans ?_
    · have h := (hCR J hJ t k R (CF * min ((M : ℝ) ^ (-(0.40 : ℝ))) ((1 + Site.norm k) ^ (-(200 : ℝ))))).1 a n
        (fun m => hblock m k) p p
      have hmin : min ((M : ℝ) ^ (-(0.40 : ℝ))) ((1 + Site.norm k) ^ (-(200 : ℝ))) ≤ blockClipBound M k :=
        le_mul_of_one_le_left (hb k) hlog
      refine h.trans ?_
      rw [mul_assoc]
      change CR * (1 + Site.norm k) ^ 2 * (CF * min ((M : ℝ) ^ (-(0.40 : ℝ))) ((1 + Site.norm k) ^ (-(200 : ℝ)))) *
        (√(cubeNormSq a n p) * √(cubeNormSq a n p)) ≤ _
      rw [Real.mul_self_sqrt (cubeNormSq_nonneg a n p)]
      refine mul_le_mul_of_nonneg_right ?_ (cubeNormSq_nonneg a n p)
      have e : |CR| * CF * (1 + Site.norm k) ^ 2 * blockClipBound M k =
          |CR| * (1 + Site.norm k) ^ 2 * (CF * blockClipBound M k) := by ring
      rw [e]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hmin hCF) (mul_nonneg hCF (hb k)) (mul_nonneg (abs_nonneg _) (sq_nonneg _))
    · have e : ∑ k ∈ K, |CR| * CF * (1 + Site.norm k) ^ 2 * blockClipBound M k * cubeNormSq a n p =
          |CR| * CF * (∑ k ∈ K, (1 + Site.norm k) ^ 2 * blockClipBound M k) * cubeNormSq a n p := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [e, hX, mul_assoc (|CR| * CF) S]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS M hM K) (mul_nonneg (abs_nonneg _) hCF))
        (cubeNormSq_nonneg a n p)
  have hz : ∀ t : Site, pairSum J (cubeBox a n t L) (fun _ _ => R) (p - p) = 0 := fun t => by
    rw [sub_self]
    exact finsum_eq_zero_of_forall_eq_zero fun _ => term_zero
  have hd : ∀ t : Site, pairSum J (cubeBox a n t L) (fun _ _ => R) (p + p) =
      4 * pairSum J (cubeBox a n t L) (fun _ _ => R) p := fun t => by
    unfold pairSum
    rw [← smul_eq_mul, smul_finsum]
    exact finsum_congr fun _ => term_double
  have hsplit : cubeQuadB cf a n J R p - cubeDiagForm cf (cube a n) p = ((L : ℝ) ^ 3)⁻¹ *
      ∑ t ∈ partitionTranslates L, J ^ (-2 : ℝ) * ((pairSum J (cubeBox a n t L) (fun _ _ => R) (p + p) -
        pairSum J (cubeBox a n t L) (fun _ _ => R) (p - p)) / 4) := by
    have e : ∀ t : Site, (pairSum J (cubeBox a n t L) (fun _ _ => R) (p + p) -
        pairSum J (cubeBox a n t L) (fun _ _ => R) (p - p)) / 4 = pairSum J (cubeBox a n t L) (fun _ _ => R) p :=
      fun t => by
        rw [hz, hd, sub_zero]
        ring
    simp only [e, ← Finset.mul_sum]
    change cubeDiagForm cf (cube a n) p + J ^ (-2 : ℝ) * ((L : ℝ) ^ 3)⁻¹ *
      (∑ t ∈ partitionTranslates L, pairSum J (cubeBox a n t L) (fun _ _ => R) p) - _ = _
    ring
  have hcard : (partitionTranslates L).card = L ^ 3 := by
    unfold partitionTranslates
    rw [Fintype.card_piFinset]
    simp
  have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 hL0) 3
  have hfinal : |cubeQuadB cf a n J R p - cubeDiagForm cf (cube a n) p| ≤ X := by
    rw [hsplit, abs_mul, abs_of_pos (inv_pos.2 hL3), inv_mul_le_iff₀ hL3]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ => hone t).trans_eq ?_)
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow]
  refine hfinal.trans_eq ?_
  rw [hX]
  ring

/-- The bounds for `B^Λ` once the error is below `c_*/2`. -/
lemma cube_elliptic {cstar ε : ℝ} {cf : Cond} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hlow : ∀ x i, cstar ≤ cf x i)
    (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (hε : ε ≤ cstar / 2) {a : Site} {n : ℕ} {J : ℝ} {R : Site → Site → ℝ}
    {p : EdgeScalarField Site}
    (h : |cubeQuadB cf a n J R p - cubeDiagForm cf (cube a n) p| ≤ ε * cubeNormSq a n p) :
    cstar / 2 * cubeNormSq a n p ≤ cubeFormB cf a n J R p p ∧ cubeFormB cf a n J R p p ≤ 2 * cubeNormSq a n p := by
  have hz : ∀ t : Site, pairSum J (cubeBox a n t ⌈J⌉₊) (fun _ _ => R) 0 = 0 := fun t =>
    finsum_eq_zero_of_forall_eq_zero fun _ => term_zero
  have hq : ∀ q, cubeQuadB cf a n J R q = cubeDiagForm cf (cube a n) q + J ^ (-2 : ℝ) * ((⌈J⌉₊ : ℝ) ^ 3)⁻¹ *
      ∑ t ∈ partitionTranslates ⌈J⌉₊, pairSum J (cubeBox a n t ⌈J⌉₊) (fun _ _ => R) q := fun _ => rfl
  have hd : cubeQuadB cf a n J R (p + p) = 4 * cubeQuadB cf a n J R p := by
    have h1 : cubeDiagForm cf (cube a n) (p + p) = 4 * cubeDiagForm cf (cube a n) p := by
      unfold cubeDiagForm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_add, Finset.mul_sum]
      refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) (by simp only [Pi.add_apply]; ring)
      split_ifs
      · simp only [Pi.add_apply]
        ring
      · rw [mul_zero]
    have h2 : ∀ t, pairSum J (cubeBox a n t ⌈J⌉₊) (fun _ _ => R) (p + p) =
        4 * pairSum J (cubeBox a n t ⌈J⌉₊) (fun _ _ => R) p := fun t => by
      unfold pairSum
      rw [← smul_eq_mul, smul_finsum]
      exact finsum_congr fun _ => term_double
    rw [hq, hq, h1]
    simp only [h2, ← Finset.mul_sum]
    ring
  have h0 : cubeQuadB cf a n J R 0 = 0 := by
    have h1 : cubeDiagForm cf (cube a n) 0 = 0 := by
      unfold cubeDiagForm
      simp
    rw [hq, h1]
    simp only [hz, Finset.sum_const_zero, mul_zero, add_zero]
  have hself : cubeFormB cf a n J R p p = cubeQuadB cf a n J R p := by
    unfold cubeFormB polarize
    rw [hd, sub_self, h0]
    ring
  obtain ⟨d1, d2⟩ := cubeDiag_bounds hc0.le (hc1.trans (by norm_num)) hlow hdeg a n p
  have hN := cubeNormSq_nonneg a n p
  obtain ⟨e1, e2⟩ := abs_le.1 (h.trans (mul_le_mul_of_nonneg_right hε hN))
  have hcN : cstar * cubeNormSq a n p ≤ cubeNormSq a n p :=
    mul_le_of_le_one_left hN (hc1.trans (by norm_num))
  rw [hself]
  constructor <;> linarith only [d1, d2, e1, e2, hcN, hN]

end QD.EllipticClaim
