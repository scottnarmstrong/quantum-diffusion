module

public import QD.Proofs.EllipticClaim.Lattice
public import QD.Proofs.EllipticClaim.Pairs
public import QD.Statements.M11.M11Reconstruction
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# `EllipticClaim`: the stationary operator `B_J` (§16.3)

The bounds (16.18) from Lemma 16.6 and the clipping, the symmetry, the range, the input radius and the
translation covariance.
-/

public section

open scoped Matrix

namespace QD.EllipticClaim

open QD.Lib.MeansSeen

variable {M : ℕ} {J E : ℝ} {sol : UpperSolMap M} {ω : Input M}

/-- The form of `diag(c, 1)` on `ℤ³`. -/
@[expose] noncomputable def diagQ (c : Cond) (q : EdgeScalarField Site) : ℝ :=
  ∑ᶠ x : Site, ((∑ i : Fin 3, c x i * q x (some i) ^ 2) + q x none ^ 2)

private lemma statQuad_eq (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (q : EdgeScalarField Site) :
    statQuadB sol E J ω q = diagQ ω.1 q + J ^ (-2 : ℝ) * ((⌈J⌉₊ : ℝ) ^ 3)⁻¹ *
      ∑ t ∈ partitionTranslates ⌈J⌉₊, pairSum J (latticeBox t ⌈J⌉₊) (statBlock sol E J ω t) q :=
  rfl

private lemma statQuad_sub_comm (p p' : EdgeScalarField Site) :
    statQuadB sol E J ω (p - p') = statQuadB sol E J ω (p' - p) := by
  have h1 : diagQ ω.1 (p - p') = diagQ ω.1 (p' - p) :=
    finsum_congr fun x => by
      simp only [Pi.sub_apply]
      exact congrArg₂ _ (Finset.sum_congr rfl fun i _ => by ring) (by ring)
  rw [statQuad_eq, statQuad_eq, h1]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun t _ => finsum_congr fun mm => term_sub_comm))

lemma statKernel_symm (x : Site) (a : Option (Fin 3)) (y : Site) (b : Option (Fin 3)) :
    statKernel sol E J ω x a y b = statKernel sol E J ω y b x a := by
  unfold statKernel statFormB polarize
  rw [add_comm (unitField x a), statQuad_sub_comm]

private lemma statQuad_double (p : EdgeScalarField Site) :
    statQuadB sol E J ω (p + p) = 4 * statQuadB sol E J ω p := by
  have h1 : diagQ ω.1 (p + p) = 4 * diagQ ω.1 p := by
    unfold diagQ
    rw [← smul_eq_mul, smul_finsum]
    refine finsum_congr fun x => ?_
    simp only [Pi.add_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    exact congrArg₂ _ (Finset.sum_congr rfl fun i _ => by ring) (by ring)
  have h2 : ∀ t, pairSum J (latticeBox t ⌈J⌉₊) (statBlock sol E J ω t) (p + p) =
      4 * pairSum J (latticeBox t ⌈J⌉₊) (statBlock sol E J ω t) p := fun t => by
    unfold pairSum
    rw [← smul_eq_mul, smul_finsum]
    exact finsum_congr fun mm => term_double
  rw [statQuad_eq, statQuad_eq, h1]
  simp only [h2, ← Finset.mul_sum]
  ring

private lemma statQuad_zero : statQuadB sol E J ω 0 = 0 := by
  have h := statQuad_double (sol := sol) (E := E) (J := J) (ω := ω) 0
  rw [add_zero] at h
  linarith only [h]

lemma statForm_self (p : EdgeScalarField Site) : statFormB sol E J ω p p = statQuadB sol E J ω p := by
  unfold statFormB polarize
  rw [statQuad_double, sub_self, statQuad_zero]
  ring

/-! ### Finitely supported fields -/

/-- A field with finitely many sites in its support vanishes off a finite set. -/
lemma exists_support {p : EdgeScalarField Site} (hp : (Function.support fun x => ∑ c, p x c ^ 2).Finite) :
    ∃ S : Finset Site, ∀ x ∉ S, ∀ c, p x c = 0 := by
  refine ⟨hp.toFinset, fun x hx c => ?_⟩
  rw [Set.Finite.mem_toFinset, Function.notMem_support] at hx
  exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hx c (Finset.mem_univ c))

private lemma finsum_on {S : Finset Site} (f : Site → ℝ) (h : ∀ x ∉ S, f x = 0) : ∑ᶠ x, f x = ∑ x ∈ S, f x :=
  finsum_eq_sum_of_support_subset _ fun x hx => by
    by_contra hc
    exact hx (h x hc)

private lemma diag_polar (c : Cond) {p p' : EdgeScalarField Site} {S : Finset Site} (hp : ∀ x ∉ S, ∀ a, p x a = 0)
    (hp' : ∀ x ∉ S, ∀ a, p' x a = 0) :
    (diagQ c (p + p') - diagQ c (p - p')) / 4 =
      ∑ᶠ x : Site, ((∑ i : Fin 3, c x i * p x (some i) * p' x (some i)) + p x none * p' x none) := by
  unfold diagQ
  rw [finsum_on (S := S), finsum_on (S := S), finsum_on (S := S), ← Finset.sum_sub_distrib, Finset.sum_div]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.add_apply, Pi.sub_apply, Fin.sum_univ_three]
    ring
  all_goals
    intro x hx
    simp [hp x hx, hp' x hx]

/-- The diagonal form is comparable with the `ℓ²` norm under (C3). -/
lemma diag_bounds {cstar : ℝ} {c : Cond} (hc0 : 0 ≤ cstar) (hc1 : cstar ≤ 1 / 2) (hlow : ∀ x i, cstar ≤ c x i)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {p : EdgeScalarField Site}
    (hp : (Function.support fun x => ∑ a, p x a ^ 2).Finite) :
    cstar * (∑ᶠ x : Site, ∑ a, p x a ^ 2) ≤ diagQ c p ∧ diagQ c p ≤ ∑ᶠ x : Site, ∑ a, p x a ^ 2 := by
  obtain ⟨S, hS⟩ := exists_support hp
  have hup : ∀ x i, c x i ≤ 1 / 2 := by
    intro x i
    have h : c x i + c (x - coordVec i) i ≤ c.degree x :=
      Finset.single_le_sum (f := fun j => c x j + c (x - coordVec j) j)
        (fun j _ => add_nonneg (hc0.trans (hlow _ _)) (hc0.trans (hlow _ _))) (Finset.mem_univ i)
    linarith only [h, hdeg x, hc0.trans (hlow (x - coordVec i) i)]
  unfold diagQ
  rw [finsum_on (S := S), finsum_on (S := S), Finset.mul_sum]
  · constructor
    all_goals
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Fintype.sum_option]
    · rw [mul_add, Finset.mul_sum, add_comm]
      exact add_le_add (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlow x i) (sq_nonneg _))
        (mul_le_of_le_one_left (sq_nonneg _) (hc1.trans (by norm_num)))
    · rw [add_comm]
      exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
        mul_le_of_le_one_left (sq_nonneg _) ((hup x i).trans (by norm_num)))
  all_goals
    intro x hx
    simp [hS x hx]

/-! ### The terms which a finitely supported field sees -/

private lemma block_far {t m m' : Site} (h : J ^ (0.1 : ℝ) < (supDist m' m : ℝ)) :
    statBlock sol E J ω t m m' = fun _ _ => 0 :=
  ite_eq_left h

private lemma far_of_notMem {m m' : Site} {N : ℤ} (hN : J ^ (0.1 : ℝ) ≤ N)
    (h : m' - m ∉ Finset.Icc (fun _ => -N : Site) fun _ => N) : J ^ (0.1 : ℝ) < (supDist m' m : ℝ) := by
  by_contra hc
  refine h (Finset.mem_Icc.2 ?_)
  have key : ∀ i, |m' i - m i| ≤ N := by
    intro i
    have h1 : (m' i - m i).natAbs ≤ supDist m' m := Finset.le_sup (f := fun i => (m' i - m i).natAbs) (Finset.mem_univ i)
    have h2 : ((supDist m' m : ℕ) : ℝ) ≤ N := (not_lt.1 hc).trans hN
    have h3 : ((supDist m' m : ℕ) : ℤ) ≤ N := by exact_mod_cast h2
    rw [Int.abs_eq_natAbs]
    exact (Int.ofNat_le.2 h1).trans h3
  exact ⟨fun i => (abs_le.1 (key i)).1, fun i => (abs_le.1 (key i)).2⟩

/-- The terms which see a field supported on `S` form a finite set, which does not depend on the inputs. -/
private lemma exists_seen (J : ℝ) (t : Site) (L : ℕ) (S : Finset Site) :
    ∃ F K : Finset Site, ∀ (sol : UpperSolMap M) (E : ℝ) (ω : Input M) (q : EdgeScalarField Site),
      (∀ x ∉ S, ∀ a, q x a = 0) → ∀ m m', m ∉ F ∨ m' - m ∉ K →
        meansTerm J (latticeBox t L) (statBlock sol E J ω t m m') q m m' = 0 := by
  set N := ⌈J ^ (0.1 : ℝ)⌉ with hN
  set K := Finset.Icc (fun _ => -N : Site) fun _ => N with hK
  refine ⟨(S ×ˢ K).image fun a => boxIndex t L a.1 - a.2, K, fun sol E ω q hq m m' h => ?_⟩
  by_cases hk : m' - m ∈ K
  swap
  · rw [block_far (far_of_notMem (Int.le_ceil _) (hN ▸ hk))]
    exact term_zero_block
  have hm := h.resolve_right (not_not.2 hk)
  refine term_unseen fun c hc x hx => funext fun a => ?_
  by_contra hne
  have hxS : x ∈ S := by
    by_contra hxS
    exact hne (hq x hxS a)
  refine hm (Finset.mem_image.2 ⟨(x, c - m), Finset.mem_product.2 ⟨hxS, ?_⟩, ?_⟩)
  · rw [hK, Finset.mem_Icc] at hk ⊢
    constructor
    all_goals
      intro i
      have h1 := hk.1 i
      have h2 := hk.2 i
      have h3 := (hc i).1
      have h4 := (hc i).2
      simp only [Pi.sub_apply] at h1 h2 ⊢
      omega
  · rw [boxIndex_of_mem hx, sub_sub_cancel]

/-! ### The bounds (16.18) -/

private lemma block_bound (hM : 1 ≤ M) (t m k : Site) :
    matOpNorm (Matrix.of fun x y : (latticeBox t ⌈J⌉₊ m ∪ latticeBox t ⌈J⌉₊ (m + k) : Finset Site) =>
      if x.1 ∈ latticeBox t ⌈J⌉₊ m ∧ y.1 ∈ latticeBox t ⌈J⌉₊ (m + k) then
        statBlock sol E J ω t (boxIndex t ⌈J⌉₊ x.1) (boxIndex t ⌈J⌉₊ y.1) x.1 y.1 else 0) ≤ blockClipBound M k := by
  set L := ⌈J⌉₊ with hL
  set Q := latticeBox t L m with hQ
  set Q' := latticeBox t L (m + k) with hQ'
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM
  have hb : 0 ≤ blockClipBound M k := by
    refine mul_nonneg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hM1))
      (le_min (Real.rpow_nonneg (Nat.cast_nonneg M) _) (Real.rpow_nonneg ?_ _))
    exact add_nonneg zero_le_one (QD.Lib.ResponseWeight.site_norm_nonneg k)
  have key : ∀ (Λ' : Finset Site) (B : Matrix Λ' Λ' ℝ), matOpNorm B ≤ blockClipBound M k →
      (∀ a b : Λ', ¬(a.1 ∈ Q ∧ b.1 ∈ Q') → B a b = 0) →
      (∀ x ∈ Q, ∀ y ∈ Q', statBlock sol E J ω t m (m + k) x y = matOnSites B x y) →
      matOpNorm (Matrix.of fun x y : (Q ∪ Q' : Finset Site) => if x.1 ∈ Q ∧ y.1 ∈ Q' then
        statBlock sol E J ω t (boxIndex t L x.1) (boxIndex t L y.1) x.1 y.1 else 0) ≤ blockClipBound M k := by
    intro Λ' B hB hsupp heq
    have hentry : ∀ x y : (Q ∪ Q' : Finset Site), (Matrix.of fun x y : (Q ∪ Q' : Finset Site) =>
        if x.1 ∈ Q ∧ y.1 ∈ Q' then
          statBlock sol E J ω t (boxIndex t L x.1) (boxIndex t L y.1) x.1 y.1 else 0) x y =
        if x.1 ∈ Q ∧ y.1 ∈ Q' then matOnSites B x.1 y.1 else 0 := by
      intro x y
      rw [Matrix.of_apply]
      split_ifs with h
      · rw [boxIndex_of_mem h.1, boxIndex_of_mem h.2, heq _ h.1 _ h.2]
      · rfl
    refine le_trans (matOpNorm_le_of_re (i := Subtype.val) (j := Subtype.val) Subtype.val_injective
      Subtype.val_injective _ B (fun x y a b ha hb' => ?_) fun x y h => ?_) hB
    · rw [hentry, RCLike.re_to_real]
      have e : matOnSites B x.1 y.1 = B a b := by
        rw [← ha, ← hb']
        unfold matOnSites
        rw [dite_eq_left a.2, dite_eq_left b.2]
      split_ifs with h
      · exact e
      · exact (hsupp a b (by rwa [ha, hb'])).symm
    · rw [hentry]
      have e : matOnSites B x.1 y.1 = 0 := by
        unfold matOnSites
        rcases h with h | h
        · exact dite_eq_right fun hx => h ⟨_, hx⟩ rfl
        · split_ifs with hx hy
          exacts [absurd rfl (h ⟨_, hy⟩), rfl, rfl]
      rw [e, ite_self]
  by_cases hfar : J ^ (0.1 : ℝ) < (supDist (m + k) m : ℝ)
  · refine key ∅ 0 ?_ (fun _ _ _ => rfl) fun x _ y _ => ?_
    · have h0 : matOpNorm (0 : Matrix (∅ : Finset Site) (∅ : Finset Site) ℝ) = 0 := by
        unfold matOpNorm
        rw [map_zero, norm_zero]
      rw [h0]
      exact hb
    · rw [block_far hfar]
      unfold matOnSites
      rw [dite_eq_right (Finset.notMem_empty _)]
  by_cases hor : m = m + k ∨ LexLT m (m + k)
  · refine key _ (radialClip (blockClipBound M (m + k - m)) (fun a b => if a.1 ∈ latticeBox t L m ∧
        b.1 ∈ latticeBox t L (m + k) then auxRemainder sol E J ω (auxCube J fun i =>
          (t i : ℝ) + L * (((m i : ℝ) + (m + k) i) / 2) + ((L : ℝ) - 1) / 2) a b else 0)) ?_ (fun a b h => ?_)
      fun x _ y _ => ?_
    · rw [add_sub_cancel_left]
      exact matOpNorm_radialClip_le hb _
    · exact radialClip_apply_eq_zero _ _ (ite_eq_right h)
    · unfold statBlock
      rw [ite_eq_right hfar, ite_eq_left hor]
      rfl
  · set B' : Matrix (auxCube J fun i => (t i : ℝ) + L * ((((m + k) i : ℝ) + m i) / 2) + ((L : ℝ) - 1) / 2)
        (auxCube J fun i => (t i : ℝ) + L * ((((m + k) i : ℝ) + m i) / 2) + ((L : ℝ) - 1) / 2) ℝ :=
      radialClip (blockClipBound M (m - (m + k))) (fun a b => if a.1 ∈ latticeBox t L (m + k) ∧
        b.1 ∈ latticeBox t L m then auxRemainder sol E J ω (auxCube J fun i =>
          (t i : ℝ) + L * ((((m + k) i : ℝ) + m i) / 2) + ((L : ℝ) - 1) / 2) a b else 0) with hB'
    refine key _ B'.transpose ?_ (fun a b h => ?_) fun x _ y _ => ?_
    · have e : blockClipBound M (m - (m + k)) = blockClipBound M k := by
        rw [sub_add_cancel_left]
        unfold blockClipBound
        rw [site_norm_neg]
      rw [matOpNorm_transpose, hB', e]
      exact matOpNorm_radialClip_le hb _
    · rw [Matrix.transpose_apply, hB']
      exact radialClip_apply_eq_zero _ _ (ite_eq_right fun h' => h ⟨h'.2, h'.1⟩)
    · have e : statBlock sol E J ω t m (m + k) x y = matOnSites B' y x := by
        unfold statBlock
        rw [ite_eq_right hfar, ite_eq_right hor]
        rfl
      rw [e]
      unfold matOnSites
      split_ifs <;> rfl

/-- **(16.18)**, first bound, for finitely supported fields. -/
lemma exists_stat_bound (hR : QD.M11Reconstruction.Stmt) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ), 1 ≤ M → ∀ (J E : ℝ), 1 ≤ J → ∀ (sol : UpperSolMap M) (ω : Input M)
      (p p' : EdgeScalarField Site), (Function.support fun x => ∑ c, p x c ^ 2).Finite →
      (Function.support fun x => ∑ c, p' x c ^ 2).Finite →
      |statFormB sol E J ω p p' -
          ∑ᶠ x : Site, ((∑ i : Fin 3, ω.1 x i * p x (some i) * p' x (some i)) + p x none * p' x none)| ≤
        C * (M : ℝ) ^ (-(0.389 : ℝ)) * √(∑ᶠ x : Site, ∑ c, p x c ^ 2) * √(∑ᶠ x : Site, ∑ c, p' x c ^ 2) := by
  obtain ⟨CR, hCR⟩ := hR
  obtain ⟨S, hS0, hS⟩ := sum_clip_le
  refine ⟨|CR| * S, mul_nonneg (abs_nonneg _) hS0, fun M hM J E hJ sol ω p p' hp hp' => ?_⟩
  set np := √(∑ᶠ x : Site, ∑ c, p x c ^ 2) with hnp
  set np' := √(∑ᶠ x : Site, ∑ c, p' x c ^ 2) with hnp'
  set L := ⌈J⌉₊ with hL
  have hL0 : 0 < L := Nat.ceil_pos.2 (zero_lt_one.trans_le hJ)
  obtain ⟨s, hs⟩ := exists_support hp
  obtain ⟨s', hs'⟩ := exists_support hp'
  set X := |CR| * S * (M : ℝ) ^ (-(0.389 : ℝ)) * np * np' with hX
  have hone : ∀ t : Site, |J ^ (-2 : ℝ) * ((pairSum J (latticeBox t L) (statBlock sol E J ω t) (p + p') -
      pairSum J (latticeBox t L) (statBlock sol E J ω t) (p - p')) / 4)| ≤ X := by
    intro t
    obtain ⟨F, K, hseen⟩ := exists_seen (M := M) J t L (s ∪ s')
    have hsupp : ∀ q, q = p + p' ∨ q = p - p' → ∀ x ∉ s ∪ s', ∀ a, q x a = 0 := by
      intro q hq x hx a
      rw [Finset.mem_union, not_or] at hx
      rcases hq with rfl | rfl <;> simp [hs x hx.1, hs' x hx.2]
    set R : Site → Site → ℝ := fun x y => statBlock sol E J ω t (boxIndex t L x) (boxIndex t L y) x y with hRdef
    refine (pair_polar_le (R := R) (F := F) (K := K) (fun m m' x hx y hy => ?_)
      (fun q hq => hseen sol E ω q (hsupp q hq)) (fun k => |CR| * (1 + Site.norm k) ^ 2 * blockClipBound M k * np * np')
      fun k _ => ?_).trans ?_
    · change statBlock sol E J ω t (boxIndex t L x) (boxIndex t L y) x y = _
      rw [boxIndex_of_mem hx, boxIndex_of_mem hy]
    · have h := (hCR J hJ t k R (blockClipBound M k)).2 (fun m => block_bound hM t m k) p p' hp hp'
      have hb : 0 ≤ blockClipBound M k := by
        have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM
        refine mul_nonneg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hM1))
          (le_min (Real.rpow_nonneg (Nat.cast_nonneg M) _) (Real.rpow_nonneg ?_ _))
        exact add_nonneg zero_le_one (QD.Lib.ResponseWeight.site_norm_nonneg k)
      refine h.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)) hb) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    · have e : ∑ k ∈ K, |CR| * (1 + Site.norm k) ^ 2 * blockClipBound M k * np * np' =
          |CR| * (∑ k ∈ K, (1 + Site.norm k) ^ 2 * blockClipBound M k) * np * np' := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [e, hX, mul_assoc |CR| S]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hS M hM K) (abs_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hdiag := diag_polar ω.1 (p := p) (p' := p') (S := s ∪ s')
    (fun x hx a => hs x (fun h => hx (Finset.mem_union_left _ h)) a)
    (fun x hx a => hs' x (fun h => hx (Finset.mem_union_right _ h)) a)
  have hsplit : statFormB sol E J ω p p' -
      ∑ᶠ x : Site, ((∑ i : Fin 3, ω.1 x i * p x (some i) * p' x (some i)) + p x none * p' x none) =
      ((L : ℝ) ^ 3)⁻¹ * ∑ t ∈ partitionTranslates L, J ^ (-2 : ℝ) *
        ((pairSum J (latticeBox t L) (statBlock sol E J ω t) (p + p') -
          pairSum J (latticeBox t L) (statBlock sol E J ω t) (p - p')) / 4) := by
    rw [← hdiag]
    unfold statFormB polarize
    rw [statQuad_eq, statQuad_eq, ← hL, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib]
    ring
  have hcard : (partitionTranslates L).card = L ^ 3 := by
    unfold partitionTranslates
    rw [Fintype.card_piFinset]
    simp
  have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 hL0) 3
  rw [hsplit, abs_mul, abs_of_pos (inv_pos.2 hL3), inv_mul_le_iff₀ hL3]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ => hone t).trans_eq ?_)
  rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow]

/-! ### The range -/

private lemma unit_unseen {t m m' x : Site} {L : ℕ} (a : Option (Fin 3))
    (h : ∀ c, Btw m m' c → x ∉ latticeBox t L c) : Unseen (latticeBox t L) m m' (unitField x a) :=
  fun c hc u hu => funext fun b => by
    change (if u = x ∧ b = a then (1 : ℝ) else 0) = 0
    exact ite_eq_right fun e : u = x ∧ b = a => h c hc (e.1 ▸ hu)

lemma statKernel_range (hJ : 18 ≤ J) (x : Site) (a : Option (Fin 3)) (y : Site) (b : Option (Fin 3))
    (hxy : J ^ (101 : ℝ) < (supDist x y : ℝ)) : statKernel sol E J ω x a y b = 0 := by
  obtain ⟨f1, f2, -⟩ := length_facts hJ
  have hne : x ≠ y := by
    rintro rfl
    have h0 : supDist x x = 0 := by simp [supDist]
    rw [h0, Nat.cast_zero] at hxy
    exact absurd hxy (not_lt.2 (Real.rpow_nonneg (le_trans (by norm_num) hJ) _))
  set p := unitField x a with hp
  set p' := unitField y b with hp'
  have h1 : diagQ ω.1 (p + p') = diagQ ω.1 (p - p') := by
    refine finsum_congr fun u => ?_
    have h0 : ∀ c, p u c = 0 ∨ p' u c = 0 := by
      intro c
      by_cases h : u = x
      · exact Or.inr (ite_eq_right fun e : u = y ∧ c = b => hne (h.symm.trans e.1))
      · exact Or.inl (ite_eq_right fun e : u = x ∧ c = a => h e.1)
    have hsq : ∀ c, (p + p') u c ^ 2 = (p - p') u c ^ 2 := fun c => by
      rcases h0 c with h | h <;> simp [h]
    simp only [hsq]
  have h2 : ∀ t, pairSum J (latticeBox t ⌈J⌉₊) (statBlock sol E J ω t) (p + p') =
      pairSum J (latticeBox t ⌈J⌉₊) (statBlock sol E J ω t) (p - p') := by
    intro t
    refine finsum_congr fun mm => ?_
    by_cases hfar : J ^ (0.1 : ℝ) < (supDist mm.2 mm.1 : ℝ)
    · rw [block_far hfar, term_zero_block, term_zero_block]
    refine term_polar_unseen ?_
    by_contra hc
    rw [not_or] at hc
    have seen : ∀ (w : Site) (d : Option (Fin 3)), ¬Unseen (latticeBox t ⌈J⌉₊) mm.1 mm.2 (unitField w d) →
        ∀ i, |(w i : ℝ) - ((t i : ℝ) + ⌈J⌉₊ * (((mm.1 i : ℝ) + mm.2 i) / 2) + ((⌈J⌉₊ : ℝ) - 1) / 2)| ≤ 4 * J ^ 2 := by
      intro w d hw i
      by_contra hfail
      refine hw (unit_unseen d fun c hc' hmem => hfail ?_)
      exact (near_centre hmem hc' (not_lt.1 hfar) i).trans f1
    have hb : ∀ i, (((x i - y i).natAbs : ℕ) : ℝ) ≤ 8 * J ^ 2 := by
      intro i
      obtain ⟨a1, a2⟩ := abs_le.1 (seen x a hc.1 i)
      obtain ⟨b1, b2⟩ := abs_le.1 (seen y b hc.2 i)
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, abs_le]
      constructor <;> linarith only [a1, a2, b1, b2]
    have hsup : (supDist x y : ℝ) ≤ 8 * J ^ 2 := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (x i - y i).natAbs
      unfold supDist
      rw [hi]
      exact hb i
    exact absurd hxy (not_lt.2 (hsup.trans f2))
  unfold statKernel statFormB polarize
  rw [← hp, ← hp', statQuad_eq, statQuad_eq, h1]
  simp only [h2, sub_self, zero_div]

/-! ### The input radius -/

lemma stat_inputRadius (hM : 0 < M) (hJ : 18 ≤ J) (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol)
    (hc0 : ∀ x j, 0 ≤ ω.1 x j) (hdeg : ∀ x, ω.1.degree x ≤ 1 / 2) (x : Site) (ω' : Input M)
    (hω : InputsAgreeNear (J ^ (101 : ℝ)) x ω ω') :
    (∀ a y b, statKernel sol E J ω x a y b = statKernel sol E J ω' x a y b) ∧
      auxMass sol E J ω x = auxMass sol E J ω' x := by
  obtain ⟨f1, -, f3⟩ := length_facts hJ
  have hJ1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hJ
  have hJ0 : (0 : ℝ) < J := zero_lt_one.trans_le hJ1
  have hcarry : ∀ p : Fin 3 → ℝ, (∀ i, |p i - x i| ≤ 4 * J ^ 2) → Carries 0 (auxCube J p) ω ω' := fun p hp =>
    carries_of_near hω fun u hu => (norm_sub_le_of_mem_auxCube hJ0 hp hu).trans f3
  constructor
  swap
  · have h0 : ∀ i : Fin 3, |((x i : ℤ) : ℝ) - x i| ≤ 4 * J ^ 2 := fun i => by
      rw [sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (sq_nonneg _)
    have h := auxMass_carried (z := 0) hM hJ1 hsol hc0 hdeg (x := x) (hcarry _ h0)
    rw [add_zero] at h
    exact h.symm
  intro a y b
  set p := unitField x a with hp
  set p' := unitField y b with hp'
  -- the diagonal part
  have hsupp : ∀ q, q = p + p' ∨ q = p - p' → ∀ u ∉ ({x, y} : Finset Site), ∀ c, q u c = 0 := by
    intro q hq u hu c
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    have h1 : p u c = 0 := ite_eq_right fun e : u = x ∧ c = a => hu.1 e.1
    have h2 : p' u c = 0 := ite_eq_right fun e : u = y ∧ c = b => hu.2 e.1
    rcases hq with rfl | rfl <;> simp [h1, h2]
  have h1 : diagQ ω.1 (p + p') - diagQ ω.1 (p - p') = diagQ ω'.1 (p + p') - diagQ ω'.1 (p - p') := by
    have e : ∀ c : Cond, ∀ q, q = p + p' ∨ q = p - p' → diagQ c q =
        ∑ u ∈ ({x, y} : Finset Site), ((∑ i : Fin 3, c u i * q u (some i) ^ 2) + q u none ^ 2) := fun c q hq =>
      finsum_on _ fun u hu => by simp [hsupp q hq u hu]
    rw [e _ _ (Or.inl rfl), e _ _ (Or.inr rfl), e _ _ (Or.inl rfl), e _ _ (Or.inr rfl), ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u = x
    · have hc : ∀ i, ω.1 u i = ω'.1 u i := fun i => by
        refine hω.1 u i (Or.inl ?_)
        have h0 : Site.norm (u - x) = 0 := by
          have e0 : Site.toE (0 : Site) = 0 := by
            unfold Site.toE
            rw [← WithLp.toLp_zero]
            congr 1
            funext j
            simp
          rw [hu, sub_self]
          unfold Site.norm
          rw [e0, norm_zero]
        rw [h0]
        exact Real.rpow_nonneg hJ0.le _
      simp only [hc]
    · have hsq : ∀ c, (p + p') u c ^ 2 = (p - p') u c ^ 2 := fun c => by
        have h : p u c = 0 := ite_eq_right fun e : u = x ∧ c = a => hu e.1
        simp [h]
      simp only [hsq, sub_self]
  -- the pairs of boxes
  have h2 : ∀ t, pairSum J (latticeBox t ⌈J⌉₊) (statBlock sol E J ω t) (p + p') -
      pairSum J (latticeBox t ⌈J⌉₊) (statBlock sol E J ω t) (p - p') =
      pairSum J (latticeBox t ⌈J⌉₊) (statBlock sol E J ω' t) (p + p') -
      pairSum J (latticeBox t ⌈J⌉₊) (statBlock sol E J ω' t) (p - p') := by
    intro t
    obtain ⟨F, K, hseen⟩ := exists_seen (M := M) J t ⌈J⌉₊ {x, y}
    rw [pairSum_eq_sum (hseen sol E ω _ (hsupp _ (Or.inl rfl))), pairSum_eq_sum (hseen sol E ω _ (hsupp _ (Or.inr rfl))),
      pairSum_eq_sum (hseen sol E ω' _ (hsupp _ (Or.inl rfl))),
      pairSum_eq_sum (hseen sol E ω' _ (hsupp _ (Or.inr rfl)))]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
    by_cases hx : Unseen (latticeBox t ⌈J⌉₊) m (m + k) p
    · rw [term_polar_unseen (Or.inl hx), term_polar_unseen (Or.inl hx), sub_self, sub_self]
    have e : statBlock sol E J ω t m (m + k) = statBlock sol E J ω' t m (m + k) := by
      by_cases hfar : J ^ (0.1 : ℝ) < (supDist (m + k) m : ℝ)
      · rw [block_far hfar, block_far hfar]
      have hcentre : ∀ i, |(t i : ℝ) + ⌈J⌉₊ * (((m i : ℝ) + (m + k) i) / 2) + ((⌈J⌉₊ : ℝ) - 1) / 2 - x i| ≤
          4 * J ^ 2 := by
        intro i
        by_contra hfail
        refine hx (unit_unseen a fun c hc hmem => hfail ?_)
        rw [abs_sub_comm]
        exact (near_centre hmem hc (not_lt.1 hfar) i).trans f1
      funext u v
      have h := statBlock_carried (z := 0) (n := 0) (t := t) (t' := t) (m := m) (m' := m + k) hM hJ1 hsol hc0 hdeg
        (fun i => by simp) (Or.inr (hcarry _ hcentre)) u v
      simpa only [add_zero] using h
    rw [e]
  unfold statKernel statFormB polarize
  rw [← hp, ← hp', statQuad_eq, statQuad_eq, statQuad_eq, statQuad_eq]
  have h3 := Finset.sum_congr rfl fun t (_ : t ∈ partitionTranslates ⌈J⌉₊) => h2 t
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h3
  linear_combination (1 / 4 : ℝ) * h1 + (1 / 4 : ℝ) * J ^ (-2 : ℝ) * ((⌈J⌉₊ : ℝ) ^ 3)⁻¹ * h3

end QD.EllipticClaim
