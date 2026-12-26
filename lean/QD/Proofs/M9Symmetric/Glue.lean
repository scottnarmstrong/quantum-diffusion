module

public import QD.Proofs.M9Symmetric.Pairs
public import QD.Proofs.M9Symmetric.Blocks
public import QD.Lib.PathMeans
public import QD.Lib.SlopeBounds

/-!
# (6.31) summed over the offsets (§14.10, proof of Lemma 14.14)

The block decay, the bounds (14.19), the bound of the sum of the block terms, its change when the residuals and mean
differences of the local tests are replaced by multiples `t_{i,Q}` of those of `f'`, and the same change for the mass of `𝒫`.
-/

@[expose] public section

open scoped Matrix

namespace QD.M9Symmetric

open Finset QD.Lib.AltSlopes

variable {J : ℝ} {a₀ : Fin 3 → ℤ} {n : ℕ} {P : (i : Fin 3) → Finpartition (Finset.Icc (a₀ i + 1) (a₀ i + n))}

/-! ### Offsets -/

/-- The offset from the box `I` to the box `I'`. -/
def boff (P : (i : Fin 3) → Finpartition (Finset.Icc (a₀ i + 1) (a₀ i + n))) (I I' : Fin 3 → Finset ℤ) :
    Fin 3 → ℤ :=
  brank P I' - brank P I

lemma boff_injOn_right (hP : IsAuxSidePartitions J a₀ n P) (I : Fin 3 → Finset ℤ) :
    Set.InjOn (boff P I) (auxBoxes P) := fun _ hx _ hy h => brank_inj hP hx hy (sub_left_injective h)

lemma boff_injOn_left (hP : IsAuxSidePartitions J a₀ n P) (I' : Fin 3 → Finset ℤ) :
    Set.InjOn (fun I => boff P I I') (auxBoxes P) := fun _ hx _ hy h => brank_inj hP hx hy (sub_right_injective h)

lemma onorm_zero : onorm 0 = 0 := by
  simp [onorm]

lemma boff_self (I : Fin 3 → Finset ℤ) : onorm (boff P I I) = 0 := by
  rw [boff, sub_self, onorm_zero]

lemma isBoxOffset_iff {I I' : Fin 3 → Finset ℤ} (hI : I ∈ auxBoxes P) (hI' : I' ∈ auxBoxes P) (k : Fin 3 → ℤ) :
    IsBoxOffset P I I' k ↔ boff P I I' = k := by
  constructor
  · intro h
    funext i
    have := (h i).2.2
    simp only [boff, brank, Pi.sub_apply]
    omega
  · intro h i
    refine ⟨mem_parts hI i, mem_parts hI' i, ?_⟩
    have := congrFun h i
    simp only [boff, brank, Pi.sub_apply] at this
    omega

/-- The decay of the blocks of `Y`. -/
lemma norm_blk_decay (Y : Matrix (cube a₀ n) (cube a₀ n) ℝ) {Cdec : ℝ}
    (hblock : ∀ (I I' : Fin 3 → Finset ℤ) (k : Fin 3 → ℤ), IsBoxOffset P I I' k →
      matOpNorm (rectRestrict (productBox I) (productBox I') Y) ≤
        Cdec * (1 + ((Finset.univ.sup fun i => (k i).natAbs : ℕ) : ℝ)) ^ (-200 : ℝ)) :
    ∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P, ‖blk Y (productBox I) (productBox I')‖ ≤ |Cdec| * owt (boff P I I') := by
  intro I hI I' hI'
  rw [norm_blk]
  exact (hblock I I' _ ((isBoxOffset_iff hI hI' _).2 rfl)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (owt_nonneg _))

/-! ### The matrix `𝒫` -/

variable {Λ : Finset (Fin 3 → ℤ)}

lemma norm_blk_le_two {Pm : Matrix Λ Λ ℝ} (hPt : Pmᵀ = Pm) (hP0 : Pm.PosSemidef)
    (hP2 : ((2 : ℝ) • 1 - Pm).PosSemidef) (Q Q' : Finset (Fin 3 → ℤ)) : ‖blk Pm Q Q'‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun g => ?_
  set h := blk Pm Q Q' g with hh
  set f : Λ → ℝ := h.ofLp with hf
  set g' : Λ → ℝ := restr Q' g.ofLp with hg'
  have hfoff : ∀ x : Λ, x.1 ∉ Q → f x = 0 := by
    intro x hx
    rw [hf, hh, blk, Matrix.ofLp_toEuclideanCLM]
    change ∑ y, rectRestrict Q Q' Pm x y * g.ofLp y = 0
    exact sum_eq_zero fun y _ => by simp [rectRestrict, hx]
  have hblk : blk Pm Q Q' g = blk Pm Q Q' (WithLp.toLp 2 g') := by
    refine WithLp.ofLp_injective 2 ?_
    rw [blk, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
    funext x
    refine sum_congr rfl fun y _ => ?_
    change rectRestrict Q Q' Pm x y * g.ofLp y = rectRestrict Q Q' Pm x y * g' y
    by_cases hy : y.1 ∈ Q'
    · rw [hg', restr, ite_eq_left hy]
    · simp [rectRestrict, hy]
  have hsq : ‖h‖ ^ 2 = f ⬝ᵥ (Pm *ᵥ g') := by
    rw [← inner_blk Pm hfoff (fun x hx => restr_off x hx), ← hg', ← hblk, ← hh, hf, WithLp.toLp_ofLp,
      real_inner_self_eq_norm_sq]
  have hg'le : ∑ x, g' x ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [← WithLp.toLp_ofLp 2 g, norm_sq_toLp]
    refine sum_le_sum fun x _ => ?_
    rw [hg', restr]
    split_ifs
    · exact le_rfl
    · rw [zero_pow two_ne_zero]
      exact sq_nonneg _
  have hfsq : ‖h‖ ^ 2 = ∑ x, f x ^ 2 := by
    rw [← norm_sq_toLp, hf, WithLp.toLp_ofLp]
  have h2 : ∀ v : Λ → ℝ, v ⬝ᵥ (Pm *ᵥ v) ≤ 2 * ∑ x, v x ^ 2 := fun v => by
    have := hP2.dotProduct_mulVec_nonneg v
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul] at this
    have e : v ⬝ᵥ v = ∑ x, v x ^ 2 := sum_congr rfl fun x _ => (sq _).symm
    linarith
  have h3 : 0 ≤ ((1 / 2 : ℝ) • f - g') ⬝ᵥ (Pm *ᵥ ((1 / 2 : ℝ) • f - g')) := by
    have := hP0.dotProduct_mulVec_nonneg ((1 / 2 : ℝ) • f - g')
    rwa [star_trivial] at this
  have h4 : g' ⬝ᵥ (Pm *ᵥ f) = f ⬝ᵥ (Pm *ᵥ g') := Lib.Cplx.dot_symm hPt g' f
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul] at h3
  rw [h4] at h3
  have h5 := h2 f
  have h6 := h2 g'
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _))).1 ?_
  rw [mul_pow]
  linarith

/-- The blocks of a matrix of range `C J` vanish beyond offsets of size `C + 2`, so they decay like the blocks of `Y`. -/
lemma norm_blk_range (hP : IsAuxSidePartitions J a₀ n P) (hJ : 1 ≤ J) {Pm : Matrix (cube a₀ n) (cube a₀ n) ℝ}
    (hPt : Pmᵀ = Pm) (hP0 : Pm.PosSemidef) (hP2 : ((2 : ℝ) • 1 - Pm).PosSemidef) {Crg : ℝ}
    (hrg : ∀ x y : cube a₀ n, Crg * J < supDist x.1 y.1 → Pm x y = 0) :
    ∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P,
      ‖blk Pm (productBox I) (productBox I')‖ ≤ 2 * (|Crg| + 3) ^ (200 : ℝ) * owt (boff P I I') := by
  intro I hI I' hI'
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hK : 0 < |Crg| + 3 := by
    have := abs_nonneg Crg
    linarith
  by_cases hnear : ∃ x y : cube a₀ n, x.1 ∈ productBox I ∧ y.1 ∈ productBox I' ∧ (supDist x.1 y.1 : ℝ) ≤ |Crg| * J
  swap
  · have h0 : blk Pm (productBox I) (productBox I') = 0 := by
      have e : rectRestrict (productBox I) (productBox I') Pm = 0 := by
        ext x y
        rw [rectRestrict, Matrix.of_apply, Matrix.zero_apply]
        split_ifs with h
        swap
        · rfl
        refine hrg x y (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_abs_self _) hJ0.le) ?_)
        exact lt_of_not_ge fun hc => hnear ⟨x, y, h.1, h.2, hc⟩
      rw [blk, e, map_zero]
    rw [h0, norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hK.le _)) (owt_nonneg _)
  obtain ⟨x, y, hx, hy, hd⟩ := hnear
  have hcoord : ∀ i, (((boff P I I' i).natAbs : ℕ) : ℝ) ≤ |Crg| + 2 := by
    intro i
    have h := offset_le_of_supDist hP hJ0 hI hI' hx hy hd i
    have e : (|Crg| * J + 1) / J = |Crg| + 1 / J := by
      field_simp
    have h1 : 1 / J ≤ 1 := by
      rw [div_le_one hJ0]
      exact hJ
    refine h.trans ?_
    rw [e]
    linarith
  have hon : (onorm (boff P I I') : ℝ) ≤ |Crg| + 2 := by
    obtain ⟨i, -, hi⟩ := exists_mem_eq_sup (univ : Finset (Fin 3)) univ_nonempty
      (fun i => (boff P I I' i).natAbs)
    rw [onorm, hi]
    exact hcoord i
  have h1 : 1 ≤ (|Crg| + 3) ^ (200 : ℝ) * owt (boff P I I') := by
    have h2 : (|Crg| + 3) ^ (-200 : ℝ) ≤ owt (boff P I I') :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hK.le (200 : ℝ))
    rwa [← Real.rpow_add hK, add_neg_cancel, Real.rpow_zero] at h3
  refine (norm_blk_le_two hPt hP0 hP2 _ _).trans ?_
  rw [mul_assoc]
  exact le_mul_of_one_le_right zero_le_two h1

/-! ### The bounds (14.19) -/

/-- The residuals of `v` on all boxes, by the Poincaré inequality. -/
lemma sum_res_le (hP : IsAuxSidePartitions J a₀ n P) (v : cube a₀ n → ℝ) :
    ∑ I ∈ auxBoxes P, ‖WithLp.toLp 2 (cellResidual (productBox I) v (smean (productBox I) v))‖ ^ 2 ≤
      3 * (2 * J + 2) ^ 2 * gradSq v := by
  have h1 : ∀ I ∈ auxBoxes P, ‖WithLp.toLp 2 (cellResidual (productBox I) v (smean (productBox I) v))‖ ^ 2 ≤
      3 * (2 * J + 2) ^ 2 * ∑ x ∈ sites (cube a₀ n) (productBox I), ∑ k, edgeGrad v x k ^ 2 := by
    intro I hI
    obtain ⟨lo, hi, hle, hbox, hsub, hs⟩ := box_data hP hI
    have e : ‖WithLp.toLp 2 (cellResidual (productBox I) v (smean (productBox I) v))‖ ^ 2 =
        ∑ x ∈ sites (cube a₀ n) (productBox I), (v x - smean (productBox I) v) ^ 2 := by
      rw [norm_sq_toLp, sites, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      unfold cellResidual
      split_ifs <;> ring
    rw [e, hbox]
    exact sub_poincare hle hsub (fun i => (hs i).2) v
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact sum_boxes_le (auxBoxes P) id (fun I hI => hI) (Set.injOn_id _) _ fun x => sum_nonneg fun _ _ => sq_nonneg _

/-- The mean differences of `v` between boxes at the offset `k`. -/
lemma sum_mean_le (hP : IsAuxSidePartitions J a₀ n P) (hJ : 1 ≤ J) (v : cube a₀ n → ℝ) (k : Fin 3 → ℤ) :
    ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P with boff P I I' = k,
        J ^ 3 * (smean (productBox I') v - smean (productBox I) v) ^ 2 ≤
      500000 * J ^ 2 * gradSq v * (1 + (onorm k : ℝ)) ^ 4 := by
  classical
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hne : ∀ I : Fin 3 → Finset ℤ, ∃ x : Fin 3 → ℤ, I ∈ auxBoxes P → x ∈ productBox I := by
    intro I
    by_cases hI : I ∈ auxBoxes P
    swap
    · exact ⟨0, fun h => absurd h hI⟩
    have h := box_card_ge hP hJ0.le hI
    obtain ⟨x, hx⟩ := card_pos.1 (show 0 < (productBox I).card by
      exact_mod_cast (pow_pos hJ0 3).trans_le h)
    exact ⟨x, fun _ => hx⟩
  choose xQ hxQ using hne
  have hdata : Data (ι := Unit) (a₀ := a₀) (n := n) (fun _ _ => 0) (fun _ => v) v 0 (gradSq v) := by
    refine ⟨le_rfl, fun x y => by simp, le_of_eq ?_⟩
    simp [gradSq]
  have h := hdata.mean_le hP hJ xQ hxQ k
  simp only [univ_unique, sum_singleton, zero_mul, sub_zero, mul_zero, add_zero] at h
  have hfil : ∀ I ∈ auxBoxes P, (auxBoxes P).filter (fun I' => boff P I I' = k) =
      (auxBoxes P).filter (fun I' => IsBoxOffset P I I' k) := fun I hI =>
    filter_congr fun I' hI' => (isBoxOffset_iff hI hI' k).symm
  rw [sum_congr rfl fun I hI => by rw [hfil I hI]]
  refine h.trans ?_
  have hp := plen_le k
  change (plen k : ℝ) ≤ 3 * (1 + (onorm k : ℝ)) at hp
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hp 4
  have h2 : (4 * J + 4) ^ 2 ≤ 64 * J ^ 2 := by
    have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 4 * J + 4) (by linarith : 4 * J + 4 ≤ 8 * J) 2
    linarith
  have hg := gradSq_nonneg v
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 96 by norm_num)) hg
  refine (mul_le_mul h1 h3 (by positivity) (by positivity)).trans ?_
  have h4 : 0 ≤ J ^ 2 * gradSq v * (1 + (onorm k : ℝ)) ^ 4 := by positivity
  have e1 : (3 * (1 + (onorm k : ℝ))) ^ 4 * (96 * (64 * J ^ 2) * gradSq v) =
      497664 * (J ^ 2 * gradSq v * (1 + (onorm k : ℝ)) ^ 4) := by ring
  have e2 : 500000 * J ^ 2 * gradSq v * (1 + (onorm k : ℝ)) ^ 4 =
      500000 * (J ^ 2 * gradSq v * (1 + (onorm k : ℝ)) ^ 4) := by ring
  rw [e1, e2]
  linarith

lemma norm_sq_cst_le (hP : IsAuxSidePartitions J a₀ n P) (hJ : 1 ≤ J) {I : Fin 3 → Finset ℤ} (hI : I ∈ auxBoxes P)
    (c : ℝ) : ‖WithLp.toLp 2 (cst (Λ := cube a₀ n) (productBox I) c)‖ ^ 2 ≤ 64 * (J ^ 3 * c ^ 2) := by
  obtain ⟨lo, hi, -, -, hsub, -⟩ := box_data hP hI
  have hcard : ((sites (cube a₀ n) (productBox I)).card : ℝ) ≤ 64 * J ^ 3 := by
    have h1 : (sites (cube a₀ n) (productBox I)).card ≤ (productBox I).card := by
      refine card_le_card_of_injOn (fun x => x.1) (fun x hx => ?_) Subtype.val_injective.injOn
      exact mem_sites.1 hx
    have h2 : ((productBox I).card : ℝ) ≤ (4 * J) ^ 3 := by
      rw [productBox, Fintype.card_piFinset, Nat.cast_prod]
      refine (prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ =>
        (show ((I i).card : ℝ) ≤ 4 * J from ((hP i (I i) (mem_parts hI i)).2.2).trans (by linarith))).trans_eq ?_
      rw [prod_const, card_univ, Fintype.card_fin]
    have h3 : ((sites (cube a₀ n) (productBox I)).card : ℝ) ≤ ((productBox I).card : ℝ) := by exact_mod_cast h1
    refine (h3.trans h2).trans_eq ?_
    ring
  have e : ‖WithLp.toLp 2 (cst (Λ := cube a₀ n) (productBox I) c)‖ ^ 2 =
      (sites (cube a₀ n) (productBox I)).card * c ^ 2 := by
    rw [norm_sq_toLp, ← nsmul_eq_mul, ← sum_const, sites, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    unfold cst
    split_ifs <;> ring
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)

/-! ### The block terms -/

section Terms

variable {Z : Matrix (cube a₀ n) (cube a₀ n) ℝ} {f : cube a₀ n → ℝ} {u : (Fin 3 → Finset ℤ) → ℝ} {Cd R D : ℝ}

/-- The fiber bounds of the residuals and the constants of `f'`. -/
lemma base_bounds (hP : IsAuxSidePartitions J a₀ n P) (hJ : 1 ≤ J) (hD : 0 ≤ D) (hR0 : 0 ≤ R)
    (hr : ∑ I ∈ auxBoxes P, ‖WithLp.toLp 2 (cellResidual (productBox I) f (u I))‖ ^ 2 ≤ R)
    (hm : ∀ k, ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P with boff P I I' = k, J ^ 3 * (u I' - u I) ^ 2 ≤
      D * (1 + (onorm k : ℝ)) ^ 4) (k : Fin 3 → ℤ) :
    (∑ I ∈ auxBoxes P, ∑ _I' ∈ auxBoxes P with boff P I _I' = k,
        ‖WithLp.toLp 2 (cellResidual (productBox I) f (u I))‖ ^ 2 ≤ (R + 64 * D) * (1 + (onorm k : ℝ)) ^ 4) ∧
      (∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P with boff P I I' = k,
        ‖WithLp.toLp 2 (cellResidual (productBox I') f (u I'))‖ ^ 2 ≤ (R + 64 * D) * (1 + (onorm k : ℝ)) ^ 4) ∧
      (∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P with boff P I I' = k,
        ‖WithLp.toLp 2 (cst (Λ := cube a₀ n) (productBox I) (u I' - u I))‖ ^ 2 ≤
          (R + 64 * D) * (1 + (onorm k : ℝ)) ^ 4) ∧
      ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P with boff P I I' = k,
        ‖WithLp.toLp 2 (cst (Λ := cube a₀ n) (productBox I') (u I' - u I))‖ ^ 2 ≤
          (R + 64 * D) * (1 + (onorm k : ℝ)) ^ 4 := by
  have h1 : 1 ≤ (1 + (onorm k : ℝ)) ^ 4 := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hR1 : R ≤ (R + 64 * D) * (1 + (onorm k : ℝ)) ^ 4 :=
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) hD)).trans
      (le_mul_of_one_le_right (add_nonneg hR0 (mul_nonneg (by norm_num) hD)) h1)
  have hD1 : 64 * (D * (1 + (onorm k : ℝ)) ^ 4) ≤ (R + 64 * D) * (1 + (onorm k : ℝ)) ^ 4 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hR0) (zero_le_one.trans h1)
  have hcst : ∀ J₁ : (Fin 3 → Finset ℤ) → (Fin 3 → Finset ℤ) → (Fin 3 → Finset ℤ),
      (∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P, J₁ I I' ∈ auxBoxes P) →
      ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P with boff P I I' = k,
        ‖WithLp.toLp 2 (cst (Λ := cube a₀ n) (productBox (J₁ I I')) (u I' - u I))‖ ^ 2 ≤
          (R + 64 * D) * (1 + (onorm k : ℝ)) ^ 4 := by
    intro J₁ hJ₁
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hm k) (by norm_num : (0 : ℝ) ≤ 64)).trans hD1)
    rw [mul_sum]
    refine sum_le_sum fun I hI => ?_
    rw [mul_sum]
    exact sum_le_sum fun I' hI' => norm_sq_cst_le hP hJ (hJ₁ I hI I' (mem_filter.1 hI').1) _
  refine ⟨?_, ?_, hcst (fun I _ => I) (fun I hI _ _ => hI), hcst (fun _ I' => I') (fun _ _ _ hI' => hI')⟩
  · exact ((fiber_fst (fun I _ => boff_injOn_right hP I) (fun _ _ => sq_nonneg _) k).trans hr).trans hR1
  · exact ((fiber_snd (fun I _ => boff_injOn_left hP I) (fun _ _ => sq_nonneg _) k).trans hr).trans hR1

/-- The sum of the block terms is bounded: `‖Y‖_𝒰 ≤ C`. -/
lemma sum_abs_cellTerm_le (hP : IsAuxSidePartitions J a₀ n P) (hJ : 1 ≤ J) (hD : 0 ≤ D) (hR0 : 0 ≤ R)
    (hCd : 0 ≤ Cd)
    (hZ : ∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P, ‖blk Z (productBox I) (productBox I')‖ ≤ Cd * owt (boff P I I'))
    (hr : ∑ I ∈ auxBoxes P, ‖WithLp.toLp 2 (cellResidual (productBox I) f (u I))‖ ^ 2 ≤ R)
    (hm : ∀ k, ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P with boff P I I' = k, J ^ 3 * (u I' - u I) ^ 2 ≤
      D * (1 + (onorm k : ℝ)) ^ 4) :
    ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P, |cellTerm Z f (productBox I) (productBox I') (u I) (u I')| ≤
      224 * Cd * (R + 64 * D) := by
  have hX : 0 ≤ R + 64 * D := add_nonneg hR0 (mul_nonneg (by norm_num) hD)
  have hb := base_bounds hP hJ hD hR0 hr hm
  have h1 := glue_base (B := auxBoxes P) (off := boff P) hCd hX hZ
    (a := fun I _ => WithLp.toLp 2 (cellResidual (productBox I) f (u I)))
    (b := fun _ I' => WithLp.toLp 2 (cellResidual (productBox I') f (u I')))
    (fun k => (hb k).1) (fun k => (hb k).2.1)
  have h2 := glue_base (B := auxBoxes P) (off := boff P) hCd hX hZ
    (a := fun I _ => WithLp.toLp 2 (cellResidual (productBox I) f (u I)))
    (b := fun I I' => WithLp.toLp 2 (cst (productBox I') (u I' - u I)))
    (fun k => (hb k).1) (fun k => (hb k).2.2.2)
  have h3 := glue_base (B := auxBoxes P) (off := boff P) hCd hX hZ
    (a := fun I I' => WithLp.toLp 2 (cst (productBox I) (u I' - u I)))
    (b := fun I I' => WithLp.toLp 2 (cst (productBox I') (u I' - u I)))
    (fun k => (hb k).2.2.1) (fun k => (hb k).2.2.2)
  have h4 : ∀ x y z : ℝ, |x + 2 * y - 1 / 2 * z| ≤ |x| + 2 * |y| + 1 / 2 * |z| := by
    intro x y z
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (le_of_eq ?_)) (le_of_eq ?_))
    · rw [abs_mul, abs_two]
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine (sum_le_sum fun I _ => sum_le_sum fun I' _ => h4 _ _ _).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  have : 0 ≤ Cd * (R + 64 * D) := mul_nonneg hCd hX
  linarith

/-- The change of the block terms when the residuals and mean differences of the local tests are replaced by multiples of
those of `f'`. -/
lemma sum_cellTerm_err_le {ι : Type*} [Fintype ι] {fi : ι → cube a₀ n → ℝ} {ui : ι → (Fin 3 → Finset ℤ) → ℝ}
    {t : ι → (Fin 3 → Finset ℤ) → ℝ} {lam E ν : ℝ} (hP : IsAuxSidePartitions J a₀ n P) (hJ : 1 ≤ J)
    (hD : 0 ≤ D) (hR0 : 0 ≤ R) (hCd : 0 ≤ Cd) (hlam : 0 < lam) (hE : 0 ≤ E) (hν : 0 ≤ ν)
    (hZ : ∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P, ‖blk Z (productBox I) (productBox I')‖ ≤ Cd * owt (boff P I I'))
    (hr : ∑ I ∈ auxBoxes P, ‖WithLp.toLp 2 (cellResidual (productBox I) f (u I))‖ ^ 2 ≤ R)
    (hm : ∀ k, ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P with boff P I I' = k, J ^ 3 * (u I' - u I) ^ 2 ≤
      D * (1 + (onorm k : ℝ)) ^ 4)
    (ht : ∀ I ∈ auxBoxes P, ∑ i, t i I ^ 2 ≤ 1)
    (hmult : ∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P, ∑ i, (t i I' - t i I) ^ 2 ≤ ν * (1 + (onorm (boff P I I') : ℝ)) ^ 2)
    (hres : ∑ i, ∑ I ∈ auxBoxes P, ‖WithLp.toLp 2 (cellResidual (productBox I) (fi i) (ui i I)) -
      t i I • WithLp.toLp 2 (cellResidual (productBox I) f (u I))‖ ^ 2 ≤ E)
    (hmean : ∀ k, ∑ i, ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P with boff P I I' = k,
      J ^ 3 * (ui i I' - ui i I - t i I * (u I' - u I)) ^ 2 ≤ E * (1 + (onorm k : ℝ)) ^ 4) :
    ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P,
        |(∑ i, cellTerm Z (fi i) (productBox I) (productBox I') (ui i I) (ui i I')) -
          (∑ i, t i I ^ 2) * cellTerm Z f (productBox I) (productBox I') (u I) (u I')| ≤
      224 * Cd * (lam * (R + 64 * D) + (lam⁻¹ + 1) * (64 * E + 2 * ν * R)) := by
  have hX : 0 ≤ R + 64 * D := add_nonneg hR0 (mul_nonneg (by norm_num) hD)
  have hW : 0 ≤ 64 * E + 2 * ν * R := by positivity
  have hb := base_bounds hP hJ hD hR0 hr hm
  set r : (Fin 3 → Finset ℤ) → EuclideanSpace ℝ (cube a₀ n) :=
    fun I => WithLp.toLp 2 (cellResidual (productBox I) f (u I)) with hrdef
  set ri : ι → (Fin 3 → Finset ℤ) → EuclideanSpace ℝ (cube a₀ n) :=
    fun i I => WithLp.toLp 2 (cellResidual (productBox I) (fi i) (ui i I)) with hridef
  set e : (Fin 3 → Finset ℤ) → ℝ := fun I => ∑ i, ‖ri i I - t i I • r I‖ ^ 2 with he
  have hesum : ∑ I ∈ auxBoxes P, e I ≤ E := by
    rw [he, sum_comm]
    exact hres
  have he0 : ∀ I, 0 ≤ e I := fun I => sum_nonneg fun _ _ => sq_nonneg _
  have h4 : ∀ k : Fin 3 → ℤ, 1 ≤ (1 + (onorm k : ℝ)) ^ 4 := fun k =>
    one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hνR : 0 ≤ ν * R := mul_nonneg hν hR0
  have hEW : ∀ k : Fin 3 → ℤ, E ≤ (64 * E + 2 * ν * R) * (1 + (onorm k : ℝ)) ^ 4 := fun k =>
    (show E ≤ 64 * E + 2 * ν * R by linarith).trans (le_mul_of_one_le_right hW (h4 k))
  have hea : ∀ k, ∑ I ∈ auxBoxes P, ∑ _I' ∈ auxBoxes P with boff P I _I' = k, e I ≤
      (64 * E + 2 * ν * R) * (1 + (onorm k : ℝ)) ^ 4 := fun k =>
    ((fiber_fst (fun I _ => boff_injOn_right hP I) (fun I _ => he0 I) k).trans hesum).trans (hEW k)
  have heb : ∀ k, ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P with boff P I I' = k, ∑ i, ‖ri i I' - t i I • r I'‖ ^ 2 ≤
      (64 * E + 2 * ν * R) * (1 + (onorm k : ℝ)) ^ 4 := by
    intro k
    have h1 : ∀ I ∈ auxBoxes P, ∀ I' ∈ (auxBoxes P).filter (fun I' => boff P I I' = k),
        ∑ i, ‖ri i I' - t i I • r I'‖ ^ 2 ≤ 2 * e I' + 2 * (ν * (1 + (onorm k : ℝ)) ^ 2) * ‖r I'‖ ^ 2 := by
      intro I hI I' hI'
      rw [mem_filter] at hI'
      have h2 : ∀ i, ‖ri i I' - t i I • r I'‖ ^ 2 ≤
          2 * ‖ri i I' - t i I' • r I'‖ ^ 2 + 2 * ((t i I' - t i I) ^ 2 * ‖r I'‖ ^ 2) := by
        intro i
        have e1 : ri i I' - t i I • r I' = (ri i I' - t i I' • r I') + (t i I' - t i I) • r I' := by
          rw [sub_smul]
          abel
        have h3 := norm_add_le (ri i I' - t i I' • r I') ((t i I' - t i I) • r I')
        rw [← e1] at h3
        have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        have h6 : ‖(t i I' - t i I) • r I'‖ ^ 2 = (t i I' - t i I) ^ 2 * ‖r I'‖ ^ 2 := by
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        rw [← h6]
        nlinarith [sq_nonneg (‖ri i I' - t i I' • r I'‖ - ‖(t i I' - t i I) • r I'‖)]
      refine (sum_le_sum fun i _ => h2 i).trans ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul]
      have h7 := hmult I hI I' hI'.1
      rw [hI'.2] at h7
      have h8 := mul_le_mul_of_nonneg_right h7 (sq_nonneg ‖r I'‖)
      simp only [he]
      linarith
    refine (sum_le_sum fun I hI => sum_le_sum (h1 I hI)).trans ?_
    simp only [sum_add_distrib, ← mul_sum]
    have h9 := (fiber_snd (fun I _ => boff_injOn_left hP I) (fun I _ => he0 I) k).trans hesum
    have h10 := (fiber_snd (F := fun I => ‖r I‖ ^ 2) (fun I _ => boff_injOn_left hP I)
      (fun I _ => sq_nonneg _) k).trans hr
    have h11 : (1 + (onorm k : ℝ)) ^ 2 ≤ (1 + (onorm k : ℝ)) ^ 4 :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by norm_num)
    have h12 := mul_le_mul_of_nonneg_left h10 (show 0 ≤ 2 * (ν * (1 + (onorm k : ℝ)) ^ 2) by positivity)
    have h13 := mul_le_mul_of_nonneg_left h11 (show 0 ≤ 2 * ν * R by positivity)
    have h14 := mul_le_mul_of_nonneg_left (h4 k) (show 0 ≤ 2 * E by positivity)
    have h15 : 0 ≤ E * (1 + (onorm k : ℝ)) ^ 4 := mul_nonneg hE (zero_le_one.trans (h4 k))
    linarith
  have hcst : ∀ (i : ι) (Q : Finset (Fin 3 → ℤ)) (c d s : ℝ),
      WithLp.toLp 2 (cst (Λ := cube a₀ n) Q c) - s • WithLp.toLp 2 (cst Q d) = WithLp.toLp 2 (cst Q (c - s * d)) := by
    intro _ Q c d s
    rw [← WithLp.toLp_smul, ← WithLp.toLp_sub]
    congr 1
    funext x
    unfold cst
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hec : ∀ J₁ : (Fin 3 → Finset ℤ) → (Fin 3 → Finset ℤ) → (Fin 3 → Finset ℤ),
      (∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P, J₁ I I' ∈ auxBoxes P) → ∀ k,
      ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P with boff P I I' = k,
        ∑ i, ‖WithLp.toLp 2 (cst (Λ := cube a₀ n) (productBox (J₁ I I')) (ui i I' - ui i I)) -
          t i I • WithLp.toLp 2 (cst (productBox (J₁ I I')) (u I' - u I))‖ ^ 2 ≤
        (64 * E + 2 * ν * R) * (1 + (onorm k : ℝ)) ^ 4 := by
    intro J₁ hJ₁ k
    have h1 : ∀ I ∈ auxBoxes P, ∀ I' ∈ (auxBoxes P).filter (fun I' => boff P I I' = k),
        ∑ i, ‖WithLp.toLp 2 (cst (Λ := cube a₀ n) (productBox (J₁ I I')) (ui i I' - ui i I)) -
          t i I • WithLp.toLp 2 (cst (productBox (J₁ I I')) (u I' - u I))‖ ^ 2 ≤
          64 * ∑ i, J ^ 3 * (ui i I' - ui i I - t i I * (u I' - u I)) ^ 2 := by
      intro I hI I' hI'
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [hcst i]
      exact norm_sq_cst_le hP hJ (hJ₁ I hI I' (mem_filter.1 hI').1) _
    refine (sum_le_sum fun I hI => sum_le_sum (h1 I hI)).trans ?_
    simp only [← mul_sum (a := (64 : ℝ))]
    have h2 : ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P with boff P I I' = k,
        ∑ i, J ^ 3 * (ui i I' - ui i I - t i I * (u I' - u I)) ^ 2 ≤ E * (1 + (onorm k : ℝ)) ^ 4 := by
      refine le_trans (le_of_eq ?_) (hmean k)
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun I _ => sum_comm
    refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans (h4 k))
  have g1 := glue_err (B := auxBoxes P) (off := boff P) (t := t) (lam := lam) hCd hlam hX hW hZ ht
    (a := fun I _ => r I) (b := fun _ I' => r I') (ai := fun i I _ => ri i I) (bi := fun i _ I' => ri i I')
    (fun k => (hb k).1) (fun k => (hb k).2.1) hea heb
  have g2 := glue_err (B := auxBoxes P) (off := boff P) (t := t) (lam := lam) hCd hlam hX hW hZ ht
    (a := fun I _ => r I) (b := fun I I' => WithLp.toLp 2 (cst (productBox I') (u I' - u I)))
    (ai := fun i I _ => ri i I) (bi := fun i I I' => WithLp.toLp 2 (cst (productBox I') (ui i I' - ui i I)))
    (fun k => (hb k).1) (fun k => (hb k).2.2.2) hea (hec (fun _ I' => I') (fun _ _ _ hI' => hI'))
  have g3 := glue_err (B := auxBoxes P) (off := boff P) (t := t) (lam := lam) hCd hlam hX hW hZ ht
    (a := fun I I' => WithLp.toLp 2 (cst (productBox I) (u I' - u I)))
    (b := fun I I' => WithLp.toLp 2 (cst (productBox I') (u I' - u I)))
    (ai := fun i I I' => WithLp.toLp 2 (cst (productBox I) (ui i I' - ui i I)))
    (bi := fun i I I' => WithLp.toLp 2 (cst (productBox I') (ui i I' - ui i I)))
    (fun k => (hb k).2.2.1) (fun k => (hb k).2.2.2) (hec (fun I _ => I) (fun _ hI _ _ => hI))
    (hec (fun _ I' => I') (fun _ _ _ hI' => hI'))
  have h5 : ∀ x y z : ℝ, |x + 2 * y - 1 / 2 * z| ≤ |x| + 2 * |y| + 1 / 2 * |z| := by
    intro x y z
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (le_of_eq ?_)) (le_of_eq ?_))
    · rw [abs_mul, abs_two]
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsplit : ∀ I I', (∑ i, cellTerm Z (fi i) (productBox I) (productBox I') (ui i I) (ui i I')) -
      (∑ i, t i I ^ 2) * cellTerm Z f (productBox I) (productBox I') (u I) (u I') =
      ((∑ i, inner ℝ (ri i I) (blk Z (productBox I) (productBox I') (ri i I'))) -
          (∑ i, t i I ^ 2) * inner ℝ (r I) (blk Z (productBox I) (productBox I') (r I'))) +
        2 * ((∑ i, inner ℝ (ri i I) (blk Z (productBox I) (productBox I')
              (WithLp.toLp 2 (cst (productBox I') (ui i I' - ui i I))))) -
          (∑ i, t i I ^ 2) * inner ℝ (r I) (blk Z (productBox I) (productBox I')
              (WithLp.toLp 2 (cst (productBox I') (u I' - u I))))) -
        1 / 2 * ((∑ i, inner ℝ (WithLp.toLp 2 (cst (productBox I) (ui i I' - ui i I)))
              (blk Z (productBox I) (productBox I') (WithLp.toLp 2 (cst (productBox I') (ui i I' - ui i I))))) -
          (∑ i, t i I ^ 2) * inner ℝ (WithLp.toLp 2 (cst (productBox I) (u I' - u I)))
              (blk Z (productBox I) (productBox I') (WithLp.toLp 2 (cst (productBox I') (u I' - u I))))) := by
    intro I I'
    unfold cellTerm
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    ring
  refine (sum_le_sum fun I _ => sum_le_sum fun I' _ => (congrArg _ (hsplit I I')).trans_le (h5 _ _ _)).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  have : 0 ≤ Cd * (lam * (R + 64 * D) + (lam⁻¹ + 1) * (64 * E + 2 * ν * R)) :=
    mul_nonneg hCd (add_nonneg (mul_nonneg hlam.le hX)
      (mul_nonneg (add_nonneg (inv_nonneg.2 hlam.le) zero_le_one) hW))
  linarith

end Terms

/-! ### The mass of `𝒫` -/

/-- `∑ᵢ ⟨tᵢw', 𝒫 tᵢw'⟩` against `⟨w', 𝒫 w'⟩`, with the multipliers frozen at one site of each box. -/
lemma sum_mass_le {ι : Type*} [Fintype ι] (hP : IsAuxSidePartitions J a₀ n P)
    {Pm : Matrix (cube a₀ n) (cube a₀ n) ℝ} {Cp lam ν : ℝ} (hCp : 0 ≤ Cp) (hlam : 0 < lam) (hν : 0 ≤ ν)
    (hPb : ∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P, ‖blk Pm (productBox I) (productBox I')‖ ≤ Cp * owt (boff P I I'))
    (w : cube a₀ n → ℝ) (τi : ι → cube a₀ n → ℝ) (t : ι → (Fin 3 → Finset ℤ) → ℝ)
    (ht : ∀ I ∈ auxBoxes P, ∑ i, t i I ^ 2 ≤ 1)
    (hmult : ∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P, ∀ x : cube a₀ n, x.1 ∈ productBox I' →
      ∑ i, (τi i x - t i I) ^ 2 ≤ ν * (1 + (onorm (boff P I I') : ℝ)) ^ 2) :
    ∑ i, (τi i * w) ⬝ᵥ (Pm *ᵥ (τi i * w)) ≤ w ⬝ᵥ (Pm *ᵥ w) +
      (∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P, (1 - ∑ i, t i I ^ 2) *
        |inner ℝ (WithLp.toLp 2 (restr (productBox I) w))
          (blk Pm (productBox I) (productBox I') (WithLp.toLp 2 (restr (productBox I') w)))|) +
      64 * Cp * (lam * ∑ x, w x ^ 2 + (lam⁻¹ + 1) * (ν * ∑ x, w x ^ 2)) := by
  set X := ∑ x, w x ^ 2 with hXdef
  have hX : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  set r : (Fin 3 → Finset ℤ) → EuclideanSpace ℝ (cube a₀ n) :=
    fun I => WithLp.toLp 2 (restr (productBox I) w) with hrdef
  set ri : ι → (Fin 3 → Finset ℤ) → EuclideanSpace ℝ (cube a₀ n) :=
    fun i I => WithLp.toLp 2 (restr (productBox I) (τi i * w)) with hridef
  have hrsum : ∑ I ∈ auxBoxes P, ‖r I‖ ^ 2 = X := sum_norm_sq_restr w
  have h4 : ∀ k : Fin 3 → ℤ, 1 ≤ (1 + (onorm k : ℝ)) ^ 4 := fun k =>
    one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hdiff : ∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P, ∑ i, ‖ri i I' - t i I • r I'‖ ^ 2 ≤
      ν * (1 + (onorm (boff P I I') : ℝ)) ^ 2 * ‖r I'‖ ^ 2 := by
    intro I hI I' hI'
    have e : ∀ i, ‖ri i I' - t i I • r I'‖ ^ 2 = ∑ x, (τi i x - t i I) ^ 2 * restr (productBox I') w x ^ 2 := by
      intro i
      have e1 : ri i I' - t i I • r I' =
          WithLp.toLp 2 (restr (productBox I') (τi i * w) - t i I • restr (productBox I') w) := rfl
      rw [e1, norm_sq_toLp]
      refine sum_congr rfl fun x _ => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, restr, Pi.mul_apply]
      split_ifs <;> ring
    simp_rw [e]
    rw [sum_comm, hrdef]
    change _ ≤ _ * ‖WithLp.toLp 2 (restr (productBox I') w)‖ ^ 2
    rw [norm_sq_toLp, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_mul]
    by_cases hx : x.1 ∈ productBox I'
    · exact mul_le_mul_of_nonneg_right (hmult I hI I' hI' x hx) (sq_nonneg _)
    · rw [restr_off x hx, zero_pow two_ne_zero, mul_zero, mul_zero]
  have ha : ∀ k, ∑ I ∈ auxBoxes P, ∑ _I' ∈ auxBoxes P with boff P I _I' = k, ‖r I‖ ^ 2 ≤
      X * (1 + (onorm k : ℝ)) ^ 4 := fun k =>
    ((fiber_fst (F := fun I => ‖r I‖ ^ 2) (fun I _ => boff_injOn_right hP I) (fun _ _ => sq_nonneg _) k).trans
      hrsum.le).trans (le_mul_of_one_le_right hX (h4 k))
  have hb : ∀ k, ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P with boff P I I' = k, ‖r I'‖ ^ 2 ≤
      X * (1 + (onorm k : ℝ)) ^ 4 := fun k =>
    ((fiber_snd (F := fun I => ‖r I‖ ^ 2) (fun I _ => boff_injOn_left hP I) (fun _ _ => sq_nonneg _) k).trans
      hrsum.le).trans (le_mul_of_one_le_right hX (h4 k))
  have hνX : 0 ≤ ν * X := mul_nonneg hν hX
  have hea : ∀ k, ∑ I ∈ auxBoxes P, ∑ _I' ∈ auxBoxes P with boff P I _I' = k, ∑ i, ‖ri i I - t i I • r I‖ ^ 2 ≤
      ν * X * (1 + (onorm k : ℝ)) ^ 4 := by
    intro k
    refine (fiber_fst (F := fun I => ∑ i, ‖ri i I - t i I • r I‖ ^ 2) (fun I _ => boff_injOn_right hP I)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) k).trans ?_
    have h1 : ∀ I ∈ auxBoxes P, ∑ i, ‖ri i I - t i I • r I‖ ^ 2 ≤ ν * ‖r I‖ ^ 2 := by
      intro I hI
      refine (hdiff I hI I hI).trans_eq ?_
      rw [boff_self, Nat.cast_zero, add_zero, one_pow, mul_one]
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, hrsum]
    exact le_mul_of_one_le_right hνX (h4 k)
  have heb : ∀ k, ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P with boff P I I' = k, ∑ i, ‖ri i I' - t i I • r I'‖ ^ 2 ≤
      ν * X * (1 + (onorm k : ℝ)) ^ 4 := by
    intro k
    have h1 : ∀ I ∈ auxBoxes P, ∀ I' ∈ (auxBoxes P).filter (fun I' => boff P I I' = k),
        ∑ i, ‖ri i I' - t i I • r I'‖ ^ 2 ≤ ν * (1 + (onorm k : ℝ)) ^ 2 * ‖r I'‖ ^ 2 := by
      intro I hI I' hI'
      rw [mem_filter] at hI'
      have := hdiff I hI I' hI'.1
      rwa [hI'.2] at this
    refine (sum_le_sum fun I hI => sum_le_sum (h1 I hI)).trans ?_
    simp only [← mul_sum]
    have h2 := (fiber_snd (F := fun I => ‖r I‖ ^ 2) (fun I _ => boff_injOn_left hP I)
      (fun _ _ => sq_nonneg _) k).trans hrsum.le
    refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg hν (sq_nonneg _))).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by norm_num)) hνX
  have g := glue_err (B := auxBoxes P) (off := boff P) (t := t) (lam := lam) hCp hlam hX hνX hPb ht
    (a := fun I _ => r I) (b := fun _ I' => r I') (ai := fun i I _ => ri i I) (bi := fun i _ I' => ri i I')
    ha hb hea heb
  have e1 : ∑ i, (τi i * w) ⬝ᵥ (Pm *ᵥ (τi i * w)) = ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P,
      ∑ i, inner ℝ (ri i I) (blk Pm (productBox I) (productBox I') (ri i I')) := by
    rw [sum_congr rfl fun i _ => (sum_blocks_form (P := P) Pm (τi i * w) (τi i * w)).symm, sum_comm]
    exact sum_congr rfl fun I _ => sum_comm
  have e2 : w ⬝ᵥ (Pm *ᵥ w) = ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P,
      inner ℝ (r I) (blk Pm (productBox I) (productBox I') (r I')) := (sum_blocks_form (P := P) Pm w w).symm
  have h1 : ∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P,
      (∑ i, inner ℝ (ri i I) (blk Pm (productBox I) (productBox I') (ri i I'))) ≤
        inner ℝ (r I) (blk Pm (productBox I) (productBox I') (r I')) +
          (1 - ∑ i, t i I ^ 2) * |inner ℝ (r I) (blk Pm (productBox I) (productBox I') (r I'))| +
          |(∑ i, inner ℝ (ri i I) (blk Pm (productBox I) (productBox I') (ri i I'))) -
            (∑ i, t i I ^ 2) * inner ℝ (r I) (blk Pm (productBox I) (productBox I') (r I'))| := by
    intro I hI I' _
    set z := inner ℝ (r I) (blk Pm (productBox I) (productBox I') (r I'))
    set y := ∑ i, inner ℝ (ri i I) (blk Pm (productBox I) (productBox I') (ri i I'))
    have h2 := le_abs_self (y - (∑ i, t i I ^ 2) * z)
    have h3 : (1 - ∑ i, t i I ^ 2) * (-z) ≤ (1 - ∑ i, t i I ^ 2) * |z| :=
      mul_le_mul_of_nonneg_left (neg_le_abs z) (sub_nonneg.2 (ht I hI))
    linarith
  rw [e1, e2]
  refine (sum_le_sum fun I hI => sum_le_sum fun I' hI' => h1 I hI I' hI').trans ?_
  simp only [sum_add_distrib]
  exact add_le_add le_rfl g

/-- The sum of the block pairings of `𝒫` with `w'`. -/
lemma sum_abs_mass_le (hP : IsAuxSidePartitions J a₀ n P) {Pm : Matrix (cube a₀ n) (cube a₀ n) ℝ} {Cp : ℝ}
    (hCp : 0 ≤ Cp)
    (hPb : ∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P, ‖blk Pm (productBox I) (productBox I')‖ ≤ Cp * owt (boff P I I'))
    (w : cube a₀ n → ℝ) :
    ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P, |inner ℝ (WithLp.toLp 2 (restr (productBox I) w))
        (blk Pm (productBox I) (productBox I') (WithLp.toLp 2 (restr (productBox I') w)))| ≤
      64 * Cp * ∑ x, w x ^ 2 := by
  have hX : 0 ≤ ∑ x, w x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h4 : ∀ k : Fin 3 → ℤ, 1 ≤ (1 + (onorm k : ℝ)) ^ 4 := fun k =>
    one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  refine glue_base (B := auxBoxes P) (off := boff P) hCp hX hPb
    (a := fun I _ => WithLp.toLp 2 (restr (productBox I) w))
    (b := fun _ I' => WithLp.toLp 2 (restr (productBox I') w)) (fun k => ?_) fun k => ?_
  · exact ((fiber_fst (F := fun I => ‖WithLp.toLp 2 (restr (productBox I) w)‖ ^ 2)
      (fun I _ => boff_injOn_right hP I) (fun _ _ => sq_nonneg _) k).trans (sum_norm_sq_restr w).le).trans
        (le_mul_of_one_le_right hX (h4 k))
  · exact ((fiber_snd (F := fun I => ‖WithLp.toLp 2 (restr (productBox I) w)‖ ^ 2)
      (fun I _ => boff_injOn_left hP I) (fun _ _ => sq_nonneg _) k).trans (sum_norm_sq_restr w).le).trans
        (le_mul_of_one_le_right hX (h4 k))

end QD.M9Symmetric
