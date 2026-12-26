module

public import QD.Proofs.WeakClaim.Split
public import QD.Proofs.WeakClaim.Form
public import QD.Proofs.WeakClaim.Real
public import QD.Statements.M11.EnergySplitClaim
public import QD.Statements.M11.MeansClaim
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Claim `WeakClaim`: the minimizing split of (16.12) on a cube (§16.3)

On real site functions `v, w`, `B^Λ` at the field `(∂v, w)` is the splitting energy of `ℰ_τ` plus `J^{-2}⟨u, 𝓡u⟩`,
`u = v + Jw` (the claims `EnergySplitClaim` and `MeansClaim`), so its minimum over the splits of `u` is `τ⟨u, 𝒞_su⟩`.
With the
coercivity of `B^Λ` this gives the minimizing split.
-/

public section

open scoped Matrix

namespace QD.WeakClaim

open QD.Lib.Cplx

/-- `B^Λ` at the field `(∂v, w)`: the diagonal part is the splitting energy of the walk, and the means give `⟨u, 𝓡u⟩`. -/
lemma cubeQuadB_pairField (hS : QD.EnergySplitClaim.Stmt) (hM : QD.MeansClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) {cf : Cond} (hlow : ∀ x j, cstar ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (a : Site) (n : ℕ)
    {J : ℝ} (hJ : 1 ≤ J) (R : Matrix (cube a n) (cube a n) ℝ) (hR : R.IsSymm) (hR1 : R *ᵥ (fun _ => 1) = 0)
    (v w : cube a n → ℝ) :
    cubeQuadB cf a n J (matOnSites R) (pairField (cube a n) (Sum.elim v w)) =
      (v ⬝ᵥ ((1 - walkMatrix cf (cube a n)) *ᵥ v) + ∑ x, w x ^ 2) +
        tauOf J * ((v + J • w) ⬝ᵥ (R *ᵥ (v + J • w))) := by
  set p := pairField (cube a n) (Sum.elim v w) with hp
  have hmeans : ∀ t : Site, ∑ᶠ mm : Site × Site, meansTerm J (cubeBox a n t ⌈J⌉₊) (matOnSites R) p mm.1 mm.2 =
      (v + J • w) ⬝ᵥ (R *ᵥ (v + J • w)) := by
    intro t
    have h := hM J hJ a t n R hR hR1 v w
    refine (h.trans (finsum_congr fun mm => ?_)).symm
    congr 1
  have hdiag : cubeDiagForm cf (cube a n) p = v ⬝ᵥ ((1 - walkMatrix cf (cube a n)) *ᵥ v) + ∑ x, w x ^ 2 := by
    rw [(hS cstar hc0 hc1 cf hlow hdeg a n J hJ).2 v, cubeDiagForm, ← Finset.sum_coe_sort (cube a n),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) ?_
    · by_cases h : x.1 + coordVec i ∈ cube a n
      · have h1 : p x.1 (some i) = v ⟨x.1 + coordVec i, h⟩ - v x := by
          change (if x.1 ∈ cube a n ∧ x.1 + coordVec i ∈ cube a n then
            siteValue v (x.1 + coordVec i) - siteValue v x.1 else 0) = _
          rw [ite_eq_left ⟨x.2, h⟩, siteValue, siteValue, dite_eq_left h, dite_eq_left x.2]
        rw [ite_eq_left h, dite_eq_left h, h1]
      · rw [ite_eq_right h, dite_eq_right h]
    · have h1 : p x.1 none = w x := by
        change siteValue w x.1 = w x
        rw [siteValue, dite_eq_left x.2]
      rw [h1]
  have hcard : (partitionTranslates ⌈J⌉₊).card = ⌈J⌉₊ ^ 3 := by
    unfold partitionTranslates
    rw [Fintype.card_piFinset]
    simp
  have hL : ((⌈J⌉₊ : ℝ) ^ 3) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.ceil_pos.2 (zero_lt_one.trans_le hJ)).ne')
  unfold cubeQuadB
  rw [hdiag, Finset.sum_congr rfl fun t _ => hmeans t, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, mul_assoc,
    inv_mul_cancel_left₀ hL, tauOf]

/-- The minimizing split of `B^Λ` on the event of Lemma 16.5: a real matrix `L` with `B^Λ` given by a matrix `H`. -/
theorem exists_split_cube (hS : QD.EnergySplitClaim.Stmt) (hM : QD.MeansClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) {cf : Cond} (hlow : ∀ x j, cstar ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {M : ℕ}
    (a : Site) (n : ℕ) {J : ℝ} (hJ : 1 ≤ J) (E : ℝ) (H' : Matrix (cube a n × Fin M) (cube a n × Fin M) ℂ)
    (g : cube a n → ℂ) (C : Matrix (cube a n) (cube a n) ℂ)
    (hCdef : C = slidingComparison (walkMatrix cf (cube a n)) (slidingAverage (cube a n) (ellOf J)) (tauOf J)
      (vStarReal E) g (shiftedResolvent H' (walkMatrix cf (cube a n)) (timeOf J) (E : ℂ) g))
    (h1 : C *ᵥ (fun _ => 1) = 0) (h2 : Cᵀ *ᵥ (fun _ => 1) = 0)
    (hco : ∀ p : EdgeScalarField Site, cstar / 2 * √(∑ x ∈ cube a n, (p x none ^ 2 +
      ∑ i : Fin 3, if x + coordVec i ∈ cube a n then p x (some i) ^ 2 else 0)) ^ 2 ≤ cubeB cf a n J E H' g p p) :
    ∃ (H : Matrix (cube a n ⊕ cube a n) (cube a n ⊕ cube a n) ℝ) (L : Matrix (cube a n ⊕ cube a n) (cube a n) ℝ),
      let Ec : (cube a n ⊕ cube a n → ℂ) → (cube a n → ℂ) := fun x => x ∘ Sum.inl + (J : ℂ) • (x ∘ Sum.inr)
      (∀ x y, cubeB cf a n J E H' g (pairField (cube a n) x) (pairField (cube a n) y) = x ⬝ᵥ (H *ᵥ y)) ∧
      (∀ u, Ec (cplx L *ᵥ u) = u) ∧
      (∀ x, (∀ x', Ec x' = 0 → star x' ⬝ᵥ (cplx H *ᵥ x) = 0) ↔ x = cplx L *ᵥ Ec x) ∧
      (∀ x, (∀ x', Ec x' = Ec x → (star x ⬝ᵥ (cplx H *ᵥ x)).re ≤ (star x' ⬝ᵥ (cplx H *ᵥ x')).re) ↔
        x = cplx L *ᵥ Ec x) ∧
      ∀ u x', star x' ⬝ᵥ (cplx H *ᵥ (cplx L *ᵥ u)) =
        ((tauOf J : ℝ) : ℂ) * (star (Ec x') ⬝ᵥ (symPart C *ᵥ u)) := by
  set S := walkMatrix cf (cube a n) with hSdef
  set ℰ := energyForm S (tauOf J) 0 with hℰ
  have hℰf := energyForm_symm_one (Λ := cube a n) (fun x j => hc0.le.trans (hlow x j)) hdeg (zero_lt_one.trans_le hJ)
  rw [← hSdef, ← hℰ] at hℰf
  obtain ⟨hℰT, hℰ1⟩ := hℰf
  -- the symmetric part of the comparison matrix is real
  set Cr : Matrix (cube a n) (cube a n) ℝ := (symPart C).map Complex.re with hCr
  have him : ∀ x y, (C x y).im = 0 := fun x y => by
    rw [hCdef]
    exact slidingComparison_im _ _ _ _ _ _ x y
  have hCs : symPart C = cplx Cr := by
    ext x y
    refine Complex.ext rfl ?_
    change (symPart C x y).im = (((Cr x y : ℝ)) : ℂ).im
    rw [Complex.ofReal_im]
    simp [symPart, Complex.mul_im, him]
  have hCrT : Crᵀ = Cr := by
    have h : (symPart C)ᵀ = symPart C := by
      rw [symPart, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
    rw [hCr, ← Matrix.transpose_map, h]
  -- the remainder
  set ℰr : Matrix (cube a n) (cube a n) ℝ := ℰ.map Complex.re with hℰr
  set R := Cr - ℰr with hR
  have hRsymm : R.IsSymm := by
    change Rᵀ = R
    rw [hR, Matrix.transpose_sub, hCrT, hℰr, ← Matrix.transpose_map, hℰT]
  have hR1 : R *ᵥ (fun _ => 1) = 0 := by
    have h : (symPart C - ℰ) *ᵥ (fun _ => 1) = 0 := by
      rw [Matrix.sub_mulVec, hℰ1, sub_zero, symPart, Matrix.smul_mulVec, Matrix.add_mulVec, h1, h2, add_zero, smul_zero]
    funext x
    have hx := congrArg Complex.re (congrFun h x)
    simp only [Matrix.mulVec, dotProduct, mul_one, Complex.re_sum, Pi.zero_apply, Complex.zero_re] at hx ⊢
    exact hx
  have hRsites : realOnSites (cubeRemainder S (slidingAverage (cube a n) (ellOf J)) (tauOf J) (vStarReal E) g
      (shiftedResolvent H' S (timeOf J) (E : ℂ) g)) = matOnSites R := by
    rw [cubeRemainder, ← hCdef, formRemainder, ← hℰ]
    rfl
  have hB : ∀ p p', cubeB cf a n J E H' g p p' = cubeFormB cf a n J (matOnSites R) p p' := fun p p' => by
    rw [cubeB, ← hSdef, hRsites]
  obtain ⟨H, hHT, hHB, hHQ⟩ := exists_formMatrix cf a n J (matOnSites R)
  -- the splits
  set Es : Matrix (cube a n) (cube a n ⊕ cube a n) ℝ := Matrix.fromCols 1 (J • 1) with hEs
  set Is : Matrix (cube a n ⊕ cube a n) (cube a n) ℝ := Matrix.fromRows 1 0 with hIs
  set Ns : Matrix (cube a n ⊕ cube a n) (cube a n) ℝ := Matrix.fromRows (-(J • 1)) 1 with hNs
  set Ks : Matrix (cube a n) (cube a n ⊕ cube a n) ℝ := Matrix.fromCols 0 1 with hKs
  have hEx : ∀ x, Es *ᵥ x = x ∘ Sum.inl + J • (x ∘ Sum.inr) := fun x => by
    rw [hEs, Matrix.fromCols_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hEI : Es * Is = 1 := by
    rw [hEs, hIs, Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hEN : Es * Ns = 0 := by
    rw [hEs, hNs, Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one, neg_add_cancel]
  have hdec : Is * Es + Ns * Ks = 1 := by
    rw [hIs, hEs, hNs, hKs, Matrix.fromRows_mul_fromCols, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_add]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, add_neg_cancel,
      Matrix.fromBlocks_one]
  have hquad : ∀ x : cube a n ⊕ cube a n → ℝ, x ⬝ᵥ (H *ᵥ x) =
      ((x ∘ Sum.inl) ⬝ᵥ ((1 - S) *ᵥ (x ∘ Sum.inl)) + ∑ z, (x ∘ Sum.inr) z ^ 2) +
        tauOf J * ((Es *ᵥ x) ⬝ᵥ (R *ᵥ (Es *ᵥ x))) := fun x => by
    rw [hHQ, hEx]
    have h := cubeQuadB_pairField hS hM hc0 hc1 hlow hdeg a n hJ R hRsymm hR1 (x ∘ Sum.inl) (x ∘ Sum.inr)
    rwa [Sum.elim_comp_inl_inr] at h
  have hpos : ∀ w : cube a n → ℝ, w ≠ 0 → 0 < (Ns *ᵥ w) ⬝ᵥ (H *ᵥ (Ns *ᵥ w)) := by
    intro w hw
    have h := hco (pairField (cube a n) (Ns *ᵥ w))
    rw [hB, hHB] at h
    refine lt_of_lt_of_le (mul_pos (half_pos hc0) ?_) h
    have hsum : 0 < ∑ x ∈ cube a n, (pairField (cube a n) (Ns *ᵥ w) x none ^ 2 +
        ∑ i : Fin 3, if x + coordVec i ∈ cube a n then pairField (cube a n) (Ns *ᵥ w) x (some i) ^ 2 else 0) := by
      obtain ⟨z, hz⟩ := Function.ne_iff.1 hw
      have hnn : ∀ x : Site, 0 ≤ ∑ i : Fin 3,
          if x + coordVec i ∈ cube a n then pairField (cube a n) (Ns *ᵥ w) x (some i) ^ 2 else 0 := fun x =>
        Finset.sum_nonneg fun _ _ => by
          split_ifs
          exacts [sq_nonneg _, le_rfl]
      refine Finset.sum_pos' (fun x _ => add_nonneg (sq_nonneg _) (hnn x)) ⟨z.1, z.2, ?_⟩
      have hz' : pairField (cube a n) (Ns *ᵥ w) z.1 none = w z := by
        change siteValue (fun y => (Ns *ᵥ w) (Sum.inr y)) z.1 = w z
        rw [siteValue, dite_eq_left z.2, hNs, Matrix.fromRows_mulVec, Matrix.one_mulVec]
        rfl
      rw [hz']
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hz) (hnn _)
    rw [Real.sq_sqrt hsum.le]
    exact hsum
  have hsplit := hS cstar hc0 hc1 cf hlow hdeg a n J hJ
  have htau : J ^ (-2 : ℤ) = tauOf J := by
    rw [tauOf, ← Real.rpow_intCast]
    norm_num
  have hbelow : ∀ u v : cube a n → ℝ,
      tauOf J * (u ⬝ᵥ (ℰr *ᵥ u)) ≤ v ⬝ᵥ ((1 - S) *ᵥ v) + ∑ z, ((u z - v z) / J) ^ 2 := by
    intro u v
    have h := (hsplit.1 u).2 v
    rw [htau] at h
    exact h
  have hmin : ∀ u : cube a n → ℝ, ∃ v : cube a n → ℝ,
      tauOf J * (u ⬝ᵥ (ℰr *ᵥ u)) = v ⬝ᵥ ((1 - S) *ᵥ v) + ∑ z, ((u z - v z) / J) ^ 2 := by
    intro u
    have h := (hsplit.1 u).1
    rw [htau] at h
    exact h
  have hCrR : Cr = ℰr + R := by rw [hR, add_sub_cancel]
  have hJ0 : J ≠ 0 := (zero_lt_one.trans_le hJ).ne'
  have hlowq : ∀ x, tauOf J * ((Es *ᵥ x) ⬝ᵥ (Cr *ᵥ (Es *ᵥ x))) ≤ x ⬝ᵥ (H *ᵥ x) := by
    intro x
    have h := hbelow (Es *ᵥ x) (x ∘ Sum.inl)
    have e : ∑ z, (((Es *ᵥ x) z - (x ∘ Sum.inl) z) / J) ^ 2 = ∑ z, (x ∘ Sum.inr) z ^ 2 :=
      Finset.sum_congr rfl fun z _ => by
        rw [hEx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, mul_div_cancel_left₀ _ hJ0]
    rw [e] at h
    rw [hquad, hCrR, Matrix.add_mulVec, dotProduct_add, mul_add]
    exact add_le_add h le_rfl
  have hatt : ∀ u, ∃ x, Es *ᵥ x = u ∧ x ⬝ᵥ (H *ᵥ x) = tauOf J * (u ⬝ᵥ (Cr *ᵥ u)) := by
    intro u
    obtain ⟨v, hv⟩ := hmin u
    set x : cube a n ⊕ cube a n → ℝ := Sum.elim v (fun z => (u z - v z) / J) with hx
    have hxu : Es *ᵥ x = u := by
      rw [hEx]
      funext z
      change v z + J * ((u z - v z) / J) = u z
      rw [mul_div_cancel₀ _ hJ0, add_sub_cancel]
    refine ⟨x, hxu, ?_⟩
    have h1 : x ∘ Sum.inl = v := rfl
    have h2 : x ∘ Sum.inr = fun z => (u z - v z) / J := rfl
    rw [hquad, hxu, h1, h2, hCrR, Matrix.add_mulVec, dotProduct_add, mul_add, hv]
  obtain ⟨L, hL1, hL2, hL3, hL4⟩ :=
    exists_minSplit H hHT Es Is Ns Ks hEI hEN hdec hpos Cr hCrT _ hlowq hatt
  have hEc : ∀ x : cube a n ⊕ cube a n → ℂ, cplx Es *ᵥ x = x ∘ Sum.inl + (J : ℂ) • (x ∘ Sum.inr) := by
    intro x
    have e1 : cplx Es = Matrix.fromCols 1 ((J : ℂ) • 1) := by
      ext i j
      rcases j with j | j
      all_goals
        simp only [cplx, hEs, Matrix.map_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
    rw [e1, Matrix.fromCols_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨H, L, fun x y => by rw [hB, hHB], ?_⟩
  simp only [← hEc]
  exact ⟨hL1, hL2, hL3, fun u x' => by rw [hL4, hCs]⟩

end QD.WeakClaim
