module

public import QD.Defs.M2.Localization
public import QD.Lib.Walk
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Library: the energy form, the kernel of the walk of a box, the relative norm on the kernel, energy floors

`(L + a)(L + b)⁻¹` is the functional calculus of `L ⪰ 0`; the kernel of `1 - S` for the walk of a box consists of the constants;
a finite relative norm vanishes on the kernel of the form; the energy floor (6.24).
-/

public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace QD.Lib.EnergyForm

variable {n : Type*} [Fintype n] [DecidableEq n] {L A Y : Matrix n n ℂ}

/-- For `L ⪰ 0` and `b > 0`, `L + b` is invertible and `(L + a)(L + b)⁻¹` is the functional calculus of `L` at
`u ↦ (u + a) / (u + b)`. -/
lemma isUnit_add_and_eq_cfc (hL : L.PosSemidef) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    IsUnit (L + (b : ℂ) • (1 : Matrix n n ℂ)) ∧
      (L + (a : ℂ) • 1) * (L + (b : ℂ) • 1)⁻¹ = cfc (fun x : ℝ => (x + a) / (x + b)) L := by
  have hsa : IsSelfAdjoint L := hL.isHermitian
  have hc : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ L) := fun g =>
    (Matrix.finite_real_spectrum (A := L)).continuousOn g
  have hne : ∀ x ∈ spectrum ℝ L, x + b ≠ 0 := fun x hx =>
    (add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx) hb).ne'
  have hadd : ∀ c : ℝ, cfc (fun x : ℝ => x + c) L = L + (c : ℂ) • 1 := by
    intro c
    rw [cfc_add_const c (fun x : ℝ => x) L (hc _) hsa, cfc_id' ℝ L hsa, Algebra.algebraMap_eq_smul_one,
      Complex.coe_smul]
  have hmul : cfc (fun x : ℝ => (x + a) / (x + b)) L * (L + (b : ℂ) • 1) = L + (a : ℂ) • 1 := by
    rw [← hadd a, ← hadd b, ← cfc_mul _ _ L (hc _) (hc _)]
    exact cfc_congr fun x hx => div_mul_cancel₀ _ (hne x hx)
  have hunit : IsUnit (L + (b : ℂ) • (1 : Matrix n n ℂ)) := by
    rw [← hadd b]
    exact (isUnit_cfc_iff _ L (hc _) hsa).2 hne
  refine ⟨hunit, ?_⟩
  rw [← hmul, Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)]

omit [DecidableEq n] in
/-- A fixed vector of a symmetric stochastic matrix is constant along every pair of states with a positive transition. -/
lemma eq_of_mulVec_eq_self (S : Matrix n n ℝ) (hsymm : ∀ x y, S x y = S y x) (hnn : ∀ x y, 0 ≤ S x y)
    (hrow : ∀ x, ∑ y, S x y = 1) {f : n → ℂ} (hf : cplx S *ᵥ f = f) {x y : n} (hxy : 0 < S x y) : f x = f y := by
  have hre : ∀ x, ∑ y, S x y * (f y).re = (f x).re := by
    intro x
    have h := congrArg Complex.re (congrFun hf x)
    simpa [Matrix.mulVec, dotProduct, cplx, Complex.re_sum] using h
  have him : ∀ x, ∑ y, S x y * (f y).im = (f x).im := by
    intro x
    have h := congrArg Complex.im (congrFun hf x)
    simpa [Matrix.mulVec, dotProduct, cplx, Complex.im_sum] using h
  have key : ∀ u : n → ℝ, (∀ x, ∑ y, S x y * u y = u x) → u x = u y := by
    intro u hu
    have hcol : ∀ y, ∑ x, S x y = 1 := fun y => by
      simp_rw [hsymm _ y]
      exact hrow y
    have h0 : ∑ x, ∑ y, S x y * (u x - u y) ^ 2 = 0 := by
      have hexp : ∀ x y, S x y * (u x - u y) ^ 2 =
          S x y * u x ^ 2 - 2 * (u x * (S x y * u y)) + S x y * u y ^ 2 := fun x y => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun x y => S x y * u y ^ 2)]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hrow, hcol, hu, one_mul, ← sq]
      ring
    have hterm : ∀ x y, 0 ≤ S x y * (u x - u y) ^ 2 := fun x y => mul_nonneg (hnn x y) (sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ => Finset.sum_nonneg fun y _ => hterm x y] at h0
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hterm x y).1 (h0 x (Finset.mem_univ _)) y
      (Finset.mem_univ _)
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h1).resolve_left hxy.ne'))
  exact Complex.ext (key (fun z => (f z).re) hre) (key (fun z => (f z).im) him)

/-- The conductance of the bond `{y, y + e_j}` is at most `c_xy` for `x = y + e_j`, when the field is nonnegative. -/
lemma le_bond_add_coordVec {c : Cond} (h : ∀ x j, 0 ≤ c x j) (y : Fin 3 → ℤ) (j : Fin 3) :
    c y j ≤ c.bond (y + coordVec j) y := by
  have hite : ∀ (p : Prop) [Decidable p] (z : Fin 3 → ℤ) (k : Fin 3), 0 ≤ if p then c z k else 0 := by
    intro p _ z k
    split_ifs <;> simp [h]
  unfold Cond.bond
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => add_nonneg (hite _ _ _) (hite _ _ _)) (Finset.mem_univ j))
  rw [ite_eq_left (rfl : y + coordVec j = y + coordVec j)]
  exact le_add_of_nonneg_left (hite _ _ _)

/-- A function on a box which takes the same value at the two ends of every bond of the box is constant. -/
lemma eq_lo_of_bond_eq {β : Type*} {lo hi : Fin 3 → ℤ} (hle : lo ≤ hi) (f : box lo hi → β)
    (hf : ∀ (x y : box lo hi) (j : Fin 3), x.1 = y.1 + coordVec j → f x = f y) (x : box lo hi) :
    f x = f ⟨lo, Finset.mem_Icc.2 ⟨le_rfl, hle⟩⟩ := by
  suffices h : ∀ (m : ℕ) (x : box lo hi), ∑ i, (x.1 i - lo i).toNat = m →
      f x = f ⟨lo, Finset.mem_Icc.2 ⟨le_rfl, hle⟩⟩ from h _ x rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hm
    have hx := Finset.mem_Icc.1 x.2
    by_cases hxlo : x.1 = lo
    · exact congrArg f (Subtype.ext hxlo)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hxlo
    have hjlt : lo j < x.1 j := lt_of_le_of_ne (hx.1 j) (Ne.symm hj)
    have hval : ∀ i, (x.1 - coordVec j) i = x.1 i - if i = j then 1 else 0 := fun i => by
      rw [Pi.sub_apply, coordVec, Pi.single_apply]
    have hbounds : ∀ i, lo i ≤ (x.1 - coordVec j) i ∧ (x.1 - coordVec j) i ≤ hi i := by
      intro i
      have h1 : lo i ≤ x.1 i := hx.1 i
      have h2 : x.1 i ≤ hi i := hx.2 i
      rw [hval]
      split_ifs with hij
      · subst hij
        omega
      · omega
    have hy : x.1 - coordVec j ∈ box lo hi := Finset.mem_Icc.2 ⟨fun i => (hbounds i).1, fun i => (hbounds i).2⟩
    rw [hf x ⟨_, hy⟩ j (sub_add_cancel _ _).symm]
    refine ih _ ?_ ⟨_, hy⟩ rfl
    rw [← hm]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
    · change ((x.1 - coordVec j) i - lo i).toNat ≤ (x.1 i - lo i).toNat
      rw [hval]
      split_ifs <;> omega
    · change ((x.1 - coordVec j) j - lo j).toNat < (x.1 j - lo j).toNat
      rw [hval, ite_eq_left rfl]
      omega

/-- The kernel of `1 - S`, for the walk of a box with positive conductances, consists of the constants. -/
lemma walk_ker_iff {cstar : ℝ} (hc0 : 0 < cstar) {Λ : Finset (Fin 3 → ℤ)} (hΛ : IsBox Λ) {c : Cond}
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (f : Λ → ℂ) :
    (1 - cplx (walkMatrix c Λ)) *ᵥ f = 0 ↔ ∃ z : ℂ, f = z • fun _ => 1 := by
  have hnn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hone : cplx (walkMatrix c Λ) *ᵥ (fun _ => 1) = fun _ => 1 := by
    funext x
    simp only [Matrix.mulVec, dotProduct, cplx, Matrix.map_apply, mul_one]
    exact_mod_cast QD.Lib.Walk.walkMatrix_row_sum (cf := c) x
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
  constructor
  · intro hf
    obtain ⟨lo, hi, hle, rfl⟩ := hΛ
    refine ⟨f ⟨lo, Finset.mem_Icc.2 ⟨le_rfl, hle⟩⟩, funext fun x => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, mul_one]
    refine eq_lo_of_bond_eq hle f (fun x y j hxy => ?_) x
    refine eq_of_mulVec_eq_self _ QD.Lib.Walk.walkMatrix_symm (QD.Lib.Walk.walkMatrix_nonneg hnn hdeg)
      QD.Lib.Walk.walkMatrix_row_sum hf ?_
    have hne : x ≠ y := by
      rintro rfl
      have h := congrFun hxy j
      rw [Pi.add_apply, coordVec, Pi.single_eq_same] at h
      omega
    unfold walkMatrix
    rw [ite_eq_right hne, hxy]
    exact hc0.trans_le ((hc _ _).trans (le_bond_add_coordVec hnn _ _))
  · rintro ⟨z, rfl⟩
    rw [Matrix.mulVec_smul, hone]

omit [DecidableEq n] in
/-- A finite relative norm makes the pairing vanish as soon as one argument is in the kernel. -/
lemma dot_eq_zero_of_relNorm_lt_top (h : relNorm A Y < ⊤) {f w : n → ℂ} (hfw : A *ᵥ f = 0 ∨ A *ᵥ w = 0) :
    star f ⬝ᵥ (Y *ᵥ w) = 0 := by
  obtain ⟨C, hC, -⟩ := sInf_lt_iff.1 h
  have := hC f w
  rcases hfw with h0 | h0 <;> simpa [h0] using this

/-- A form with an energy floor has its kernel inside the kernel of `1 - S`. -/
lemma mulVec_eq_zero_of_floor {S : Matrix n n ℝ} {ℰ : Matrix n n ℂ} {r c₁ : ℝ}
    (hL : (1 - cplx S).PosSemidef) (hr : 0 < r) (hc : 0 < c₁) (h : IsEnergyFloor S ℰ r c₁)
    (f : n → ℂ) (hf : ℰ *ᵥ f = 0) : (1 - cplx S) *ᵥ f = 0 := by
  obtain ⟨-, -, hfl⟩ := h
  set L := 1 - cplx S with hLdef
  have hsa : IsSelfAdjoint L := hL.isHermitian
  have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ L) := fun g =>
    (Matrix.finite_real_spectrum (A := L)).continuousOn g
  have hspec : ∀ x ∈ spectrum ℝ L, 0 ≤ x := fun x hx =>
    spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx
  set g : ℝ → ℝ := fun u => min 1 (r ^ 2 * u) with hg
  have hM : (cfc g L).PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef]
    exact cfc_nonneg fun x hx => le_min zero_le_one (mul_nonneg (sq_nonneg r) (hspec x hx))
  have hMf : cfc g L *ᵥ f = 0 := by
    refine hM.dotProduct_mulVec_zero_iff.1 (le_antisymm ?_ (hM.dotProduct_mulVec_nonneg f))
    have h1 := hfl.dotProduct_mulVec_nonneg f
    rw [Matrix.sub_mulVec, hf, zero_sub, Matrix.smul_mulVec, dotProduct_neg, dotProduct_smul,
      smul_eq_mul, neg_nonneg] at h1
    rw [Complex.le_def] at h1 ⊢
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.zero_re, Complex.zero_im] at h1 ⊢
    exact ⟨nonpos_of_mul_nonpos_right h1.1 hc, (mul_eq_zero.1 h1.2).resolve_left hc.ne'⟩
  have hmul : cfc (fun u => u / g u) L * cfc g L = L := by
    rw [← cfc_mul _ _ L (hcont _) (hcont _)]
    conv_rhs => rw [← cfc_id' ℝ L hsa]
    refine cfc_congr fun x hx => ?_
    refine div_mul_cancel_of_imp fun h0 => ?_
    have hx0 := hspec x hx
    by_contra hne
    have hpos : 0 < g x := lt_min one_pos (mul_pos (pow_pos hr 2) (lt_of_le_of_ne hx0 (Ne.symm hne)))
    exact hpos.ne' h0
  rw [← hmul, ← Matrix.mulVec_mulVec, hMf, Matrix.mulVec_zero]

/-- The functional calculus of `1 - S` at `u ↦ (u + a) / (u + a + τ)` has the floor `c₁ = 1/2` for `r ≤ τ^{-1/2}`. -/
lemma isEnergyFloor_cfc {S : Matrix n n ℝ} (hS : S.IsSymm) (hL : (1 - cplx S).PosSemidef) {τ a r : ℝ} (hτ : 0 < τ)
    (ha : 0 ≤ a) (hr : 0 < r) (hrτ : r ≤ τ ^ (-(1 / 2 : ℝ))) :
    IsEnergyFloor S (cfc (fun x : ℝ => (x + a) / (x + (a + τ))) (1 - cplx S)) r (1 / 2) := by
  refine ⟨hS, ⟨_, rfl⟩, ?_⟩
  set L := 1 - cplx S with hLdef
  have hsa : IsSelfAdjoint L := hL.isHermitian
  have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ L) := fun g =>
    (Matrix.finite_real_spectrum (A := L)).continuousOn g
  have hr2 : r ^ 2 * τ ≤ 1 := by
    have h := pow_le_pow_left₀ hr.le hrτ 2
    rw [← Real.rpow_mul_natCast hτ.le] at h
    norm_num [Real.rpow_neg_one] at h
    calc r ^ 2 * τ ≤ τ⁻¹ * τ := mul_le_mul_of_nonneg_right h hτ.le
      _ = 1 := inv_mul_cancel₀ hτ.ne'
  rw [← Matrix.le_iff, Complex.coe_smul, ← cfc_smul (1 / 2 : ℝ) _ L (hcont _)]
  refine cfc_mono (fun x hx => ?_) (hcont _) (hcont _)
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx
  rw [smul_eq_mul, le_div_iff₀ (by linarith)]
  have h1 : min 1 (r ^ 2 * x) ≤ 1 := min_le_left _ _
  have h2 : min 1 (r ^ 2 * x) ≤ r ^ 2 * x := min_le_right _ _
  have h3 : 0 ≤ min 1 (r ^ 2 * x) := le_min zero_le_one (mul_nonneg (sq_nonneg r) hx0)
  have h4 : min 1 (r ^ 2 * x) * τ ≤ x :=
    (mul_le_mul_of_nonneg_right h2 hτ.le).trans (by nlinarith [mul_le_mul_of_nonneg_right hr2 hx0])
  nlinarith [mul_le_mul_of_nonneg_right h1 (add_nonneg hx0 ha)]

end QD.Lib.EnergyForm
