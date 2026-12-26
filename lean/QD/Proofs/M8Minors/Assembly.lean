module

public import QD.Proofs.M8Minors.Linear
public import QD.Defs.M8.Count
public import QD.Lib.Walk
public import QD.Lib.SchurComplement

/-!
# Lemma 13.11, step 2: a large minor of the shifted resolvent

`H` is Hermitian with blocks only at sites and on nearest-neighbour bonds, and
`Ĝ = (H - E - i diag d)⁻¹` with `d = k⁻²` on a set `S₀` of orbitals containing the enlarged regions `Ω⁺_j`, `d = η` elsewhere.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open QD.Lib (nv)

namespace QD.M8Minors

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Diagonal projections onto sets of sites -/

lemma sandwich_apply (A B : Finset (Fin 3 → ℤ)) (X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (p q : Λ × Fin M) :
    (orbProjSet M A * X * orbProjSet M B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p q =
      if p.1.1 ∈ A then if q.1.1 ∈ B then X p q else 0 else 0 := by
  rw [orbProjSet, orbProjSet, Matrix.mul_diagonal, Matrix.diagonal_mul]
  split_ifs <;> simp

lemma mem_sitesOf (T : Finset Λ) (x : Λ) : x.1 ∈ M8.sitesOf T ↔ x ∈ T := by
  rw [M8.sitesOf, Finset.mem_map]
  constructor
  · rintro ⟨y, hy, h⟩
    exact Subtype.ext h ▸ hy
  · exact fun h => ⟨x, h, rfl⟩

/-! ### The isolated resolvent -/

variable {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (E : ℝ) (k : ℕ) (Ω : Finset Λ)

/-- The spectral parameter `E + i k⁻²` of the isolated resolvent. -/
noncomputable def locZ : ℂ := (E : ℂ) + Complex.I * (((k : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ)

lemma localResolvent_eq_zero (p q : Λ × Fin M) (h : p.1 ∉ Ω ∨ q.1 ∉ Ω) : M8.localResolvent H Ω E k p q = 0 := by
  unfold M8.localResolvent M8.padZero
  split_ifs with hp hq
  · simp only [orbitalsOf, Finset.mem_product, Finset.mem_univ, and_true] at hp hq
    exact (h.elim (· hp) (· hq)).elim
  · rfl
  · rfl

/-- On the orbitals of `Ω`, the isolated resolvent is a right inverse of `H - E - i k⁻²`. -/
lemma sub_mul_localResolvent (hH : H.IsHermitian) (hk : 1 ≤ k) (p r : Λ × Fin M) (hp : p.1 ∈ Ω) (hr : r.1 ∈ Ω) :
    ∑ q, (H - locZ E k • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) p q * M8.localResolvent H Ω E k q r =
        (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p r ∧
      ∑ q, M8.localResolvent H Ω E k p q * (H - locZ E k • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) q r =
        (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p r := by
  set I := orbitalsOf M Ω with hI
  have hmem : ∀ q : Λ × Fin M, q ∈ I ↔ q.1 ∈ Ω := fun q => by simp [hI, orbitalsOf]
  set A := compress H I - locZ E k • (1 : Matrix I I ℂ) with hA
  have hz : 0 < (locZ E k).im := by
    have h1 : (locZ E k).im = (k : ℝ) ^ (-2 : ℝ) := by
      rw [locZ]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
      ring
    rw [h1]
    exact Real.rpow_pos_of_pos (by exact_mod_cast hk) _
  have hcH : (compress H I).IsHermitian := hH.submatrix _
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.SchurComplement.isUnit_sub_smul hcH hz)
  have hG : ∀ a b : I, M8.localResolvent H Ω E k a.1 b.1 = A⁻¹ a b := by
    intro a b
    unfold M8.localResolvent M8.padZero
    exact (dite_eq_left a.2).trans (dite_eq_left b.2)
  have hAe : ∀ a b : I, A a b = (H - locZ E k • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) a.1 b.1 := by
    intro a b
    simp only [hA, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Subtype.ext_iff]
    rfl
  have hsum : ∀ f : Λ × Fin M → ℂ, (∀ q, q.1 ∉ Ω → f q = 0) → ∑ q, f q = ∑ a : I, f a.1 := by
    intro f hf
    rw [Finset.sum_coe_sort I f]
    exact (Finset.sum_subset (Finset.subset_univ I) fun q _ hq => hf q (by rwa [hmem] at hq)).symm
  have h1 : (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p r =
      (1 : Matrix I I ℂ) ⟨p, (hmem p).2 hp⟩ ⟨r, (hmem r).2 hr⟩ := by
    simp only [Matrix.one_apply, Subtype.mk.injEq]
  constructor
  · rw [h1, ← Matrix.mul_nonsing_inv A hu, Matrix.mul_apply, hsum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [hAe, hG a ⟨r, (hmem r).2 hr⟩]
    · exact fun q hq => by rw [localResolvent_eq_zero E k Ω q r (Or.inl hq), mul_zero]
  · rw [h1, ← Matrix.nonsing_inv_mul A hu, Matrix.mul_apply, hsum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [hAe, hG ⟨p, (hmem p).2 hp⟩ a]
    · exact fun q hq => by rw [localResolvent_eq_zero E k Ω p q (Or.inr hq), zero_mul]

/-- `‖G_Ω‖ ≤ k²`. -/
lemma norm_localResolvent_le (hH : H.IsHermitian) (hk : 1 ≤ k) : ‖M8.localResolvent H Ω E k‖ ≤ (k : ℝ) ^ 2 := by
  set G := M8.localResolvent H Ω E k with hG
  refine QD.Lib.norm_le_of_nv (sq_nonneg _) fun f => ?_
  set u := G *ᵥ f with hu
  have hu0 : ∀ p : Λ × Fin M, p.1 ∉ Ω → u p = 0 := fun p hp =>
    Finset.sum_eq_zero fun q _ => by
      change G p q * f q = 0
      rw [hG, localResolvent_eq_zero E k Ω p q (Or.inl hp), zero_mul]
  have hAu : ∀ p : Λ × Fin M, p.1 ∈ Ω →
      ((H - locZ E k • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) *ᵥ u) p = if p.1 ∈ Ω then f p else 0 := by
    intro p hp
    rw [ite_eq_left hp, hu, Matrix.mulVec_mulVec]
    have h1 : ∀ r, ((H - locZ E k • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) * G) p r =
        if r.1 ∈ Ω then (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p r else 0 := by
      intro r
      rw [Matrix.mul_apply]
      split_ifs with hr
      · exact (sub_mul_localResolvent E k Ω hH hk p r hp hr).1
      · exact Finset.sum_eq_zero fun q _ => by
          rw [hG, localResolvent_eq_zero E k Ω q r (Or.inr hr), mul_zero]
    change ∑ r, ((H - locZ E k • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) * G) p r * f r = f p
    rw [Finset.sum_eq_single p]
    · rw [h1, ite_eq_left hp, Matrix.one_apply_eq, one_mul]
    · intro r _ hr
      rw [h1, Matrix.one_apply_ne hr.symm]
      simp
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hmat : (H - (E : ℂ) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) -
      Complex.I • Matrix.diagonal fun _ => (((k : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ)) =
      H - locZ E k • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
    rw [locZ, add_smul, ← sub_sub, mul_smul, ← Matrix.smul_one_eq_diagonal]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h := mul_nv_restrict_le hH E (fun _ => (k : ℝ) ^ (-2 : ℝ)) u f (by
      rw [hmat]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p.1 ∈ Ω
      · rw [hAu p hp, ite_eq_left hp]
      · rw [Pi.star_apply, hu0 p hp, star_zero, zero_mul, zero_mul])
    (fun _ => Real.rpow_nonneg hk0.le _) Finset.univ ((k : ℝ) ^ (-2 : ℝ)) (fun _ _ => le_rfl)
    (fun p hp => (hp (Finset.mem_univ _)).elim)
  simp only [Finset.mem_univ, ite_true] at h
  rw [Real.rpow_neg hk0.le, Real.rpow_two, inv_mul_le_iff₀ (by positivity)] at h
  exact h

/-! ### The shifted resolvent `Ĝ` (proof of Lemma 13.11) -/

/-- `H - E - i diag d` with `d = k⁻²` on `S₀` and `d = η` elsewhere. -/
noncomputable def shiftMat (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (E η : ℝ) (k : ℕ) (S₀ : Finset (Λ × Fin M)) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  H - (E : ℂ) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) -
    Complex.I • Matrix.diagonal fun p => (((if p ∈ S₀ then (k : ℝ) ^ (-2 : ℝ) else η) : ℝ) : ℂ)

variable {E k} {η : ℝ} {S₀ : Finset (Λ × Fin M)}

lemma isUnit_shiftMat (hH : H.IsHermitian) (hη : 0 < η) (hηk : η ≤ (k : ℝ) ^ (-2 : ℝ)) :
    IsUnit (shiftMat H E η k S₀) :=
  isUnit_dissipative hH E _ hη fun p => by
    split_ifs
    exacts [hηk, le_rfl]

/-- The compression of `Ĝ` to `S₀` has norm at most `k²`. -/
lemma norm_compress_shiftInv_le (hH : H.IsHermitian) (hη : 0 < η) (hηk : η ≤ (k : ℝ) ^ (-2 : ℝ)) (hk : 1 ≤ k) :
    ‖(Matrix.diagonal fun p => if p ∈ S₀ then (1 : ℂ) else 0) * (shiftMat H E η k S₀)⁻¹ *
      Matrix.diagonal fun p => if p ∈ S₀ then (1 : ℂ) else 0‖ ≤ (k : ℝ) ^ 2 := by
  set P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := Matrix.diagonal fun p => if p ∈ S₀ then (1 : ℂ) else 0 with hP
  have hPv : ∀ x : Λ × Fin M → ℂ, P *ᵥ x = fun p => if p ∈ S₀ then x p else 0 := by
    intro x
    funext p
    rw [hP, Matrix.mulVec_diagonal]
    split_ifs <;> simp
  refine QD.Lib.norm_le_of_nv (sq_nonneg _) fun x => ?_
  set f := P *ᵥ x with hf
  set u := (shiftMat H E η k S₀)⁻¹ *ᵥ f with hu
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hAu : shiftMat H E η k S₀ *ᵥ u = f := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_shiftMat hH hη hηk)), Matrix.one_mulVec]
  have h := mul_nv_restrict_le hH E (fun p => if p ∈ S₀ then (k : ℝ) ^ (-2 : ℝ) else η) u f
    (congrArg (star u ⬝ᵥ ·) hAu)
    (fun p => by split_ifs; exacts [Real.rpow_nonneg hk0.le _, hη.le]) S₀ ((k : ℝ) ^ (-2 : ℝ))
    (fun p hp => (ite_eq_left hp).ge) (fun p hp => by
      rw [hf, hPv]
      exact ite_eq_right hp)
  have h1 : (P * (shiftMat H E η k S₀)⁻¹ * P) *ᵥ x = fun p => if p ∈ S₀ then u p else 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hf, ← hu, hPv]
  have h2 : nv f ≤ nv x := by
    refine (pow_le_pow_iff_left₀ (nv_nonneg _) (nv_nonneg _) two_ne_zero).1 ?_
    rw [nv_sq, nv_sq, hf, hPv]
    refine Finset.sum_le_sum fun p _ => ?_
    change ‖if p ∈ S₀ then x p else 0‖ ^ 2 ≤ ‖x p‖ ^ 2
    split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
  rw [h1]
  rw [Real.rpow_neg hk0.le, Real.rpow_two, inv_mul_le_iff₀ (by positivity)] at h
  exact h.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))

/-! ### The row equation on one region (proof of Lemma 13.11) -/

variable (hr1 : ∀ p q : Λ × Fin M, p.1 ≠ q.1 → ¬ IsNNBond p.1.1 q.1.1 → H p q = 0)

include hr1 in
/-- `Ĝ_{pc} = (G_Ω)_{pc} - (G_Ω H P_{Ω⁺∖Ω} Ĝ)_{pc}` for a row `p` in `Ω`. -/
lemma row_equation (hH : H.IsHermitian) (hη : 0 < η) (hηk : η ≤ (k : ℝ) ^ (-2 : ℝ)) (hk : 1 ≤ k)
    (hS : ∀ p : Λ × Fin M, p.1 ∈ M8.regionPlus Ω → p ∈ S₀) (p c : Λ × Fin M) (hp : p.1 ∈ Ω) :
    (shiftMat H E η k S₀)⁻¹ p c = M8.localResolvent H Ω E k p c -
      ∑ w, (if w.1 ∈ M8.regionPlus Ω \ Ω then
        (∑ q, M8.localResolvent H Ω E k p q * H q w) * (shiftMat H E η k S₀)⁻¹ w c else 0) := by
  set G := M8.localResolvent H Ω E k with hG
  set A := shiftMat H E η k S₀ with hA
  set B := H - locZ E k • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) with hB
  have hAB : ∀ q w : Λ × Fin M, q.1 ∈ Ω → A q w = B q w := by
    intro q w hq
    have hqS : q ∈ S₀ := hS q (Finset.mem_union_left _ hq)
    rw [hA, hB, shiftMat, locZ]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have h1 : G p c = ∑ q, G p q * ∑ w, A q w * A⁻¹ w c := by
    have h2 : ∀ q, ∑ w, A q w * A⁻¹ w c = (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) q c := fun q => by
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_shiftMat hH hη hηk))]
    simp_rw [h2]
    rw [← Matrix.mul_apply, Matrix.mul_one]
  have h3 : G p c = ∑ w, (∑ q, G p q * B q w) * A⁻¹ w c := by
    have h4 : ∀ q, G p q * ∑ w, A q w * A⁻¹ w c = ∑ w, G p q * B q w * A⁻¹ w c := by
      intro q
      by_cases hq : q.1 ∈ Ω
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by rw [hAB q w hq, mul_assoc]
      · simp [hG, localResolvent_eq_zero E k Ω p q (Or.inr hq)]
    rw [h1]
    simp_rw [h4, Finset.sum_mul]
    exact Finset.sum_comm
  have h5 : ∀ w, (∑ q, G p q * B q w) * A⁻¹ w c =
      (if w = p then A⁻¹ w c else 0) +
        if w.1 ∈ M8.regionPlus Ω \ Ω then (∑ q, G p q * H q w) * A⁻¹ w c else 0 := by
    intro w
    by_cases hw : w.1 ∈ Ω
    · have h6 := (sub_mul_localResolvent E k Ω hH hk p w hp hw).2
      rw [← hB, ← hG] at h6
      have h7 : w.1 ∉ M8.regionPlus Ω \ Ω := fun h => (Finset.mem_sdiff.1 h).2 hw
      rw [h6, ite_eq_right h7, add_zero, Matrix.one_apply]
      by_cases hwp : w = p
      · rw [ite_eq_left hwp.symm, ite_eq_left hwp, one_mul]
      · rw [ite_eq_right (Ne.symm hwp), ite_eq_right hwp, zero_mul]
    · have hwp : w ≠ p := fun h => hw (h ▸ hp)
      have h6 : ∑ q, G p q * B q w = ∑ q, G p q * H q w := by
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq : q.1 ∈ Ω
        · have hqw : q ≠ w := fun h => hw (h ▸ hq)
          rw [hB, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hqw, smul_zero, sub_zero]
        · simp [hG, localResolvent_eq_zero E k Ω p q (Or.inr hq)]
      rw [ite_eq_right hwp, zero_add, h6]
      split_ifs with hR
      · rfl
      · refine mul_eq_zero_of_left (Finset.sum_eq_zero fun q _ => ?_) _
        by_cases hq : q.1 ∈ Ω
        · have hqw : q.1 ≠ w.1 := fun h => hw (h ▸ hq)
          rw [hr1 q w hqw fun hb => hR ?_, mul_zero]
          refine Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ ?_, hw⟩
          simp only [outerBoundary, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hw, q.1, hq, hqw, Or.inl hb⟩
        · simp [hG, localResolvent_eq_zero E k Ω p q (Or.inr hq)]
  have h8 : G p c = A⁻¹ p c + ∑ w, if w.1 ∈ M8.regionPlus Ω \ Ω then (∑ q, G p q * H q w) * A⁻¹ w c else 0 := by
    rw [h3]
    simp_rw [h5]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ p fun w => A⁻¹ w c, ite_eq_left (Finset.mem_univ _)]
  rw [h8]
  ring

include hr1 in
/-- The difference of `Ĝ` from `G_Ω` on the rows `Q ∪ Q'` and the columns in `S₀` has norm at most `k⁻³⁸`. -/
lemma exists_error (hH : H.IsHermitian) (hη : 0 < η) (hηk : η ≤ (k : ℝ) ^ (-2 : ℝ)) (hk : 1 ≤ k)
    {cdens cloc : ℝ} {Q Q' : Finset (Fin 3 → ℤ)} (hgood : M8.IsGoodPair cdens cloc E k Λ Q Q' H)
    (hS : ∀ p : Λ × Fin M, p.1 ∈ M8.regionPlus (M8.pairRegion Λ Q Q' k) → p ∈ S₀) :
    ∃ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, ‖Z‖ ≤ ((k : ℝ)⁻¹) ^ 38 ∧ ∀ p c : Λ × Fin M, p.1.1 ∈ Q ∪ Q' → c ∈ S₀ →
      (shiftMat H E η k S₀)⁻¹ p c = M8.localResolvent H (M8.pairRegion Λ Q Q' k) E k p c - Z p c := by
  set Ω := M8.pairRegion Λ Q Q' k with hΩ
  set G := M8.localResolvent H Ω E k with hG
  set A := shiftMat H E η k S₀ with hA
  set bd := M8.sitesOf (innerBoundary (nnGraph Λ) Ω) with hbd
  set R := M8.sitesOf (M8.regionPlus Ω \ Ω) with hR
  set X₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbProjSet M (Q ∪ Q') * G * orbProjSet M bd with hX₁
  set X₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbProjSet M (M8.sitesOf Ω) * H * orbProjSet M R with hX₂
  set P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := Matrix.diagonal fun p => if p ∈ S₀ then (1 : ℂ) else 0 with hP
  set X₃ := P * A⁻¹ * P with hX₃
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨X₁ * X₂ * X₃, ?_, fun p c hp hc => ?_⟩
  · have h12 : ‖X₁‖ * ‖X₂‖ ≤ (k : ℝ) ^ (-40 : ℝ) := hgood.2
    have h3 : ‖X₃‖ ≤ (k : ℝ) ^ 2 := norm_compress_shiftInv_le hH hη hηk hk
    calc ‖X₁ * X₂ * X₃‖ ≤ ‖X₁‖ * ‖X₂‖ * ‖X₃‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (k : ℝ) ^ (-40 : ℝ) * (k : ℝ) ^ 2 :=
          mul_le_mul h12 h3 (norm_nonneg _) (Real.rpow_nonneg hk0.le _)
      _ = ((k : ℝ)⁻¹) ^ 38 := by
          rw [Real.rpow_neg hk0.le, show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow,
            show (k : ℝ) ^ 40 = (k : ℝ) ^ 38 * (k : ℝ) ^ 2 by rw [← pow_add], mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 2 hk0.ne'), mul_one]
  · have hpΩ : p.1 ∈ Ω := by
      rw [hΩ, M8.pairRegion, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, p.1.1, hp, by rw [QD.Lib.Walk.supDist_self]; exact Nat.zero_le _⟩
    have hSR : ∀ w : Λ × Fin M, w.1 ∈ M8.regionPlus Ω \ Ω → w ∈ S₀ := fun w hw => hS w (Finset.mem_sdiff.1 hw).1
    have h12 : ∀ w, (X₁ * X₂) p w =
        if w.1 ∈ M8.regionPlus Ω \ Ω then ∑ q, G p q * H q w else 0 := by
      intro w
      rw [Matrix.mul_apply]
      split_ifs with hw
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [hX₁, hX₂, sandwich_apply, sandwich_apply, ite_eq_left hp, hR]
        simp only [mem_sitesOf, hbd, ite_eq_left hw]
        by_cases hqΩ : q.1 ∈ Ω
        · rw [ite_eq_left hqΩ]
          by_cases hqb : q.1 ∈ innerBoundary (nnGraph Λ) Ω
          · rw [ite_eq_left hqb]
          · rw [ite_eq_right hqb, zero_mul]
            have hwΩ := (Finset.mem_sdiff.1 hw).2
            have hqw : q.1 ≠ w.1 := fun h => hwΩ (h ▸ hqΩ)
            rw [hr1 q w hqw fun hb => hqb ?_, mul_zero]
            simp only [innerBoundary, Finset.mem_filter]
            exact ⟨hqΩ, w.1, hwΩ, hqw, Or.inl hb⟩
        · rw [ite_eq_right hqΩ, mul_zero, hG, localResolvent_eq_zero E k Ω p q (Or.inr hqΩ), zero_mul]
      · refine Finset.sum_eq_zero fun q _ => ?_
        rw [hX₂, sandwich_apply, hR]
        simp only [mem_sitesOf, ite_eq_right hw, ite_self, mul_zero]
    rw [row_equation Ω hr1 hH hη hηk hk hS p c hpΩ, Matrix.mul_apply]
    refine congrArg (G p c - ·) (Finset.sum_congr rfl fun w _ => ?_)
    rw [h12]
    split_ifs with hw
    · rw [hX₃, hP, Matrix.mul_diagonal, Matrix.diagonal_mul, ite_eq_left (hSR w hw), ite_eq_left hc, one_mul, mul_one]
    · rw [zero_mul]

end QD.M8Minors
