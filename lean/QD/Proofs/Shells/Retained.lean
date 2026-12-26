module

public import QD.Proofs.Shells.Outward

/-!
# Proposition 19.3 (b): the coefficients under the shell bounds

The sizes of `u_k = δ^k P A^{-(k+1)}ψ`, of `ℛ` and of `w_{l+1}`.
-/

public section

open Complex
open scoped Matrix InnerProductSpace

namespace QD.Shells

open QD.Lib.ExtendCube QD.Lib.L1Shells

variable {M : ℕ} {H : Mat M} {x₀ : Site} {l : ℕ} {E δ K : ℝ}

lemma vecNorm2_restrict_le (S : Finset Site) (φ : Hil M) : vecNorm2 (restrictToCube S φ) ≤ ‖φ‖ := by
  set v := restrictToCube S φ with hv
  have h1 : ⟪extendCubeVec v, φ⟫_ℂ = ((vecNorm2 v ^ 2 : ℝ) : ℂ) := by
    rw [inner_ext_left, ← hv, vecNorm2_sq]
    push_cast
    exact Finset.sum_congr rfl fun p _ => RCLike.conj_mul (v p)
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (extendCubeVec v) φ
  rw [h1, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_ext, sq] at h2
  rcases (vecNorm2_nonneg v).eq_or_lt with h | h
  · rw [← h]
    exact norm_nonneg _
  exact le_of_mul_le_mul_left h2 h

/-- A diagonal block has at most the norm of the larger block. -/
lemma vecNorm2_compress_le {S T : Finset Site} (hST : S ⊆ T) {C : ℝ}
    (hC : matOpNorm (matCompress H T T) ≤ C) (u : S × Fin M → ℂ) :
    vecNorm2 (matCompress H S S *ᵥ u) ≤ C * vecNorm2 u := by
  set w := restrictToCube T (extendCubeVec u) with hw
  have he : extendCubeVec w = extendCubeVec u := by
    refine ext_restrict fun a ha => hST ?_
    by_contra k
    rw [extendCubeVec_apply, dite_eq_right k] at ha
    exact ha rfl
  have e : matCompress H S S *ᵥ u = restrictToCube S (extendCubeVec (matCompress H T T *ᵥ w)) := by
    funext p
    have hp : p.1.1 ∈ T := hST p.1.2
    rw [restrictToCube, extendCubeVec_apply, dite_eq_left hp]
    change ∑ q : S × Fin M, H (p.1.1, p.2) (q.1.1, q.2) * u q = ∑ q : T × Fin M, H (p.1.1, p.2) (q.1.1, q.2) * w q
    rw [← tsum_mul_extendCubeVec, ← tsum_mul_extendCubeVec, he]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  rw [e]
  refine (vecNorm2_restrict_le S _).trans ?_
  rw [norm_ext]
  refine (vecNorm2_mulVec_le _ _).trans (mul_le_mul hC ?_ (vecNorm2_nonneg _) hC0)
  rw [← norm_ext u]
  exact vecNorm2_restrict_le T _

lemma matOpNorm_ballMatrix_le (hK : 1 ≤ K)
    (h1 : matOpNorm (matCompress H (shellBall x₀ (l + 1)) (shellBall x₀ (l + 1))) ≤ K) (hE : |E| ≤ 3) :
    matOpNorm (ballMatrix H x₀ l (E : ℂ)) ≤ 5 * K := by
  refine matOpNorm_le_of_vecNorm2 _ (by linarith) fun u => ?_
  have hsub : shellBall x₀ l ⊆ shellBall x₀ (l + 1) := fun x hx =>
    mem_shellBall.2 ((mem_shellBall.1 hx).trans (by omega))
  set D : Matrix (shellBall x₀ l × Fin M) (shellBall x₀ l × Fin M) ℂ :=
    Matrix.diagonal fun a => if a.1.1 ∈ shellSet x₀ l then 1 else 0 with hD
  have hDu : vecNorm2 (D *ᵥ u) ≤ vecNorm2 u := by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    rw [hD, Matrix.mulVec_diagonal]
    split_ifs
    · rw [one_mul]
    · rw [zero_mul, norm_zero]
      exact norm_nonneg _
  have e : ballMatrix H x₀ l (E : ℂ) *ᵥ u =
      matCompress H (shellBall x₀ l) (shellBall x₀ l) *ᵥ u - (E : ℂ) • u - I • (D *ᵥ u) := by
    rw [ballMatrix, ← hD, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec]
  have h2 : vecNorm2 ((E : ℂ) • u) ≤ 3 * vecNorm2 u := by
    rw [vecNorm2_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hE (vecNorm2_nonneg _)
  have h3 : vecNorm2 (I • (D *ᵥ u)) ≤ vecNorm2 u := by
    rwa [vecNorm2_smul, Complex.norm_I, one_mul]
  rw [e]
  refine (vecNorm2_sub_le _ _).trans ((add_le_add (vecNorm2_sub_le _ _) h3).trans ?_)
  have h4 := vecNorm2_compress_le hsub h1 u
  have h5 : (K + 4) * vecNorm2 u ≤ 5 * K * vecNorm2 u :=
    mul_le_mul_of_nonneg_right (by linarith) (vecNorm2_nonneg _)
  linarith

/-- `‖ℛ‖ ≤ 1 + K` (proof of Proposition 19.3). -/
lemma vecNorm2_shellLoad_le (hK : 0 ≤ K)
    (h1 : matOpNorm (matCompress H (shellBall x₀ (l + 1)) (shellBall x₀ (l + 1))) ≤ K)
    (u : shellSet x₀ l × Fin M → ℂ) : vecNorm2 (shellLoad H x₀ l *ᵥ u) ≤ (1 + K) * vecNorm2 u := by
  set S := shellBall x₀ (l + 1) with hS
  set w := restrictToCube S (extendCubeVec u) with hw
  have hsub : shellSet x₀ l ⊆ S := fun x hx => mem_shellBall.2 ((mem_shellSet.1 hx).trans_le (by omega))
  have he : extendCubeVec w = extendCubeVec u := by
    refine ext_restrict fun a ha => hsub ?_
    by_contra k
    rw [extendCubeVec_apply, dite_eq_right k] at ha
    exact ha rfl
  have hwn : vecNorm2 w ≤ vecNorm2 u := by
    rw [← norm_ext u]
    exact vecNorm2_restrict_le S _
  set m : S × Fin M → ℂ := fun p => if p.1.1 ∈ shellSet x₀ (l + 1) then (matCompress H S S *ᵥ w) p else 0 with hm
  have e : shellLoad H x₀ l *ᵥ u = I • w + m := by
    funext p
    have hwp : w p = if h : p.1.1 ∈ shellSet x₀ l then u (⟨p.1.1, h⟩, p.2) else 0 := extendCubeVec_apply u _
    have hHw : (matCompress H S S *ᵥ w) p = ∑ q : shellSet x₀ l × Fin M, H (p.1.1, p.2) (q.1.1, q.2) * u q := by
      change ∑ q : S × Fin M, H (p.1.1, p.2) (q.1.1, q.2) * w q = _
      rw [← tsum_mul_extendCubeVec, ← tsum_mul_extendCubeVec, he]
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hwp]
    change ∑ q, shellLoad H x₀ l p q * u q = _
    by_cases hp : p.1.1 ∈ shellSet x₀ l
    · have hp1 : p.1.1 ∉ shellSet x₀ (l + 1) := fun c => by
        have a1 := mem_shellSet.1 hp
        have a2 := mem_shellSet.1 c
        omega
      rw [dite_eq_left hp, hm]
      change _ = _ + if _ then _ else _
      rw [ite_eq_right hp1, add_zero, Finset.sum_eq_single (⟨p.1.1, hp⟩, p.2)]
      · rw [shellLoad, ite_eq_left ⟨rfl, rfl⟩]
      · intro q _ hq
        rw [shellLoad, ite_eq_right, ite_eq_right hp1, zero_mul]
        exact fun c => hq (Prod.ext (Subtype.ext c.1.symm) c.2.symm)
      · exact fun k => absurd (Finset.mem_univ _) k
    · have hne : ∀ q : shellSet x₀ l × Fin M, ¬(p.1.1 = q.1.1 ∧ p.2 = q.2) := fun q c => hp (c.1 ▸ q.1.2)
      rw [dite_eq_right hp, mul_zero, zero_add, hm]
      change _ = if _ then _ else _
      split_ifs with hp1
      · rw [hHw]
        exact Finset.sum_congr rfl fun q _ => by rw [shellLoad, ite_eq_right (hne q), ite_eq_left hp1]
      · exact Finset.sum_eq_zero fun q _ => by rw [shellLoad, ite_eq_right (hne q), ite_eq_right hp1, zero_mul]
  have hmn : vecNorm2 m ≤ vecNorm2 (matCompress H S S *ᵥ w) := by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    rw [hm]
    change ‖if _ then _ else _‖ ≤ _
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  rw [e]
  refine (vecNorm2_add_le _ _).trans ?_
  rw [vecNorm2_smul, Complex.norm_I, one_mul, add_mul, one_mul]
  refine add_le_add hwn (hmn.trans ((vecNorm2_mulVec_le _ _).trans ?_))
  exact mul_le_mul h1 hwn (vecNorm2_nonneg _) hK

lemma ballToBoundary_eq_submatrix :
    ballToBoundary (M := M) x₀ l = (1 : Matrix _ _ ℂ).submatrix (shellIncl x₀ le_rfl) id := by
  ext a b
  rw [ballToBoundary, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
  refine ite_congr (propext ⟨fun h => ?_, fun h => ?_⟩) (fun _ => rfl) fun _ => rfl
  · exact Prod.ext (Subtype.ext h.1) h.2
  · subst h
    exact ⟨rfl, rfl⟩

/-- `‖P_{∂𝖢} v‖` is the norm of the part of `v` on the outer sphere. -/
lemma vecNorm2_boundary (v : shellBall x₀ l × Fin M → ℂ) :
    vecNorm2 (ballToBoundary x₀ l *ᵥ v) = vecNorm2 (shellMask x₀ l l v) := by
  have h : ballToBoundary x₀ l *ᵥ v = v ∘ shellIncl x₀ le_rfl := by
    rw [ballToBoundary_eq_submatrix]
    funext a
    change ((1 : Matrix (shellBall x₀ l × Fin M) (shellBall x₀ l × Fin M) ℂ) *ᵥ v) (shellIncl x₀ le_rfl a) = _
    rw [Matrix.one_mulVec]
    rfl
  rw [h, vecNorm2_shellMask le_rfl]

/-- **The sizes of the shell coefficients** under the shell bounds (i) (proof of Proposition 19.3).
-/
lemma coeff_data (hH : IsShellSetting H) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {j₁ j₂ : ℝ}
    {Y : ℝ → Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ}
    (hY : ShellBoundsWith H Φ x₀ l K (Set.Icc j₁ j₂) Y) (hK : 1 ≤ K) (hE : E ∈ Set.Icc j₁ j₂) (hE3 : |E| ≤ 3)
    (hδ : 0 ≤ δ) {ψ : Hil M} (hψ : IsLocalPreparation M l x₀ ψ) :
    ∃ u : ℕ → (shellSet x₀ l × Fin M → ℂ),
      (∀ k ≤ l, shellCoeff H x₀ l E δ ψ k = -(shellLoad H x₀ l *ᵥ u k)) ∧
      (∀ k ≤ l, vecNorm2 (u k) ≤ δ ^ k * K ^ (k + 1)) ∧
      (∃ j ≤ l, δ ^ j * (outwardConst l * (K ^ ((l + 1) ^ 2))⁻¹) ≤ vecNorm2 (u j)) ∧
      vecNorm2 (shellCoeff H x₀ l E δ ψ (l + 1)) ≤ δ ^ (l + 1) * K ^ (l + 1) := by
  set A := ballMatrix H x₀ l (E : ℂ) with hAdef
  set ψC := restrictToCube (shellBall x₀ l) ψ with hψC
  have hψe : extendCubeVec ψC = ψ := ext_restrict fun a ha => mem_shellBall.2 (hψ.2 a ha)
  have hψn : vecNorm2 ψC = 1 := by rw [← norm_ext, hψe, hψ.1]
  obtain ⟨hAu, hAinv⟩ := hY.1.2.2 E hE
  rw [← hAdef] at hAu hAinv
  have hinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).1 hAu)
  have hpow : ∀ i j : ℕ, A ^ i * A⁻¹ ^ (i + j) = A⁻¹ ^ j := by
    intro i
    induction i with
    | zero =>
      intro j
      rw [pow_zero, Matrix.one_mul, zero_add]
    | succ i ih =>
      intro j
      rw [pow_succ A, show i + 1 + j = (i + j) + 1 by omega, pow_succ' A⁻¹, Matrix.mul_assoc,
        ← Matrix.mul_assoc A, hinv, Matrix.one_mul, ih]
  set a : ℕ → (shellBall x₀ l × Fin M → ℂ) := fun k => A⁻¹ ^ (k + 1) *ᵥ ψC with ha
  have han : ∀ k, vecNorm2 (a k) ≤ K ^ (k + 1) := fun k => by
    have h := vecNorm2_pow_le hAinv (k + 1) ψC
    rwa [hψn, mul_one] at h
  have hrec : ∀ k ≤ l, A ^ k *ᵥ a l = a (l - k) := fun k hk => by
    change A ^ k *ᵥ (A⁻¹ ^ (l + 1) *ᵥ ψC) = A⁻¹ ^ (l - k + 1) *ᵥ ψC
    rw [Matrix.mulVec_mulVec, show l + 1 = k + (l - k + 1) by omega, hpow]
  have h1 : vecNorm2 (A ^ (l + 1) *ᵥ a l) = 1 := by
    change vecNorm2 (A ^ (l + 1) *ᵥ (A⁻¹ ^ (l + 1) *ᵥ ψC)) = 1
    have h := hpow (l + 1) 0
    rw [add_zero, pow_zero] at h
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec, hψn]
  obtain ⟨j, hj, hbig⟩ := exists_outer_large hH hK (E : ℂ) (matOpNorm_ballMatrix_le hK hY.1.1 hE3)
    hY.1.2.1 a hrec h1
  have hnorm : ∀ k, vecNorm2 (((δ : ℂ) ^ k) • (ballToBoundary x₀ l *ᵥ a k)) =
      δ ^ k * vecNorm2 (ballToBoundary x₀ l *ᵥ a k) := fun k => by
    rw [vecNorm2_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ]
  refine ⟨fun k => ((δ : ℂ) ^ k) • (ballToBoundary x₀ l *ᵥ a k), fun k hk => ?_, fun k _ => ?_,
    ⟨j, hj, ?_⟩, ?_⟩
  · rw [shellCoeff_low hk, ← hAdef, ← hψC, Matrix.mulVec_smul, neg_smul]
  · rw [hnorm]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hδ _)
    rw [vecNorm2_boundary]
    refine le_trans ?_ (han k)
    rw [vecNorm2_shellMask le_rfl]
    exact vecNorm2_comp_le (shellIncl_injective le_rfl) _
  · rw [hnorm, vecNorm2_boundary]
    exact mul_le_mul_of_nonneg_left hbig (pow_nonneg hδ _)
  · rw [shellCoeff_top, ← hAdef, ← hψC, vecNorm2_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ,
      ← norm_ext, ext_ballToPlus, norm_ext]
    exact mul_le_mul_of_nonneg_left (han l) (pow_nonneg hδ _)

end QD.Shells
