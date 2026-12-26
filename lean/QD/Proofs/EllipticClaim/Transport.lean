module

public import QD.Proofs.EllipticClaim.Reindex
public import QD.Proofs.EllipticClaim.Bounds
public import QD.Lib.UpperExists
public import QD.Lib.UpperUniqueHermitian
public import QD.Lib.Direction
public import QD.Lib.Walk

/-!
# `EllipticClaim`: the trace fields, the blocks and the masses under a translation of the inputs (§16.3)

The upper solution on an auxiliary cube exists and is unique for the Hermitian cube matrix, so every choice of upper solutions
is carried to the translated cube; hence so are the blocks `𝓡_{Q,Q'}` and the masses `ϖ_J`.
-/

public section

open scoped Matrix

namespace QD.EllipticClaim

variable {M : ℕ} {z : Site} {A A' : Finset Site}

private lemma isHermitian_cubeInput (c : Cond) (w : LatticeDirection M → ℝ) (Λ : Finset Site) (s : ℝ) :
    (cubeInputOf c w Λ s).IsHermitian := by
  unfold Matrix.IsHermitian cubeInputOf
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Complex.star_def, Complex.conj_ofReal]
  refine congrArg _ (Finset.sum_congr rfl fun ι _ => ?_)
  rw [Matrix.conjTranspose_smul, (QD.Lib.Direction.isHermitian_direction _ ι).eq, Complex.star_def, Complex.conj_ofReal]

/-- The trace field of an auxiliary cube is carried to the translated cube. -/
lemma sol_shift (hM : 0 < M) (h : Shift z A A') {J E : ℝ} (hJ : 1 ≤ J) {sol : UpperSolMap M}
    (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol) {ω ω' : Input M} (hc0 : ∀ x j, 0 ≤ ω.1 x j)
    (hdeg : ∀ x, ω.1.degree x ≤ 1 / 2)
    (hc : ∀ x ∈ A, ∀ y ∈ A, ω'.1.bond x y = ω.1.bond (x + z) (y + z))
    (hw : ∀ ι : CubeDirection A M, ω'.2 ι.toLattice = ω.2 (LatticeDirection.shift z ι.toLattice)) :
    sol ω'.1 A (cubeInputOf ω'.1 ω'.2 A (timeOf J)) =
      sol ω.1 A' (cubeInputOf ω.1 ω.2 A' (timeOf J)) ∘ shiftEquiv h := by
  have hJ0 : (0 : ℝ) < J := zero_lt_one.trans_le hJ
  have ht1 : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
  have hs0 : 0 ≤ timeOf J := sub_nonneg.2 ht1
  have hs1 : timeOf J ≤ 1 := sub_le_self _ (Real.rpow_nonneg hJ0.le _)
  have him : 0 < (auxParam E J).im := by
    have e : (auxParam E J).im = J ^ (-10 : ℝ) := by
      simp only [auxParam, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero]
    rw [e]
    exact Real.rpow_pos_of_pos hJ0 _
  set H := cubeInputOf ω.1 ω.2 A' (timeOf J) with hH
  set H' := cubeInputOf ω'.1 ω'.2 A (timeOf J) with hH'
  have hherm : H.IsHermitian := isHermitian_cubeInput _ _ _ _
  have hherm' : H'.IsHermitian := isHermitian_cubeInput _ _ _ _
  obtain ⟨g₀, hg₀, hg₀im⟩ := QD.Lib.UpperExists.upper_exists hM hherm
    (QD.Lib.Walk.walkMatrix_nonneg (Λ := A') hc0 hdeg)
    (QD.Lib.UpperUniqueHermitian.wardFacts_of_hermitian hM hherm _) hs0 hs1 _ him
  have hg : IsUpperSolution H (walkMatrix ω.1 A') (timeOf J) (auxParam E J) (sol ω.1 A' H) :=
    hsol _ _ _ ⟨g₀, him, hg₀, hg₀im⟩
  have htr : walkMatrix ω'.1 A = walkMatrix (translate z ω.1) A := by
    have hc' : ∀ x ∈ A, ∀ y ∈ A, ω'.1.bond x y = (translate z ω.1).bond x y := fun x hx y hy => by
      rw [hc x hx y hy, cond_bond_translate]
    ext x y
    unfold walkMatrix
    refine if_congr Iff.rfl (congrArg _ (Finset.sum_congr rfl fun y' hy' => ?_)) (hc' _ x.2 _ y.2)
    exact hc' _ x.2 _ (Finset.mem_of_mem_erase hy')
  have hre := isUpperSolution_reindex (shiftEquiv h) H (walkMatrix ω.1 A') (timeOf J) (auxParam E J) _ hg
  rw [← walkMatrix_shift h hc, ← cubeInputOf_shift h hc hw, ← hH'] at hre
  have hg' : IsUpperSolution H' (walkMatrix ω'.1 A) (timeOf J) (auxParam E J) (sol ω'.1 A H') :=
    hsol _ _ _ ⟨_, hre⟩
  rw [htr] at hre hg'
  refine QD.Lib.UpperUniqueHermitian.upperSolution_unique hM hherm' (cf := translate z ω.1) (fun x j => hc0 _ j)
    (fun x => ?_) hs0 hs1 hg' hre
  have e : (translate z ω.1).degree x = ω.1.degree (x + z) := by
    unfold Cond.degree translate
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_add_eq_add_sub]
  rw [e]
  exact hdeg _

/-- The inputs `ω'` on the cube `A` are the inputs `ω` on its translate by `z`. -/
@[expose] def Carries (z : Site) (A : Finset Site) (ω ω' : Input M) : Prop :=
  (∀ x ∈ A, ∀ y ∈ A, ω'.1.bond x y = ω.1.bond (x + z) (y + z)) ∧
    ∀ ι : CubeDirection A M, ω'.2 ι.toLattice = ω.2 (LatticeDirection.shift z ι.toLattice)

lemma carries_inputShift (z : Site) (A : Finset Site) (ω : Input M) : Carries z A ω (inputShift z ω) :=
  ⟨fun x _ y _ => cond_bond_translate _ x y, fun _ => rfl⟩

private lemma auxRemainder_carried (hM : 0 < M) (h : Shift z A A') {J E : ℝ} (hJ : 1 ≤ J) {sol : UpperSolMap M}
    (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol) {ω ω' : Input M} (hc0 : ∀ x j, 0 ≤ ω.1 x j)
    (hdeg : ∀ x, ω.1.degree x ≤ 1 / 2) (hω : Carries z A ω ω') :
    auxRemainder sol E J ω' A = (auxRemainder sol E J ω A').submatrix (shiftEquiv h) (shiftEquiv h) :=
  auxRemainder_shift h sol E J ω ω' hω.1 hω.2 (sol_shift hM h hJ hsol hc0 hdeg hω.1 hω.2)

lemma auxMass_carried (hM : 0 < M) {J E : ℝ} (hJ : 1 ≤ J) {sol : UpperSolMap M}
    (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol) {ω ω' : Input M} (hc0 : ∀ x j, 0 ≤ ω.1 x j)
    (hdeg : ∀ x, ω.1.degree x ≤ 1 / 2) {x : Site} (hω : Carries z (auxCube J fun i => (x i : ℝ)) ω ω') :
    auxMass sol E J ω' x = auxMass sol E J ω (x + z) := by
  have h : Shift z (auxCube J fun i => (x i : ℝ)) (auxCube J fun i => ((x + z) i : ℝ)) :=
    shift_auxCube J _ _ fun i => by rw [Pi.add_apply, Int.cast_add]
  unfold auxMass
  dsimp only
  rw [sol_shift hM h hJ hsol hc0 hdeg hω.1 hω.2, slidingAverage_shift h]
  have hm : ∀ g : (auxCube J fun i => ((x + z) i : ℝ)) → ℂ,
      massRatio (g ∘ shiftEquiv h) (vStarReal E) = massRatio g (vStarReal E) ∘ shiftEquiv h := fun _ => rfl
  rw [hm, slidingTransform_reindex, transposeSum_reindex, siteValue_shift h]

private lemma statBlockRaw_carried (hM : 0 < M) {J E : ℝ} (hJ : 1 ≤ J) {sol : UpperSolMap M}
    (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol) {ω ω' : Input M} (hc0 : ∀ x j, 0 ≤ ω.1 x j)
    (hdeg : ∀ x, ω.1.degree x ≤ 1 / 2) {t t' n m m' : Site} (ht : ∀ i, t' i + (⌈J⌉₊ : ℤ) * n i = t i + z i)
    (hω : Carries z (auxCube J fun i => (t i : ℝ) + ⌈J⌉₊ * (((m i : ℝ) + m' i) / 2) + ((⌈J⌉₊ : ℝ) - 1) / 2) ω ω')
    (u v : Site) :
    statBlockRaw sol E J ω t' (m + n) (m' + n) (u + z) (v + z) = statBlockRaw sol E J ω' t m m' u v := by
  set L := ⌈J⌉₊ with hL
  have h : Shift z (auxCube J fun i => (t i : ℝ) + L * (((m i : ℝ) + m' i) / 2) + ((L : ℝ) - 1) / 2)
      (auxCube J fun i => (t' i : ℝ) + L * ((((m + n) i : ℝ) + (m' + n) i) / 2) + ((L : ℝ) - 1) / 2) :=
    shift_auxCube J _ _ fun i => by
      have e : (t' i : ℝ) + (L : ℝ) * n i = t i + z i := by exact_mod_cast ht i
      simp only [Pi.add_apply, Int.cast_add]
      linear_combination e
  unfold statBlockRaw
  rw [← hL, matOnSites_shift h, add_sub_add_right_eq_sub]
  refine (congrArg (fun B => matOnSites B u v) (radialClip_submatrix (shiftEquiv h) _ _).symm).trans ?_
  refine congrArg (fun B => matOnSites (radialClip (blockClipBound M (m' - m)) B) u v) ?_
  ext x y
  have hr : auxRemainder sol E J ω' _ x y = auxRemainder sol E J ω _ (shiftEquiv h x) (shiftEquiv h y) :=
    congrFun (congrFun (auxRemainder_carried hM h hJ hsol hc0 hdeg hω) x) y
  exact if_congr (and_congr (shift_latticeBox ht m x.1) (shift_latticeBox ht m' y.1)) hr.symm rfl

/-- The blocks of the stationary operator are carried to those of the translated partition. -/
lemma statBlock_carried (hM : 0 < M) {J E : ℝ} (hJ : 1 ≤ J) {sol : UpperSolMap M}
    (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol) {ω ω' : Input M} (hc0 : ∀ x j, 0 ≤ ω.1 x j)
    (hdeg : ∀ x, ω.1.degree x ≤ 1 / 2) {t t' n m m' : Site} (ht : ∀ i, t' i + (⌈J⌉₊ : ℤ) * n i = t i + z i)
    (hω : J ^ (0.1 : ℝ) < (supDist m' m : ℝ) ∨
      Carries z (auxCube J fun i => (t i : ℝ) + ⌈J⌉₊ * (((m i : ℝ) + m' i) / 2) + ((⌈J⌉₊ : ℝ) - 1) / 2) ω ω')
    (u v : Site) :
    statBlock sol E J ω t' (m + n) (m' + n) (u + z) (v + z) = statBlock sol E J ω' t m m' u v := by
  have hd : supDist (m' + n) (m + n) = supDist m' m := by
    unfold supDist
    simp only [Pi.add_apply, add_sub_add_right_eq_sub]
  unfold statBlock
  rw [hd]
  by_cases hfar : J ^ (0.1 : ℝ) < (supDist m' m : ℝ)
  · simp only [ite_eq_left hfar]
  have hω := hω.resolve_left hfar
  simp only [ite_eq_right hfar, add_left_inj, lexLT_add]
  by_cases hor : m = m' ∨ LexLT m m'
  · simp only [ite_eq_left hor]
    exact statBlockRaw_carried hM hJ hsol hc0 hdeg ht hω u v
  · simp only [ite_eq_right hor]
    refine statBlockRaw_carried hM hJ hsol hc0 hdeg ht ?_ v u
    have e : (fun i => (t i : ℝ) + ⌈J⌉₊ * (((m' i : ℝ) + m i) / 2) + ((⌈J⌉₊ : ℝ) - 1) / 2) =
        fun i => (t i : ℝ) + ⌈J⌉₊ * (((m i : ℝ) + m' i) / 2) + ((⌈J⌉₊ : ℝ) - 1) / 2 := by
      funext i
      rw [add_comm (m' i : ℝ)]
    rwa [e]

end QD.EllipticClaim
