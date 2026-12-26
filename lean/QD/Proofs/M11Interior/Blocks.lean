module

public import QD.Proofs.M11Interior.Forms
public import QD.Proofs.M11Interior.Compare
public import QD.Lib.M6Path

/-!
# Lemma 16.7: the blocks of the retained pairs

The stationary block of a pair seen far inside the cube is computed on an auxiliary cube which lies inside the cube; there the
two remainders agree up to `2J^{-4}`. The block of the cube is below the clipping bound, so clipping at most doubles the error.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator NNReal

namespace QD.M11Interior

open QD.Lib.MeansSeen QD.Lib.ReconBoxes QD.Lib.CubeOffsets QD.Lib.M11CorrectorFields

variable {M : ℕ} {Λ : Finset Site} {J E CF : ℝ} {cf : Cond} {w : LatticeDirection M → ℝ} {sol : UpperSolMap M}
  {a t : Site} {n : ℕ}

/-- The remainder of the cube at the energy `E`. -/
noncomputable def remE (cf : Cond) (J E : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Matrix Λ Λ ℂ :=
  remMat (walkMatrix cf Λ) (J ^ 2)⁻¹ (tMat Λ J E g) (xMat cf J H' (E : ℂ) g)

/-- The remainder at the energy `E` in the form of `QD.cubeB`. -/
lemma cubeRemainder_eq (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) (hJ : 0 ≤ J) :
    cubeRemainder (walkMatrix cf Λ) (slidingAverage Λ (ellOf J)) (tauOf J) (vStarReal E) g
      (shiftedResolvent H' (walkMatrix cf Λ) (timeOf J) (E : ℂ) g) = remE cf J E H' g := by
  rw [tauOf_eq hJ]
  rfl

lemma remE_transpose (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : (remE cf J E H' g)ᵀ = remE cf J E H' g :=
  remMat_transpose_symm _ _ _ _ (Matrix.ext fun x y => QD.Lib.Walk.walkMatrix_symm y x)

lemma realOnSites_symm (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) (x y : Site) :
    realOnSites (remE cf J E H' g) x y = realOnSites (remE cf J E H' g) y x := by
  unfold realOnSites
  by_cases hx : x ∈ Λ <;> by_cases hy : y ∈ Λ <;> simp only [hx, hy, dite_true, dite_false]
  have h := congrFun (congrFun (remE_transpose (cf := cf) (J := J) (E := E) H' g) ⟨x, hx⟩) ⟨y, hy⟩
  rw [Matrix.transpose_apply] at h
  rw [h]

/-- The input of an auxiliary cube at the Brownian input of the cube. -/
lemma cubeInputOf_eq {Ω : Type*} (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (ω : Ω) (Q : Finset Site) (hJ : 1000 ≤ J) :
    cubeInputOf cf (fun ι => W ι (timeOf J).toNNReal ω / √((timeOf J).toNNReal : ℝ)) Q (timeOf J) =
      hermitianBM (walkMatrix cf Q) W (timeOf J).toNNReal ω := by
  have hs : 0 < timeOf J := by
    have h1 : J ^ (-2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
    unfold timeOf
    linarith
  have hc : ((timeOf J).toNNReal : ℝ) = timeOf J := Real.coe_toNNReal _ hs.le
  rw [QD.Lib.M6Path.hermitianBM_eq_input]
  unfold cubeInputOf QD.Lib.M6Path.input QD.Lib.M6Path.coords
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [smul_smul, ← Complex.ofReal_mul, hc, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.2 hs)]

lemma matOpNorm_of_zero_complex {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ} (h : ∀ x y, A x y = 0) :
    matOpNorm A = 0 := by
  have e : A = 0 := by
    ext x y
    exact h x y
  rw [e]
  simp [matOpNorm]

/-! ### Radial clipping -/

/-- Clipping at a bound which `B` satisfies at most doubles the distance to `B`. -/
lemma radialClip_sub_le {m : Type*} [Fintype m] [DecidableEq m] {b : ℝ} (A B : Matrix m m ℝ) (hB : matOpNorm B ≤ b) :
    matOpNorm (B - radialClip b A) ≤ 2 * matOpNorm (A - B) := by
  have h0 : ∀ X : Matrix m m ℝ, 0 ≤ matOpNorm X := fun X => norm_nonneg _
  have hsub : ∀ X Y : Matrix m m ℝ, matOpNorm (X - Y) = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) X -
      Matrix.toEuclideanCLM (𝕜 := ℝ) Y‖ := fun X Y => by rw [matOpNorm, map_sub]
  have hrev : matOpNorm (B - A) = matOpNorm (A - B) := by rw [hsub, hsub, norm_sub_rev]
  unfold radialClip
  split_ifs with h
  · rw [hrev]
    linarith [h0 (A - B)]
  · have hA : b < matOpNorm A := not_le.1 h
    have hb : 0 ≤ b := (h0 B).trans hB
    have hA0 : 0 < matOpNorm A := hb.trans_lt hA
    have h1 : matOpNorm (A - (b / matOpNorm A) • A) = matOpNorm A - b := by
      have e : A - (b / matOpNorm A) • A = (1 - b / matOpNorm A) • A := by rw [sub_smul, one_smul]
      have h2 : 0 ≤ 1 - b / matOpNorm A := sub_nonneg.2 ((div_le_one hA0).2 hA.le)
      rw [e, matOpNorm, map_smul, norm_smul, Real.norm_of_nonneg h2, ← matOpNorm, sub_mul, one_mul,
        div_mul_cancel₀ _ hA0.ne']
    have h3 : matOpNorm A ≤ matOpNorm B + matOpNorm (A - B) := by
      rw [hsub]
      exact norm_le_norm_add_norm_sub' _ _
    have h4 : matOpNorm (B - (b / matOpNorm A) • A) ≤
        matOpNorm (B - A) + matOpNorm (A - (b / matOpNorm A) • A) := by
      rw [hsub, hsub, hsub]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith

/-! ### The geometry of a retained pair seen from far inside -/

/-- The auxiliary cube centred at a point `p` within `4J^2` of a site far inside the cube: it lies in the cube, its
artificial faces are far from the site, and it contains the points within `4J^2` of `p`. -/
lemma center_geometry (hJ : 1000 ≤ J) {x0 : Site} (hfar : FarIn (cube a n) J x0) (p : Fin 3 → ℝ)
    (hx0p : ∀ i, |(x0 i : ℝ) - p i| ≤ 4 * J ^ 2) :
    ∃ b : Site, auxCube J p = cube b ⌈J ^ (100 : ℝ)⌉₊ ∧ cube b ⌈J ^ (100 : ℝ)⌉₊ ⊆ cube a n ∧
      Deep x0 (cube a n) (cube b ⌈J ^ (100 : ℝ)⌉₊) (2 * J ^ 90) ∧
      ∀ x : Site, (∀ i, |(x i : ℝ) - p i| ≤ 4 * J ^ 2) →
        x ∈ cube b ⌈J ^ (100 : ℝ)⌉₊ ∧ (supDist x0 x : ℝ) ≤ J ^ 90 / 2 := by
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  set N := ⌈J ^ (100 : ℝ)⌉₊ with hN
  set b : Site := fun i => ⌊p i - ((N : ℝ) - 1) / 2⌋ - 1 with hb
  have hpair : auxCube J p = cube b N := rfl
  have hN1 : J ^ 100 ≤ (N : ℝ) := by
    have e : J ^ (100 : ℝ) = J ^ 100 := by exact_mod_cast Real.rpow_natCast J 100
    rw [← e]
    exact Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ J ^ 100 + 1 := by
    have e : J ^ (100 : ℝ) = J ^ 100 := by exact_mod_cast Real.rpow_natCast J 100
    rw [← e]
    exact (Nat.ceil_lt_add_one (Real.rpow_nonneg hJ0.le _)).le
  -- powers of `J`
  have h2J : (1000 : ℝ) * J ^ 2 ≤ J ^ 3 := by
    rw [pow_succ' J 2]
    exact mul_le_mul_of_nonneg_right hJ (by positivity)
  have h90 : 1000 * J ^ 3 ≤ J ^ 90 := by
    have h1 : 1000 * J ^ 3 ≤ J * J ^ 3 := mul_le_mul_of_nonneg_right hJ (by positivity)
    rw [← pow_succ'] at h1
    exact h1.trans (pow_le_pow_right₀ hJ1 (by norm_num))
  have h100 : 1000 * J ^ 90 ≤ J ^ 100 := by
    have h1 : 1000 * J ^ 90 ≤ J * J ^ 90 := mul_le_mul_of_nonneg_right hJ (by positivity)
    rw [← pow_succ'] at h1
    exact h1.trans (pow_le_pow_right₀ hJ1 (by norm_num))
  have h102 : 1000 * J ^ 100 ≤ J ^ 102 := by
    have h1 : 1000 * J ^ 100 ≤ J * J ^ 100 := mul_le_mul_of_nonneg_right hJ (by positivity)
    rw [← pow_succ'] at h1
    exact h1.trans (pow_le_pow_right₀ hJ1 (by norm_num))
  have h32 : (1000 : ℝ) ≤ J ^ 2 := hJ.trans (by
    conv_lhs => rw [← pow_one J]
    exact pow_le_pow_right₀ hJ1 (by norm_num))
  -- membership in the auxiliary cube
  have hmem : ∀ y : Site, (∀ i, |(y i : ℝ) - p i| ≤ ((N : ℝ) - 3) / 2) → y ∈ cube b N := by
    intro y hy
    unfold cube box
    rw [Finset.mem_Icc]
    have key : ∀ i, b i + 1 ≤ y i ∧ y i ≤ b i + N := by
      intro i
      obtain ⟨g1, g2⟩ := abs_le.1 (hy i)
      have f1 := Int.floor_le (p i - ((N : ℝ) - 1) / 2)
      have f2 := Int.lt_floor_add_one (p i - ((N : ℝ) - 1) / 2)
      have r1 : (⌊p i - ((N : ℝ) - 1) / 2⌋ : ℝ) ≤ y i := by linarith
      have r2 : (y i : ℝ) < ⌊p i - ((N : ℝ) - 1) / 2⌋ + N - 1 := by linarith
      have z1 : ⌊p i - ((N : ℝ) - 1) / 2⌋ ≤ y i := by exact_mod_cast r1
      have z2 : y i < ⌊p i - ((N : ℝ) - 1) / 2⌋ + N - 1 := by exact_mod_cast r2
      simp only [hb]
      omega
    exact ⟨fun i => (key i).1, fun i => (key i).2⟩
  have hclose : ∀ y : Site, ∀ r : ℝ, (supDist x0 y : ℝ) ≤ r → ∀ i, |(y i : ℝ) - p i| ≤ r + 4 * J ^ 2 := by
    intro y r hy i
    have h1 : ((x0 i - y i).natAbs : ℝ) ≤ supDist x0 y :=
      Nat.cast_le.2 (Finset.le_sup (f := fun j => (x0 j - y j).natAbs) (Finset.mem_univ i))
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, abs_sub_comm] at h1
    have h2 := abs_sub_le (y i : ℝ) (x0 i) (p i)
    have h3 := hx0p i
    linarith
  have hsub : cube b N ⊆ cube a n := by
    intro u hu
    by_contra hun
    have h1 := hfar.2 u hun
    have e : J ^ (102 : ℝ) = J ^ 102 := by exact_mod_cast Real.rpow_natCast J 102
    rw [e] at h1
    have h2 : (supDist x0 u : ℝ) ≤ J ^ 100 := by
      have h3 : supDist x0 u ≤ ⌊J ^ 100⌋₊ := by
        refine Finset.sup_le fun i _ => Nat.le_floor ?_
        rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
        unfold cube box at hu
        rw [Finset.mem_Icc] at hu
        have u1 : (b i : ℝ) + 1 ≤ u i := by exact_mod_cast hu.1 i
        have u2 : (u i : ℝ) ≤ b i + N := by exact_mod_cast hu.2 i
        have f1 := Int.floor_le (p i - ((N : ℝ) - 1) / 2)
        have f2 := Int.lt_floor_add_one (p i - ((N : ℝ) - 1) / 2)
        have eb : (b i : ℝ) = ⌊p i - ((N : ℝ) - 1) / 2⌋ - 1 := by simp only [hb, Int.cast_sub, Int.cast_one]
        have hup : |(u i : ℝ) - p i| ≤ (N : ℝ) / 2 + 1 := by
          rw [abs_le]
          constructor <;> linarith
        have h4 := abs_sub_le (x0 i : ℝ) (p i) (u i)
        rw [abs_sub_comm (p i)] at h4
        have h5 := hx0p i
        linarith
      exact (Nat.cast_le.2 h3).trans (Nat.floor_le (by positivity))
    have h6 : (0 : ℝ) < J ^ 100 := pow_pos hJ0 100
    linarith
  refine ⟨b, hpair, hsub, fun y _ hy => hmem y fun i => ?_, fun x hx => ⟨hmem x fun i => ?_, ?_⟩⟩
  · refine (hclose y _ hy i).trans ?_
    linarith
  · refine (hx i).trans ?_
    linarith
  · have h3 : supDist x0 x ≤ ⌊J ^ 90 / 2⌋₊ := by
      refine Finset.sup_le fun i _ => Nat.le_floor ?_
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
      have h4 := abs_sub_le (x0 i : ℝ) (p i) (x i)
      rw [abs_sub_comm (p i)] at h4
      have h5 := hx0p i
      have h6 := hx i
      linarith
    exact (Nat.cast_le.2 h3).trans (Nat.floor_le (by positivity))

/-- The auxiliary cube of a retained seen pair lies in the cube, contains the two boxes, and has its artificial faces far from
the seeing site. -/
lemma pair_geometry (hJ : 1000 ≤ J) {c x0 m m' : Site} (hfar : FarIn (cube a n) J x0)
    (hx0 : x0 ∈ latticeBox t ⌈J⌉₊ c) (hc : Btw m m' c) (hd : (supDist m' m : ℝ) ≤ J ^ (0.1 : ℝ)) :
    ∃ b : Site, pairCube J t m m' = cube b ⌈J ^ (100 : ℝ)⌉₊ ∧ cube b ⌈J ^ (100 : ℝ)⌉₊ ⊆ cube a n ∧
      Deep x0 (cube a n) (cube b ⌈J ^ (100 : ℝ)⌉₊) (2 * J ^ 90) ∧
      ∀ c', Btw m m' c' → ∀ x ∈ latticeBox t ⌈J⌉₊ c', x ∈ cube b ⌈J ^ (100 : ℝ)⌉₊ ∧ (supDist x0 x : ℝ) ≤ J ^ 90 / 2 := by
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hLJ : (⌈J⌉₊ : ℝ) ≤ J + 1 := (Nat.ceil_lt_add_one hJ0.le).le
  have hu1 : J ^ (0.1 : ℝ) ≤ J := by
    conv_rhs => rw [← Real.rpow_one J]
    exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  -- the points of the boxes are within `4J^2` of the midpoint
  have hnear : ∀ c', Btw m m' c' → ∀ x ∈ latticeBox t ⌈J⌉₊ c', ∀ i,
      |(x i : ℝ) - ((t i : ℝ) + ⌈J⌉₊ * (((m i : ℝ) + m' i) / 2) + ((⌈J⌉₊ : ℝ) - 1) / 2)| ≤ 4 * J ^ 2 := by
    intro c' hc' x hx i
    refine (near_centre (J := J) hx hc' hd i).trans ?_
    have h1 : (⌈J⌉₊ : ℝ) * (J ^ (0.1 : ℝ) + 1) ≤ (J + 1) * (J + 1) :=
      mul_le_mul hLJ (by linarith) (add_nonneg (Real.rpow_nonneg hJ0.le _) zero_le_one) (by linarith)
    have h2 : J ≤ J ^ 2 := by
      conv_lhs => rw [← pow_one J]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
    nlinarith
  obtain ⟨b, h1, h2, h3, h4⟩ := center_geometry hJ hfar _ (hnear c hc x0 hx0)
  exact ⟨b, h1, h2, h3, fun c' hc' x hx => h4 x (hnear c' hc' x hx)⟩

/-! ### The blocks of the cube -/

/-- The blocks of the remainder of a good cube between the boxes of a merged partition (16.8). -/
lemma form_blocks {H' : Matrix (cube a n × Fin M) (cube a n × Fin M) ℂ} {g : cube a n → ℂ} (hJ : 1000 ≤ J)
    (hCF : 0 ≤ CF) (hn : ⌈J⌉₊ ≤ n) (hF : FormAt cf J E CF H' g) (t m k : Site) :
    matOpNorm (Matrix.of fun x y : cube a n =>
      if x.1 ∈ cubeBox a n t ⌈J⌉₊ m ∧ y.1 ∈ cubeBox a n t ⌈J⌉₊ (m + k) then remE cf J E H' g x y else 0) ≤
      CF * min ((M : ℝ) ^ (-(0.40 : ℝ))) ((1 + Site.norm k) ^ (-(200 : ℝ))) := by
  have hJ0 : (0 : ℝ) < J := by linarith
  have hR0 : 0 ≤ CF * min ((M : ℝ) ^ (-(0.40 : ℝ))) ((1 + Site.norm k) ^ (-(200 : ℝ))) :=
    mul_nonneg hCF (le_min (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (add_nonneg zero_le_one (site_norm_nonneg k)) _))
  by_cases hne : (cubeBox a n t ⌈J⌉₊ m).Nonempty ∧ (cubeBox a n t ⌈J⌉₊ (m + k)).Nonempty
  swap
  · refine le_of_eq_of_le (matOpNorm_of_zero_complex fun x y => ?_) hR0
    rw [Matrix.of_apply, ite_eq_right]
    exact fun h => hne ⟨⟨x.1, h.1⟩, ⟨y.1, h.2⟩⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := cube_partition (a := a) (t := t) (n := n) (Nat.ceil_pos.2 hJ0) (Nat.le_ceil J)
    (Nat.ceil_lt_add_one hJ0.le).le hn
  have h := hF.2.1 _ p1 p2 p3 p4 p5 m k hne.1 hne.2
  rw [← cubeRemainder_eq H' g hJ0.le]
  exact h

lemma remE_blocks {H' : Matrix (cube a n × Fin M) (cube a n × Fin M) ℂ} {g : cube a n → ℂ} (hJ : 1000 ≤ J)
    (hCF : 0 ≤ CF) (hn : ⌈J⌉₊ ≤ n) (hF : FormAt cf J E CF H' g) (t m k : Site) :
    matOpNorm (Matrix.of fun x y : (cubeBox a n t ⌈J⌉₊ m ∪ cubeBox a n t ⌈J⌉₊ (m + k) : Finset Site) =>
      if x.1 ∈ cubeBox a n t ⌈J⌉₊ m ∧ y.1 ∈ cubeBox a n t ⌈J⌉₊ (m + k) then
        realOnSites (remE cf J E H' g) x.1 y.1 else 0) ≤ CF * (1 + Site.norm k) ^ (-(200 : ℝ)) :=
  block_of_cube _ _ _ ((form_blocks hJ hCF hn hF t m k).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hCF))

/-! ### From the remainders to the blocks -/

variable {P Qm Qm' : Finset Site}

/-- Two site matrices which agree near a site in the sense of `QD.M11Interior.Half` have close blocks there. -/
lemma block_of_half {h : P ⊆ Λ} {x0 : Site} {R₁ : Matrix Λ Λ ℂ} {R₂ : Matrix P P ℂ} {r ε : ℝ}
    (hh : Half (siteGeo h x0).ι (siteGeo h x0).ρ R₁ R₂ r ε) (hr : ∀ y : P, y.1 ∈ Qm' → (supDist x0 y.1 : ℝ) ≤ r) :
    matOpNorm ((Matrix.of fun x y : P => if x.1 ∈ Qm ∧ y.1 ∈ Qm' then (R₂ x y).re else 0) -
      Matrix.of fun x y : P => if x.1 ∈ Qm ∧ y.1 ∈ Qm' then (R₁ ⟨x.1, h x.2⟩ ⟨y.1, h y.2⟩).re else 0) ≤ ε := by
  set ι := (siteGeo h x0).ι with hι
  set D := (R₁ * extMat ι - extMat ι * R₂) * ind (fun q : P => (siteGeo h x0).ρ (ι q) ≤ r) with hD
  have hDn : ‖D‖ ≤ ε := hh
  have hε : 0 ≤ ε := (norm_nonneg _).trans hDn
  have hinj : Function.Injective ι := (siteGeo h x0).inj
  set C : Matrix P P ℂ := Matrix.diagonal (fun x : P => if x.1 ∈ Qm then (1 : ℂ) else 0) *
    ((extMat ι)ᴴ * D) * Matrix.diagonal (fun x : P => if x.1 ∈ Qm' then (1 : ℂ) else 0) with hC
  have hind : ∀ Q : Finset Site, ‖Matrix.diagonal (fun x : P => if x.1 ∈ Q then (1 : ℂ) else 0)‖ ≤ 1 := by
    intro Q
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => ?_
    split_ifs
    · rw [norm_one]
    · rw [norm_zero]
      exact zero_le_one
  have hCn : ‖C‖ ≤ ε := by
    have h1 : ‖(extMat ι)ᴴ * D‖ ≤ ε := by
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      rw [Matrix.l2_opNorm_conjTranspose]
      refine (mul_le_mul (norm_extMat_le hinj) hDn (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine (mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hind Qm) h1 (norm_nonneg _) zero_le_one))
      (hind Qm') (norm_nonneg _) (mul_nonneg zero_le_one hε)).trans_eq (by ring)
  have hent : ∀ x y : P, x.1 ∈ Qm → y.1 ∈ Qm' → C x y = R₁ (ι x) (ι y) - R₂ x y := by
    intro x y hx hy
    have e1 : ((extMat ι)ᴴ * (R₁ * extMat ι)) x y = R₁ (ι x) (ι y) := by
      have e2 : ∀ z : Λ, (R₁ * extMat ι) z y = R₁ z (ι y) := fun z => by
        rw [Matrix.mul_apply, Finset.sum_eq_single (ι y)]
        · simp [extMat]
        · intro u _ hu
          simp [extMat]
          exact fun e => absurd e.symm hu
        · exact fun h => absurd (Finset.mem_univ _) h
      rw [Matrix.mul_apply, Finset.sum_eq_single (ι x)]
      · rw [e2]
        simp [extMat, Matrix.conjTranspose_apply]
      · intro u _ hu
        simp [extMat, Matrix.conjTranspose_apply]
        exact fun e => absurd e.symm hu
      · exact fun h => absurd (Finset.mem_univ _) h
    have e3 : (extMat ι)ᴴ * (R₁ * extMat ι - extMat ι * R₂) = (extMat ι)ᴴ * (R₁ * extMat ι) - R₂ := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc (extMat ι)ᴴ (extMat ι), extMat_conjTranspose_mul hinj, Matrix.one_mul]
    have hρ : (siteGeo h x0).ρ (ι y) ≤ r := hr y hy
    rw [hC, Matrix.mul_diagonal, Matrix.diagonal_mul, ite_eq_left hx, ite_eq_left hy, one_mul, mul_one, hD,
      ← Matrix.mul_assoc, e3, ind, Matrix.mul_diagonal, ite_eq_left hρ, mul_one, Matrix.sub_apply, e1]
  have h2 : matOpNorm ((Matrix.of fun x y : P => if x.1 ∈ Qm ∧ y.1 ∈ Qm' then (R₂ x y).re else 0) -
      Matrix.of fun x y : P => if x.1 ∈ Qm ∧ y.1 ∈ Qm' then (R₁ ⟨x.1, h x.2⟩ ⟨y.1, h y.2⟩).re else 0) ≤
      matOpNorm (-C) := by
    refine matOpNorm_le_of_re (i := id) (j := id) Function.injective_id Function.injective_id _ _
      (fun x y u v hu hv => ?_) fun x y h => ?_
    · simp only [id] at hu hv
      subst hu hv
      rw [Matrix.sub_apply, Matrix.of_apply, Matrix.of_apply, Matrix.neg_apply]
      by_cases hxy : u.1 ∈ Qm ∧ v.1 ∈ Qm'
      · rw [ite_eq_left hxy, ite_eq_left hxy, hent u v hxy.1 hxy.2, neg_sub, map_sub]
        rfl
      · have h0 : C u v = 0 := by
          rw [hC, Matrix.mul_diagonal, Matrix.diagonal_mul]
          rcases not_and_or.1 hxy with h | h
          · rw [ite_eq_right h, zero_mul, zero_mul]
          · rw [ite_eq_right h, mul_zero]
        rw [ite_eq_right hxy, ite_eq_right hxy, h0, sub_zero, neg_zero, map_zero]
    · rcases h with h | h
      · exact absurd rfl (h x)
      · exact absurd rfl (h y)
  refine h2.trans (le_trans (le_of_eq ?_) hCn)
  rw [matOpNorm, map_neg, norm_neg, Matrix.cstar_norm_def]

/-- A block of the remainder of the cube, read on a subcube, is at most the block on the cube. -/
lemma block_le_cube (h : P ⊆ Λ) (R : Matrix Λ Λ ℂ) :
    matOpNorm (Matrix.of fun x y : P => if x.1 ∈ Qm ∧ y.1 ∈ Qm' then (R ⟨x.1, h x.2⟩ ⟨y.1, h y.2⟩).re else 0) ≤
      matOpNorm (Matrix.of fun x y : Λ => if x.1 ∈ Qm ∧ y.1 ∈ Qm' then R x y else 0) := by
  refine matOpNorm_le_of_re (i := Subtype.val) (j := Subtype.val) Subtype.val_injective Subtype.val_injective _ _
    (fun x y u v hu hv => ?_) fun x y hxy => ?_
  · have eu : u = ⟨x.1, h x.2⟩ := Subtype.ext hu
    have ev : v = ⟨y.1, h y.2⟩ := Subtype.ext hv
    rw [eu, ev, Matrix.of_apply, Matrix.of_apply]
    split_ifs
    · rfl
    · rw [map_zero]
  · rcases hxy with hxy | hxy
    · exact absurd rfl (hxy ⟨x.1, h x.2⟩)
    · exact absurd rfl (hxy ⟨y.1, h y.2⟩)

/-- Clipping at a bound of the second block, read on the union of the two boxes. -/
lemma block_clip (A : Matrix P P ℝ) (f g : Site → Site → ℝ) {b ε : ℝ} (hQ : Qm ⊆ P) (hQ' : Qm' ⊆ P)
    (hA : ∀ x y : P, ¬ (x.1 ∈ Qm ∧ y.1 ∈ Qm') → A x y = 0)
    (hg : ∀ x y : Site, ∀ (hx : x ∈ P) (hy : y ∈ P), g x y = radialClip b A ⟨x, hx⟩ ⟨y, hy⟩)
    (hb : matOpNorm (Matrix.of fun x y : P => if x.1 ∈ Qm ∧ y.1 ∈ Qm' then f x.1 y.1 else 0) ≤ b)
    (hε : matOpNorm (A - Matrix.of fun x y : P => if x.1 ∈ Qm ∧ y.1 ∈ Qm' then f x.1 y.1 else 0) ≤ ε) :
    matOpNorm (Matrix.of fun x y : (Qm ∪ Qm' : Finset Site) =>
      if x.1 ∈ Qm ∧ y.1 ∈ Qm' then f x.1 y.1 - g x.1 y.1 else 0) ≤ 2 * ε := by
  set Bm : Matrix P P ℝ := Matrix.of fun x y => if x.1 ∈ Qm ∧ y.1 ∈ Qm' then f x.1 y.1 else 0 with hBm
  have hzero : ∀ u v : P, ¬ (u.1 ∈ Qm ∧ v.1 ∈ Qm') → radialClip b A u v = 0 := by
    intro u v h
    unfold radialClip
    split_ifs
    · exact hA u v h
    · rw [Matrix.smul_apply, hA u v h, smul_zero]
  have hunion : ∀ x ∈ Qm ∪ Qm', x ∈ P := fun x hx => by
    rcases Finset.mem_union.1 hx with h | h
    exacts [hQ h, hQ' h]
  have hfinal : matOpNorm (Matrix.of fun x y : (Qm ∪ Qm' : Finset Site) =>
      if x.1 ∈ Qm ∧ y.1 ∈ Qm' then f x.1 y.1 - g x.1 y.1 else 0) ≤ matOpNorm (Bm - radialClip b A) := by
    refine matOpNorm_le_of_re (i := Subtype.val) (j := Subtype.val) Subtype.val_injective Subtype.val_injective _ _
      (fun x y u v hu hv => ?_) fun x y h => ?_
    · have hx := hunion _ x.2
      have hy := hunion _ y.2
      have eu : u = ⟨x.1, hx⟩ := Subtype.ext hu
      have ev : v = ⟨y.1, hy⟩ := Subtype.ext hv
      rw [eu, ev, Matrix.of_apply, Matrix.sub_apply, hBm, Matrix.of_apply, hg _ _ hx hy]
      split_ifs with h
      · rfl
      · rw [hzero ⟨x.1, hx⟩ ⟨y.1, hy⟩ h, sub_zero, map_zero]
    · rcases h with h | h
      · exact absurd rfl (h ⟨x.1, hunion _ x.2⟩)
      · exact absurd rfl (h ⟨y.1, hunion _ y.2⟩)
  exact hfinal.trans ((radialClip_sub_le A Bm hb).trans (mul_le_mul_of_nonneg_left hε zero_le_two))

/-! ### The block of a retained pair -/

/-- The auxiliary remainder on a good cube is the real part of the remainder at `E + iJ^{-10}`. -/
lemma aux_eq (hc : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (hJ : 1000 ≤ J) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv : v₀ ≤ vStarReal E) (hJv : 8 / v₀ ≤ J) (b : Site) {N : ℕ} (hN : ellOf J + 1 ≤ N)
    {gE : cube b N → ℂ}
    (hf : CubeFacts cf J E CF (cubeInputOf cf w (cube b N) (timeOf J)) gE
      (sol cf (cube b N) (cubeInputOf cf w (cube b N) (timeOf J)))) :
    auxRemainder sol E J (cf, w) (cube b N) =
      (remMat (walkMatrix cf (cube b N)) (J ^ 2)⁻¹
        (tMat (cube b N) J E (sol cf (cube b N) (cubeInputOf cf w (cube b N) (timeOf J))))
        (xMat cf J (cubeInputOf cf w (cube b N) (timeOf J)) (auxParam E J)
          (sol cf (cube b N) (cubeInputOf cf w (cube b N) (timeOf J))))).map Complex.re := by
  have hJ0 : (0 : ℝ) < J := by linarith
  have hunit := (move_facts hc hdeg hJ hv₀ hv hJv b hN hf).unit
  unfold wMat xMat at hunit
  rw [← tauOf_eq hJ0.le] at hunit
  unfold auxRemainder
  simp only
  rw [ite_eq_left hunit, ← tauOf_eq hJ0.le]
  rfl

/-- The block of the cube against the stationary block of a retained pair seen from far inside, in the orientation of its
computation. -/
lemma raw_block (hc : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (hJ : 1000 ≤ J) {v₀ CN : ℝ}
    (hv₀ : 0 < v₀) (hv : v₀ ≤ vStarReal E) (hJv : 8 / v₀ ≤ J) (hCN : 0 ≤ CN) (hJC : CN ≤ J) (hCF : 0 ≤ CF)
    (hCFM : CF ≤ Real.log (Real.exp 1 * M)) (hℓJ : (ellOf J : ℝ) * 16 ≤ J) (hℓ1 : (ellOf J : ℝ) + 1 ≤ J)
    (hM : 1 ≤ M) (hMJ : (M : ℝ) ≤ J) (hn : J ^ 100 ≤ (n : ℝ))
    {H₁ : Matrix (cube a n × Fin M) (cube a n × Fin M) ℂ} {gE gz : cube a n → ℂ} (hf : CubeFacts cf J E CF H₁ gE gz)
    (hsub : ∀ b : Site, ∀ h : cube b ⌈J ^ (100 : ℝ)⌉₊ ⊆ cube a n,
      ∃ (H₂ : Matrix (cube b ⌈J ^ (100 : ℝ)⌉₊ × Fin M) (cube b ⌈J ^ (100 : ℝ)⌉₊ × Fin M) ℂ)
        (gE' gz' : cube b ⌈J ^ (100 : ℝ)⌉₊ → ℂ),
      CubeFacts cf J E CF H₂ gE' gz' ∧
      AgreeFacts h J (CN * (n : ℝ) ^ (-(10 : ℝ)))
        (shiftedResolvent H₁ (walkMatrix cf (cube a n)) (timeOf J) (auxParam E J) gz)
        (shiftedResolvent H₂ (walkMatrix cf (cube b ⌈J ^ (100 : ℝ)⌉₊)) (timeOf J) (auxParam E J) gz') gz gz' ∧
      auxRemainder sol E J (cf, w) (cube b ⌈J ^ (100 : ℝ)⌉₊) =
        (remMat (walkMatrix cf (cube b ⌈J ^ (100 : ℝ)⌉₊)) (J ^ 2)⁻¹ (tMat (cube b ⌈J ^ (100 : ℝ)⌉₊) J E gz')
          (xMat cf J H₂ (auxParam E J) gz')).map Complex.re)
    (t m m' : Site) (hd : (supDist m' m : ℝ) ≤ J ^ (0.1 : ℝ)) (hnear : Near (cube a n) J t ⌈J⌉₊ m m') :
    matOpNorm (Matrix.of fun x y : (latticeBox t ⌈J⌉₊ m ∪ latticeBox t ⌈J⌉₊ m' : Finset Site) =>
      if x.1 ∈ latticeBox t ⌈J⌉₊ m ∧ y.1 ∈ latticeBox t ⌈J⌉₊ m' then
        realOnSites (remE cf J E H₁ gE) x.1 y.1 - statBlockRaw sol E J (cf, w) t m m' x.1 y.1 else 0) ≤
      4 * J⁻¹ ^ 4 := by
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hboxes := near_boxes hJ hd hnear
  obtain ⟨c, hcB, x0, hx0, hfar⟩ := hnear
  obtain ⟨b, hP, hPsub, hdeep, hin⟩ := pair_geometry hJ hfar hx0 hcB hd
  obtain ⟨H₂, gE', gz', hf', hag, haux⟩ := hsub b hPsub
  have hQmP : latticeBox t ⌈J⌉₊ m ⊆ cube b ⌈J ^ (100 : ℝ)⌉₊ := fun x hx => (hin m (btw_left _ _) x hx).1
  have hQm'P : latticeBox t ⌈J⌉₊ m' ⊆ cube b ⌈J ^ (100 : ℝ)⌉₊ := fun x hx => (hin m' (btw_right _ _) x hx).1
  have hpow : J ≤ J ^ 100 := by
    conv_lhs => rw [← pow_one J]
    exact pow_le_pow_right₀ hJ1 (by norm_num)
  have hℓn : ellOf J + 1 ≤ n := by
    have h1 : (ellOf J : ℝ) + 1 ≤ (n : ℝ) := hℓ1.trans (hpow.trans hn)
    exact_mod_cast h1
  have hNJ : J ^ 100 ≤ (⌈J ^ (100 : ℝ)⌉₊ : ℝ) := by
    have e : J ^ (100 : ℝ) = J ^ 100 := by exact_mod_cast Real.rpow_natCast J 100
    rw [← e]
    exact Nat.le_ceil _
  have hℓN : ellOf J + 1 ≤ ⌈J ^ (100 : ℝ)⌉₊ := by
    have h1 : (ellOf J : ℝ) + 1 ≤ (⌈J ^ (100 : ℝ)⌉₊ : ℝ) := hℓ1.trans (hpow.trans hNJ)
    exact_mod_cast h1
  have hNn : ⌈J ^ (100 : ℝ)⌉₊ ≤ n := by
    have h1 := Finset.card_le_card hPsub
    have hcard : ∀ (u : Site) (q : ℕ), (cube u q).card = q ^ 3 := fun u q => by
      rw [cube, box, Pi.card_Icc]
      simp
    rw [hcard, hcard] at h1
    exact (Nat.pow_le_pow_iff_left (by norm_num : (3 : ℕ) ≠ 0)).1 h1
  have hhalf : Half (siteGeo hPsub x0).ι (siteGeo hPsub x0).ρ (remE cf J E H₁ gE)
      (remMat (walkMatrix cf (cube b ⌈J ^ (100 : ℝ)⌉₊)) (J ^ 2)⁻¹ (tMat (cube b ⌈J ^ (100 : ℝ)⌉₊) J E gz')
        (xMat cf J H₂ (auxParam E J) gz')) (J ^ 90 / 2) (2 * J⁻¹ ^ 4) :=
    pair_remainder hc hdeg hJ hv₀ hv hJv hCN hJC a b hPsub hℓn hℓN hn hNn hℓJ hM hMJ x0 hdeep hf hf' hag
  have hre : ∀ x y : (cube b ⌈J ^ (100 : ℝ)⌉₊ : Finset Site), realOnSites (remE cf J E H₁ gE) x.1 y.1 =
      (remE cf J E H₁ gE ⟨x.1, hPsub x.2⟩ ⟨y.1, hPsub y.2⟩).re := fun x y => by
    unfold realOnSites
    rw [dite_eq_left_of_eq_true (eq_true (hPsub x.2)), dite_eq_left_of_eq_true (eq_true (hPsub y.2))]
  have hBeq : (Matrix.of fun x y : (cube b ⌈J ^ (100 : ℝ)⌉₊ : Finset Site) =>
        if x.1 ∈ latticeBox t ⌈J⌉₊ m ∧ y.1 ∈ latticeBox t ⌈J⌉₊ m' then
          realOnSites (remE cf J E H₁ gE) x.1 y.1 else 0) =
      Matrix.of fun x y : (cube b ⌈J ^ (100 : ℝ)⌉₊ : Finset Site) =>
        if x.1 ∈ latticeBox t ⌈J⌉₊ m ∧ y.1 ∈ latticeBox t ⌈J⌉₊ m' then
          (remE cf J E H₁ gE ⟨x.1, hPsub x.2⟩ ⟨y.1, hPsub y.2⟩).re else 0 := by
    simp only [hre]
  -- the difference of the two blocks
  have hAB : matOpNorm ((Matrix.of fun x y : (cube b ⌈J ^ (100 : ℝ)⌉₊ : Finset Site) =>
        if x.1 ∈ latticeBox t ⌈J⌉₊ m ∧ y.1 ∈ latticeBox t ⌈J⌉₊ m' then
          auxRemainder sol E J (cf, w) (cube b ⌈J ^ (100 : ℝ)⌉₊) x y else 0) -
      Matrix.of fun x y : (cube b ⌈J ^ (100 : ℝ)⌉₊ : Finset Site) =>
        if x.1 ∈ latticeBox t ⌈J⌉₊ m ∧ y.1 ∈ latticeBox t ⌈J⌉₊ m' then
          realOnSites (remE cf J E H₁ gE) x.1 y.1 else 0) ≤ 2 * J⁻¹ ^ 4 := by
    rw [hBeq, haux]
    exact block_of_half (Qm := latticeBox t ⌈J⌉₊ m) (Qm' := latticeBox t ⌈J⌉₊ m') hhalf
      fun y hy => (hin m' (btw_right _ _) y.1 hy).2
  -- the block of the cube is below the clipping bound
  have hB : matOpNorm (Matrix.of fun x y : (cube b ⌈J ^ (100 : ℝ)⌉₊ : Finset Site) =>
      if x.1 ∈ latticeBox t ⌈J⌉₊ m ∧ y.1 ∈ latticeBox t ⌈J⌉₊ m' then
        realOnSites (remE cf J E H₁ gE) x.1 y.1 else 0) ≤ blockClipBound M (m' - m) := by
    have hmm : m + (m' - m) = m' := add_sub_cancel _ _
    have hLn : ⌈J⌉₊ ≤ n := by
      have h1 : (⌈J⌉₊ : ℝ) ≤ (n : ℝ) := by
        refine le_trans (Nat.ceil_lt_add_one hJ0.le).le (le_trans ?_ hn)
        have h2 : J + 1 ≤ J ^ 2 := by nlinarith
        exact h2.trans (pow_le_pow_right₀ hJ1 (by norm_num))
      exact_mod_cast h1
    have hforms := form_blocks (t := t) hJ hCF hLn hf.form m (m' - m)
    rw [hmm, (hboxes m (btw_left _ _)).1, (hboxes m' (btw_right _ _)).1] at hforms
    rw [hBeq]
    refine (block_le_cube hPsub _).trans (hforms.trans ?_)
    exact mul_le_mul_of_nonneg_right hCFM (le_min (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (add_nonneg zero_le_one (site_norm_nonneg _)) _))
  have hraw : ∀ x y : Site, ∀ (hx : x ∈ cube b ⌈J ^ (100 : ℝ)⌉₊) (hy : y ∈ cube b ⌈J ^ (100 : ℝ)⌉₊),
      statBlockRaw sol E J (cf, w) t m m' x y = radialClip (blockClipBound M (m' - m))
        (Matrix.of fun x y : (cube b ⌈J ^ (100 : ℝ)⌉₊ : Finset Site) =>
          if x.1 ∈ latticeBox t ⌈J⌉₊ m ∧ y.1 ∈ latticeBox t ⌈J⌉₊ m' then
            auxRemainder sol E J (cf, w) (cube b ⌈J ^ (100 : ℝ)⌉₊) x y else 0) ⟨x, hx⟩ ⟨y, hy⟩ := by
    have key : ∀ (Q : Finset Site), pairCube J t m m' = Q → ∀ x y : Site, ∀ (hx : x ∈ Q) (hy : y ∈ Q),
        statBlockRaw sol E J (cf, w) t m m' x y = radialClip (blockClipBound M (m' - m))
          (Matrix.of fun u v : Q => if u.1 ∈ latticeBox t ⌈J⌉₊ m ∧ v.1 ∈ latticeBox t ⌈J⌉₊ m' then
            auxRemainder sol E J (cf, w) Q u v else 0) ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro Q hQ x y hx hy
      subst hQ
      unfold statBlockRaw matOnSites
      exact (dite_eq_left_of_eq_true (eq_true hx)).trans (dite_eq_left_of_eq_true (eq_true hy))
    exact key _ hP
  have hfinal := block_clip _ (realOnSites (remE cf J E H₁ gE)) (statBlockRaw sol E J (cf, w) t m m') hQmP hQm'P
    (fun x y h => by rw [Matrix.of_apply, ite_eq_right h]) hraw hB hAB
  exact hfinal.trans_eq (by ring)

end QD.M11Interior
