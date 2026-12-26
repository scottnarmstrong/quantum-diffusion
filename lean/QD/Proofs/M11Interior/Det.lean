module

public import QD.Proofs.M11Interior.Blocks

/-!
# Lemma 16.7: the deterministic comparison on a good event

On a good cube whose auxiliary subcubes are good, the two forms differ by `CJ^{-3}` (`QD.M11Interior.forms_close`) and the
two masses differ by `J^{-3}` at the sites far inside the cube.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M11Interior

open QD.Lib.MeansSeen QD.Lib.ReconBoxes QD.Lib.CubeOffsets QD.Lib.M11CorrectorFields

variable {M : ℕ} {Λ Λ' : Finset Site} {J E CF : ℝ} {cf : Cond} {w : LatticeDirection M → ℝ} {sol : UpperSolMap M}
  {a : Site} {n : ℕ}

/-- The radius of the sliding average against `J`. -/
lemma ellOf_bounds (hJ : 10000 ≤ J) : (ellOf J : ℝ) * 16 ≤ J ∧ (ellOf J : ℝ) + 1 ≤ J := by
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have h1 : (ellOf J : ℝ) ≤ J ^ (0.6 : ℝ) + 1 := by
    have e : Numbers.cellExp = 0.6 := rfl
    unfold ellOf
    rw [e]
    exact (Nat.ceil_lt_add_one (Real.rpow_nonneg hJ0.le _)).le
  have h2 : (1 : ℝ) ≤ J ^ (0.6 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
  have h3 : (32 : ℝ) ≤ J ^ (0.4 : ℝ) := by
    have h4 : (J ^ (0.4 : ℝ)) ^ 5 = J ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le, ← Real.rpow_natCast J 2]
      norm_num
    have h5 : (32 : ℝ) ^ 5 ≤ (J ^ (0.4 : ℝ)) ^ 5 := by
      rw [h4]
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hJ 2)
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hJ0.le _) h5
  have h6 : J ^ (0.4 : ℝ) * J ^ (0.6 : ℝ) = J := by
    rw [← Real.rpow_add hJ0]
    norm_num
  have h7 : 32 * J ^ (0.6 : ℝ) ≤ J := by
    conv_rhs => rw [← h6]
    exact mul_le_mul_of_nonneg_right h3 (le_trans zero_le_one h2)
  have h8 : (ellOf J : ℝ) * 16 ≤ J := by linarith
  have h9 : (0 : ℝ) ≤ ellOf J := Nat.cast_nonneg _
  exact ⟨h8, by linarith⟩

/-- Clipping to an interval does not increase the distance to a point of the interval. -/
lemma abs_sub_clipTo_le {lo hi u v : ℝ} (h1 : lo ≤ u) (h2 : u ≤ hi) : |u - clipTo lo hi v| ≤ |u - v| := by
  unfold clipTo
  rcases le_total v lo with h | h
  · rw [min_eq_right (h.trans (h1.trans h2)), max_eq_left h, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  rcases le_total v hi with h' | h'
  · rw [min_eq_right h', max_eq_right h]
  · rw [min_eq_left h', max_eq_right (h1.trans h2), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

lemma transposeSum_sliding (Q : Matrix Λ Λ ℂ) (υ : Λ → ℝ) (x : Λ) :
    transposeSum (slidingTransform Q υ) x = 1 + ∑ y, (((υ y : ℝ) : ℂ) - 1) * Q y x := by
  unfold transposeSum slidingTransform
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, Matrix.diagonal_mul]

/-- The two masses of the transform at a site whose neighbourhood lies deep in the subcube. -/
lemma mass_sub_le (hJ : 10000 ≤ J) {v₀ η : ℝ} (hη : 0 ≤ η) (h : Λ' ⊆ Λ) {c : Site}
    (hdeep : Deep c Λ Λ' (2 * J ^ 90)) {b : Site} {N : ℕ} (hΛ' : Λ' = cube b N) (hℓ : ellOf J + 1 ≤ N) (x : Λ')
    (hx : x.1 = c) (υ : Λ → ℝ) (υ' : Λ' → ℝ)
    (hυ : ∀ y : Λ', (supDist y.1 c : ℝ) ≤ ellOf J → ‖((υ ⟨y.1, h y.2⟩ : ℝ) : ℂ) - (υ' y : ℝ)‖ ≤ η / v₀)
    (hv₀ : 0 < v₀) :
    ‖transposeSum (slidingTransform (slidingAverage Λ (ellOf J)) υ) ⟨x.1, h x.2⟩ -
      transposeSum (slidingTransform (slidingAverage Λ' (ellOf J)) υ') x‖ ≤ 8 * (η / v₀) := by
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  set ℓ := ellOf J with hℓdef
  obtain ⟨-, hℓJ⟩ := ellOf_bounds hJ
  rw [← hℓdef] at hℓJ
  have hR : (ℓ : ℝ) + ℓ ≤ 2 * J ^ 90 := by
    have h1 : J ≤ J ^ 90 := by
      conv_lhs => rw [← pow_one J]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
    linarith
  set ι : Λ' → Λ := fun y => ⟨y.1, h y.2⟩ with hι
  have hinj : Function.Injective ι := fun u v e => Subtype.ext (congrArg (fun z : Λ => z.1) e)
  have hsum : ∑ y : Λ, (((υ y : ℝ) : ℂ) - 1) * slidingAverage Λ ℓ y (ι x) =
      ∑ y : Λ', (((υ (ι y) : ℝ) : ℂ) - 1) * slidingAverage Λ' ℓ y x := by
    refine (Fintype.sum_of_injective ι hinj _ _ (fun y hy => ?_) fun y => ?_).symm
    · have h0 : slidingAverage Λ ℓ y (ι x) = 0 := by
        refine sliding_zero fun hd => ?_
        have h1 : y.1 ∈ Λ' := by
          refine hdeep y.1 y.2 ?_
          rw [← hx]
          have h2 : (supDist x.1 y.1 : ℝ) ≤ ℓ := by exact_mod_cast hd
          have h3 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
          linarith
        exact hy ⟨⟨y.1, h1⟩, rfl⟩
      rw [h0, mul_zero]
    · by_cases hd : supDist x.1 y.1 ≤ ℓ
      · have hd' : (supDist c y.1 : ℝ) ≤ ℓ := by
          rw [← hx]
          exact_mod_cast hd
        rw [sliding_entry (x := y) (y := x) (X := ι y) (Y := ι x) rfl rfl (nbhd_eq h hdeep hd' hR)]
      · rw [sliding_zero (X := y) (Y := x) hd, sliding_zero (X := ι y) (Y := ι x) hd, mul_zero]
  have e : transposeSum (slidingTransform (slidingAverage Λ ℓ) υ) (ι x) -
      transposeSum (slidingTransform (slidingAverage Λ' ℓ) υ') x =
      ∑ y : Λ', (((υ (ι y) : ℝ) : ℂ) - (υ' y : ℝ)) * slidingAverage Λ' ℓ y x := by
    rw [transposeSum_sliding, transposeSum_sliding, hsum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  change ‖transposeSum (slidingTransform (slidingAverage Λ ℓ) υ) (ι x) - _‖ ≤ _
  rw [e]
  have hη0 : 0 ≤ η / v₀ := div_nonneg hη hv₀.le
  have hterm : ∀ y : Λ', ‖(((υ (ι y) : ℝ) : ℂ) - (υ' y : ℝ)) * slidingAverage Λ' ℓ y x‖ ≤
      η / v₀ * QD.Lib.SlidingAverage.avgReal Λ' ℓ y x := by
    intro y
    rw [norm_mul, norm_slidingAverage_apply]
    by_cases hd : supDist x.1 y.1 ≤ ℓ
    · refine mul_le_mul_of_nonneg_right (hυ y ?_) (QD.Lib.SlidingAverage.avgReal_nonneg _ _)
      rw [QD.Lib.SupDist.supDist_comm, ← hx]
      exact_mod_cast hd
    · have h0 : QD.Lib.SlidingAverage.avgReal Λ' ℓ y x = 0 := ite_eq_right hd
      rw [h0, mul_zero, mul_zero]
  have hcol : ∑ y : Λ', QD.Lib.SlidingAverage.avgReal Λ' ℓ y x ≤ 8 := by
    subst hΛ'
    exact QD.Lib.SlidingAverage.sum_avgReal_col_le_eight hℓ x
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => hterm y).trans ?_)
  rw [← Finset.mul_sum, mul_comm 8]
  exact mul_le_mul_of_nonneg_left hcol hη0

/-- **The deterministic comparison** (Lemma 16.7 and its proof) on a good cube all of whose auxiliary subcubes
are good. -/
lemma interior_det (hRec : QD.M11Reconstruction.Stmt) : ∃ Cf : ℝ, 0 ≤ Cf ∧
    ∀ (M : ℕ) (J E CF v₀ CN : ℝ) (sol : UpperSolMap M) (cf : Cond) (w : LatticeDirection M → ℝ) (a : Site) (n : ℕ),
    (∀ x j, 0 ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) → 10000 ≤ J → 0 < v₀ → v₀ ≤ vStarReal E → 8 / v₀ ≤ J →
    0 ≤ CN → CN ≤ J → 0 ≤ CF → CF ≤ Real.log (Real.exp 1 * M) → 1 ≤ M → (M : ℝ) ≤ J → J ^ 100 ≤ (n : ℝ) →
    ∀ gE : cube a n → ℂ,
    CubeFacts cf J E CF (cubeInputOf cf w (cube a n) (timeOf J)) gE
      (sol cf (cube a n) (cubeInputOf cf w (cube a n) (timeOf J))) →
    (∀ b : Site, ∀ h : cube b ⌈J ^ (100 : ℝ)⌉₊ ⊆ cube a n, ∃ gE' : cube b ⌈J ^ (100 : ℝ)⌉₊ → ℂ,
      CubeFacts cf J E CF (cubeInputOf cf w (cube b ⌈J ^ (100 : ℝ)⌉₊) (timeOf J)) gE'
        (sol cf _ (cubeInputOf cf w (cube b ⌈J ^ (100 : ℝ)⌉₊) (timeOf J))) ∧
      AgreeFacts h J (CN * (n : ℝ) ^ (-(10 : ℝ)))
        (shiftedResolvent (cubeInputOf cf w (cube a n) (timeOf J)) (walkMatrix cf (cube a n)) (timeOf J) (auxParam E J)
          (sol cf (cube a n) (cubeInputOf cf w (cube a n) (timeOf J))))
        (shiftedResolvent (cubeInputOf cf w (cube b ⌈J ^ (100 : ℝ)⌉₊) (timeOf J))
          (walkMatrix cf (cube b ⌈J ^ (100 : ℝ)⌉₊)) (timeOf J) (auxParam E J)
          (sol cf _ (cubeInputOf cf w (cube b ⌈J ^ (100 : ℝ)⌉₊) (timeOf J))))
        (sol cf (cube a n) (cubeInputOf cf w (cube a n) (timeOf J)))
        (sol cf _ (cubeInputOf cf w (cube b ⌈J ^ (100 : ℝ)⌉₊) (timeOf J)))) →
    (∀ p p' : EdgeScalarField Site, (∀ x c, p x c ≠ 0 → FarIn (cube a n) J x) → (∀ x c, p' x c ≠ 0 → x ∈ cube a n) →
      |polarize (cubeQuadB cf a n J
          (realOnSites (remE cf J E (cubeInputOf cf w (cube a n) (timeOf J)) gE))) p' p -
        statFormB sol E J (cf, w) p' p| ≤
        Cf * (1 + CF) * J ^ (-3 : ℝ) * cN (cube a n) p' * √(∑ᶠ x : Site, ∑ c, p x c ^ 2)) ∧
      ∀ x : cube a n, FarIn (cube a n) J x.1 →
        |(transposeSum (slidingTransform (slidingAverage (cube a n) (ellOf J)) (massRatio gE (vStarReal E))) x).re -
          auxMass sol E J (cf, w) x.1| ≤ J ^ (-3 : ℝ) := by
  obtain ⟨Cf, hCf, hforms⟩ := forms_close hRec
  refine ⟨Cf, hCf, ?_⟩
  intro M J E CF v₀ CN sol cf w a n hc hdeg hJ hv₀ hv hJv hCN hJC hCF hCFM hM hMJ hn gE hf hsub
  have hJ3 : (1000 : ℝ) ≤ J := by linarith
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  obtain ⟨hℓ16, hℓ1⟩ := ellOf_bounds hJ
  have hLn : ⌈J⌉₊ ≤ n := by
    have h1 : (⌈J⌉₊ : ℝ) ≤ (n : ℝ) := by
      refine le_trans (Nat.ceil_lt_add_one hJ0.le).le (le_trans ?_ hn)
      have h2 : J + 1 ≤ J ^ 2 := by nlinarith
      exact h2.trans (pow_le_pow_right₀ hJ1 (by norm_num))
    exact_mod_cast h1
  have hpow : J ≤ J ^ 100 := by
    conv_lhs => rw [← pow_one J]
    exact pow_le_pow_right₀ hJ1 (by norm_num)
  have hNJ : J ^ 100 ≤ (⌈J ^ (100 : ℝ)⌉₊ : ℝ) := by
    have e : J ^ (100 : ℝ) = J ^ 100 := by exact_mod_cast Real.rpow_natCast J 100
    rw [← e]
    exact Nat.le_ceil _
  have hℓN : ellOf J + 1 ≤ ⌈J ^ (100 : ℝ)⌉₊ := by
    have h1 : (ellOf J : ℝ) + 1 ≤ (⌈J ^ (100 : ℝ)⌉₊ : ℝ) := hℓ1.trans (hpow.trans hNJ)
    exact_mod_cast h1
  constructor
  · -- the forms
    refine hforms M J hJ3 sol E cf w a n hLn _ CF hCF (fun t _ m m' hd hnear => ?_) fun t _ m k =>
      remE_blocks hJ3 hCF hLn hf.form t m k
    have hraw : ∀ m m' : Site, (supDist m' m : ℝ) ≤ J ^ (0.1 : ℝ) → Near (cube a n) J t ⌈J⌉₊ m m' →
        matOpNorm (Matrix.of fun x y : (latticeBox t ⌈J⌉₊ m ∪ latticeBox t ⌈J⌉₊ m' : Finset Site) =>
          if x.1 ∈ latticeBox t ⌈J⌉₊ m ∧ y.1 ∈ latticeBox t ⌈J⌉₊ m' then
            realOnSites (remE cf J E (cubeInputOf cf w (cube a n) (timeOf J)) gE) x.1 y.1 -
              statBlockRaw sol E J (cf, w) t m m' x.1 y.1 else 0) ≤ 4 * J⁻¹ ^ 4 := by
      intro m m' hd hnear
      refine raw_block hc hdeg hJ3 hv₀ hv hJv hCN hJC hCF hCFM hℓ16 hℓ1 hM hMJ hn hf (fun b h => ?_) t m m' hd hnear
      obtain ⟨gE', hf', hag⟩ := hsub b h
      exact ⟨_, gE', _, hf', hag, aux_eq hc hdeg hJ3 hv₀ hv hJv b hℓN hf'⟩
    have hnot : ¬ J ^ (0.1 : ℝ) < (supDist m' m : ℝ) := not_lt.2 hd
    by_cases hor : m = m' ∨ LexLT m m'
    · have e : statBlock sol E J (cf, w) t m m' = statBlockRaw sol E J (cf, w) t m m' := by
        unfold statBlock
        rw [ite_eq_right hnot, ite_eq_left hor]
      rw [e]
      exact hraw m m' hd hnear
    · have e : ∀ x y, statBlock sol E J (cf, w) t m m' x y = statBlockRaw sol E J (cf, w) t m' m y x := fun x y => by
        unfold statBlock
        rw [ite_eq_right hnot, ite_eq_right hor]
      have hnear' : Near (cube a n) J t ⌈J⌉₊ m' m := by
        obtain ⟨c, hc1, hc2⟩ := hnear
        exact ⟨c, hc1.symm, hc2⟩
      have h := hraw m' m (by rwa [QD.Lib.SupDist.supDist_comm]) hnear'
      rw [← matOpNorm_transpose] at h
      refine le_trans ?_ h
      refine matOpNorm_le_of_re (i := Subtype.val) (j := Subtype.val) Subtype.val_injective Subtype.val_injective _ _
        (fun x y u v hu hv => ?_) fun x y hxy => ?_
      · rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, hu, hv, e,
          realOnSites_symm _ _ x.1 y.1]
        change _ = (if _ then _ else _)
        refine if_congr and_comm rfl rfl
      · rcases hxy with hxy | hxy
        · exact absurd rfl (hxy ⟨x.1, by rw [Finset.union_comm]; exact x.2⟩)
        · exact absurd rfl (hxy ⟨y.1, by rw [Finset.union_comm]; exact y.2⟩)
  · -- the masses
    intro x hfar
    have hcen : ∀ i, |(x.1 i : ℝ) - (x.1 i : ℝ)| ≤ 4 * J ^ 2 := fun i => by
      rw [sub_self, abs_zero]
      positivity
    obtain ⟨b, hP, hPsub, hdeep, hin⟩ := center_geometry hJ3 hfar (fun i => (x.1 i : ℝ)) hcen
    obtain ⟨gE', hf', hag⟩ := hsub b hPsub
    have hxP : x.1 ∈ cube b ⌈J ^ (100 : ℝ)⌉₊ := (hin x.1 hcen).1
    set H₂ := cubeInputOf cf w (cube b ⌈J ^ (100 : ℝ)⌉₊) (timeOf J) with hH₂
    set g₂ := sol cf (cube b ⌈J ^ (100 : ℝ)⌉₊) H₂ with hg₂
    set η : ℝ := CN * (n : ℝ) ^ (-(10 : ℝ)) with hηdef
    have hn0 : (0 : ℝ) < n := (pow_pos hJ0 100).trans_le hn
    have hη0 : 0 ≤ η := mul_nonneg hCN (Real.rpow_nonneg hn0.le _)
    have hηJ : η ≤ J⁻¹ ^ 7 := by
      have e : (n : ℝ) ^ (-(10 : ℝ)) = (n : ℝ)⁻¹ ^ 10 := by exact_mod_cast rpow_neg_nat hn0.le 10
      have hni : (n : ℝ)⁻¹ ≤ J⁻¹ ^ 100 := by
        rw [inv_pow]
        exact inv_anti₀ (pow_pos hJ0 100) hn
      rw [hηdef, e]
      refine (mul_le_mul hJC (pow_le_pow_left₀ (inv_nonneg.2 hn0.le) hni 10) (by positivity) hJ0.le).trans ?_
      rw [← pow_mul]
      have h1 := pow_inv_le hJ3 (a := 1) (b := 100 * 10) (d := 7) (by norm_num)
      rwa [pow_one] at h1
    have hυ : ∀ y : (cube b ⌈J ^ (100 : ℝ)⌉₊ : Finset Site), (supDist y.1 x.1 : ℝ) ≤ ellOf J →
        ‖((massRatio gE (vStarReal E) ⟨y.1, hPsub y.2⟩ : ℝ) : ℂ) - (massRatio g₂ (vStarReal E) y : ℝ)‖ ≤
          (J⁻¹ ^ 7 + J⁻¹ ^ 7) / v₀ := by
      intro y hy
      have h90 : (supDist x.1 y.1 : ℝ) ≤ J ^ 90 := by
        rw [QD.Lib.SupDist.supDist_comm]
        refine hy.trans (le_trans (by linarith : (ellOf J : ℝ) ≤ J) ?_)
        conv_lhs => rw [← pow_one J]
        exact pow_le_pow_right₀ hJ1 (by norm_num)
      have h1 := (delta_entries hag y (far_faces hJ3 hdeep h90)).1
      refine massRatio_sub_le hv₀ hv ?_
      have h2 := hf.dg ⟨y.1, hPsub y.2⟩
      rw [norm_sub_rev] at h2
      refine (norm_sub_le_norm_sub_add_norm_sub _
        (sol cf (cube a n) (cubeInputOf cf w (cube a n) (timeOf J)) ⟨y.1, hPsub y.2⟩) _).trans
        (add_le_add h2 ?_)
      rw [norm_sub_rev]
      exact h1.trans hηJ
    have hmass := mass_sub_le hJ (η := J⁻¹ ^ 7 + J⁻¹ ^ 7) (by positivity) hPsub hdeep rfl hℓN ⟨x.1, hxP⟩ rfl
      (massRatio gE (vStarReal E)) (massRatio g₂ (vStarReal E)) hυ hv₀
    change ‖transposeSum (slidingTransform (slidingAverage (cube a n) (ellOf J)) (massRatio gE (vStarReal E))) x -
      transposeSum (slidingTransform (slidingAverage (cube b ⌈J ^ (100 : ℝ)⌉₊) (ellOf J))
        (massRatio g₂ (vStarReal E))) ⟨x.1, hxP⟩‖ ≤ _ at hmass
    set z₁ := transposeSum (slidingTransform (slidingAverage (cube a n) (ellOf J)) (massRatio gE (vStarReal E))) x
      with hz₁
    set z₂ := transposeSum (slidingTransform (slidingAverage (cube b ⌈J ^ (100 : ℝ)⌉₊) (ellOf J))
      (massRatio g₂ (vStarReal E))) ⟨x.1, hxP⟩ with hz₂
    have haux : auxMass sol E J (cf, w) x.1 = clipTo (1 - massClipRadius M) (1 + massClipRadius M) z₂.re := by
      have key : ∀ (Q : Finset Site), auxCube J (fun i => (x.1 i : ℝ)) = Q → ∀ hx : x.1 ∈ Q,
          auxMass sol E J (cf, w) x.1 = clipTo (1 - massClipRadius M) (1 + massClipRadius M)
            (transposeSum (slidingTransform (slidingAverage Q (ellOf J))
              (massRatio (sol cf Q (cubeInputOf cf w Q (timeOf J))) (vStarReal E))) ⟨x.1, hx⟩).re := by
        intro Q hQ hx
        subst hQ
        unfold auxMass siteValue
        exact congrArg (fun z : ℂ => clipTo _ _ z.re) (dite_eq_left_of_eq_true (eq_true hx))
      exact key _ hP hxP
    have hclip : |z₁.re - 1| ≤ massClipRadius M := by
      have h1 := hf.mass x
      have h2 : |z₁.re - 1| ≤ ‖z₁ - 1‖ := by
        have h3 := Complex.abs_re_le_norm (z₁ - 1)
        rwa [Complex.sub_re, Complex.one_re] at h3
      refine h2.trans (h1.trans ?_)
      unfold massClipRadius
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hCFM (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    obtain ⟨g1, g2⟩ := abs_le.1 hclip
    rw [haux]
    refine (abs_sub_clipTo_le (by linarith) (by linarith)).trans ?_
    have h1 : |z₁.re - z₂.re| ≤ ‖z₁ - z₂‖ := by
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    refine h1.trans (hmass.trans ?_)
    have e : J ^ (-3 : ℝ) = J⁻¹ ^ 3 := by exact_mod_cast rpow_neg_nat hJ0.le 3
    have h2 : 8 * ((J⁻¹ ^ 7 + J⁻¹ ^ 7) / v₀) = (8 / v₀) * (J⁻¹ ^ 7 + J⁻¹ ^ 7) := by ring
    rw [e, h2]
    refine (mul_le_mul_of_nonneg_right hJv (by positivity)).trans ?_
    have h3 : J * (J⁻¹ ^ 7 + J⁻¹ ^ 7) = 2 * J⁻¹ ^ 6 := by
      rw [pow_succ' J⁻¹ 6, mul_add, mul_inv_cancel_left₀ hJ0.ne', two_mul]
    rw [h3]
    have h4 : 2 * J⁻¹ ^ 6 ≤ J * J⁻¹ ^ 6 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine h4.trans ?_
    have h5 := pow_inv_le hJ3 (a := 1) (b := 6) (d := 3) (by norm_num)
    rwa [pow_one] at h5

end QD.M11Interior
