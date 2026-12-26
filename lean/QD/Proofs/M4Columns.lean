module

public import QD.Statements.M4.M4Columns
public import QD.Statements.M4.Ward
public import QD.Statements.M3.M3HdruleClaim
public import QD.Statements.M4.M4BasicconsClaim
public import QD.Statements.M4.M4FamiliesClaim
public import QD.Statements.M4.M4FourthparamClaim
public import QD.Lib.BlockTools
import QD.Proofs.M4Columns.Sector
import QD.Proofs.M4Columns.Norms

/-!
# Lemma 8.13: proof

 .

The bound `𝗐^{1/2} ≤ υh` of (8.14) is obtained here from the definitions and `U(ψ) ≤ R`: `M4FourthparamClaim` states it only
for `L` larger than a constant, while the lemma holds for every `L ≥ 2`.
-/

public section

open scoped Matrix ComplexOrder NNReal

open QD.Lib

namespace QD.M4Columns

/-- The statement (8.20). -/
private lemma sector_bound (Λ : Finset (Fin 3 → ℤ)) (μ : Λ → ℝ) (γ : ℕ → ℝ) (q : ℕ) (x₀ : Λ) (k : Fin 3 → ℕ)
    (i : Fin 3) (hμ : ∀ x, 0 ≤ μ x) (hγ : 0 < γ 1) (hpow : ∀ j ≤ q, γ j = γ 1 ^ j) (hk : 0 < multiIndexAbs k)
    (hkq : multiIndexAbs k < q) :
    ∑ x ∈ sector x₀ i, μ x * ((displacementMonomial k (x.1 - x₀.1) : ℝ) ^ 2 / γ (multiIndexAbs k) ^ 2) ≤
      (∑ x, μ x) ^ (1 - (multiIndexAbs k : ℝ) / q) *
        (∑ x, μ x * (((x.1 i - x₀.1 i : ℤ) : ℝ) ^ (2 * q) / γ q ^ 2)) ^ ((multiIndexAbs k : ℝ) / q) := by
  have hq : 0 < q := hk.trans hkq
  have h0 : 0 < (multiIndexAbs k : ℝ) / q := div_pos (Nat.cast_pos.2 hk) (Nat.cast_pos.2 hq)
  have h1 : (multiIndexAbs k : ℝ) / q ≤ 1 :=
    (div_le_one (Nat.cast_pos.2 hq)).2 (Nat.cast_le.2 hkq.le)
  set f : Λ → ℝ := fun x => ((x.1 i - x₀.1 i : ℤ) : ℝ) ^ (2 * q) / γ q ^ 2 with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => div_nonneg (by rw [pow_mul]; positivity) (sq_nonneg _)
  refine le_trans (Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (monomial_sq_le x₀ x i hx γ q k hγ hpow hkq.le hq) (hμ x)) ?_
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun x _ _ => mul_nonneg (hμ x) (Real.rpow_nonneg (hf0 x) _)) ?_
  exact sum_mul_rpow_le Finset.univ μ f hμ hf0 _ h0 h1

private lemma rpow_split (B ϑ : ℝ) (hB : 0 ≤ B) (h0 : 0 ≤ ϑ) (h1 : ϑ ≤ 1) : B ^ (1 - ϑ) * B ^ ϑ = B := by
  rw [← Real.rpow_add_of_nonneg hB (sub_nonneg.2 h1) h0, sub_add_cancel, Real.rpow_one]

/-- Interpolation of the two bounds for `‖p^{(k)}‖₂²` on one sector. -/
private lemma interp_bound {R υ h b ϑ : ℝ} (hR : 1 ≤ R) (hυ : 0 ≤ υ) (hb : 0 ≤ b) (h0 : 0 < ϑ) (h1 : ϑ ≤ 1) :
    ((υ * h) ^ 2) ^ (1 - ϑ) * (6 * R ^ 4 * h ^ 2 * b ^ 2) ^ ϑ ≤
      6 * R ^ 4 * h ^ 2 * (υ ^ (1 - ϑ) * b ^ ϑ) ^ 2 := by
  have h6 : (6 * R ^ 4 : ℝ) ^ ϑ ≤ 6 * R ^ 4 := by
    have h1R : (1 : ℝ) ≤ 6 * R ^ 4 := by
      have := (one_le_pow₀ hR : (1 : ℝ) ≤ R ^ 4)
      linarith
    exact le_trans (Real.rpow_le_rpow_of_exponent_le h1R h1) (Real.rpow_one _).le
  have hh : (h ^ 2) ^ (1 - ϑ) * (h ^ 2) ^ ϑ = h ^ 2 := rpow_split _ _ (sq_nonneg h) h0.le h1
  have hsq : ∀ (x e : ℝ), 0 ≤ x → (x ^ 2) ^ e = (x ^ e) ^ 2 := by
    intro x e hx
    rw [← Real.rpow_natCast x 2, ← Real.rpow_natCast (x ^ e) 2, ← Real.rpow_mul hx, ← Real.rpow_mul hx, mul_comm]
  have e : ((υ * h) ^ 2) ^ (1 - ϑ) * (6 * R ^ 4 * h ^ 2 * b ^ 2) ^ ϑ =
      (6 * R ^ 4) ^ ϑ * h ^ 2 * (υ ^ (1 - ϑ) * b ^ ϑ) ^ 2 := by
    rw [mul_pow υ h, Real.mul_rpow (sq_nonneg υ) (sq_nonneg h),
      Real.mul_rpow (mul_nonneg (by positivity) (sq_nonneg h)) (sq_nonneg b),
      Real.mul_rpow (by positivity) (sq_nonneg h), hsq υ _ hυ, hsq b _ hb, mul_pow (υ ^ (1 - ϑ))]
    linear_combination (6 * R ^ 4) ^ ϑ * (υ ^ (1 - ϑ)) ^ 2 * (b ^ ϑ) ^ 2 * hh
  rw [e]
  gcongr

theorem proof : QD.Ward.Stmt → QD.M3HdruleClaim.Stmt → QD.M4BasicconsClaim.Stmt → QD.M4FamiliesClaim.Stmt →
    QD.M4FourthparamClaim.Stmt → QD.M4Columns.Stmt := by
  intro hWard _ hBasic hFam _
  refine ⟨fun Λ μ γ q x₀ k i hμ hγ hpow hk hkq => sector_bound Λ μ γ q x₀ k i hμ hγ hpow hk hkq, ?_⟩
  intro cstar hc0 hc1 a b ha hab hb qpol qstar Cd fo ν₀ hν0 hν L hL n Λ hΛ c hc hdeg M hM E η hE hη hη1
    s₀ sIn sFin s hs₀ hsIn hlt hsFin hη0 hsIns hsle H₀ H' g₀ g hH₀ hH' hb0 hbs cont J fc qmax further hfc hcont
    hjump S z R G₀ G hf htf h hJ hdf hd bf bb υ Fams γf ordOf topOf W U p tests basic hbasic htests F hF G' hG'
    x₀ ψ hψ k hk Gk ϑ
  obtain ⟨C, _, hW⟩ := hWard cstar hc0 hc1 a b ha hab hb
  have hW' := (hW qpol qstar Cd fo ν₀ hν0 hν L hL n Λ hΛ c hc hdeg M hM E η hE hη hη1 s₀ sIn sFin s hs₀ hsIn hlt
    hsFin hη0 hsIns hsle H₀ H' g₀ g hH₀ hH' hb0 hbs cont J fc qmax hfc hcont hjump hbasic).2
  have hB := hBasic cstar hc0 hc1 a b ha hab hb qpol qstar Cd fo ν₀ hν0 hν L hL n Λ hΛ c hc hdeg M hM E η hE hη
    hη1 s₀ sIn sFin s hs₀ hsIn hlt hsFin hη0 hsIns hsle H₀ H' g₀ g hH₀ hH' hb0 hbs cont J fc qmax hfc hcont hjump
    hbasic.1
  have hFm := hFam cstar hc0 hc1 a b ha hab hb qpol qstar Cd fo ν₀ hν0 hν L hL n Λ hΛ c hc hdeg M hM E η hE hη
    hη1 s₀ sIn sFin s hs₀ hsIn hlt hsFin hη0 hsIns hsle H₀ H' g₀ g hH₀ hH' hb0 hbs cont J fc qmax hfc hcont hjump
    F hF
  have hL1 : (1 : ℝ) ≤ L := le_trans one_le_two hL
  have hR : 1 ≤ R := Real.one_le_rpow hL1 hν0.le
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hh1 : 1 ≤ h := by
    have := hbasic.1.2.1
    linarith
  have hh : 0 < h := lt_of_lt_of_le one_pos hh1
  have hU : ∀ (x : Λ) (φ : Fin M → ℂ), M3.IsUnitVec φ → R⁻¹ ≤ U x φ ∧ U x φ ≤ R :=
    fun x φ hφ => (hB x).2.2.2.2.1 φ hφ
  have hWlo : ∀ x, R⁻¹ ≤ W x := fun x => (hB x).2.2.1
  have hWhi : ∀ x, W x ≤ R := fun x => (hB x).2.2.2.1
  have hW0 : ∀ x, 0 ≤ W x := fun x => le_trans (inv_nonneg.2 hR0.le) (hWlo x)
  have hGG : ∀ G'' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      G''ᴴ ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := by
    intro G'' hG''
    rcases hG'' with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (Matrix.conjTranspose_conjTranspose G)
  -- the order and the largest tested order of the family
  have hq : 1 ≤ ordOf F ∧ ordOf F ≤ topOf F ∧ (cont = true → topOf F = ordOf F) := by
    rcases hF with rfl | ⟨hc', F', hF', rfl⟩
    · cases cont
      · have h2 := hjump rfl
        exact ⟨h2.2.2.2.2.1, h2.2.2.2.2.2, fun h => (Bool.false_ne_true h).elim⟩
      · have h2 := hcont rfl
        exact ⟨h2.2.2.2.2.2.1, le_rfl, fun _ => rfl⟩
    · have h2 := hcont hc'
      exact ⟨le_trans h2.2.2.2.2.2.1 (h2.2.2.2.2.2.2.2 F' hF').1, le_rfl, fun _ => rfl⟩
  have hγ1 : 0 < γf F s 1 := lt_of_lt_of_le hh (le_trans hFm.2.1 hFm.1)
  have hpow : ∀ j ≤ ordOf F, γf F s j = γf F s 1 ^ j := hFm.2.2
  have hυ : 0 ≤ υ := by
    change 0 ≤ (if cont then M4.upsilonCont R hd h else M4.upsilonJump L)
    split_ifs
    · rw [M4.upsilonCont]
      have hd0 : 0 ≤ hd := by
        have hCd : 1 ≤ Cd := (hcont ‹_›).2.2.2.2.2.2.1
        change 0 ≤ h * max Cd _
        exact mul_nonneg hh.le (le_trans (zero_le_one.trans hCd) (le_max_left _ _))
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hd0 _)) (inv_nonneg.2 hh.le)
    · exact Real.rpow_nonneg (zero_le_one.trans hL1) _
  have hbb : 0 ≤ bb := by
    change 0 ≤ (if cont then M4.bCont J h else M4.bJump L)
    split_ifs
    · have hLJ : L = J := (hcont ‹_›).1
      exact mul_nonneg (Real.rpow_nonneg (hLJ ▸ zero_le_one.trans hL1) _) (Real.rpow_nonneg hh.le _)
    · exact Real.rpow_nonneg (zero_le_one.trans hL1) _
  -- the tests of the family, with `𝗐^{1/2} ≤ υh`
  have htest : ∀ G'' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ (y : Λ) (φ : Fin M → ℂ),
      M3.IsUnitVec φ → ∑ x, p G'' y φ x ^ 2 ≤ (υ * h) ^ 2 ∧
        ∀ m : Fin 3 → ℕ, ordOf F ≤ multiIndexAbs m → multiIndexAbs m ≤ topOf F →
          (∑ x, W x * p (orbDisplaceNorm (γf F s) m G'') y φ x ≤ h ^ 2 * U y φ) ∧
            ∀ u v, matOpNorm (block (orbDisplaceNorm (γf F s) m G'') u v) ≤ bb := by
    intro G'' hG'' y φ hφ
    cases hcb : cont
    · have hFn : F = none := by
        rcases hF with h0 | ⟨hc', _⟩
        · exact h0
        · exact absurd (hcb.symm.trans hc') Bool.false_ne_true
      have ht : M4.JumpTests 1 S g₀ G₀ G L η s qpol qstar qmax := by
        simpa only [tests, hcb, Bool.false_eq_true, ite_false] using htests
      have hw : υ = M4.upsilonJump L := by simp only [υ, hcb, Bool.false_eq_true, ite_false]
      have hbw : bb = M4.bJump L := by simp only [bb, bf, hcb, Bool.false_eq_true, ite_false]
      have hwsq : M4.wJump L h = (υ * h) ^ 2 := by
        rw [hw, M4.wJump, M4.upsilonJump, mul_pow, ← Real.rpow_natCast (L ^ (-(4 / 100) : ℝ)),
          ← Real.rpow_mul (zero_le_one.trans hL1)]
        norm_num
      obtain ⟨h1, h2⟩ := ht G'' hG''
      refine ⟨?_, fun m hm1 hm2 => ?_⟩
      · have := (h1 y φ hφ).1
        rw [M4.FourthPowerTest, one_mul] at this
        exact this.trans hwsq.le
      · have hmem : (γf F s, m) ∈ M4.jumpTested L (heightLength (1 - s) 0) qstar qmax := by
          subst hFn
          refine ⟨?_, ?_, ?_⟩
          · simp only [γf, htf, hcb, Bool.false_eq_true, ite_false]
          · exact hm1
          · simpa only [topOf, hcb, Bool.false_eq_true, ite_false] using hm2
        refine ⟨?_, ?_⟩
        · have := (h1 y φ hφ).2 _ hmem
          rw [M4.ColumnTest, one_mul] at this
          exact this
        · have := (h2 _ hmem).1
          intro u v
          rw [hbw, ← one_mul (M4.bJump L)]
          exact this u v
    · have ht : M4.ContinuationTests 1 S g₀ G₀ G n J η s sIn sFin qstar Cd further := by
        simpa only [tests, hcb, ite_true] using htests
      have hw : υ = M4.upsilonCont R hd h := by simp only [υ, hcb, ite_true]
      have hbw : bb = M4.bCont J h := by simp only [bb, bf, hcb, ite_true]; rfl
      have hwsq : M4.wCont hd (U y φ) ≤ (υ * h) ^ 2 := by
        have hCd : 1 ≤ Cd := (hcont hcb).2.2.2.2.2.2.1
        have hd0 : 0 ≤ hd := by
          change 0 ≤ h * max Cd _
          exact mul_nonneg hh.le (le_trans (zero_le_one.trans hCd) (le_max_left _ _))
        have e : υ * h = R ^ 2 * √hd := by
          rw [hw, M4.upsilonCont, ← Real.sqrt_eq_rpow, inv_mul_cancel_right₀ hh.ne']
        have hUR : U y φ ≤ R ^ 2 := le_trans (hU y φ hφ).2 (le_self_pow₀ hR two_ne_zero)
        have hU0 : 0 ≤ U y φ := le_trans (inv_nonneg.2 hR0.le) (hU y φ hφ).1
        rw [e, M4.wCont, mul_pow, Real.sq_sqrt hd0, mul_comm ((R ^ 2) ^ 2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU0 hUR 2) hd0
      obtain ⟨h1, h2⟩ := ht G'' hG''
      refine ⟨?_, fun m hm1 hm2 => ?_⟩
      · have := (h1 y φ hφ).1
        rw [M4.FourthPowerTest, one_mul] at this
        exact this.trans hwsq
      · have hm : multiIndexAbs m = ordOf F := le_antisymm (hq.2.2 hcb ▸ hm2) hm1
        have hmem : (γf F s, m) ∈ M4.continuationTested J (heightLength (1 - s) η) (heightLength (1 - timeOf J) η)
            qstar Cd further := by
          rcases hF with rfl | ⟨_, F', hF', rfl⟩
          · refine Or.inl ⟨?_, hm⟩
            simp only [γf, hcb, ite_true]
            rfl
          · exact Or.inr ⟨F', hF', rfl, hm⟩
        refine ⟨?_, ?_⟩
        · have := (h1 y φ hφ).2 _ hmem
          rw [M4.ColumnTest, one_mul] at this
          exact this
        · have := (h2 _ hmem).1
          intro u v
          rw [hbw, ← one_mul (M4.bCont J h)]
          exact this u v
  have hp0 : ∀ (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) (φ : Fin M → ℂ) x, 0 ≤ p Z y φ x :=
    fun Z y φ x => columnWeight_nonneg Z y φ x
  -- `∑ W p ≤ 2R²h²U` by (8.15)
  have hward : ∀ G'' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ (y : Λ) (φ : Fin M → ℂ),
      M3.IsUnitVec φ → ∑ x, W x * p G'' y φ x ≤ 2 * R ^ 2 * h ^ 2 * U y φ := by
    intro G'' hG'' y φ hφ
    have h1 : ∑ x, p G'' y φ x ≤ 2 * R * h ^ 2 * U y φ := (hW' G'' hG'' y φ hφ).1.2.2
    calc ∑ x, W x * p G'' y φ x ≤ ∑ x, R * p G'' y φ x :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hWhi x) (hp0 _ _ _ _)
      _ = R * ∑ x, p G'' y φ x := (Finset.mul_sum _ _ _).symm
      _ ≤ R * (2 * R * h ^ 2 * U y φ) := mul_le_mul_of_nonneg_left h1 hR0.le
      _ = _ := by ring
  have hzero : multiIndexAbs k = 0 → ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      orbDisplaceNorm (γf F s) k Z = Z := by
    intro hk0 Z
    have h0 : γf F s 0 = 1 := by rw [hpow 0 (Nat.zero_le _), pow_zero]
    have hki : ∀ i, k i = 0 := fun i =>
      Finset.sum_eq_zero_iff.1 hk0 i (Finset.mem_univ i)
    ext u v
    simp [orbDisplaceNorm, orbDisplace, displacementMonomial, hk0, h0, hki]
  -- the sector decomposition for `0 < |k| < q`
  set f : Λ → Fin 3 → Λ → ℝ := fun y i x =>
    ((x.1 i - y.1 i : ℤ) : ℝ) ^ (2 * ordOf F) / γf F s (ordOf F) ^ 2 with hf_def
  have hf0 : ∀ y i x, 0 ≤ f y i x := fun y i x => div_nonneg (by rw [pow_mul]; positivity) (sq_nonneg _)
  have hsingle : ∀ i : Fin 3, multiIndexAbs (Pi.single i (ordOf F)) = ordOf F := fun i => by
    simp [multiIndexAbs]
  have hqe : ∀ (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) (φ : Fin M → ℂ) (i : Fin 3) (x : Λ),
      p (orbDisplaceNorm (γf F s) (Pi.single i (ordOf F)) Z) y φ x = f y i x * p Z y φ x := by
    intro Z y φ i x
    have hmono : displacementMonomial (Pi.single i (ordOf F)) (x.1 - y.1) = (x.1 i - y.1 i) ^ ordOf F := by
      rw [displacementMonomial, Finset.prod_eq_single i (fun j _ hj => by simp [hj])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    change M3.columnWeight _ y φ x = _
    rw [columnWeight_displace, hsingle, hmono]
    change _ = ((x.1 i - y.1 i : ℤ) : ℝ) ^ (2 * ordOf F) / γf F s (ordOf F) ^ 2 * M3.columnWeight Z y φ x
    rw [Int.cast_pow, ← pow_mul, mul_comm (ordOf F)]
  have hsec : 0 < multiIndexAbs k → multiIndexAbs k < ordOf F → ∀ (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ)
      (φ : Fin M → ℂ) (i : Fin 3), ∀ x ∈ sector y i,
      p (orbDisplaceNorm (γf F s) k Z) y φ x ≤ f y i x ^ ((multiIndexAbs k : ℝ) / ordOf F) * p Z y φ x := by
    intro _ hkq Z y φ i x hx
    change M3.columnWeight _ y φ x ≤ _
    rw [columnWeight_displace]
    exact mul_le_mul_of_nonneg_right
      (monomial_sq_le y x i hx _ _ k hγ1 hpow hkq.le (lt_of_lt_of_le one_pos hq.1)) (hp0 _ _ _ _)
  have hϑ : 0 < multiIndexAbs k → multiIndexAbs k < ordOf F →
      0 < (multiIndexAbs k : ℝ) / ordOf F ∧ (multiIndexAbs k : ℝ) / ordOf F ≤ 1 := by
    intro hk0 hkq
    have hq0 : (0 : ℝ) < ordOf F := Nat.cast_pos.2 (lt_of_lt_of_le one_pos hq.1)
    exact ⟨div_pos (Nat.cast_pos.2 hk0) hq0, (div_le_one hq0).2 (Nat.cast_le.2 hkq.le)⟩
  -- the first bound of (8.19)
  have hfirst : ∀ G'' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ (y : Λ) (φ : Fin M → ℂ),
      M3.IsUnitVec φ → ∑ x, W x * p (orbDisplaceNorm (γf F s) k G'') y φ x ≤ 6 * R ^ 2 * h ^ 2 * U y φ := by
    intro G'' hG'' y φ hφ
    have hU0 : 0 ≤ U y φ := le_trans (inv_nonneg.2 hR0.le) (hU y φ hφ).1
    set B : ℝ := 2 * R ^ 2 * h ^ 2 * U y φ with hBdef
    have hB0 : 0 ≤ B := mul_nonneg (by positivity) hU0
    have hle : h ^ 2 * U y φ ≤ B := by
      rw [hBdef]
      refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg h) ?_) hU0
      nlinarith [one_le_pow₀ (n := 2) hR]
    have h3 : 6 * R ^ 2 * h ^ 2 * U y φ = 3 * B := by rw [hBdef]; ring
    rcases Nat.eq_zero_or_pos (multiIndexAbs k) with hk0 | hk0
    · rw [hzero hk0]
      have := hward G'' hG'' y φ hφ
      rw [h3]
      linarith
    rcases lt_or_ge (multiIndexAbs k) (ordOf F) with hkq | hkq
    · obtain ⟨hϑ0, hϑ1⟩ := hϑ hk0 hkq
      set t : ℝ := (multiIndexAbs k : ℝ) / ordOf F with ht
      refine le_trans (sum_le_sum_sector y _ fun x => mul_nonneg (hW0 x) (hp0 _ _ _ _)) ?_
      have hi : ∀ i : Fin 3, ∑ x ∈ sector y i, W x * p (orbDisplaceNorm (γf F s) k G'') y φ x ≤ B := by
        intro i
        have hμ : ∀ x, 0 ≤ W x * p G'' y φ x := fun x => mul_nonneg (hW0 x) (hp0 _ _ _ _)
        have hcol : ∑ x, W x * p G'' y φ x * f y i x ≤ B := by
          have := ((htest G'' hG'' y φ hφ).2 (Pi.single i (ordOf F)) (hsingle i).ge
            (by rw [hsingle]; exact hq.2.1)).1
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (this.trans hle)
          rw [hqe]
          ring
        calc ∑ x ∈ sector y i, W x * p (orbDisplaceNorm (γf F s) k G'') y φ x
            ≤ ∑ x ∈ sector y i, W x * p G'' y φ x * f y i x ^ t := by
              refine Finset.sum_le_sum fun x hx => ?_
              refine le_trans (mul_le_mul_of_nonneg_left (hsec hk0 hkq G'' y φ i x hx) (hW0 x)) (le_of_eq ?_)
              ring
          _ ≤ ∑ x, W x * p G'' y φ x * f y i x ^ t :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun x _ _ => mul_nonneg (hμ x) (Real.rpow_nonneg (hf0 _ _ _) _)
          _ ≤ (∑ x, W x * p G'' y φ x) ^ (1 - t) * (∑ x, W x * p G'' y φ x * f y i x) ^ t :=
              sum_mul_rpow_le _ _ _ hμ (hf0 y i) t hϑ0 hϑ1
          _ ≤ B ^ (1 - t) * B ^ t := by
              refine mul_le_mul (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => hμ x) (hward G'' hG'' y φ hφ)
                (sub_nonneg.2 hϑ1)) (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ =>
                  mul_nonneg (hμ x) (hf0 _ _ _)) hcol hϑ0.le)
                (Real.rpow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (hf0 _ _ _)) _)
                (Real.rpow_nonneg hB0 _)
          _ = B := rpow_split B t hB0 hϑ0.le hϑ1
      refine le_trans (Finset.sum_le_sum fun i _ => hi i) (le_of_eq ?_)
      rw [Fin.sum_univ_three, h3]
      ring
    · have := ((htest G'' hG'' y φ hφ).2 k hkq hk).1
      rw [h3]
      linarith
  -- `‖p^{(k)}‖₁ ≤ 6R⁴h²`
  have hsum : ∀ G'' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ (φ : Fin M → ℂ),
      M3.IsUnitVec φ → ∑ x, p (orbDisplaceNorm (γf F s) k G'') x₀ φ x ≤ 6 * R ^ 4 * h ^ 2 := by
    intro G'' hG'' φ hφ
    have h1 : ∀ x, p (orbDisplaceNorm (γf F s) k G'') x₀ φ x ≤
        R * (W x * p (orbDisplaceNorm (γf F s) k G'') x₀ φ x) := by
      intro x
      have : 1 ≤ R * W x := by
        have := mul_le_mul_of_nonneg_left (hWlo x) hR0.le
        rwa [mul_inv_cancel₀ hR0.ne'] at this
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (hp0 _ _ _ _) this
    calc _ ≤ R * ∑ x, W x * p (orbDisplaceNorm (γf F s) k G'') x₀ φ x := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun x _ => h1 x
      _ ≤ R * (6 * R ^ 2 * h ^ 2 * R) := by
          refine mul_le_mul_of_nonneg_left (le_trans (hfirst G'' hG'' x₀ φ hφ) ?_) hR0.le
          exact mul_le_mul_of_nonneg_left (hU x₀ φ hφ).2 (by positivity)
      _ = _ := by ring
  have hnorm : ∀ G'' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      matOpNorm (orbDisplaceNorm (γf F s) k G'' * siteProj M x₀) ≤ 5 / 2 * R ^ 2 * h := by
    intro G'' hG''
    refine matOpNorm_mul_siteProj_le _ _ _ (by positivity) fun φ hφ => le_trans (hsum G'' hG'' φ hφ) ?_
    have : 0 ≤ R ^ 4 * h ^ 2 := by positivity
    nlinarith
  refine ⟨hfirst G' hG' x₀ ψ hψ, ?_, ?_⟩
  · have hP : matOpNorm (siteProj M x₀ * Gk) = matOpNorm (orbDisplaceNorm (γf F s) k G'ᴴ * siteProj M x₀) := by
      have hPH : (siteProj M x₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)ᴴ = siteProj M x₀ := by
        rw [siteProj, Matrix.diagonal_conjTranspose]
        congr 1
        funext u
        simp only [Pi.star_apply]
        split_ifs <;> simp
      rw [← matOpNorm_conjTranspose, Matrix.conjTranspose_mul, hPH, orbDisplaceNorm_conjTranspose,
        Matrix.smul_mul, matOpNorm_neg_one_pow_smul]
    have h1 := hnorm G' hG'
    have h2 := hnorm _ (hGG G' hG')
    rw [hP]
    linarith
  · have hϑdef : ϑ = min ((multiIndexAbs k : ℝ) / ordOf F) 1 := rfl
    have hfour := (htest G' hG' x₀ ψ hψ).1
    have key : ∑ x, p Gk x₀ ψ x ^ 2 ≤ 25 * R ^ 4 * h ^ 2 * (υ ^ (1 - ϑ) * bb ^ ϑ) ^ 2 := by
      have hRh : 0 ≤ R ^ 4 * h ^ 2 := by positivity
      rcases Nat.eq_zero_or_pos (multiIndexAbs k) with hk0 | hk0
      · have hϑ0 : ϑ = 0 := by
          rw [hϑdef, hk0, Nat.cast_zero, zero_div]
          exact min_eq_left zero_le_one
        rw [show Gk = G' from hzero hk0 G', hϑ0, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
        refine hfour.trans ?_
        rw [mul_pow, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have : h ^ 2 ≤ R ^ 4 * h ^ 2 := le_mul_of_one_le_left (sq_nonneg h) (one_le_pow₀ hR)
        linarith
      rcases lt_or_ge (multiIndexAbs k) (ordOf F) with hkq | hkq
      · obtain ⟨hϑ0, hϑ1⟩ := hϑ hk0 hkq
        have hϑt : ϑ = (multiIndexAbs k : ℝ) / ordOf F := hϑdef.trans (min_eq_left hϑ1)
        rw [← hϑt] at hϑ0 hϑ1
        refine le_trans (sum_le_sum_sector x₀ _ fun x => sq_nonneg _) ?_
        have hi : ∀ i : Fin 3, ∑ x ∈ sector x₀ i, p Gk x₀ ψ x ^ 2 ≤
            6 * R ^ 4 * h ^ 2 * (υ ^ (1 - ϑ) * bb ^ ϑ) ^ 2 := by
          intro i
          set μ : Λ → ℝ := fun x => p G' x₀ ψ x ^ 2 with hμdef
          have hμ : ∀ x, 0 ≤ μ x := fun x => sq_nonneg _
          have hsq0 : ∀ x, 0 ≤ f x₀ i x ^ 2 := fun x => sq_nonneg _
          have htop := (htest G' hG' x₀ ψ hψ).2 (Pi.single i (ordOf F)) (hsingle i).ge
            (by rw [hsingle]; exact hq.2.1)
          have hcol : ∑ x, μ x * f x₀ i x ^ 2 ≤ 6 * R ^ 4 * h ^ 2 * bb ^ 2 := by
            set Z := orbDisplaceNorm (γf F s) (Pi.single i (ordOf F)) G' with hZ
            have hle : ∀ x, p Z x₀ ψ x ≤ bb ^ 2 := fun x =>
              le_trans (columnWeight_le_opNorm Z x₀ ψ hψ x)
                (pow_le_pow_left₀ (norm_nonneg _) (htop.2 x x₀) 2)
            have h1 : ∑ x, p Z x₀ ψ x ≤ 6 * R ^ 4 * h ^ 2 := by
              have h2 : ∀ x, p Z x₀ ψ x ≤ R * (W x * p Z x₀ ψ x) := by
                intro x
                have : 1 ≤ R * W x := by
                  have := mul_le_mul_of_nonneg_left (hWlo x) hR0.le
                  rwa [mul_inv_cancel₀ hR0.ne'] at this
                rw [← mul_assoc]
                exact le_mul_of_one_le_left (hp0 _ _ _ _) this
              have h3 : ∑ x, W x * p Z x₀ ψ x ≤ h ^ 2 * R :=
                htop.1.trans (mul_le_mul_of_nonneg_left (hU x₀ ψ hψ).2 (sq_nonneg _))
              calc ∑ x, p Z x₀ ψ x ≤ R * ∑ x, W x * p Z x₀ ψ x := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_le_sum fun x _ => h2 x
                _ ≤ R * (h ^ 2 * R) := mul_le_mul_of_nonneg_left h3 hR0.le
                _ = R ^ 2 * h ^ 2 := by ring
                _ ≤ 6 * R ^ 4 * h ^ 2 := by
                    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                    have := pow_le_pow_right₀ hR (show 2 ≤ 4 by norm_num)
                    have := pow_nonneg hR0.le 4
                    linarith
            calc ∑ x, μ x * f x₀ i x ^ 2 = ∑ x, p Z x₀ ψ x * p Z x₀ ψ x := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [hZ, hqe, hμdef]
                  ring
              _ ≤ ∑ x, bb ^ 2 * p Z x₀ ψ x :=
                  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hle x) (hp0 _ _ _ _)
              _ = bb ^ 2 * ∑ x, p Z x₀ ψ x := (Finset.mul_sum _ _ _).symm
              _ ≤ bb ^ 2 * (6 * R ^ 4 * h ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
              _ = _ := by ring
          calc ∑ x ∈ sector x₀ i, p Gk x₀ ψ x ^ 2
              ≤ ∑ x ∈ sector x₀ i, μ x * (f x₀ i x ^ 2) ^ ϑ := by
                refine Finset.sum_le_sum fun x hx => ?_
                have h1 := hsec hk0 hkq G' x₀ ψ i x hx
                rw [← hϑt] at h1
                refine le_trans (pow_le_pow_left₀ (hp0 _ _ _ _) h1 2) (le_of_eq ?_)
                rw [mul_pow, mul_comm, ← Real.rpow_natCast (f x₀ i x ^ ϑ), ← Real.rpow_mul (hf0 _ _ _),
                  ← Real.rpow_natCast (f x₀ i x) 2, ← Real.rpow_mul (hf0 _ _ _), mul_comm ϑ]
            _ ≤ ∑ x, μ x * (f x₀ i x ^ 2) ^ ϑ :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun x _ _ => mul_nonneg (hμ x) (Real.rpow_nonneg (hsq0 _) _)
            _ ≤ (∑ x, μ x) ^ (1 - ϑ) * (∑ x, μ x * f x₀ i x ^ 2) ^ ϑ :=
                sum_mul_rpow_le _ _ _ hμ hsq0 ϑ hϑ0 hϑ1
            _ ≤ ((υ * h) ^ 2) ^ (1 - ϑ) * (6 * R ^ 4 * h ^ 2 * bb ^ 2) ^ ϑ := by
                refine mul_le_mul (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => hμ x) hfour
                  (sub_nonneg.2 hϑ1)) (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ =>
                    mul_nonneg (hμ x) (hsq0 _)) hcol hϑ0.le)
                  (Real.rpow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (hsq0 _)) _)
                  (Real.rpow_nonneg (sq_nonneg _) _)
            _ ≤ _ := interp_bound hR hυ hbb hϑ0 hϑ1
        refine le_trans (Finset.sum_le_sum fun i _ => hi i) ?_
        rw [Fin.sum_univ_three]
        have : 0 ≤ R ^ 4 * h ^ 2 * (υ ^ (1 - ϑ) * bb ^ ϑ) ^ 2 := mul_nonneg hRh (sq_nonneg _)
        linarith
      · have hϑ1 : ϑ = 1 := by
          have hq0 : (0 : ℝ) < ordOf F := Nat.cast_pos.2 (lt_of_lt_of_le one_pos hq.1)
          rw [hϑdef]
          exact min_eq_right ((one_le_div hq0).2 (Nat.cast_le.2 hkq))
        rw [hϑ1, sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
        have htop := (htest G' hG' x₀ ψ hψ).2 k hkq hk
        have hle : ∀ x, p Gk x₀ ψ x ≤ bb ^ 2 := fun x =>
          le_trans (columnWeight_le_opNorm Gk x₀ ψ hψ x)
            (pow_le_pow_left₀ (norm_nonneg _) (htop.2 x x₀) 2)
        calc ∑ x, p Gk x₀ ψ x ^ 2 ≤ ∑ x, bb ^ 2 * p Gk x₀ ψ x :=
              Finset.sum_le_sum fun x _ => by
                rw [sq (p Gk x₀ ψ x)]
                exact mul_le_mul_of_nonneg_right (hle x) (hp0 _ _ _ _)
          _ = bb ^ 2 * ∑ x, p Gk x₀ ψ x := (Finset.mul_sum _ _ _).symm
          _ ≤ bb ^ 2 * (6 * R ^ 4 * h ^ 2) := mul_le_mul_of_nonneg_left (hsum G' hG' ψ hψ) (sq_nonneg _)
          _ ≤ 25 * R ^ 4 * h ^ 2 * bb ^ 2 := by
              have : 0 ≤ R ^ 4 * h ^ 2 * bb ^ 2 := mul_nonneg hRh (sq_nonneg _)
              nlinarith
    refine (Real.sqrt_le_left (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hυ _))
      (Real.rpow_nonneg hbb _))).2 (key.trans (le_of_eq ?_))
    ring

end QD.M4Columns
