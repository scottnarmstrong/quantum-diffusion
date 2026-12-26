module

public import QD.Proofs.M14Transfer.Cubes
public import QD.Proofs.M14Transfer.Det
public import QD.Statements.M7.Paramchange
public import QD.Lib.CrudeMono
public import QD.Lib.M6Path
public import QD.Lib.M9FullCore.Coupling
public import QD.Lib.ProfileBounds
public import QD.Lib.RangeOne
public import QD.Lib.SiteFacts
public import QD.Lib.SupDist

/-!
# Lemma 19.9: the two cubes and the change of the parameter

The coupling of the cube and of the subcube (§19.3), Step 1 on the fixed support (proof of Lemma 19.9) and the
application of
Proposition 12.1 at time `s_J`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator NNReal

namespace QD.M14Transfer

variable {M : ℕ}

/-- The input of a cube couples only nearest neighbours and a site with itself. -/
lemma hermitianBM_eq_zero_of_norm1 {Λ : Finset Site} {Ω : Type*} (S : Matrix Λ Λ ℝ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) (a b : Λ × Fin M)
    (hab : 1 < Site.norm1 (a.1.1 - b.1.1)) : hermitianBM S W s ω a b = 0 := by
  have hr : IsRangeOne (hermitianBM S W s ω) := by
    rw [QD.Lib.M6Path.hermitianBM_eq_input]
    exact QD.Lib.RangeOne.isRangeOne_sum_direction _ _
  have hne : a.1 ≠ b.1 := by
    intro h
    rw [h, sub_self] at hab
    simp [Site.norm1] at hab
  have hnb : ¬ IsNNBond a.1.1 b.1.1 := by
    intro h
    have e : Site.norm1 (a.1.1 - b.1.1) = 1 := by
      unfold IsNNBond at h
      unfold Site.norm1
      simp only [Pi.sub_apply, Int.abs_eq_natAbs]
      exact_mod_cast h
    omega
  exact congrFun (congrFun (hr a.1 b.1 hne hnb) a.2) b.2

/-- The inputs of the cube and of the subcube agree on the fixed support. -/
lemma coupling {Λ Λ' : Finset Site} (hsub : Λ' ⊆ Λ) (c : Cond) {Ω : Type*} (W : LatticeDirection M → ℝ≥0 → Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) {x₀ : Site} {l n' : ℕ} (hΛ' : IsCubeCenteredNear x₀ n' Λ') (hn' : 2 * (l + 2) + 3 ≤ n')
    (hSΛ : shellBall x₀ (l + 1) ⊆ Λ) (hSΛ' : shellBall x₀ (l + 1) ⊆ Λ') (a b : Site × Fin M)
    (ha : a.1 ∈ shellBall x₀ (l + 1)) (hb : b.1 ∈ shellBall x₀ (l + 1)) :
    cubeToMat (hermitianBM (walkMatrix c Λ') W s ω) a b = cubeToMat (hermitianBM (walkMatrix c Λ) W s ω) a b := by
  have hnear : ∀ y ∈ Λ, supDist a.1 y ≤ 1 → y ∈ Λ' := by
    intro y _ hy
    refine mem_of_centred hΛ' ?_
    have h1 := QD.Lib.Walk.supDist_triangle y a.1 x₀
    rw [QD.Lib.SupDist.supDist_comm y a.1] at h1
    have h2 := supDist_le_of_norm1 (QD.Lib.L1Shells.mem_shellBall.1 ha)
    omega
  have h := (QD.Lib.M9FullCore.hermitianBM_row hsub c W s ω ⟨a.1, hSΛ' ha⟩ hnear ⟨b.1, hSΛ hb⟩ a.2 b.2).2 (hSΛ' hb)
  unfold cubeToMat
  rw [dite_eq_left (hSΛ' ha), dite_eq_left (hSΛ' hb), dite_eq_left (hSΛ ha), dite_eq_left (hSΛ hb)]
  exact h.symm

/-- **Step 1** (proof of Lemma 19.9) for the sides `⌈J^800⌉` and `⌈J^80⌉`, once `J` is large. -/
lemma step_one (hExp : QD.M7aExpConjClaim.Stmt) :
    ∃ cE : ℝ, 0 < cE ∧ ∀ (M : ℕ) (c : Cond) (Ω : Type) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) (x₀ : Site) (l : ℕ) (Λ Λ' : Finset Site) (n n' : ℕ), Λ' ⊆ Λ → IsCubeCenteredNear x₀ n' Λ' →
    IsCubeOfSide Λ n → IsCubeOfSide Λ' n' →
    ∀ (hSΛ : shellBall x₀ (l + 1) ⊆ Λ) (hSΛ' : shellBall x₀ (l + 1) ⊆ Λ') (J c₀ νe : ℝ) (z : ℂ), 8 ≤ J →
    (M : ℝ) ≤ J → 0 < c₀ → c₀ ≤ 1 → νe ≤ 1 → c₀ * J ^ (-2 : ℝ) ≤ z.im → (n : ℝ) ≤ 2 * J ^ 800 →
    J ^ 80 ≤ (n' : ℝ) → (n' : ℝ) ≤ 2 * J ^ 80 → 440 ≤ cE * c₀ * J ^ 7 → 8 * (l : ℝ) + 24 ≤ J ^ 80 →
    512 * (((2 * l + 3) ^ 3 : ℕ) : ℝ) ^ 2 / c₀ ^ 2 * J ^ 2649 * Real.exp (-J ^ 70) ≤ J ^ (-100 : ℝ) →
    (∀ x y, matOpNorm (block (hermitianBM (walkMatrix c Λ) W s ω) x y) ≤ 2 * J ^ νe) →
    (∀ x y, matOpNorm (block (hermitianBM (walkMatrix c Λ') W s ω) x y) ≤ 2 * J ^ νe) →
    ∀ p r : ↥(shellBall x₀ (l + 1)) × Fin M,
      ‖(hermitianBM (walkMatrix c Λ) W s ω - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹
            (⟨p.1.1, hSΛ p.1.2⟩, p.2) (⟨r.1.1, hSΛ r.1.2⟩, r.2) -
          (hermitianBM (walkMatrix c Λ') W s ω - z • (1 : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ))⁻¹
            (⟨p.1.1, hSΛ' p.1.2⟩, p.2) (⟨r.1.1, hSΛ' r.1.2⟩, r.2)‖ ≤
        J ^ (-100 : ℝ) / ((((2 * l + 3) ^ 3 : ℕ) : ℝ) * J) ^ 2 := by
  obtain ⟨cE, hcE, hcube⟩ := cube_compare hExp
  refine ⟨cE, hcE, fun M c Ω W s ω x₀ l Λ Λ' n n' hsub hΛ' hcube1 hcube2 hSΛ hSΛ' J c₀ νe z hJ8 hMJ hc₀ hc₀1 hνe
    hz hn hn'1 hn'2 hseven hside htail hb hb' p r => ?_⟩
  set N : ℝ := (((2 * l + 3) ^ 3 : ℕ) : ℝ) with hN
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact_mod_cast Nat.one_le_pow 3 (2 * l + 3) (by omega)
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  set y : ℝ := z.im with hy
  have ht0 : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hy00 : 0 < y := lt_of_lt_of_le (mul_pos hc₀ ht0) hz
  have hyi0 : 0 ≤ y⁻¹ := inv_nonneg.2 hy00.le
  have hyi : y⁻¹ ≤ J ^ 2 / c₀ := by
    refine (inv_anti₀ (mul_pos hc₀ ht0) hz).trans_eq ?_
    rw [mul_inv, Real.rpow_neg hJ0.le, inv_inv, inv_mul_eq_div, Real.rpow_two]
  have hβ1 : J ^ νe ≤ J := (Real.rpow_le_rpow_of_exponent_le hJ1 hνe).trans_eq (Real.rpow_one _)
  have hβ0 : 0 ≤ J ^ νe := Real.rpow_nonneg hJ0.le _
  have hnn' : 8 * l + 24 ≤ n' := by
    have h := hside.trans hn'1
    exact_mod_cast h
  have hrd : supDist r.1.1 x₀ ≤ l + 1 := supDist_le_of_norm1 (QD.Lib.L1Shells.mem_shellBall.1 r.1.2)
  refine (hcube M c Ω W s ω x₀ Λ Λ' n' hsub hΛ' z hy00 (2 * J ^ νe) (mul_nonneg zero_le_two hβ0) hb hb'
    (l + 1) (by omega) (⟨p.1.1, hSΛ' p.1.2⟩, p.2) (⟨r.1.1, hSΛ' r.1.2⟩, r.2) hrd).trans ?_
  rw [← hy]
  have hcard : ∀ (Λ₀ : Finset Site) (side m : ℕ), IsCubeOfSide Λ₀ side → (side : ℝ) ≤ 2 * J ^ m →
      (Λ₀.card : ℝ) * M ≤ 8 * J ^ (3 * m + 1) := by
    intro Λ₀ side m hΛ₀ hs
    have e : Λ₀.card = side ^ 3 := by rw [← Fintype.card_coe, QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ₀]
    rw [e, Nat.cast_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 3) hMJ (Nat.cast_nonneg _)
      (pow_nonneg (mul_nonneg zero_le_two (pow_nonneg hJ0.le _)) _)).trans_eq ?_
    rw [mul_pow, ← pow_mul, pow_succ, mul_comm m 3]
    ring
  have hc1 := hcard Λ' n' 80 hcube2 hn'2
  have hc2 := hcard Λ n 800 hcube1 hn
  have hexp : Real.exp (-(cE * ((n' : ℝ) / 4 - ((l + 1 : ℕ) : ℝ) - 1)) / (1 + 27 * (2 * J ^ νe) * y⁻¹)) ≤
      Real.exp (-J ^ 70) := by
    rw [Real.exp_le_exp, neg_div, neg_le_neg_iff]
    have hden : 0 < 1 + 27 * (2 * J ^ νe) * y⁻¹ :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg zero_le_two hβ0)) hyi0)
    rw [le_div_iff₀ hden]
    have h1 : 1 ≤ J ^ 3 / c₀ := (one_le_div hc₀).2 (hc₀1.trans (one_le_pow₀ hJ1))
    have h2 : 1 + 27 * (2 * J ^ νe) * y⁻¹ ≤ 55 * (J ^ 3 / c₀) := by
      have h3 : J ^ νe * y⁻¹ ≤ J ^ 3 / c₀ := by
        refine (mul_le_mul hβ1 hyi hyi0 hJ0.le).trans_eq ?_
        ring
      linarith only [h1, h3]
    have h4 : J ^ 80 / 8 ≤ (n' : ℝ) / 4 - ((l + 1 : ℕ) : ℝ) - 1 := by
      push_cast
      linarith only [hside, hn'1]
    refine (mul_le_mul_of_nonneg_left h2 (pow_nonneg hJ0.le 70)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left h4 hcE.le))
    have e1 : J ^ 70 * (55 * (J ^ 3 / c₀)) = 440 * J ^ 73 / (8 * c₀) := by
      rw [show J ^ 73 = J ^ 70 * J ^ 3 by rw [← pow_add]]
      field_simp
      ring
    have e2 : cE * (J ^ 80 / 8) = cE * c₀ * J ^ 7 * J ^ 73 / (8 * c₀) := by
      rw [show J ^ 80 = J ^ 7 * J ^ 73 by rw [← pow_add]]
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hseven (pow_nonneg hJ0.le _))
      (mul_nonneg (by norm_num) hc₀.le)
  have hq0 : 0 ≤ J ^ 2 / c₀ := div_nonneg (sq_nonneg _) hc₀.le
  have h80 : ∀ m : ℕ, (0 : ℝ) ≤ 8 * J ^ m := fun m => mul_nonneg (by norm_num) (pow_nonneg hJ0.le _)
  have hbig : ((Λ'.card : ℝ) * M) * (((Λ.card : ℝ) * M) * (y⁻¹ * (2 * (2 * J ^ νe)))) *
        (2 * y⁻¹ * Real.exp (-(cE * ((n' : ℝ) / 4 - ((l + 1 : ℕ) : ℝ) - 1)) / (1 + 27 * (2 * J ^ νe) * y⁻¹))) ≤
      (8 * J ^ (3 * 80 + 1)) * ((8 * J ^ (3 * 800 + 1)) * (J ^ 2 / c₀ * (4 * J))) *
        (2 * (J ^ 2 / c₀) * Real.exp (-J ^ 70)) := by
    have h0 : 0 ≤ y⁻¹ * (2 * (2 * J ^ νe)) := mul_nonneg hyi0 (mul_nonneg zero_le_two (mul_nonneg zero_le_two hβ0))
    have h1 : y⁻¹ * (2 * (2 * J ^ νe)) ≤ J ^ 2 / c₀ * (4 * J) :=
      mul_le_mul hyi (by linarith only [hβ1]) (mul_nonneg zero_le_two (mul_nonneg zero_le_two hβ0)) hq0
    have h2 := mul_le_mul hc2 h1 h0 (h80 _)
    have h3 := mul_le_mul hc1 h2 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h0) (h80 _)
    have h4 := mul_le_mul (mul_le_mul_of_nonneg_left hyi zero_le_two) hexp (Real.exp_nonneg _)
      (mul_nonneg zero_le_two hq0)
    exact mul_le_mul h3 h4 (mul_nonneg (mul_nonneg zero_le_two hyi0) (Real.exp_nonneg _))
      (mul_nonneg (h80 _) (mul_nonneg (h80 _) (mul_nonneg hq0 (mul_nonneg (by norm_num) hJ0.le))))
  refine hbig.trans ?_
  have hNJ : 0 < (N * J) ^ 2 := pow_pos (mul_pos (one_pos.trans_le hN1) hJ0) 2
  rw [le_div_iff₀ hNJ]
  refine le_trans (le_of_eq ?_) htail
  rw [show J ^ 2649 = J ^ (3 * 80 + 1) * J ^ (3 * 800 + 1) * J ^ 2 * J * J ^ 2 * J ^ 2 by
    rw [← pow_add, ← pow_add, ← pow_succ, ← pow_add, ← pow_add]]
  ring

/-- **Proposition 12.1 at time `s_J`** (proof of Lemma 19.9): from the positive branch at `E` to the upper parameter
`E' + iη`. -/
lemma real_upper_change (hPar : QD.Paramchange.Stmt) : ∃ h₀ : ℝ, ∀ J : ℝ, h₀ ≤ J → 8 ≤ J →
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ (n : ℕ) (Λ : Finset Site) [Nonempty Λ], IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (M : ℕ), 0 < M → ∀ (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H.IsHermitian →
    ∀ Cpr q₀ ν₀ E E' η : ℝ, 0 ≤ Cpr → 0 ≤ q₀ → 0 ≤ ν₀ → ν₀ ≤ 1 / 1000 → 0 < η → |E' - E| + η ≤ J ^ (-10 : ℝ) →
    ∀ g gZ : Λ → ℂ, IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g →
    IsUpperSolution H (walkMatrix c Λ) (timeOf J) ⟨E', η⟩ gZ →
    CrudeBoundsCore Cpr q₀ J (J ^ (ν₀ / 2)) H (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) →
    IsUnit (1 - ((tauOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) * cplx (walkMatrix c Λ))) →
    normInfInf (1 - ((tauOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) * cplx (walkMatrix c Λ)))⁻¹ < J ^ (0.001 : ℝ) →
    ∀ x y : Λ, matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) ⟨E', η⟩ gZ -
      shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x y) ≤ J ^ (-(7 : ℝ)) := by
  obtain ⟨h₀, h⟩ := hPar 1 one_pos
  refine ⟨h₀, fun J hJh hJ8 cstar hc0 hc1 n Λ _ hΛ c hcl hcd M hM0 H hH Cpr q₀ ν₀ E E' η hCpr hq₀ hν₀ hν₀1 hη hηJ
    g gZ hg hgZ hcore hunit hinv x y => ?_⟩
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  set z : ℂ := ⟨E', η⟩ with hz
  have hzim : z.im = η := rfl
  have hτ : 1 - timeOf J = tauOf J := by
    rw [timeOf, tauOf, sub_sub_cancel]
  set R : ℝ := J ^ (ν₀ / 2) with hR
  have hR0 : 0 < R := Real.rpow_pos_of_pos hJ0 _
  have hRlt : R < J ^ (0.001 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
  have hE0 : (E : ℂ).im = 0 := Complex.ofReal_im _
  have hJ10 : 0 ≤ J ^ (-10 : ℝ) := Real.rpow_nonneg hJ0.le _
  have h0 : (E : ℂ).im ≤ 1 * J ^ (-10 : ℝ) := by rw [hE0, one_mul]; exact hJ10
  have h1 : z.im ≤ 1 * J ^ (-10 : ℝ) := by
    rw [hzim, one_mul]
    linarith only [hηJ, abs_nonneg (E' - E)]
  have h2 : ‖z - (E : ℂ)‖ ≤ 1 * J ^ (-10 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im, hE0, sub_zero, Complex.ofReal_re, hzim, abs_of_pos hη, one_mul]
    exact hηJ
  have hbE : M4.IsStabilityBranch H (walkMatrix c Λ) (timeOf J) (E : ℂ) g :=
    Or.inr ⟨hE0, by rwa [Complex.ofReal_re]⟩
  have hbz : M4.IsStabilityBranch H (walkMatrix c Λ) (timeOf J) z gZ := Or.inl hgZ
  have hOld : IsUnit (1 - ((tauOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
          (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) * cplx (walkMatrix c Λ))) ∧
      ((E : ℂ).im = 0 →
        (∀ x y, matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x y) < J ^ (0.001 : ℝ)) ∧
        (∀ x, matOpNorm (matImPart (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x x))⁻¹ <
          J ^ (0.001 : ℝ)) ∧
        normInfInf (traceSolve (walkMatrix c Λ) (timeOf J)
          (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)) < J ^ (0.001 : ℝ)) ∧
      (0 < (E : ℂ).im →
        (∀ x y, matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x y) ≤ J ^ (0.001 : ℝ)) ∧
        (∀ x, matOpNorm (matImPart (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x x))⁻¹ ≤
          J ^ (0.001 : ℝ)) ∧
        normInfInf (traceSolve (walkMatrix c Λ) (timeOf J)
          (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)) ≤ J ^ (0.001 : ℝ)) := by
    refine ⟨hunit, fun _ => ⟨fun x y => ?_, fun x => ?_, ?_⟩, fun h => absurd hE0 h.ne'⟩
    · exact ((hcore.2.2 x y).trans (mul_le_of_le_one_right hR0.le
        (QD.Lib.ProfileBounds.profile_le_one hCpr hq₀ hJ0.le _ _))).trans_lt hRlt
    · have h := QD.Lib.CrudeMono.norm_inv_le_of_posSemidef_sub (inv_pos.2 hR0) (hcore.2.1 x).1
      rw [inv_inv] at h
      exact lt_of_le_of_lt h hRlt
    · unfold traceSolve
      rw [hτ]
      exact hinv
  have hη0 : 0 ≤ z.im := hzim ▸ hη.le
  obtain ⟨-, -, hall⟩ := h J hJh cstar hc0 hc1 n Λ hΛ c hcl hcd M hM0 H hH (E : ℂ) (E : ℂ) z z g g hE0.ge h0 hE0.ge h0
    hη0 h1 hη0 h1 h2 h2 hbE hbE hOld hOld
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans ((hall gZ gZ hbz hbz).1 x x y)

end QD.M14Transfer
