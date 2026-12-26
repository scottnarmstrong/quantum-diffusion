module

public import QD.Proofs.M6ToStopClaim.Jacobian

/-!
# The estimates at one time (§10.2)
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder Topology
open Finset
open QD.Lib.BranchSolves

namespace QD.M6ToStopClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The estimates at one time -/

lemma estimates (hprof : QD.M6Profiles.Stmt) :
    ∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
      ∀ A : ℝ, 0 < A → ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ CH Cpos Cmom Cop : ℝ, 0 < CH → 4 < Cpos → 4 < Cmom → 16 < Cop → ∀ q : ℝ, 10003 ≤ q → ∀ b : ℝ, 0 < b →
  ∃ Cq : ℝ, 0 < Cq ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
  ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
  ∀ E : ℝ, a ≤ E → E ≤ b' → ∀ η : ℝ, (η = 0 ∨ ((n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ 1)) →
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (η = 0 → s < 1) → heightLength (1 - s) η ≤ min ((M : ℝ) ^ b) (A * n) →
  ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian → IsRangeOne H' → ∀ g : Λ → ℂ,
    let S := walkMatrix cd Λ
    let z : ℂ := ⟨E, η⟩
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    (if 0 < η then IsUpperSolution H' S s z g else IsPositiveBranch H' S s E g) →
    M6.StoppingBounds S Cpr q CH Cpos Cmom Cop s η z m H' g →
    let G := shiftedResolvent H' S s z g
    let τ : ℝ := 1 - s
    let h : ℝ := heightLength τ η
    let f : Λ → Λ → ℝ := fun x y => M6.sqProfile Cpr q h x.1 y.1
    let D : Λ → ℝ := fun x => η + τ * (S *ᵥ fun y => (g y).im) x
    (∀ x, c * h ^ (-2 : ℝ) ≤ D x ∧ D x ≤ C * h ^ (-2 : ℝ)) ∧
    matImPart G = Gᴴ * orbDiag (fun x => ((D x : ℝ) : ℂ)) * G ∧ matImPart G = G * orbDiag (fun x => ((D x : ℝ) : ℂ)) * Gᴴ ∧
    matOpNorm G ≤ C * h ^ 2 ∧
    WardPair S τ (η : ℂ) (fun x => ((g x).im : ℂ)) (twoRes G Gᴴ) ∧
    matOpNorm (twoRes G Gᴴ) ≤ C * h ^ 2 ∧
    IsUnit (1 - ((τ : ℝ) : ℂ) • (twoRes G G * cplx S)) ∧
    (∀ x y, ‖traceSolve S s G x y‖ ≤ C * Real.exp (-c * (supDist x.1 y.1 : ℝ)) + Cq * τ * (M : ℝ) ^ (-0.49 : ℝ) * f x y) ∧
    matOpNorm (traceSolve S s G) + τ * matOpNorm (twoRes G Gᴴ) ≤ C ∧
    (-matImPart (shiftedArg H' S s z g) - ((c * h ^ (-2 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)).PosSemidef := by
  intro a b' ha hab hb cstar hc0 _ A _
  refine ⟨1, le_rfl, fun Cpr hC => ?_⟩
  set κ : ℝ := √((4 - (max |a| |b'|) ^ 2) / 64) with hκd
  obtain ⟨hκ0, hκ1, -⟩ := root_facts ha hab hb hκd le_rfl hab le_rfl zero_le_one
  obtain ⟨hρ0, hρ1, hr0, hd0⟩ := rho_facts hκ0 hκ1
  set c₁ : ℝ := κ / 2 with hc₁
  have hc₁0 : 0 < c₁ := half_pos hκ0
  have hc₁1 : c₁ ≤ 1 := by
    rw [hc₁]
    nlinarith only [hκ1, sq_nonneg (κ - 1)]
  set C : ℝ := 2 + 2 / c₁ + decC κ + 4 * refC κ with hCd
  set c : ℝ := min c₁ (-Real.log (rhoOf κ)) with hcd'
  have hlog : 0 < -Real.log (rhoOf κ) := neg_pos.2 (Real.log_neg hρ0 hρ1)
  have h2c : 0 < 2 / c₁ := div_pos two_pos hc₁0
  refine ⟨C, c, by positivity, lt_min hc₁0 hlog, fun CH Cpos Cmom Cop _ _ _ _ q hq bb _ => ?_⟩
  obtain ⟨E₀, hE₀, hexp⟩ := exp_sum_bound hρ0.le hρ1 (q + 1)
  obtain ⟨Cf, Cv, hCf, hCv, hP⟩ := profile_data hprof hC hq
  obtain ⟨M₀, hM₀⟩ := threshold (q := q) hκ0 hκ1 hE₀ hCf hCv
  have hnC : 0 < nC κ q E₀ := by
    unfold nC
    positivity
  refine ⟨2 * decC κ * E₀ * nC κ q E₀, by positivity, M₀, ?_⟩
  intro M hM n _ Λ _ cd hcd hdeg E haE hEb η hη s hs0 hs1 hs _ H' hH _ g S z m hbr hstop G τ h f D
  obtain ⟨hMpos, hε1, hε2⟩ := hM₀ M hM
  have hη0 : 0 ≤ η := by
    rcases hη with h0 | ⟨h0, -⟩
    · exact h0.ge
    · exact (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans h0
  have hη1 : η ≤ 1 := by
    rcases hη with h0 | ⟨-, h0⟩
    · linarith
    · exact h0
  have hpos : 0 < 1 - s + η := by
    rcases hη0.eq_or_lt with h0 | h0
    · have := hs h0.symm
      linarith
    · linarith
  obtain ⟨-, h2, hm2⟩ := height_facts hs0 hs1 hη1 hpos
  obtain ⟨-, -, -, hm1, hmim, -⟩ := root_facts ha hab hb hκd haE hEb hη0 hη1
  have hm1' : ‖m‖ ≤ 1 := hm1
  have hmim' : κ ≤ m.im := hmim
  obtain ⟨B, hS⟩ := walkData hc0 hcd hdeg Λ
  obtain ⟨-, -, -, hg, hX, -⟩ := hstop
  have hsol := solves_of_branch hη0 hbr
  have hgim : ∀ x, c₁ ≤ (g x).im ∧ (g x).im ≤ 2 := by
    intro x
    have h1 := (Complex.abs_im_le_norm (g x - m)).trans ((hg x).trans hε1)
    rw [Complex.sub_im, abs_le] at h1
    have h3 : m.im ≤ 1 := (Complex.im_le_norm m).trans hm1'
    constructor
    · rw [hc₁]
      linarith only [h1.1, hmim']
    · linarith only [h1.2, h3, hc₁1, hc₁]
  have hv := mulVec_bounds hS (fun x => (hgim x).1) (fun x => (hgim x).2)
  have hτ0 : 0 ≤ τ := by
    change 0 ≤ 1 - s
    linarith
  have hD : ∀ x, c₁ * (1 - s + η) ≤ D x ∧ D x ≤ 2 * (1 - s + η) := by
    intro x
    have h1 := mul_le_mul_of_nonneg_left (hv x).1 hτ0
    have h3 := mul_le_mul_of_nonneg_left (hv x).2 hτ0
    have h4 := mul_le_mul_of_nonneg_right hc₁1 hη0
    change c₁ * (τ + η) ≤ η + τ * (S *ᵥ fun y => (g y).im) x ∧
      η + τ * (S *ᵥ fun y => (g y).im) x ≤ 2 * (τ + η)
    constructor
    · linear_combination h1 + h4
    · linear_combination h3 + hη0
  have hd : 0 < c₁ * (1 - s + η) := mul_pos hc₁0 hpos
  obtain ⟨-, w1, w2, hGn⟩ := resolvent_floor H' hH S s z g hd fun x => (hD x).1
  change matImPart G = Gᴴ * orbDiag (fun x => ((D x : ℝ) : ℂ)) * G at w1
  change matImPart G = G * orbDiag (fun x => ((D x : ℝ) : ℂ)) * Gᴴ at w2
  change ‖G‖ ≤ (c₁ * (1 - s + η))⁻¹ at hGn
  have htr : ∀ x, siteTrace G x = g x := fun x => (hsol.2 x).symm
  have hw := ward_pair G D w1 w2
  simp only [htr] at hw
  have hXn : ‖twoRes G Gᴴ‖ ≤ 2 / (c₁ * (1 - s + η)) :=
    norm_twoRes_le_of_ward G D (fun x => (g x).im) hd zero_le_two (fun x => (hD x).1)
      (fun x => (hgim x).2) (fun x => (hw x).1) (fun x => (hw x).2)
  have hXn' : ‖twoRes G Gᴴ‖ ≤ 2 / c₁ * h ^ 2 := by
    refine hXn.trans_eq ?_
    change 2 / (c₁ * (1 - s + η)) = 2 / c₁ * heightLength (1 - s) η ^ 2
    rw [h2, div_mul_eq_div_div, div_eq_mul_inv]
  have hτh : τ * h ^ 2 ≤ 1 := by
    change (1 - s) * heightLength (1 - s) η ^ 2 ≤ 1
    rw [h2, ← div_eq_mul_inv, div_le_one hpos]
    linarith
  obtain ⟨j1, j2, j3⟩ := jacobian (Cpr := Cpr) (q := q) (η := η) (ε := (M : ℝ) ^ (-0.49 : ℝ)) hS
    hκ0 hκ1 hm1' hmim' hs0 hs1 hη0 hη1 hpos hC hq (Real.rpow_nonneg (Nat.cast_nonneg _) _) hE₀
    hexp hCf.le hCv.le (hP Λ) hε2 (twoRes G G) hX
  have hC1 : 2 ≤ C ∧ 1 / c₁ ≤ C ∧ 2 / c₁ ≤ C ∧ decC κ ≤ C ∧ 4 * refC κ + 2 / c₁ ≤ C := by
    have h1 : 1 / c₁ ≤ 2 / c₁ := div_le_div_of_nonneg_right one_le_two hc₁0.le
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hcc : c ≤ c₁ := min_le_left _ _
  have hhm : h ^ (-2 : ℝ) = 1 - s + η := hm2
  have hh0 : 0 ≤ h ^ 2 := sq_nonneg _
  refine ⟨fun x => ?_, w1, w2, ?_, ?_, ?_, j1, fun x y => ?_, ?_, ?_⟩
  · rw [hhm]
    exact ⟨(mul_le_mul_of_nonneg_right hcc hpos.le).trans (hD x).1,
      (hD x).2.trans (mul_le_mul_of_nonneg_right hC1.1 hpos.le)⟩
  · change ‖G‖ ≤ C * h ^ 2
    refine hGn.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hC1.2.1 hh0))
    change (c₁ * (1 - s + η))⁻¹ = 1 / c₁ * heightLength (1 - s) η ^ 2
    rw [h2, mul_inv, one_div]
  · have e : (fun x => (η : ℂ) + ((τ : ℂ) • (cplx S *ᵥ fun y => ((g y).im : ℂ))) x)
        = fun x => ((D x : ℝ) : ℂ) := by
      funext x
      rw [QD.Lib.Cplx.cplx_mulVec]
      simp [D]
    refine ⟨?_, ?_⟩ <;> rw [e] <;> funext x
    · exact (hw x).1
    · exact (hw x).2
  · exact hXn'.trans (mul_le_mul_of_nonneg_right hC1.2.2.1 hh0)
  · refine (j2 x y).trans (add_le_add_left ?_ _)
    refine mul_le_mul hC1.2.2.2.1 ?_ (pow_nonneg hρ0.le _) (by linarith [hC1.1])
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ0]
    refine Real.exp_le_exp.2 ?_
    have hc' : c ≤ -Real.log (rhoOf κ) := min_le_right _ _
    have := mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α := ℝ) (supDist x.1 y.1))
    change Real.log (rhoOf κ) * (supDist x.1 y.1 : ℝ) ≤ -c * (supDist x.1 y.1 : ℝ)
    linear_combination this
  · have h1 : τ * ‖twoRes G Gᴴ‖ ≤ 2 / c₁ := by
      refine (mul_le_mul_of_nonneg_left hXn' hτ0).trans ?_
      have := mul_le_mul_of_nonneg_left hτh h2c.le
      linear_combination this
    have j3' : ‖traceSolve S s G‖ ≤ 4 * refC κ := j3
    change ‖traceSolve S s G‖ + τ * ‖twoRes G Gᴴ‖ ≤ C
    linarith [hC1.2.2.2.2]
  · have e : matImPart (shiftedArg H' S s z g) = -orbDiag (fun x => ((D x : ℝ) : ℂ)) := by
      unfold matImPart
      rw [QD.Lib.ShiftedArg.arg_sub_conj H' hH, smul_smul]
      have : (2 * Complex.I)⁻¹ * -(2 * Complex.I) = -1 := by
        rw [mul_neg, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
      rw [this, neg_one_smul]
    rw [e, neg_neg, hhm]
    unfold orbDiag
    rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
    refine Matrix.PosSemidef.diagonal fun p => ?_
    have := (mul_le_mul_of_nonneg_right hcc hpos.le).trans (hD p.1).1
    change (0 : ℂ) ≤ (D p.1 : ℂ) - ((c * (1 - s + η) : ℝ) : ℂ)
    rw [← Complex.ofReal_sub]
    exact_mod_cast sub_nonneg.2 this

end QD.M6ToStopClaim
