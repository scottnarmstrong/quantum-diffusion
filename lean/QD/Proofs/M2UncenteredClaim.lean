module

public import QD.Statements.M2.M2UncenteredClaim
public import QD.Statements.M2.M2Cancellation
public import QD.Statements.M2.M2Ito
public import QD.Statements.M1.Stability
public import QD.Statements.P1.MscEquationClaim
public import QD.Proofs.M2UncenteredClaim.Sums
public import QD.Proofs.M2UncenteredClaim.Deriv
public import QD.Lib.Walk
public import QD.Lib.CellAverage
public import QD.Lib.WardContinuation
public import QD.Lib.CubeBox
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Proof of `QD.M2UncenteredClaim.Stmt` (claim `M2UncenteredClaim`), §6.2 to §6.3

(a) Both sums of `C_{τ'}` at Ward data are `α_{τ'}T_{τ'}ᵗ𝟙`, and the continuation keeps the Ward pair (`Sums`).
(b) At the input `r P_x` the shifted equation is site-diagonal (`QD.Lib.OrbDiagSolve`); at `r = 0` its upper solution is the
constant `γ = τ^{-1/2} msc(z/√τ)` (the semicircle equation and the uniqueness of Proposition 5.1), whose Jacobian
`1 - τγ²S` is invertible (Proposition 5.1); the derivative is `Deriv`. `Id - τγ²S` maps constants to constants, so `ġ` is
not
constant on a cube with two sites. The inputs Lemma 6.3 and Lemma 6.1 are not needed: the zero sums of `C°_{τ'}`
at Ward data are algebra (`QD.Lib.TransferSums`), and the derivative in the input is taken directly.
-/

public section

open scoped Matrix ComplexConjugate
open Filter Topology

namespace QD.M2UncenteredClaim

/-- A cube with a site has positive side. -/
lemma one_le_side {Λ : Finset (Fin 3 → ℤ)} {n : ℕ} (h : IsCubeOfSide Λ n) (x : Λ) : 1 ≤ n := by
  obtain ⟨a, rfl⟩ := h
  have hx := Finset.mem_Icc.1 x.2
  have h1 := hx.1 0
  have h2 := hx.2 0
  have h3 : (1 : ℤ) ≤ n := by
    simp only at h1 h2
    linarith
  exact_mod_cast h3

theorem proof : QD.M2Cancellation.Stmt → QD.M2Ito.Stmt → QD.Stability.Stmt → QD.MscEquationClaim.Stmt →
    QD.M2UncenteredClaim.Stmt := by
  intro _ _ hstab hmsc cstar hc0 hc1 n Λ hΛ c hc hdeg S
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hS : (cplx S)ᵀ = cplx S := by
    ext x y
    simp only [Matrix.transpose_apply, cplx, Matrix.map_apply, S]
    rw [QD.Lib.Walk.walkMatrix_symm]
  have hS1 : cplx S *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
    funext x
    have h := congrArg (fun t : ℝ => (t : ℂ)) (QD.Lib.Walk.walkMatrix_row_sum (cf := c) x)
    simpa [Matrix.mulVec, dotProduct, cplx, S] using h
  have hSnn : ∀ y y', 0 ≤ S y y' := QD.Lib.Walk.walkMatrix_nonneg hc' hdeg
  refine ⟨?_, ?_⟩
  · intro a b ha hab hb 𝒢 E₁ E₂ η hE₁ hE₂ hη0 hη1 s' hs' 𝒬 z₁ z₂ m₁ m₂ Δ vs τ' hpos s₁ s₂ v₁ v₂ X₁ X₂
      h₁0 h₁s h₂0 h₂s hW₁ hW₂ hU₁ hU₂ D w
    have hbulk : ∀ E ∈ Set.Icc a b, -2 < E ∧ E < 2 := fun E hE => ⟨by linarith [hE.1], by linarith [hE.2]⟩
    obtain ⟨him₁, him₂⟩ := im_pair hmsc (η := η) (hbulk E₁ hE₁) (hbulk E₂ hE₂)
    have hm₁ : 0 < m₁.im := him₁
    have hm₂ : m₂.im < 0 := him₂
    have hvs : 0 < vs.re := by
      change 0 < (vStarPair m₁ m₂).re
      rw [re_vStarPair]
      linarith
    have hd : Δ + τ' * vs ≠ 0 := den_ne_zero (re_specGap E₁ E₂ η) hη0 (by simp only [τ']; linarith) hvs hpos
    exact diff_sums hS hS1 (QD.Lib.cellAverage_mulVec_one 𝒢) (QD.Lib.cellAverage_transpose 𝒢) hd
      (QD.Lib.WardContinuation.wardPair_continuation S hS s₁ s' Δ v₁ X₁ hW₁ hU₁)
      (QD.Lib.WardContinuation.wardPair_continuation S hS s₂ s' Δ v₂ X₂ hW₂ hU₂)
  · intro M hM s z x hs0 hs1 hz g hg τ G γ K gdot
    have hM0 : 0 < M := hM
    have hτ : 0 < τ := by
      simp only [τ]
      linarith
    have hbox : IsBox Λ := QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ (one_le_side hΛ x)
    set e : Λ → ℂ := Pi.single x 1 with he
    have he_im : ∀ y, (e y).im = 0 := fun y => by
      by_cases h : y = x
      · simp [he, h]
      · simp [he, h]
    have hinput : ∀ r : ℝ,
        ((r : ℂ) • siteProj M x : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = orbDiag ((r : ℂ) • e) := by
      intro r
      rw [QD.Lib.OrbDiagSolve.siteProj_eq_orbDiag]
      unfold orbDiag
      rw [← Matrix.diagonal_smul]
      rfl
    have hchar : ∀ (r : ℝ) (g' : Λ → ℂ), IsUpperSolution ((r : ℂ) • siteProj M x) S s z g' ↔
        (∀ y, g' y * ((r : ℂ) * e y - z - (τ : ℂ) * (cplx S *ᵥ g') y) = 1) ∧ ∀ y, 0 ≤ (g' y).im := by
      intro r g'
      rw [hinput r, IsUpperSolution, QD.Lib.OrbDiagSolve.solvesShifted_orbDiag_iff hM0]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hz, h.1, h.2⟩⟩
    have hgeq : ∀ r, (∀ y, g r y * ((r : ℂ) * e y - z - (τ : ℂ) * (cplx S *ᵥ g r) y) = 1) ∧
        ∀ y, 0 ≤ (g r y).im := fun r => (hchar r (g r)).1 (hg r)
    -- the constant solution `γ = τ^{-1/2} msc(z/√τ)`
    have hsq : 0 < √τ := Real.sqrt_pos.2 hτ
    have hq : ((√τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
    set w : ℂ := z / ((√τ : ℝ) : ℂ) with hw
    have hwim : 0 < w.im := by
      rw [hw, Complex.div_ofReal_im]
      positivity
    obtain ⟨hm, hmim⟩ := hmsc.1 w hwim
    set m : ℂ := scStieltjes w with hmdef
    have hm0 : m ≠ 0 := fun h => by
      rw [h, Complex.zero_im] at hmim
      exact lt_irrefl _ hmim
    have hγ' : γ = m / ((√τ : ℝ) : ℂ) := by
      change ((τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * m = _
      rw [Real.rpow_neg hτ.le, ← Real.sqrt_eq_rpow, Complex.ofReal_inv, div_eq_inv_mul]
    have hγeq : γ * (-z - (τ : ℂ) * γ) = 1 := by
      have hz' : z = w * ((√τ : ℝ) : ℂ) := by rw [hw, div_mul_cancel₀ _ hq]
      have hτ' : (τ : ℂ) = ((√τ : ℝ) : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, Real.sq_sqrt hτ.le]
      have hm' : -w - m = m⁻¹ := by linear_combination -hm
      calc γ * (-z - (τ : ℂ) * γ) = m * (-w - m) := by
            rw [hγ', hz', hτ']
            field_simp
        _ = 1 := by rw [hm', mul_inv_cancel₀ hm0]
    have hγim : 0 < γ.im := by
      rw [hγ', Complex.div_ofReal_im]
      positivity
    have hγ0 : γ ≠ 0 := fun h => by
      rw [h, zero_mul] at hγeq
      exact zero_ne_one hγeq
    have hSγ : (cplx S *ᵥ fun _ => γ) = fun _ => γ := by
      have h1 : (fun _ => γ : Λ → ℂ) = γ • fun _ => (1 : ℂ) := by
        funext y
        simp
      rw [h1, Matrix.mulVec_smul, hS1]
    have hconst : ∀ y, (fun _ => γ : Λ → ℂ) y *
        (((0 : ℝ) : ℂ) * e y - z - (τ : ℂ) * (cplx S *ᵥ fun _ => γ) y) = 1 := by
      intro y
      rw [hSγ, Complex.ofReal_zero, zero_mul, zero_sub]
      exact hγeq
    -- Proposition 5.1 at zero input
    have hherm : (((0 : ℝ) : ℂ) • siteProj M x : Matrix (Λ × Fin M) (Λ × Fin M) ℂ).IsHermitian := by
      rw [Complex.ofReal_zero, zero_smul]
      exact Matrix.isHermitian_zero
    obtain ⟨huniq0, hjac, -⟩ := hstab cstar hc0 hc1 Λ hbox c hc hdeg M hM0 _ hherm s hs0 hs1.le
    have hup0 : ∀ g' : Λ → ℂ, (∀ y, g' y * (((0 : ℝ) : ℂ) * e y - z - (τ : ℂ) * (cplx S *ᵥ g') y) = 1) →
        (∀ y, 0 ≤ (g' y).im) → g' = g 0 := fun g' h1 h2 =>
      (huniq0 z hz).unique ((hchar 0 g').2 ⟨h1, h2⟩) (hg 0)
    have hg0 : g 0 = fun _ => γ := (hup0 _ hconst fun _ => hγim.le).symm
    have hG : ∀ r, G r = orbDiag (g r) := fun r => by
      change shiftedResolvent ((r : ℂ) • siteProj M x) S s z (g r) = _
      rw [hinput r]
      refine QD.Lib.OrbDiagSolve.shiftedResolvent_orbDiag hM0 ?_
      rw [← hinput r]
      exact (hg r).2.1
    have hK : IsUnit K := by
      have h := (hjac z (g 0) (hg 0)).2.2
      have e1 : (1 : Matrix Λ Λ ℂ) - ((τ : ℂ) * γ ^ 2) • cplx S =
          1 - (τ : ℂ) • (twoRes (G 0) (G 0) * cplx S) := by
        rw [hG 0, hg0, QD.Lib.OrbDiagSolve.twoRes_orbDiag hM0]
        have e2 : ((fun _ => γ) * fun _ => γ : Λ → ℂ) = fun _ => γ ^ 2 := by
          funext y
          simp [sq]
        rw [e2, ← Matrix.smul_one_eq_diagonal, Matrix.smul_mul, Matrix.one_mul, smul_smul]
      change IsUnit ((1 : Matrix Λ Λ ℂ) - ((τ : ℂ) * γ ^ 2) • cplx S)
      rw [e1]
      exact h
    have hKd := (Matrix.isUnit_iff_isUnit_det K).1 hK
    have hlim := tendsto_of_unique hSnn hτ.le hz he_im (fun r => (hgeq r).1) (fun r => (hgeq r).2) hup0
    have hder : HasDerivAt g gdot 0 := hasDerivAt_of_tendsto hS1 hγeq (fun r => (hgeq r).1) hg0 hlim hK
    refine ⟨hg0, fun r => ⟨g r, hG r⟩, hK, hder, ?_, ?_⟩
    · refine ⟨Matrix.diagonal ((2 * γ) • gdot), ?_, ?_, ?_⟩
      · have hd : HasDerivAt (fun r : ℝ => fun y y' : Λ => Matrix.diagonal (g r * g r) y y')
            (fun y y' : Λ => Matrix.diagonal ((2 * γ) • gdot) y y') 0 := by
          refine hasDerivAt_pi.2 fun y => hasDerivAt_pi.2 fun y' => ?_
          have hy := hasDerivAt_pi.1 hder y
          by_cases hyy : y = y'
          · subst hyy
            simp only [Matrix.diagonal_apply_eq, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
            have h2 := hy.mul hy
            rw [hg0] at h2
            convert h2 using 1
            ring
          · simp only [Matrix.diagonal_apply_ne _ hyy]
            exact hasDerivAt_const _ _
        refine hd.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
        change (twoRes (G r) (G r) : Λ → Λ → ℂ) = _
        rw [hG r, QD.Lib.OrbDiagSolve.twoRes_orbDiag hM0]
      · funext y
        rw [Matrix.mulVec_diagonal, mul_one]
      · rw [Matrix.diagonal_transpose]
        funext y
        rw [Matrix.mulVec_diagonal, mul_one]
    · intro hcard
      obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card hcard x
      by_contra hcon
      push Not at hcon
      have hKg : K *ᵥ gdot = -(γ ^ 2) • e := by
        change K *ᵥ (-(γ ^ 2) • (K⁻¹ *ᵥ e)) = _
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K hKd, Matrix.one_mulVec]
      have hgc : gdot = (gdot x) • fun _ => (1 : ℂ) := by
        funext y'
        simp [hcon y' x]
      have hKc : K *ᵥ gdot = ((1 - (τ : ℂ) * γ ^ 2) * gdot x) • fun _ => (1 : ℂ) := by
        rw [hgc, Matrix.mulVec_smul]
        change (gdot x) • ((1 - ((τ : ℂ) * γ ^ 2) • cplx S) *ᵥ fun _ => (1 : ℂ)) = _
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hS1]
        funext y'
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      have hx' := congrFun (hKg.symm.trans hKc) x
      have hy' := congrFun (hKg.symm.trans hKc) y
      simp only [Pi.smul_apply, smul_eq_mul, he, Pi.single_eq_same, Pi.single_eq_of_ne hy, mul_one,
        mul_zero] at hx' hy'
      have hγ2 : γ ^ 2 = 0 := by linear_combination -hx' + hy'
      exact hγ0 (pow_eq_zero_iff two_ne_zero |>.1 hγ2)

end QD.M2UncenteredClaim
