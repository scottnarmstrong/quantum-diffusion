module

public import QD.Proofs.M8Distances.Step3Far
public import QD.Lib.WardRef
public import QD.Lib.WardContinuation
public import QD.Lib.MomentKernel
public import QD.Lib.OrbSiteFacts
public import QD.Lib.BranchRegularity.RightClosed

/-!
# Lemma 13.8, Step 3: the continued data at the comparison horizon stay near the reference (proof of Lemma 13.8)

`far_opp`/`far_same` reduce a horizon `s' ≥ s₁` to the comparison at `s₁`, provided both
continued data are within `R₀` of the reference at `s₁`. This file supplies that hypothesis at an upper parameter `z`
(`0 < Im z ≤ 1`, `|Re z| < 2`) from the data at their own times `t ≤ s₁`:
* `refOpp_facts`, `refSame_facts`: the reference `K_u = (λ - uS)⁻¹` (`m = msc(z)`) is defined for `u ∈ [0, 1]` (`|λ - 1/2| > 1/2`,
  `QD.Lib.BranchRegularity.isUnit_lam_sub`), continues to itself (`QD.Lib.ContinuationCompose.continuation_walkKernel`), and for
  the conjugate pair it is a Ward pair (`QD.Lib.WardRef.wardPair_ref`, with `|m|⁻² = 1 + η/Im m` from `QD.Lib.Moment.mval_facts`);
* `nearOpp_of_le`, `nearSame_of_le`: if a datum at `t` is within `μ` of `K_t` with `Cμ ≤ R₀` (`μ_max ≤ R₀/C_cont`), its
  continuation to `s₁` is defined, (opposite signs) still a Ward pair (`QD.Lib.WardContinuation.wardPair_continuation`), and
  within `R₀` of `K_{s₁}`;
* `farOpp_of_near`, `farSame_of_near`: the comparison at `s' ≥ s₁` of the continuations of two such data (at `c ≤ s₁` and at
  `t ≤ s₁`) is at most `C` times their comparison at `s₁`, with one pair of constants `R₀, C` from Proposition 5.9.
-/

@[expose] public section

open scoped ComplexConjugate Matrix

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {c : Cond}

lemma cplx_walkMatrix_transpose_ref : (cplx (walkMatrix c Λ))ᵀ = cplx (walkMatrix c Λ) := by
  ext x y
  simp [cplx, QD.Lib.Walk.walkMatrix_symm (cf := c) y x]

/-- `(Re z, -Im z) = z̄`. -/
lemma mk_re_neg_im (z : ℂ) : (⟨z.re, -z.im⟩ : ℂ) = conj z := Complex.ext (by simp) (by simp)

/-- **The reference of the conjugate pair** at an upper parameter: `λ - uS` is invertible on `[0, 1]`, `K` continues to itself,
and `(v_* 𝟙, K_u)` is a Ward pair at `1 - u`. -/
lemma refOpp_facts (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {z : ℂ} (hz : 0 < z.im) (hz1 : z.im ≤ 1)
    (hre : |z.re| < 2) :
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → IsUnit (walkLambda (scStieltjes z) (scStieltjes (conj z)) • (1 : Matrix Λ Λ ℂ) -
      (u : ℂ) • cplx (walkMatrix c Λ))) ∧
    (∀ t s₁ : ℝ, 0 ≤ t → t ≤ s₁ → s₁ ≤ 1 →
      continuation (walkMatrix c Λ) (s₁ - t) (walkKernel (walkMatrix c Λ) t (scStieltjes z) (scStieltjes (conj z))) =
        walkKernel (walkMatrix c Λ) s₁ (scStieltjes z) (scStieltjes (conj z))) ∧
    ∀ u : ℝ, 0 ≤ u → u ≤ 1 → WardPair (walkMatrix c Λ) (1 - u) (specGap z (conj z))
      (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
      (walkKernel (walkMatrix c Λ) u (scStieltjes z) (scStieltjes (conj z))) := by
  obtain ⟨B, hSB, hB, -, -⟩ := QD.Lib.BranchRegularity.walk_facts (Λ := Λ) hc hdeg
  obtain ⟨hm0, hm1⟩ := QD.Lib.BranchRegularity.scStieltjes_mem hz
  have hu : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → IsUnit (walkLambda (scStieltjes z) (scStieltjes (conj z)) •
      (1 : Matrix Λ Λ ℂ) - (u : ℂ) • cplx (walkMatrix c Λ)) := by
    intro u hu0 hu1
    refine QD.Lib.BranchRegularity.isUnit_lam_sub hSB hB hu0 hu1 ?_
    rw [walkLambda, QD.Lib.Semicircle.scStieltjes_conj]
    refine QD.Lib.BranchRegularity.half_lt_norm_inv_sub (mul_ne_zero hm0 ((map_ne_zero _).2 hm0)) ?_
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg (scStieltjes z)]
  refine ⟨hu, fun t s₁ ht0 hts hs1 => ?_, fun u hu0 hu1 => ?_⟩
  · have h := QD.Lib.ContinuationCompose.continuation_walkKernel (walkMatrix c Λ) t (s₁ - t) (scStieltjes z)
      (scStieltjes (conj z)) (hu t ht0 (hts.trans hs1)) (by rw [add_sub_cancel]; exact hu s₁ (ht0.trans hts) hs1)
    rw [h.2, add_sub_cancel]
  · have hmv : QD.Lib.Moment.mval z.re z.im = scStieltjes z := by
      rw [QD.Lib.Moment.mval_eq, ite_eq_left hz, Complex.eta]
    have hf := (QD.Lib.Moment.mval_facts (A := |z.re|) le_rfl hre hz.le hz1).2
    rw [hmv] at hf
    have h := QD.Lib.WardRef.wardPair_ref (S := walkMatrix c Λ) (QD.Lib.Walk.walkMatrix_row_sum)
      (QD.Lib.Walk.walkMatrix_symm) hf.2.2.1 hf.1 (by rw [← QD.Lib.Semicircle.scStieltjes_conj]; exact hu u hu0 hu1)
    rw [QD.Lib.OrbSiteFacts.specGap_conj_self, QD.Lib.Semicircle.scStieltjes_conj]
    exact h

/-- **The reference of the repeated pair** at an upper parameter: `λ - uS` is invertible on `[0, 1]` and `K` continues to
itself. -/
lemma refSame_facts (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {z : ℂ} (hz : 0 < z.im) :
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → IsUnit (walkLambda (scStieltjes z) (scStieltjes z) • (1 : Matrix Λ Λ ℂ) -
      (u : ℂ) • cplx (walkMatrix c Λ))) ∧
    ∀ t s₁ : ℝ, 0 ≤ t → t ≤ s₁ → s₁ ≤ 1 →
      continuation (walkMatrix c Λ) (s₁ - t) (walkKernel (walkMatrix c Λ) t (scStieltjes z) (scStieltjes z)) =
        walkKernel (walkMatrix c Λ) s₁ (scStieltjes z) (scStieltjes z) := by
  obtain ⟨B, hSB, hB, -, -⟩ := QD.Lib.BranchRegularity.walk_facts (Λ := Λ) hc hdeg
  obtain ⟨hm0, hm1⟩ := QD.Lib.BranchRegularity.scStieltjes_mem hz
  have hu : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → IsUnit (walkLambda (scStieltjes z) (scStieltjes z) •
      (1 : Matrix Λ Λ ℂ) - (u : ℂ) • cplx (walkMatrix c Λ)) := fun u hu0 hu1 =>
    QD.Lib.BranchRegularity.isUnit_lam_sub hSB hB hu0 hu1 (QD.Lib.BranchRegularity.lam_far_of_norm_lt hm0 hm1)
  refine ⟨hu, fun t s₁ ht0 hts hs1 => ?_⟩
  have h := QD.Lib.ContinuationCompose.continuation_walkKernel (walkMatrix c Λ) t (s₁ - t) (scStieltjes z)
    (scStieltjes z) (hu t ht0 (hts.trans hs1)) (by rw [add_sub_cancel]; exact hu s₁ (ht0.trans hts) hs1)
  rw [h.2, add_sub_cancel]

/-- A datum within `μ` of the reference, with `μ ≤ R₀` and `Cμ ≤ R₀`, is within `R₀` after one factor `C`. -/
lemma ofReal_mul_le_of_le {d : ENNReal} {μ C R₀ : ℝ} (hC : 0 ≤ C) (hd : d ≤ ENNReal.ofReal μ) (hCμ : C * μ ≤ R₀) :
    ENNReal.ofReal C * d ≤ ENNReal.ofReal R₀ :=
  (mul_le_mul_right hd _).trans ((ENNReal.ofReal_mul hC).symm.le.trans (ENNReal.ofReal_le_ofReal hCμ))

/-- **The conjugate pair at a far horizon, from the data at their own times.** One `R₀, C` (Proposition 5.9 (A)): if the data
`(v, X)` at `c₀` and `(v', X')` at `t` (`c₀, t ≤ s₁ ≤ s' ≤ 1`) are Ward pairs within `μ` of the reference, `μ ≤ R₀`, `Cμ ≤ R₀`,
then both continuations to `s₁` are defined and the comparison at `s'` is at most `C` times the comparison at `s₁`. -/
theorem farOpp_of_near (hCont : QD.Continuation.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 < C ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ 𝒢 : Finpartition Λ,
      ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 →
      ∀ μ : ℝ, μ ≤ R₀ → C * μ ≤ R₀ →
      ∀ c₀ t s₁ s' : ℝ, 0 ≤ c₀ → c₀ ≤ s₁ → 0 ≤ t → t ≤ s₁ → s₁ ≤ s' → s' ≤ 1 →
      ∀ (v v' : Λ → ℂ) (X X' : Matrix Λ Λ ℂ),
        WardPair (walkMatrix c Λ) (1 - c₀) (specGap z (conj z)) v X →
        WardPair (walkMatrix c Λ) (1 - t) (specGap z (conj z)) v' X' →
        distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - c₀) (specGap z (conj z))
          (vStarPair (scStieltjes z) (scStieltjes (conj z))) v X
          (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
          (walkKernel (walkMatrix c Λ) c₀ (scStieltjes z) (scStieltjes (conj z))) ≤ ENNReal.ofReal μ →
        distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - t) (specGap z (conj z))
          (vStarPair (scStieltjes z) (scStieltjes (conj z))) v' X'
          (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
          (walkKernel (walkMatrix c Λ) t (scStieltjes z) (scStieltjes (conj z))) ≤ ENNReal.ofReal μ →
        IsUnit (1 - ((s₁ - c₀ : ℝ) : ℂ) • (X * cplx (walkMatrix c Λ))) ∧
        IsUnit (1 - ((s₁ - t : ℝ) : ℂ) • (X' * cplx (walkMatrix c Λ))) ∧
        distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - s') (specGap z (conj z))
            (vStarPair (scStieltjes z) (scStieltjes (conj z))) v (continuation (walkMatrix c Λ) (s' - c₀) X) v'
            (continuation (walkMatrix c Λ) (s' - t) X') ≤
          ENNReal.ofReal C * distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - s₁) (specGap z (conj z))
            (vStarPair (scStieltjes z) (scStieltjes (conj z))) v (continuation (walkMatrix c Λ) (s₁ - c₀) X) v'
            (continuation (walkMatrix c Λ) (s₁ - t) X') := by
  obtain ⟨R₀, C, hR₀, hC, h⟩ := far_opp hCont hc0 hc1 ha hab hb
  refine ⟨R₀, C, hR₀, hC, fun Λ hΛ c hc hdeg 𝒢 z hz hη hη1 μ hμR hCμ c₀ t s₁ s' hc₀ hcs ht hts hss hs'
    v v' X X' hW hW' hd hd' => ?_⟩
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  obtain ⟨-, hK, hWK⟩ := refOpp_facts hc' hdeg hη hη1 (abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  obtain ⟨hN, hF⟩ := h Λ hΛ c hc hdeg 𝒢 z.re z.im hz hη hη1
  simp only [Complex.eta, mk_re_neg_im] at hN hF
  have hs1 : s₁ ≤ 1 := hss.trans hs'
  have near : ∀ (u : ℝ) (w : Λ → ℂ) (Y : Matrix Λ Λ ℂ), 0 ≤ u → u ≤ s₁ →
      WardPair (walkMatrix c Λ) (1 - u) (specGap z (conj z)) w Y →
      distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - u) (specGap z (conj z))
        (vStarPair (scStieltjes z) (scStieltjes (conj z))) w Y
        (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
        (walkKernel (walkMatrix c Λ) u (scStieltjes z) (scStieltjes (conj z))) ≤ ENNReal.ofReal μ →
      IsUnit (1 - ((s₁ - u : ℝ) : ℂ) • (Y * cplx (walkMatrix c Λ))) ∧
      WardPair (walkMatrix c Λ) (1 - s₁) (specGap z (conj z)) w (continuation (walkMatrix c Λ) (s₁ - u) Y) ∧
      distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - s₁) (specGap z (conj z))
        (vStarPair (scStieltjes z) (scStieltjes (conj z))) w (continuation (walkMatrix c Λ) (s₁ - u) Y)
        (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
        (walkKernel (walkMatrix c Λ) s₁ (scStieltjes z) (scStieltjes (conj z))) ≤ ENNReal.ofReal R₀ := by
    intro u w Y hu hus hWY hdY
    obtain ⟨hU, hL⟩ := hN u s₁ hu hus hs1 w Y hWY (hWK u hu (hus.trans hs1)) (hK u s₁ hu hus hs1)
      (hdY.trans (ENNReal.ofReal_le_ofReal hμR))
    exact ⟨hU, QD.Lib.WardContinuation.wardPair_continuation _ cplx_walkMatrix_transpose_ref u s₁ _ w Y hWY hU,
      hL.trans (ofReal_mul_le_of_le hC.le hdY hCμ)⟩
  obtain ⟨hU, hWc, hdc⟩ := near c₀ v X hc₀ hcs hW hd
  obtain ⟨hU', hWc', hdc'⟩ := near t v' X' ht hts hW' hd'
  exact ⟨hU, hU', hF c₀ t s₁ s' (hc₀.trans hcs) hss hs' v v' X X' hU hU' hWc hWc' hdc hdc'⟩

/-- **The repeated pair at a far horizon, from the data at their own times.** One `R₀, C` (Proposition 5.9 (B)): if `X` at `c₀`
and `X'` at `t` (`c₀, t ≤ s₁ ≤ s' ≤ 1`) are within `μ` of the reference, `μ ≤ R₀`, `Cμ ≤ R₀`, then both continuations to `s₁` are
defined and the comparison at `s'` is at most `C` times the comparison at `s₁`. -/
theorem farSame_of_near (hCont : QD.Continuation.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 < C ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 →
      ∀ μ : ℝ, μ ≤ R₀ → C * μ ≤ R₀ →
      ∀ c₀ t s₁ s' : ℝ, 0 ≤ c₀ → c₀ ≤ s₁ → 0 ≤ t → t ≤ s₁ → s₁ ≤ s' → s' ≤ 1 →
      ∀ X X' : Matrix Λ Λ ℂ,
        distSame (1 - c₀) z.im X (walkKernel (walkMatrix c Λ) c₀ (scStieltjes z) (scStieltjes z)) ≤ μ →
        distSame (1 - t) z.im X' (walkKernel (walkMatrix c Λ) t (scStieltjes z) (scStieltjes z)) ≤ μ →
        IsUnit (1 - ((s₁ - c₀ : ℝ) : ℂ) • (X * cplx (walkMatrix c Λ))) ∧
        IsUnit (1 - ((s₁ - t : ℝ) : ℂ) • (X' * cplx (walkMatrix c Λ))) ∧
        distSame (1 - s') z.im (continuation (walkMatrix c Λ) (s' - c₀) X) (continuation (walkMatrix c Λ) (s' - t) X') ≤
          C * distSame (1 - s₁) z.im (continuation (walkMatrix c Λ) (s₁ - c₀) X)
            (continuation (walkMatrix c Λ) (s₁ - t) X') := by
  obtain ⟨R₀, C, hR₀, hC, h⟩ := far_same hCont hc0 hc1 ha hab hb
  refine ⟨R₀, C, hR₀, hC, fun Λ hΛ c hc hdeg z hz hη hη1 μ hμR hCμ c₀ t s₁ s' hc₀ hcs ht hts hss hs'
    X X' hd hd' => ?_⟩
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  obtain ⟨-, hK⟩ := refSame_facts (Λ := Λ) hc' hdeg hη
  obtain ⟨hN, hF⟩ := h Λ hΛ c hc hdeg z.re z.im hz hη hη1
  simp only [Complex.eta] at hN hF
  have hs1 : s₁ ≤ 1 := hss.trans hs'
  have near : ∀ (u : ℝ) (Y : Matrix Λ Λ ℂ), 0 ≤ u → u ≤ s₁ →
      distSame (1 - u) z.im Y (walkKernel (walkMatrix c Λ) u (scStieltjes z) (scStieltjes z)) ≤ μ →
      IsUnit (1 - ((s₁ - u : ℝ) : ℂ) • (Y * cplx (walkMatrix c Λ))) ∧
      distSame (1 - s₁) z.im (continuation (walkMatrix c Λ) (s₁ - u) Y)
        (walkKernel (walkMatrix c Λ) s₁ (scStieltjes z) (scStieltjes z)) ≤ R₀ := by
    intro u Y hu hus hdY
    obtain ⟨hU, hL⟩ := hN u s₁ hu hus hs1 Y (hK u s₁ hu hus hs1) (hdY.trans hμR)
    exact ⟨hU, hL.trans ((mul_le_mul_of_nonneg_left hdY hC.le).trans hCμ)⟩
  obtain ⟨hU, hdc⟩ := near c₀ X hc₀ hcs hd
  obtain ⟨hU', hdc'⟩ := near t X' ht hts hd'
  exact ⟨hU, hU', hF c₀ t s₁ s' (hc₀.trans hcs) hss hs' X X' hU hU' hdc hdc'⟩

end QD.M8Distances
