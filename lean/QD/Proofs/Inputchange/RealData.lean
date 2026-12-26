module

public import QD.Proofs.Inputchange.RealSum
public import QD.Proofs.Inputchange.OppBound

/-!
# Proposition 12.3: the change of the real data `‖[𝒞]‖_τ + ‖[T]‖ + ‖[𝓕]‖`

`real_data`: along the chain of solutions at one parameter (`chain`), every intermediate `𝒞` has zero sums (a hypothesis
`hz` on every old solution with the transfer inverses; it is (5.34), §5.6), the transfer
inverses persist (`chain_tsmall`), the steps are localized (`step_real`), and `tele_sum` bounds the relative norm. The
transform changes by `‖[v]‖_∞/c` (`norm_transformT_sub_le`), the transfer by `τ·2·‖[X]‖·2` (`transfer_sub`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The change of the real data.** -/
theorem real_data (hB : QD.M2Boxes.Stmt) (hA : QD.M2AnchorFactsClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc : cstar ≤ 1 / 12) :
    ∃ Cb : ℝ, 0 < Cb ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ 𝒢 : Finpartition Λ,
      ∀ {M : ℕ}, 0 < M → ∀ {J : ℝ}, 8000 ≤ J → (Fintype.card Λ : ℝ) ≤ Real.exp (3 * J) → J ≤ n →
      Real.exp (2 * ((J ^ 9)⁻¹ / 2) * M3.gridDiameter 𝒢) ≤ 2 → Real.exp ((J ^ 9)⁻¹ / 2) ≤ 2 →
      ∀ {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}, V.IsHermitian → IsRangeOne V → 27 * ‖V‖ * J ^ 100 ≤ 1 →
      ∀ {z : ℂ} {vs : ℂ} {Cc c₁ : ℝ}, 1 ≤ Cc → ‖(tauOf J : ℂ) / (0 + tauOf J * vs)‖ ≤ Cc → ‖vs‖ ≤ 1 → 0 < c₁ →
      c₁ ≤ vs.re →
      ∀ {g g' : Λ → ℂ}, Strict H (walkMatrix c Λ) J z g → Moved H V (walkMatrix c Λ) J z g g' →
      (‖(tauOf J : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)
          (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)ᴴ * (1 - cplx (walkMatrix c Λ)))‖ ≤ 1 / 4 ∧
        ‖(tauOf J : ℂ) • ((1 - cplx (walkMatrix c Λ)) * twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)
          (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)ᴴ)‖ ≤ 1 / 4) →
      (∀ (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₁ : Λ → ℂ), Old H' (walkMatrix c Λ) J z g₁ →
        TSmall (walkMatrix c Λ) (tauOf J) (twoRes (shiftedResolvent H' (walkMatrix c Λ) (timeOf J) z g₁)
          (shiftedResolvent H' (walkMatrix c Λ) (timeOf J) z g₁)ᴴ) →
        HasZeroSums (comparisonC (transformT (cellAverage 𝒢) (tauOf J) 0 vs (traceGap g₁ fun y => conj (g₁ y)))
          (transfer (walkMatrix c Λ) (tauOf J) (twoRes (shiftedResolvent H' (walkMatrix c Λ) (timeOf J) z g₁)
            (shiftedResolvent H' (walkMatrix c Λ) (timeOf J) z g₁)ᴴ)))) →
      M7.realDataDiff (walkMatrix c Λ) (cellAverage 𝒢) (tauOf J) vs (traceGap g' fun x => conj (g' x))
          (twoRes (shiftedResolvent (H + V) (walkMatrix c Λ) (timeOf J) z g')
            (shiftedResolvent (H + V) (walkMatrix c Λ) (timeOf J) z g')ᴴ)
          (traceGap g fun x => conj (g x))
          (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)ᴴ) ≤
        ENNReal.ofReal ((Cb * 10 ^ 7 * 21000 * Cc ^ 2 + c₁⁻¹ + 16) * J ^ 215 * ‖V‖) := by
  obtain ⟨Cb, hCb, htel⟩ := tele_sum hB hA hc0 hc
  refine ⟨Cb, hCb, fun n Λ hΛ c hcs hdeg 𝒢 M hM J hJ hcard hnJ hgrid hκ2 H V hVh hVr hV z vs Cc c₁ hCc hcC hvs hc₁
    hre g g' st mv h₀ hz => ?_⟩
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  set S := walkMatrix c Λ with hSdef
  have hS : WalkFacts S := walkFacts_walkMatrix (fun x j => hc0.le.trans (hcs x j)) hdeg
  set τ := tauOf J with hτdef
  have hτ0 : 0 < τ := tauOf_pos hJ0
  have hτJ : τ ≤ (J ^ 2)⁻¹ := (tauOf_eq hJ0).le
  have hτ1 : τ ≤ 1 := hτJ.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hJ1))
  have hne : Nonempty Λ := by
    have h := QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ
    exact Fintype.card_pos_iff.1 (by rw [h]; exact pow_pos hn1 3)
  have hN := bondList_length_ne_zero (Λ := Λ)
  obtain ⟨gs, h0, hN', hgs⟩ := chain hM hS (by linarith) hcard hVh hVr hV st mv hN
  have ts : ∀ k ≤ (bondList Λ).length, TSmall S τ (twoRes (shiftedResolvent (H + partSum V k) S (timeOf J) z (gs k))
      (shiftedResolvent (H + partSum V k) S (timeOf J) z (gs k))ᴴ) := fun k hk =>
    chain_tsmall hM hS (by linarith) hV st.old (hgs k hk) (hgs k hk) hτ0.le hτ1 h₀
  have hzk : ∀ k ≤ (bondList Λ).length, HasZeroSums (realAt S (cellAverage 𝒢) τ vs J H V z z gs gs k) := fun k hk => by
    rw [realAt_eq]
    exact hz _ _ (hgs k hk).1 (ts k hk)
  have hstep : ∀ k (hk : k < (bondList Λ).length), SLoc ((J ^ 9)⁻¹ / 2) ((bondList Λ)[k]).1
      (21000 * Cc ^ 2 * J ^ 63 * ‖V‖)
      (realAt S (cellAverage 𝒢) τ vs J H V z z gs gs (k + 1) - realAt S (cellAverage 𝒢) τ vs J H V z z gs gs k) := by
    intro k hk
    obtain ⟨d, l⟩ := chain_step hM hS hJ hcard hVr hV hgs hk
    rw [realAt_eq, realAt_eq]
    exact step_real hM hS (by linarith) (hgs k hk.le).1 (hgs k hk.le).1 (hgs (k + 1) hk).1 (hgs (k + 1) hk).1
      (norm_nonneg V) d d l l 𝒢 hgrid hκ2 hτ0.le hτJ hCc hcC hvs (ts k hk.le) (ts (k + 1) hk)
  have hC := htel n Λ hΛ c hcs hdeg hJ hcard hnJ hτ0 (tauOf_rpow hJ0) (le_refl 0)
    (realAt S (cellAverage 𝒢) τ vs J H V z z gs gs) (by positivity) hzk hstep
  rw [realAt_eq, realAt_eq, hN', h0, partSum_length hVr, partSum_zero, add_zero] at hC
  -- the transform and the transfer
  have hT := norm_transformT_sub_le 𝒢 hτ0 hc₁ hre (traceGap g' fun x => conj (g' x)) (traceGap g fun x => conj (g x))
  have hw : ‖(traceGap g' fun x => conj (g' x)) - traceGap g fun x => conj (g x)‖ ≤ J ^ 42 * ‖V‖ :=
    norm_traceGap_sub_le mv.near mv.near
  have hX := Moved.twoRes_adj_sub_le hM hS hJ1 st.old mv mv
  have tF : matOpNorm (transfer S τ (twoRes (shiftedResolvent (H + V) S (timeOf J) z g')
      (shiftedResolvent (H + V) S (timeOf J) z g')ᴴ) - transfer S τ (twoRes (shiftedResolvent H S (timeOf J) z g)
      (shiftedResolvent H S (timeOf J) z g)ᴴ)) ≤ 16 * J ^ 53 * ‖V‖ := by
    have t := ts 0 (Nat.zero_le _)
    have t' := ts _ le_rfl
    rw [h0, partSum_zero, add_zero] at t
    rw [hN', partSum_length hVr] at t'
    obtain ⟨⟨a1, -⟩, b1, b2⟩ := t.facts
    obtain ⟨⟨a1', a2'⟩, -, -⟩ := t'.facts
    have hmo : ∀ A : Matrix Λ Λ ℂ, matOpNorm A = ‖A‖ := fun _ => rfl
    rw [hmo]
    rw [transfer_sub S τ a1 a1' b1, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
    have e : ∀ P Q R : Matrix Λ Λ ℂ, ‖P * Q * R‖ ≤ ‖P‖ * ‖Q‖ * ‖R‖ := fun P Q R =>
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left (e _ _ _) hτ0.le).trans ?_
    have hV0 : 0 ≤ ‖V‖ := norm_nonneg V
    have k1 := mul_le_mul a2' hX (norm_nonneg _) (by norm_num)
    have k2 := mul_le_mul k1 b2 (norm_nonneg _) (by positivity)
    have k3 : τ * (2 * (4 * J ^ 53 * ‖V‖) * 2) ≤ 1 * (2 * (4 * J ^ 53 * ‖V‖) * 2) :=
      mul_le_mul_of_nonneg_right hτ1 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left k2 hτ0.le]
  rw [M7.realDataDiff]
  have hV0 : 0 ≤ ‖V‖ := norm_nonneg V
  have hP0 : 0 ≤ Cb * (10 ^ 7 * J ^ 152) * (21000 * Cc ^ 2 * J ^ 63 * ‖V‖) := by positivity
  refine (add_le_add (add_le_add hC (ENNReal.ofReal_le_ofReal hT)) (ENNReal.ofReal_le_ofReal tF)).trans ?_
  rw [← ENNReal.ofReal_add hP0 (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have j42 : J ^ 42 * ‖V‖ ≤ J ^ 215 * ‖V‖ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hJ1 (by norm_num)) hV0
  have j53 : J ^ 53 * ‖V‖ ≤ J ^ 215 * ‖V‖ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hJ1 (by norm_num)) hV0
  have hTw : ‖(traceGap g' fun x => conj (g' x)) - traceGap g fun x => conj (g x)‖ / c₁ ≤ c₁⁻¹ * (J ^ 215 * ‖V‖) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hw.trans j42) (inv_nonneg.2 hc₁.le)
  have e : (Cb * 10 ^ 7 * 21000 * Cc ^ 2 + c₁⁻¹ + 16) * J ^ 215 * ‖V‖ =
      Cb * (10 ^ 7 * J ^ 152) * (21000 * Cc ^ 2 * J ^ 63 * ‖V‖) + c₁⁻¹ * (J ^ 215 * ‖V‖) + 16 * (J ^ 215 * ‖V‖) := by
    ring
  rw [e]
  linarith

end QD.Inputchange
