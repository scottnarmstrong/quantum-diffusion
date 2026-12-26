module

public import QD.Proofs.M6Relative.CentredHorizon
public import QD.Proofs.M6Relative.RealStep5

/-!
# Lemma 10.7, Step 5 for `C°`: from the next mesh horizon down to the time reached (proof of Lemma 10.7)

"For a time reached in the interval use the next mesh point as horizon, ending the integration at the time reached. In both
expressions being compared, vary only the horizon down to that time, keeping their respective data fixed. The derivatives in the
horizon … are bounded by a fixed power of `n+M` … Lemma 6.15 with `a = η` therefore allows an error at most `M^{-2}`."

`CircData` collects what is read of the data `(H, g)` at one time `t` at `z = E + iη` (`0 ≤ η ≤ 1`): the branch, the inverse
Jacobian, the distance `(1 - t + |Δ|)‖X⁺ - K⁺_t‖ ≤ ε`, `|g| ≤ 2` and the Ward pair (from `WardPairClaim`, `ward_circ`).
`circData … t … σ` is `C°_{1-σ}` of the data at `t` continued to the horizon `σ`; at `σ = t` it is `C°_{1-t}` of the data
(`circData_self`). `circ_mesh`: a bound `β` on the relative norm (in `ℰ_{1-s', η}`) of the difference at the next mesh horizon
`s'` of `s` gives `(1 + Cn²δ)β + (1 + Cn²)·2C_d(10L + 3)^κδ` at `s` (Lemma 6.15 with `a = |Δ| = η`, the derivatives from
`circ_horizon_deriv`, the zero sums from `circ_map_zero_sums`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Relative
open QD.Lib.M8TailShared (norm_specGap_conj)

open QD.Lib.ContinuationInverses

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The semicircle value of the parameter `z` (`msc(z)`, or `msc(E + i0)` at `η = 0`). -/
noncomputable def mscOf (z : ℂ) : ℂ :=
  if 0 < z.im then scStieltjes z else mscBoundary z.re

/-- **The Ward pair of the data** `(Im g, X⁺)` at the pair `(z, z̄)`, from `WardPairClaim`. -/
lemma ward_circ (hward : QD.WardPairClaim.Stmt) {cstar : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (hΛ : IsBox Λ)
    {cd : Cond} (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hM : 0 < M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {z : ℂ} {g : Λ → ℂ}
    (hsol : SolvesShifted H (walkMatrix cd Λ) t z g) :
    WardPair (walkMatrix cd Λ) (1 - t) (specGap z (conj z)) (traceGap g fun x => conj (g x))
      (twoRes (shiftedResolvent H (walkMatrix cd Λ) t z g) (shiftedResolvent H (walkMatrix cd Λ) t z g)ᴴ) := by
  have h := ((hward cstar hcs hcs' Λ hΛ cd hcd hdeg t ht0 ht1).1 M hM H hH z (conj z) g _ hsol
    (solvesShifted_conj_real hH hsol)).1
  have eR : shiftedResolvent H (walkMatrix cd Λ) t (conj z) (fun x => conj (g x)) =
      (shiftedResolvent H (walkMatrix cd Λ) t z g)ᴴ := Lib.PairIncrement.sideRes_eq hH _ t true z g
  rw [eR] at h
  exact h

/-- What is read of the data `(H, g)` at the time `t` at `z`. -/
structure CircData (cd : Cond) (Λ : Finset (Fin 3 → ℤ)) (z : ℂ) (ε t : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g : Λ → ℂ) : Prop where
  herm : H.IsHermitian
  branch : if 0 < z.im then IsUpperSolution H (walkMatrix cd Λ) t z g else IsPositiveBranch H (walkMatrix cd Λ) t z.re g
  jac : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix cd Λ) t z g)
    (shiftedResolvent H (walkMatrix cd Λ) t z g) * cplx (walkMatrix cd Λ)))
  dist : (1 - t + ‖specGap z (conj z)‖) * matOpNorm (twoRes (shiftedResolvent H (walkMatrix cd Λ) t z g)
    (shiftedResolvent H (walkMatrix cd Λ) t z g)ᴴ - walkKernel (walkMatrix cd Λ) t (mscOf z) (conj (mscOf z))) ≤ ε
  bdd : ∀ x, ‖g x‖ ≤ 2
  ward : WardPair (walkMatrix cd Λ) (1 - t) (specGap z (conj z)) (traceGap g fun x => conj (g x))
    (twoRes (shiftedResolvent H (walkMatrix cd Λ) t z g) (shiftedResolvent H (walkMatrix cd Λ) t z g)ᴴ)

/-- `C°_{1-σ}` of the data `(H, g)` at the time `t`, continued to the horizon `σ`. -/
noncomputable def circData (cd : Cond) (Λ : Finset (Fin 3 → ℤ)) (𝒢 : Finpartition Λ) (z : ℂ) (t : ℝ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) (σ : ℝ) : Matrix Λ Λ ℂ :=
  centredCirc (walkMatrix cd Λ) (1 - σ) (specGap z (conj z)) (pairStar z)
    (continuation (walkMatrix cd Λ) (σ - t)
      (twoRes (shiftedResolvent H (walkMatrix cd Λ) t z g) (shiftedResolvent H (walkMatrix cd Λ) t z g)ᴴ))
    (transformT (cellAverage 𝒢) (1 - σ) (specGap z (conj z)) (pairStar z) (traceGap g fun x => conj (g x)))

/-- At the horizon `σ = t`, `circData` is `C°_{1-t}` of the data. -/
lemma circData_self (cd : Cond) (Λ : Finset (Fin 3 → ℤ)) (𝒢 : Finpartition Λ) (z : ℂ) (t : ℝ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) :
    circData cd Λ 𝒢 z t H g t = centredCirc (walkMatrix cd Λ) (1 - t) (specGap z (conj z)) (pairStar z)
      (twoRes (shiftedResolvent H (walkMatrix cd Λ) t z g) (shiftedResolvent H (walkMatrix cd Λ) t z g)ᴴ)
      (transformT (cellAverage 𝒢) (1 - t) (specGap z (conj z)) (pairStar z) (traceGap g fun x => conj (g x))) := by
  simp [circData, continuation]

/-- The reference kernel `K_t(m, m̄)` has norm at most `(1 - t + η)⁻¹`, and the data are within `ε(1 - t + η)⁻¹` of it. -/
lemma circ_kernel {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {z : ℂ} (hz : |z.re| < 2) (hη0 : 0 ≤ z.im) (hη1 : z.im ≤ 1)
    {t ε : ℝ} (ht : 0 ≤ t) (hpos : 0 < 1 - t + z.im) {X : Matrix Λ Λ ℂ}
    (hd : (1 - t + ‖specGap z (conj z)‖) * matOpNorm (X - walkKernel S t (mscOf z) (conj (mscOf z))) ≤ ε) :
    ‖X - walkKernel S t (mscOf z) (conj (mscOf z))‖ ≤ ε * (1 - t + z.im)⁻¹ ∧
      ‖walkKernel S t (mscOf z) (conj (mscOf z))‖ ≤ (1 - t + z.im)⁻¹ := by
  obtain ⟨-, h2, h3⟩ := msc_facts hz le_rfl hη0 hη1 (m := mscOf z) (by rw [mscOf, Complex.eta])
  have hm0 : mscOf z ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_im] at h3
    have : 0 < (4 - |z.re| ^ 2) / 64 := div_pos (by nlinarith [abs_nonneg z.re]) (by norm_num)
    exact absurd h3 (not_le.2 (Real.sqrt_pos.2 this))
  rw [norm_specGap_conj hη0] at hd
  refine ⟨?_, ?_⟩
  · rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact hd
  · refine norm_walkKernel_le hS ht hpos hη0 h2 ?_ hm0 ((map_ne_zero _).2 hm0)
    rwa [Complex.norm_conj]

/-- The derivative in the horizon of `circData` of one datum, bounded by `C_d(10L + 3)^κ`, on `[t, s'']`. -/
lemma circData_deriv {κ Cd : ℝ} (hκ : 0 < κ) (hCd : 0 < Cd) {cd : Cond} {𝒢 : Finpartition Λ} {z : ℂ} {ε t s'' L : ℝ}
    (hz : |z.re| < 2) (hη0 : 0 ≤ z.im) (hη1 : z.im ≤ 1) (hS : ‖cplx (walkMatrix cd Λ)‖ ≤ 1) (ht : 0 ≤ t)
    (hts : t ≤ s'') (hpos : 0 < z.im + (1 - s'')) (hL : (z.im + (1 - s''))⁻¹ ≤ L)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (hd : CircData cd Λ z ε t H g)
    (hder : ∀ v X K, ‖K‖ ≤ (1 - t + z.im)⁻¹ → ‖X - K‖ ≤ ε * (1 - t + z.im)⁻¹ →
      WardPair (walkMatrix cd Λ) (1 - t) (specGap z (conj z)) v X →
      ∀ σ ∈ Set.Icc t s'', ∃ D : Matrix Λ Λ ℂ,
        HasDerivWithinAt (fun u => (centredCirc (walkMatrix cd Λ) (1 - u) (specGap z (conj z)) (pairStar z)
          (continuation (walkMatrix cd Λ) (u - t) X)
          (transformT (cellAverage 𝒢) (1 - u) (specGap z (conj z)) (pairStar z) v) : Λ → Λ → ℂ))
          (D : Λ → Λ → ℂ) (Set.Icc t s'') σ ∧
        matOpNorm D ≤ Cd * (9 * (1 - t + z.im)⁻¹ + (⨆ x, ‖v x‖) + (‖specGap z (conj z)‖ + (1 - s''))⁻¹ + 1) ^ κ) :
    ∀ σ ∈ Set.Icc t s'', ∃ D : Matrix Λ Λ ℂ,
      HasDerivWithinAt (fun u => (circData cd Λ 𝒢 z t H g u : Λ → Λ → ℂ)) (D : Λ → Λ → ℂ) (Set.Icc t s'') σ ∧
        matOpNorm D ≤ Cd * (10 * L + 3) ^ κ := by
  have hpos' : 0 < 1 - t + z.im := by linarith
  obtain ⟨hX, hK⟩ := circ_kernel hS hz hη0 hη1 ht hpos' hd.dist
  intro σ hσ
  obtain ⟨D, hD, hDn⟩ := hder _ _ _ hK hX hd.ward σ hσ
  rw [norm_specGap_conj hη0] at hDn
  have h1 : (1 - t + z.im)⁻¹ ≤ L := (inv_anti₀ hpos (by linarith)).trans hL
  have h2 := norm_traceGap_conj_le zero_le_two hd.bdd
  have h3 : 0 ≤ (1 - t + z.im)⁻¹ := (inv_pos.2 hpos').le
  have h5 : 0 ≤ ⨆ x, ‖traceGap g (fun x => conj (g x)) x‖ := Real.iSup_nonneg fun _ => norm_nonneg _
  refine ⟨D, hD, hDn.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [(inv_pos.2 hpos).le]) ?_ hκ.le) hCd.le)⟩
  linarith

/-- **Step 5 for `C°`**: from the next mesh horizon of `s` down to `s`, for the data at `s` and the data at the start `s₀` of
the interval continued to the horizon. -/
theorem circ_mesh (hMesh : QD.M2Mesh.Stmt) (hDer : QD.M2Derivatives.Stmt) (hCanc : QD.M2Cancellation.Stmt)
    {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) :
    ∃ κ Cd Cm : ℝ, 0 < κ ∧ 0 < Cd ∧ 0 < Cm ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) → ∀ M : ℕ, 1 ≤ M →
    ∀ (𝒢 : Finpartition Λ) (z : ℂ), z.re ∈ Set.Icc a b' → 0 ≤ z.im → z.im ≤ 1 →
    ∀ δ s₀ s₁ L ε : ℝ, 0 < δ → 0 ≤ s₀ → s₀ < s₁ → s₁ ≤ 1 → (z.im = 0 → s₁ < 1) → (z.im + (1 - s₁))⁻¹ ≤ L →
      (s₁ - s₀) * (1 - s₀ + z.im)⁻¹ ≤ 3 / 4 → 0 ≤ ε → ε ≤ 1 / 256 →
    ∀ 𝒩 : Finset ℝ, IsHorizonMesh δ s₀ s₁ 𝒩 → ∀ s : ℝ, s₀ ≤ s → s ≤ s₁ →
    ∀ (H₁ H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₁ g₀ : Λ → ℂ),
      CircData cd Λ z ε s H₁ g₁ → CircData cd Λ z ε s₀ H₀ g₀ →
    ∀ β : ℝ, 0 ≤ β →
      relNorm (energyForm (walkMatrix cd Λ) (1 - nextHorizon 𝒩 s) ‖specGap z (conj z)‖)
          (circData cd Λ 𝒢 z s H₁ g₁ (nextHorizon 𝒩 s) - circData cd Λ 𝒢 z s₀ H₀ g₀ (nextHorizon 𝒩 s)) ≤
        ENNReal.ofReal β →
      relNorm (energyForm (walkMatrix cd Λ) (1 - s) ‖specGap z (conj z)‖)
          (circData cd Λ 𝒢 z s H₁ g₁ s - circData cd Λ 𝒢 z s₀ H₀ g₀ s) ≤
        ENNReal.ofReal ((1 + Cm * n ^ 2 * δ) * β + (1 + Cm * n ^ 2) * (2 * (Cd * (10 * L + 3) ^ κ)) * δ) := by
  obtain ⟨κ, Cd, hκ, hCd, hD⟩ := circ_horizon_deriv hDer ha hab hb' hcs hcs'
  obtain ⟨Cm, hCm, hm⟩ := relNorm_sub_le_of_mesh hMesh hcs hcs'
  refine ⟨κ, Cd, Cm, hκ, hCd, hCm, fun n Λ hΛ cd hcd hdeg M hM 𝒢 z hz hη0 hη1 δ s₀ s₁ L ε hδ hs₀ hs01 hs₁ hs₁η hL
    hlen hε0 hε 𝒩 h𝒩 s hs0 hs1 H₁ H₀ g₁ g₀ hd₁ hd₀ β hβ hnext => ?_⟩
  set S := walkMatrix cd Λ with hSdef
  have hcnn : ∀ x j, 0 ≤ cd x j := fun x j => hcs.le.trans (hcd x j)
  have hSn : ‖cplx S‖ ≤ 1 :=
    Lib.Walk.norm_cplx_le_one_of_symm_stochastic S Lib.Walk.walkMatrix_symm (Lib.Walk.walkMatrix_nonneg hcnn hdeg)
      Lib.Walk.walkMatrix_row_sum
  have hzA : |z.re| < 2 := abs_lt.2 ⟨ha.trans_le hz.1, hz.2.trans_lt hb'⟩
  have hΔ := norm_specGap_conj hη0
  -- the positivity of `η + 1 - σ` up to the end of the interval
  have hpos₁ : 0 < z.im + (1 - s₁) := by
    rcases hη0.lt_or_eq with h | h
    · linarith
    · linarith [hs₁η h.symm]
  obtain ⟨hn1, hn2, hn3⟩ := nextHorizon_mem h𝒩 hs1
  set s' := nextHorizon 𝒩 s with hs'
  have hpos' : 0 < z.im + (1 - s') := by linarith
  have hs0' : 0 ≤ s := hs₀.trans hs0
  have hL' : (z.im + (1 - s'))⁻¹ ≤ L := (inv_anti₀ hpos₁ (by linarith)).trans hL
  have hlen₁ : (s₁ - s) * (1 - s + z.im)⁻¹ ≤ 3 / 4 := ratio_antitone hs0 (by linarith) hlen
  have hlen' : (s' - s) * (1 - s + z.im)⁻¹ ≤ 3 / 4 :=
    (mul_le_mul_of_nonneg_right (by linarith) (inv_pos.2 (by linarith)).le).trans hlen₁
  -- the derivative bounds of Lemma 6.16
  have hder : ∀ t s'' : ℝ, 0 ≤ t → t ≤ s'' → s'' ≤ s₁ → (s'' - t) * (1 - t + z.im)⁻¹ ≤ 3 / 4 →
      ∀ v X K, ‖K‖ ≤ (1 - t + z.im)⁻¹ → ‖X - K‖ ≤ ε * (1 - t + z.im)⁻¹ → WardPair S (1 - t) (specGap z (conj z)) v X →
      ∀ σ ∈ Set.Icc t s'', ∃ D : Matrix Λ Λ ℂ,
        HasDerivWithinAt (fun u => (centredCirc S (1 - u) (specGap z (conj z)) (pairStar z) (continuation S (u - t) X)
          (transformT (cellAverage 𝒢) (1 - u) (specGap z (conj z)) (pairStar z) v) : Λ → Λ → ℂ))
          (D : Λ → Λ → ℂ) (Set.Icc t s'') σ ∧
        matOpNorm D ≤ Cd * (9 * (1 - t + z.im)⁻¹ + (⨆ x, ‖v x‖) + (‖specGap z (conj z)‖ + (1 - s''))⁻¹ + 1) ^ κ :=
    fun t s'' ht hts hs'' hδH v X K hK hX hW => hD n Λ hΛ cd hcd hdeg z hz hη0 hη1 𝒢 t s'' ε _ v X K ht hts
      (hs''.trans hs₁) (by rw [hΔ]; linarith) (inv_pos.2 (by linarith)).le hδH hK hX (hε.trans (by norm_num)) hW
  have hd1 := circData_deriv (𝒢 := 𝒢) hκ hCd hzA hη0 hη1 hSn hs0' hn1 hpos' hL' hd₁
    (hder s s' hs0' hn1 hn2 hlen')
  have hd0 := circData_deriv (𝒢 := 𝒢) hκ hCd hzA hη0 hη1 hSn hs₀ hs01.le hpos₁ hL hd₀
    (hder s₀ s₁ hs₀ hs01.le le_rfl hlen)
  have hsub : Set.Icc s s' ⊆ Set.Icc s₀ s₁ := Set.Icc_subset_Icc hs0 hn2
  -- the zero sums of `C°` itself
  have hz0 : ∀ (t : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ), CircData cd Λ z ε t H g → 0 ≤ t →
      ∀ σ, t ≤ σ → σ ≤ s₁ → (σ - t) * (1 - t + z.im)⁻¹ ≤ 3 / 4 → HasZeroSums (circData cd Λ 𝒢 z t H g σ) :=
    fun t H g hd ht σ hσ hσ1 hδ => circ_map_zero_sums hCanc hcs hcs' ha hab hb' hΛ hcd hdeg hM 𝒢 hz hη0 hη1 ht hσ
      (hσ1.trans hs₁) (fun h => lt_of_le_of_lt hσ1 (hs₁η h)) hδ hd.herm hd.branch hd.jac hε0 hε hd.dist
  have hzero : ∀ σ ∈ Set.Icc s s', HasZeroSums (circData cd Λ 𝒢 z s H₁ g₁ σ - circData cd Λ 𝒢 z s₀ H₀ g₀ σ) := by
    intro σ hσ
    have hσ1 : σ ≤ s₁ := hσ.2.trans hn2
    have h1 := hz0 s H₁ g₁ hd₁ hs0' σ hσ.1 hσ1
      ((mul_le_mul_of_nonneg_right (by linarith [hσ.2]) (inv_pos.2 (by linarith)).le).trans hlen₁)
    have h0 := hz0 s₀ H₀ g₀ hd₀ hs₀ σ (hs0.trans hσ.1) hσ1
      ((mul_le_mul_of_nonneg_right (by linarith [hσ.2]) (inv_pos.2 (by linarith)).le).trans hlen)
    exact ⟨by rw [Matrix.sub_mulVec, h1.1, h0.1, sub_zero], by rw [Matrix.vecMul_sub, h1.2, h0.2, sub_zero]⟩
  have hK0 : 0 ≤ Cd * (10 * L + 3) ^ κ := by
    have : 0 ≤ L := (inv_pos.2 hpos₁).le.trans hL
    positivity
  obtain ⟨-, hrel⟩ := hm n Λ hΛ cd hcd hdeg ‖specGap z (conj z)‖ δ s₀ s₁ (norm_nonneg _) hδ hs₀ hs01 hs₁
    (by rw [hΔ]; linarith) 𝒩 h𝒩 s hs0 hs1
    (circData cd Λ 𝒢 z s H₁ g₁) (circData cd Λ 𝒢 z s₀ H₀ g₀) β (Cd * (10 * L + 3) ^ κ) hβ hK0
    (by
      intro F hF σ hσ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl
      · exact hd1 σ hσ
      · obtain ⟨D, hDd, hDn⟩ := hd0 σ (hsub hσ)
        exact ⟨D, hDd.mono hsub, hDn⟩)
    hzero hnext
  exact hrel

end QD.M6Relative
