module

public import QD.Statements.M1.WardPairClaim
public import QD.Lib.BranchRegularity.Margin
public import QD.Lib.SolvesConj
public import QD.Proofs.M6Relative.RealMesh
public import QD.Proofs.M6Relative.RealZero
public import QD.Proofs.M6Relative.CentredMesh
public import QD.Proofs.M6Relative.CentredZero

/-!
# Lemma 10.7 at `η = 0`, Step 5: from the next mesh horizon down to the time reached (proof of Lemma 10.7)

"For a time reached in the interval use the next mesh point as horizon, ending the integration at the time reached. In both
expressions being compared, vary only the horizon down to that time, keeping their respective data fixed. The derivatives in the
horizon … are bounded by a fixed power of `n+M` … Lemma 6.15 with `a = η` therefore allows an error at most `M^{-2}`."

`RealData` collects what is read of the data `(H, g)` at one time `t` on a doubling interval at `E + i0`: the positive branch,
the inverse Jacobian, the distance `(1 - t)‖X⁺ - K⁺_t‖ ≤ ε`, `|g| ≤ 2` and the Ward pair (from `WardPairClaim`, `ward_real`).
`compData … t … σ` is `𝒞_{1-σ}` of the data at `t` continued to the horizon `σ`. `real_mesh`: a bound `β` on the relative norm
of the difference at the next mesh horizon `s'` of `s` gives `(1 + Cn²δ)β + (1 + Cn²)·2C_d(10L + 4)^κδ` at `s`
(Lemma 6.15 with `a = 0`, the derivatives from `comparison_horizon_deriv`, the zero sums from `comparison_map_zero_sums`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.ContinuationInverses

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The reference kernel at a real parameter is `K_t(1, 1)`, of norm at most `(1 - t)⁻¹`. -/
lemma real_kernel {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {E t ε : ℝ} (hE : E ^ 2 ≤ 4) (ht : 0 ≤ t) (ht1 : t < 1)
    {X : Matrix Λ Λ ℂ} (hd : (1 - t) * ‖X - walkKernel S t (mscBoundary E) (conj (mscBoundary E))‖ ≤ ε) :
    ‖X - walkKernel S t 1 1‖ ≤ ε * (1 - t)⁻¹ ∧ ‖walkKernel S t 1 1‖ ≤ (1 - t)⁻¹ := by
  have e := walkKernel_conj_pair (S := S) (s := t) (Lib.BranchRegularity.norm_mscBoundary hE)
  rw [e] at hd
  have hpos : 0 < 1 - t := by linarith
  refine ⟨?_, ?_⟩
  · rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact hd
  · have h := norm_walkKernel_le hS ht (by linarith : 0 < 1 - t + 0) le_rfl (m₁ := 1) (m₂ := 1) (by simp) (by simp)
      one_ne_zero one_ne_zero
    simpa using h

/-- The next mesh horizon of a time of the interval lies between the time and the end of the interval. -/
lemma nextHorizon_mem {δ sIn sFin : ℝ} {𝒩 : Finset ℝ} (h : IsHorizonMesh δ sIn sFin 𝒩) {s : ℝ} (hs : s ≤ sFin) :
    s ≤ nextHorizon 𝒩 s ∧ nextHorizon 𝒩 s ≤ sFin ∧ sIn ≤ nextHorizon 𝒩 s := by
  have hne : ({t | t ∈ 𝒩 ∧ s ≤ t} : Set ℝ).Nonempty := ⟨sFin, h.2.1, hs⟩
  have hfin : ({t | t ∈ 𝒩 ∧ s ≤ t} : Set ℝ).Finite := 𝒩.finite_toSet.subset fun t ht => ht.1
  have hmem := hne.csInf_mem hfin
  exact ⟨hmem.2, csInf_le ⟨s, fun t ht => ht.2⟩ ⟨h.2.1, hs⟩, (h.1 _ hmem.1).1⟩

/-- The lower solution at a real parameter: the conjugate trace field solves the shifted equation at `z̄` (from
`QD.Lib.SolvesConj.shiftedArg_conjTranspose`). -/
lemma solvesShifted_conj_real {S : Matrix Λ Λ ℝ} {t : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian)
    {z : ℂ} {g : Λ → ℂ} (hsol : SolvesShifted H S t z g) : SolvesShifted H S t (conj z) (fun x => conj (g x)) := by
  have eA := Lib.SolvesConj.shiftedArg_conjTranspose S t H hH z g
  have eR : shiftedResolvent H S t (conj z) (fun x => conj (g x)) = (shiftedResolvent H S t z g)ᴴ := by
    rw [shiftedResolvent, shiftedResolvent, ← eA, Matrix.conjTranspose_nonsing_inv]
  refine ⟨?_, fun x => ?_⟩
  · rw [← eA]
    exact hsol.1.star
  · rw [eR]
    have h := congrFun (Lib.siteTraces_conjTranspose (shiftedResolvent H S t z g)) x
    change siteTrace _ x = star (siteTrace _ x) at h
    rw [h, ← hsol.2 x]
    rfl

/-- **The Ward pair of the data** `(Im g, X⁺)` at a real parameter, from `WardPairClaim`. -/
lemma ward_real (hward : QD.WardPairClaim.Stmt) {cstar : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (hΛ : IsBox Λ)
    {cd : Cond} (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hM : 0 < M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {E : ℝ} {g : Λ → ℂ}
    (hsol : SolvesShifted H (walkMatrix cd Λ) t ⟨E, 0⟩ g) :
    WardPair (walkMatrix cd Λ) (1 - t) 0 (traceGap g fun x => conj (g x))
      (twoRes (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g) (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g)ᴴ) := by
  have h := ((hward cstar hcs hcs' Λ hΛ cd hcd hdeg t ht0 ht1).1 M hM H hH ⟨E, 0⟩ (conj ⟨E, 0⟩) g _ hsol
    (solvesShifted_conj_real hH hsol)).1
  have eR : shiftedResolvent H (walkMatrix cd Λ) t (conj ⟨E, 0⟩) (fun x => conj (g x)) =
      (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g)ᴴ := Lib.PairIncrement.sideRes_eq hH _ t true ⟨E, 0⟩ g
  rw [eR, QD.Lib.SpecGapConj.specGap_conj, Complex.ofReal_zero] at h
  exact h

/-- What is read of the data `(H, g)` at the time `t` at `E + i0`. -/
structure RealData (cd : Cond) (Λ : Finset (Fin 3 → ℤ)) (E ε t : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g : Λ → ℂ) : Prop where
  herm : H.IsHermitian
  branch : IsPositiveBranch H (walkMatrix cd Λ) t E g
  jac : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g)
    (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g) * cplx (walkMatrix cd Λ)))
  dist : (1 - t) * ‖twoRes (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g)
    (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g)ᴴ -
      walkKernel (walkMatrix cd Λ) t (mscBoundary E) (conj (mscBoundary E))‖ ≤ ε
  bdd : ∀ x, ‖g x‖ ≤ 2
  ward : WardPair (walkMatrix cd Λ) (1 - t) 0 (traceGap g fun x => conj (g x))
    (twoRes (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g) (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g)ᴴ)

/-- `𝒞_{1-σ}` of the data `(H, g)` at the time `t`, continued to the horizon `σ`. -/
noncomputable def compData (cd : Cond) (Λ : Finset (Fin 3 → ℤ)) (𝒢 : Finpartition Λ) (E t : ℝ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) (σ : ℝ) : Matrix Λ Λ ℂ :=
  comparisonC (transformT (cellAverage 𝒢) (1 - σ) 0 (pairStar ⟨E, 0⟩) (traceGap g fun x => conj (g x)))
    (transfer (walkMatrix cd Λ) (1 - σ) (continuation (walkMatrix cd Λ) (σ - t)
      (twoRes (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g) (shiftedResolvent H (walkMatrix cd Λ) t ⟨E, 0⟩ g)ᴴ)))

lemma norm_traceGap_conj_le {g : Λ → ℂ} {c : ℝ} (hc : 0 ≤ c) (hg : ∀ x, ‖g x‖ ≤ c) :
    (⨆ x, ‖traceGap g (fun x => conj (g x)) x‖) ≤ c := by
  refine Real.iSup_le (fun x => ?_) hc
  rw [traceGap, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two, div_le_iff₀ two_pos]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_conj]
  linarith [hg x]

/-- The derivative in the horizon of `compData` of one datum, bounded by `C_d(10L + 4)^κ`, on `[t, s'']`. -/
lemma compData_deriv {κ Cd : ℝ} (hκ : 0 < κ) (hCd : 0 < Cd) {cd : Cond} {𝒢 : Finpartition Λ} {E ε t s'' L : ℝ}
    (hE : E ^ 2 ≤ 4) (hS : ‖cplx (walkMatrix cd Λ)‖ ≤ 1) (ht : 0 ≤ t) (hts : t ≤ s'') (hs1 : s'' < 1)
    (hL : (1 - s'')⁻¹ ≤ L)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (hd : RealData cd Λ E ε t H g)
    (hder : ∀ v X, ‖X - walkKernel (walkMatrix cd Λ) t 1 1‖ ≤ ε * (1 - t)⁻¹ →
      ‖walkKernel (walkMatrix cd Λ) t 1 1‖ ≤ (1 - t)⁻¹ → WardPair (walkMatrix cd Λ) (1 - t) 0 v X →
      ∀ σ ∈ Set.Icc t s'', ∃ D : Matrix Λ Λ ℂ,
        HasDerivWithinAt (fun u => (comparisonC (transformT (cellAverage 𝒢) (1 - u) 0 (pairStar ⟨E, 0⟩) v)
          (transfer (walkMatrix cd Λ) (1 - u) (continuation (walkMatrix cd Λ) (u - t) X)) : Λ → Λ → ℂ))
          (D : Λ → Λ → ℂ) (Set.Icc t s'') σ ∧
        matOpNorm D ≤ Cd * (9 * (1 - t)⁻¹ + (⨆ x, ‖v x‖) + (1 - s'')⁻¹ + 2) ^ κ) :
    ∀ σ ∈ Set.Icc t s'', ∃ D : Matrix Λ Λ ℂ,
      HasDerivWithinAt (fun u => (compData cd Λ 𝒢 E t H g u : Λ → Λ → ℂ)) (D : Λ → Λ → ℂ) (Set.Icc t s'') σ ∧
        matOpNorm D ≤ Cd * (10 * L + 4) ^ κ := by
  obtain ⟨hX, hK⟩ := real_kernel hS hE ht (lt_of_le_of_lt hts hs1) hd.dist
  intro σ hσ
  obtain ⟨D, hD, hDn⟩ := hder _ _ hX hK hd.ward σ hσ
  have h1 : (1 - t)⁻¹ ≤ L := (inv_anti₀ (by linarith) (by linarith)).trans hL
  have h2 := norm_traceGap_conj_le zero_le_two hd.bdd
  have h3 : 0 ≤ (1 - t)⁻¹ := (inv_pos.2 (by linarith)).le
  have h4 : 0 ≤ (1 - s'')⁻¹ := (inv_pos.2 (by linarith)).le
  have h5 : 0 ≤ ⨆ x, ‖traceGap g (fun x => conj (g x)) x‖ := Real.iSup_nonneg fun _ => norm_nonneg _
  refine ⟨D, hD, hDn.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) ?_ hκ.le) hCd.le)⟩
  linarith

/-- **Step 5 at `η = 0`**: from the next mesh horizon of `s` down to `s`, for the data at `s` and the data at the start `s₀`
of the interval continued to the horizon. -/
theorem real_mesh (hMesh : QD.M2Mesh.Stmt) (hDer : QD.M2Derivatives.Stmt) (hCanc : QD.M2Cancellation.Stmt)
    {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) :
    ∃ κ Cd Cm : ℝ, 0 < κ ∧ 0 < Cd ∧ 0 < Cm ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) → ∀ M : ℕ, 1 ≤ M →
    ∀ (𝒢 : Finpartition Λ) (E : ℝ), E ∈ Set.Icc a b' →
    ∀ δ s₀ s₁ L ε : ℝ, 0 < δ → 0 ≤ s₀ → s₀ < s₁ → s₁ < 1 → (1 - s₁)⁻¹ ≤ L → (s₁ - s₀) * (1 - s₀)⁻¹ ≤ 3 / 4 →
      0 ≤ ε → ε ≤ 1 / 256 →
    ∀ 𝒩 : Finset ℝ, IsHorizonMesh δ s₀ s₁ 𝒩 → ∀ s : ℝ, s₀ ≤ s → s ≤ s₁ →
    ∀ (H₁ H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₁ g₀ : Λ → ℂ),
      RealData cd Λ E ε s H₁ g₁ → RealData cd Λ E ε s₀ H₀ g₀ →
    ∀ β : ℝ, 0 ≤ β →
      relNorm (energyForm (walkMatrix cd Λ) (1 - nextHorizon 𝒩 s) 0)
          (compData cd Λ 𝒢 E s H₁ g₁ (nextHorizon 𝒩 s) - compData cd Λ 𝒢 E s₀ H₀ g₀ (nextHorizon 𝒩 s)) ≤
        ENNReal.ofReal β →
      relNorm (energyForm (walkMatrix cd Λ) (1 - s) 0) (compData cd Λ 𝒢 E s H₁ g₁ s - compData cd Λ 𝒢 E s₀ H₀ g₀ s) ≤
        ENNReal.ofReal ((1 + Cm * n ^ 2 * δ) * β + (1 + Cm * n ^ 2) * (2 * (Cd * (10 * L + 4) ^ κ)) * δ) := by
  obtain ⟨κ, Cd, hκ, hCd, hD⟩ := comparison_horizon_deriv hDer ha hab hb' hcs hcs'
  obtain ⟨Cm, hCm, hm⟩ := relNorm_sub_le_of_mesh hMesh hcs hcs'
  refine ⟨κ, Cd, Cm, hκ, hCd, hCm, fun n Λ hΛ cd hcd hdeg M hM 𝒢 E hE δ s₀ s₁ L ε hδ hs₀ hs01 hs₁ hL hlen hε0 hε
    𝒩 h𝒩 s hs0 hs1 H₁ H₀ g₁ g₀ hd₁ hd₀ β hβ hnext => ?_⟩
  set S := walkMatrix cd Λ with hSdef
  have hcnn : ∀ x j, 0 ≤ cd x j := fun x j => hcs.le.trans (hcd x j)
  have hSn : ‖cplx S‖ ≤ 1 :=
    Lib.Walk.norm_cplx_le_one_of_symm_stochastic S Lib.Walk.walkMatrix_symm (Lib.Walk.walkMatrix_nonneg hcnn hdeg)
      Lib.Walk.walkMatrix_row_sum
  have hE2 : E ^ 2 ≤ 4 := by nlinarith [hE.1, hE.2]
  obtain ⟨hn1, hn2, hn3⟩ := nextHorizon_mem h𝒩 hs1
  set s' := nextHorizon 𝒩 s with hs'
  have hs'1 : s' < 1 := lt_of_le_of_lt hn2 hs₁
  have hs0' : 0 ≤ s := hs₀.trans hs0
  have hL' : (1 - s')⁻¹ ≤ L := (inv_anti₀ (by linarith) (by linarith)).trans hL
  have hlen₁ : (s₁ - s) * (1 - s)⁻¹ ≤ 3 / 4 := by
    have h := ratio_antitone (η := 0) hs0 (by linarith) (by simpa using hlen)
    simpa using h
  have hlen' : (s' - s) * (1 - s)⁻¹ ≤ 3 / 4 :=
    (mul_le_mul_of_nonneg_right (by linarith) (inv_pos.2 (by linarith)).le).trans hlen₁
  -- the derivative bounds of Lemma 6.16
  have hder : ∀ (t s'' : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ), 0 ≤ t → t ≤ s'' → s'' < 1 →
      (s'' - t) * (1 - t)⁻¹ ≤ 3 / 4 → ∀ v X, ‖X - walkKernel S t 1 1‖ ≤ ε * (1 - t)⁻¹ →
      ‖walkKernel S t 1 1‖ ≤ (1 - t)⁻¹ → WardPair S (1 - t) 0 v X →
      ∀ σ ∈ Set.Icc t s'', ∃ D : Matrix Λ Λ ℂ,
        HasDerivWithinAt (fun u => (comparisonC (transformT (cellAverage 𝒢) (1 - u) 0 (pairStar ⟨E, 0⟩) v)
          (transfer S (1 - u) (continuation S (u - t) X)) : Λ → Λ → ℂ)) (D : Λ → Λ → ℂ) (Set.Icc t s'') σ ∧
        matOpNorm D ≤ Cd * (9 * (1 - t)⁻¹ + (⨆ x, ‖v x‖) + (1 - s'')⁻¹ + 2) ^ κ := by
    intro t s'' H g ht hts hs1' hδH v X hX hK hW σ hσ
    have hW' : WardPair S (1 - t) (specGap (⟨E, 0⟩ : ℂ) ⟨E, 0⟩) v X := by
      rw [specGap, sub_self, zero_div]
      exact hW
    obtain ⟨D, hDd, hDn⟩ := hD n Λ hΛ cd hcd hdeg ⟨E, 0⟩ ⟨E, 0⟩ hE hE le_rfl zero_le_one (by simp) 𝒢 t s'' ε v X ht hts
      hs1' hδH hX hK hε hε0 hW' σ hσ
    have e1 : specGap (⟨E, 0⟩ : ℂ) ⟨E, 0⟩ = 0 := by rw [specGap, sub_self, zero_div]
    have e2 : vStarPair (if 0 < (⟨E, 0⟩ : ℂ).im then scStieltjes ⟨E, 0⟩ else mscBoundary (⟨E, 0⟩ : ℂ).re)
        (if 0 < (⟨E, 0⟩ : ℂ).im then scStieltjes ⟨E, 0⟩ else conj (mscBoundary (⟨E, 0⟩ : ℂ).re)) =
        pairStar ⟨E, 0⟩ := by simp [pairStar]
    rw [e1, e2] at hDd
    exact ⟨D, hDd, hDn⟩
  have hd1 := compData_deriv (𝒢 := 𝒢) hκ hCd hE2 hSn hs0' hn1 hs'1 hL' hd₁
    (hder s s' H₁ g₁ hs0' hn1 hs'1 hlen')
  have hd0 := compData_deriv (𝒢 := 𝒢) hκ hCd hE2 hSn hs₀ hs01.le hs₁ hL hd₀
    (hder s₀ s₁ H₀ g₀ hs₀ hs01.le hs₁ hlen)
  have hsub : Set.Icc s s' ⊆ Set.Icc s₀ s₁ := Set.Icc_subset_Icc hs0 hn2
  -- the zero sums of `𝒞` itself
  have hz : ∀ (t : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ), RealData cd Λ E ε t H g → 0 ≤ t →
      ∀ σ, t ≤ σ → σ < 1 → (σ - t) * (1 - t)⁻¹ ≤ 3 / 4 → HasZeroSums (compData cd Λ 𝒢 E t H g σ) :=
    fun t H g hd ht σ hσ hσ1 hδ => comparison_map_zero_sums hCanc hcs hcs' ha hab hb' hΛ hcd hdeg hM 𝒢 hE ht hσ hσ1
      hδ hd.herm hd.branch hd.jac hε0 hε hd.dist
  have hzero : ∀ σ ∈ Set.Icc s s', HasZeroSums (compData cd Λ 𝒢 E s H₁ g₁ σ - compData cd Λ 𝒢 E s₀ H₀ g₀ σ) := by
    intro σ hσ
    have hσ1 : σ < 1 := lt_of_le_of_lt hσ.2 hs'1
    have h1 := hz s H₁ g₁ hd₁ hs0' σ hσ.1 hσ1
      ((mul_le_mul_of_nonneg_right (by linarith [hσ.2]) (inv_pos.2 (by linarith)).le).trans hlen')
    have h0 := hz s₀ H₀ g₀ hd₀ hs₀ σ (hs0.trans hσ.1) hσ1
      ((mul_le_mul_of_nonneg_right (by linarith [hσ.2]) (inv_pos.2 (by linarith)).le).trans hlen)
    exact ⟨by rw [Matrix.sub_mulVec, h1.1, h0.1, sub_zero], by rw [Matrix.vecMul_sub, h1.2, h0.2, sub_zero]⟩
  have hK0 : 0 ≤ Cd * (10 * L + 4) ^ κ := by
    have : 0 ≤ L := (inv_pos.2 (by linarith : (0 : ℝ) < 1 - s₁)).le.trans hL
    positivity
  obtain ⟨-, hrel⟩ := hm n Λ hΛ cd hcd hdeg 0 δ s₀ s₁ le_rfl hδ hs₀ hs01 hs₁.le (by linarith) 𝒩 h𝒩 s hs0 hs1
    (compData cd Λ 𝒢 E s H₁ g₁) (compData cd Λ 𝒢 E s₀ H₀ g₀) β (Cd * (10 * L + 4) ^ κ) hβ hK0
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
