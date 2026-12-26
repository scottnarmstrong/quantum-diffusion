module

public import QD.Statements.M2.M2Cancellation
public import QD.Lib.ContinuationInverses
public import QD.Lib.ContinuationMap
public import QD.Lib.PairIncrement
public import QD.Lib.BranchRegularity.Margin
public import QD.Defs.M4.Setting
public import QD.Defs.M7.ContinuationIto

/-!
# The pointwise facts of a stopped interval at an opposite pair

Library module, moved from `QD.Proofs.M3RelincrementClaim` (`M3RelincrementClaim`, §7.1); used by
Lemma 10.7 (Step 2 : "Both the row and column sums of each noise coefficient and of each separate group
drift of `C°_{τ'}` and `𝒞_{τ'}` vanish. This is the cancellation of Lemma 6.3"). At one time `t ≤ s'`, from the
two branches, the inverse Jacobians and the distance of `X = 𝒳(G₁, G₂^*)` from the walk: the two inverses of the continuation,
zero sums of every noise coefficient and root drift of `C°_{τ'}` (Lemma 6.3), and at a real conjugate pair the inverse
of the transfer and zero sums of the coefficients of `𝒞_{τ'}`.
-/

public section

open scoped Matrix ComplexOrder NNReal ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Lib.SliceFacts

open QD.Lib.ContinuationInverses

/-- The pointwise facts of the stopped interval at an opposite pair `z₁ = E₁ + iη`, `z₂ = E₂ - iη`: the two inverses of the
continuation, and zero sums of every noise coefficient and root drift of the centred matrices. -/
lemma slice (hCanc : QD.M2Cancellation.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {n : ℕ} {Λ : Finset (Fin 3 → ℤ)} (hΛ : IsCubeOfSide Λ n) {c : Cond}
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {M : ℕ} (hM : 1 ≤ M) (𝒢 : Finpartition Λ)
    {E₁ E₂ η : ℝ} (hE₁ : E₁ ∈ Set.Icc a b) (hE₂ : E₂ ∈ Set.Icc a b) (hη : 0 ≤ η) (hη1 : η ≤ 1) {t s' : ℝ}
    (ht : 0 ≤ t) (hts : t ≤ s') (hs1 : s' ≤ 1) (hs0 : η = 0 → s' < 1) (hpos : 0 < 1 - t + η)
    (hδH : (s' - t) * (1 - t + η)⁻¹ ≤ 3 / 4) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian)
    {g₁ g₂ : Λ → ℂ} {ζ₁ ζ₂ : ℂ} (hζ₁ : ζ₁ = ⟨E₁, η⟩) (hζ₂ : ζ₂ = ⟨E₂, η⟩)
    (hbr₁ : M4.IsStabilityBranch H (walkMatrix c Λ) t ζ₁ g₁) (hbr₂ : M4.IsStabilityBranch H (walkMatrix c Λ) t ζ₂ g₂)
    {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hG₁ : G₁ = shiftedResolvent H (walkMatrix c Λ) t ζ₁ g₁)
    (hG₂ : G₂ = shiftedResolvent H (walkMatrix c Λ) t ζ₂ g₂)
    (hJ₁ : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G₁ G₁ * cplx (walkMatrix c Λ))))
    (hJ₂ : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G₂ G₂ * cplx (walkMatrix c Λ))))
    {m₁ m₂ : ℂ} (hm₁ : m₁ = if 0 < η then scStieltjes ζ₁ else mscBoundary E₁)
    (hm₂ : m₂ = if 0 < η then scStieltjes ζ₂ else mscBoundary E₂) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 256)
    (hdist : (1 - t + ‖specGap ζ₁ (conj ζ₂)‖) *
      matOpNorm (twoRes G₁ G₂ᴴ - walkKernel (walkMatrix c Λ) t m₁ (conj m₂)) ≤ ε) :
    IsUnit (1 - ((s' - t : ℝ) : ℂ) • (twoRes G₁ G₂ᴴ * cplx (walkMatrix c Λ))) ∧
    IsUnit (1 - ((s' - t : ℝ) : ℂ) • (cplx (walkMatrix c Λ) * twoRes G₁ G₂ᴴ)) ∧
    (∀ ι, HasZeroSums (M7.centredCircNoise (walkMatrix c Λ) (cellAverage 𝒢) (specGap ζ₁ (conj ζ₂))
      (vStarPair m₁ (conj m₂)) t s' G₁ G₂ᴴ ι)) ∧
    (∀ r, HasZeroSums (M7.centredCircRootDrift (walkMatrix c Λ) (cellAverage 𝒢) (specGap ζ₁ (conj ζ₂))
      (vStarPair m₁ (conj m₂)) t s' G₁ G₂ᴴ r)) ∧
    (η = 0 → E₁ = E₂ →
      IsUnit (1 + ((1 - s' : ℝ) : ℂ) •
        (continuation (walkMatrix c Λ) (s' - t) (twoRes G₁ G₂ᴴ) * (1 - cplx (walkMatrix c Λ)))) ∧
      (∀ ι, HasZeroSums (M7.comparisonNoise (walkMatrix c Λ) (cellAverage 𝒢) 0
        (vStarPair (mscBoundary E₁) (conj (mscBoundary E₁))) t s' G₁ G₂ᴴ ι)) ∧
      ∀ r, HasZeroSums (M7.comparisonRootDrift (walkMatrix c Λ) (cellAverage 𝒢) 0
        (vStarPair (mscBoundary E₁) (conj (mscBoundary E₁))) t s' G₁ G₂ᴴ r)) := by
  set S := walkMatrix c Λ with hS
  have hcnn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hSn : ‖cplx S‖ ≤ 1 :=
    Lib.Walk.norm_cplx_le_one_of_symm_stochastic S Lib.Walk.walkMatrix_symm (Lib.Walk.walkMatrix_nonneg hcnn hdeg)
      Lib.Walk.walkMatrix_row_sum
  have ht1 : t ≤ 1 := hts.trans hs1
  have hre₁ : ζ₁.re = E₁ := by rw [hζ₁]
  have hre₂ : ζ₂.re = E₂ := by rw [hζ₂]
  have him₁ : ζ₁.im = η := by rw [hζ₁]
  have him₂ : ζ₂.im = η := by rw [hζ₂]
  -- the semicircle values
  have hmsc : ∀ E ∈ Set.Icc a b, ∀ ζ m : ℂ, ζ = ⟨E, η⟩ → (m = if 0 < η then scStieltjes ζ else mscBoundary E) →
      ‖m‖ ^ 2 * (1 + η) ≤ 1 ∧ m ≠ 0 := by
    intro E hE ζ m hζ hm
    have hE2 : |E| < 2 := abs_lt.2 ⟨ha.trans_le hE.1, hE.2.trans_lt hb⟩
    obtain ⟨-, h2, h3⟩ := msc_facts hE2 le_rfl hη hη1 (hζ ▸ hm)
    refine ⟨h2, fun h0 => ?_⟩
    have hpos' : 0 < √((4 - |E| ^ 2) / 64) := by
      refine Real.sqrt_pos.2 (div_pos ?_ (by norm_num))
      nlinarith [abs_nonneg E]
    rw [h0, Complex.zero_im] at h3
    exact absurd h3 (not_le.2 hpos')
  obtain ⟨hm₁s, hm₁0⟩ := hmsc E₁ hE₁ ζ₁ m₁ hζ₁ hm₁
  obtain ⟨hm₂s, hm₂0⟩ := hmsc E₂ hE₂ ζ₂ m₂ hζ₂ hm₂
  have hΔη : η ≤ ‖specGap ζ₁ (conj ζ₂)‖ := by
    have e : (specGap ζ₁ (conj ζ₂)).re = η := by
      have h1 : ζ₁ - conj ζ₂ = ((E₁ - E₂ : ℝ) : ℂ) + ((2 * η : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [hζ₁, hζ₂]
        · simp [hζ₁, hζ₂, two_mul]
      have h2 : specGap ζ₁ (conj ζ₂) = (η : ℂ) - (((E₁ - E₂) / 2 : ℝ) : ℂ) * Complex.I := by
        rw [specGap, h1, div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
        push_cast
        linear_combination ((E₁ : ℂ) - E₂) * Complex.I_sq
      rw [h2]
      simp
    exact e.ge.trans (Complex.re_le_norm _)
  have hz : ∀ (ζ : ℂ) (g : Λ → ℂ), ζ.im = η → M4.IsStabilityBranch H S t ζ g →
      (if 0 < η then IsUpperSolution H S t ζ g else IsPositiveBranch H S t ζ.re g) ∧ SolvesShifted H S t ζ g := by
    intro ζ g him hbr
    rcases hbr with hu | ⟨h0, hp⟩
    · rw [ite_eq_left (show 0 < η from him ▸ hu.1)]
      exact ⟨hu, hu.2.1⟩
    · rw [ite_eq_right (show ¬0 < η from fun h => h.ne' (him.symm.trans h0))]
      refine ⟨hp, ?_⟩
      have e : ζ = (ζ.re : ℂ) := Complex.ext rfl h0
      have h2 := hp.2.1
      rwa [← e] at h2
  obtain ⟨hb₁, hsol₁⟩ := hz ζ₁ g₁ him₁ hbr₁
  obtain ⟨hb₂, hsol₂⟩ := hz ζ₂ g₂ him₂ hbr₂
  have hX : ‖twoRes G₁ G₂ᴴ - walkKernel S t m₁ (conj m₂)‖ ≤ ε * (1 - t + η)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) hdist
  have hK : ‖walkKernel S t m₁ (conj m₂)‖ ≤ (1 - t + η)⁻¹ :=
    norm_walkKernel_le hSn ht hpos hη hm₁s (by rwa [Complex.norm_conj]) hm₁0 ((map_ne_zero _).2 hm₂0)
  have hinv := (continuation_bounds hSn (sub_nonneg.2 hts) (inv_nonneg.2 hpos.le) hδH hK hX
    (hε'.trans (by norm_num))).1
  have hreal : η = 0 → E₁ = E₂ → IsUnit (1 + ((1 - s' : ℝ) : ℂ) •
      (continuation S (s' - t) (twoRes G₁ G₂ᴴ) * (1 - cplx S))) := by
    intro hη0 hE
    have hE2 : E₁ ^ 2 ≤ 4 := by nlinarith [hE₁.1, hE₁.2]
    have h1 : m₁ = mscBoundary E₁ := by rw [hm₁, ite_eq_right hη0.not_gt]
    have h2 : m₂ = mscBoundary E₁ := by rw [hm₂, ite_eq_right hη0.not_gt, hE]
    have hK1 : walkKernel S t m₁ (conj m₂) = walkKernel S t 1 1 := by
      rw [h1, h2]
      exact walkKernel_conj_pair (Lib.BranchRegularity.norm_mscBoundary hE2)
    rw [hK1] at hX hK
    rw [hη0, add_zero] at hX hK hδH
    exact (transfer_inverse_bounds hSn ht hts (hs0 hη0) hδH hX hK hε' hε).1
  refine ⟨hinv, (Lib.ContinuationMap.continuation_swap S _ _ hinv).1, ?_⟩
  have eL : shiftedResolvent H S t (conj ζ₂) (fun x => conj (g₂ x)) = G₂ᴴ := by
    rw [hG₂]
    exact Lib.PairIncrement.sideRes_eq hH S t true ζ₂ g₂
  have h0 : 0 < ‖specGap ζ₁ (conj ζ₂)‖ + (1 - s') := by
    rcases hη.eq_or_lt with h | h
    · have := hs0 h.symm
      have := norm_nonneg (specGap ζ₁ (conj ζ₂))
      linarith
    · linarith
  have hC := hCanc cstar hc0 hc1 a b ha hab hb n Λ hΛ c hc hdeg M hM 𝒢 ζ₁ ζ₂ (hre₁ ▸ hE₁) (hre₂ ▸ hE₂)
    (him₁ ▸ hη) (him₁ ▸ hη1) (him₂.trans him₁.symm) t s' H g₁ g₂ ht hts hs1 hH (by
      intro zg hzg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hzg
      rcases hzg with rfl | rfl
      · dsimp only
        rw [him₁, ← hS, ← hG₁]
        exact ⟨hb₁, hJ₁⟩
      · dsimp only
        rw [him₁, ← hS, ← hG₂]
        exact ⟨hb₂, hJ₂⟩)
  dsimp only at hC
  rw [← hS, eL, ← hG₁, him₁, hre₁, hre₂] at hC
  have em₁ : (if 0 < η then scStieltjes ζ₁ else mscBoundary E₁) = m₁ := hm₁.symm
  have em₂ : (if 0 < η then scStieltjes (conj ζ₂) else conj (mscBoundary E₂)) = conj m₂ := by
    rw [hm₂]
    split_ifs
    · exact Lib.Semicircle.scStieltjes_conj ζ₂
    · rfl
  rw [em₁, em₂] at hC
  obtain ⟨⟨-, -, hq, hd, -⟩, hcomp, -⟩ := hC hinv h0
  -- the state, its noise and its root drifts
  have ep : M7.contPoint S t s' G₁ G₂ᴴ =
      (traceGap g₁ (fun x => conj (g₂ x)), Matrix.of.symm (continuation S (s' - t) (twoRes G₁ G₂ᴴ))) := by
    have h1 : siteTraces G₁ = g₁ := by
      rw [hG₁]
      exact funext fun x => (hsol₁.2 x).symm
    have h2 : siteTraces G₂ᴴ = fun x => conj (g₂ x) := by
      rw [hG₂]
      have := siteTraces_pair (G := shiftedResolvent H S t ζ₂ g₂) (g := g₂) hsol₂.2 false
      simpa using this
    rw [M7.contPoint, h1, h2]
  have eq : ∀ ι, M7.contPointNoise S t s' G₁ G₂ᴴ ι =
      ((2 * Complex.I)⁻¹ • (traceCoeff S t G₁ (direction S ι) - traceCoeff S t G₂ᴴ (direction S ι)),
        Matrix.of.symm (contFactorLeft S (s' - t) (twoRes G₁ G₂ᴴ) * pairNoise S t G₁ G₂ᴴ ι *
          contFactorRight S (s' - t) (twoRes G₁ G₂ᴴ))) := by
    intro ι
    refine Prod.ext (funext fun x => ?_) rfl
    change (_ - _) / (2 * Complex.I) = (2 * Complex.I)⁻¹ * (_ - _)
    rw [div_eq_inv_mul]
  have ed : ∀ r, M7.contPointRootDrift S t s' G₁ G₂ᴴ r =
      ((2 * Complex.I)⁻¹ • (rootTraceDrift S t G₁ r - rootTraceDrift S t G₂ᴴ r),
        Matrix.of.symm (contFactorLeft S (s' - t) (twoRes G₁ G₂ᴴ) *
          (pairRootDrift S t G₁ G₂ᴴ r + ((s' - t : ℝ) : ℂ) •
            ∑ ι : CubeDirection Λ M with ι.root = r, pairNoise S t G₁ G₂ᴴ ι * cplx S *
              contFactorLeft S (s' - t) (twoRes G₁ G₂ᴴ) * pairNoise S t G₁ G₂ᴴ ι) *
          contFactorRight S (s' - t) (twoRes G₁ G₂ᴴ))) := by
    intro r
    refine Prod.ext (funext fun x => ?_) rfl
    change (_ - _) / (2 * Complex.I) = (2 * Complex.I)⁻¹ * (_ - _)
    rw [div_eq_inv_mul]
  refine ⟨fun ι => ?_, fun r => ?_, fun hη0 hE => ?_⟩
  · rw [M7.centredCircNoise, M7.itoNoise, ep, eq]
    exact hq ι
  · rw [M7.centredCircRootDrift, M7.itoRootDrift, ep, ed, funext eq]
    exact hd r
  · have eΔ : specGap ζ₁ (conj ζ₂) = 0 := by
      have : conj ζ₂ = ζ₁ := by
        rw [hζ₁, hζ₂]
        exact Complex.ext hE.symm (by simp [hη0])
      rw [specGap, this, sub_self, zero_div]
    have evs : vStarPair m₁ (conj m₂) = vStarPair (mscBoundary E₁) (conj (mscBoundary E₁)) := by
      have h1 : m₁ = mscBoundary E₁ := by rw [hm₁, ite_eq_right hη0.not_gt]
      have h2 : m₂ = mscBoundary E₁ := by rw [hm₂, ite_eq_right hη0.not_gt, hE]
      rw [h1, h2]
    have hG := hcomp (hreal hη0 hE)
    rw [eΔ, evs] at hG
    obtain ⟨-, -, hq', hd', -⟩ := hG
    have eα : alphaTau (1 - s') 0 (vStarPair (mscBoundary E₁) (conj (mscBoundary E₁))) = 0 := by
      rw [alphaTau, zero_div]
    simp only [eα, zero_smul, sub_zero] at hq' hd'
    refine ⟨hreal hη0 hE, fun ι => ?_, fun r => ?_⟩
    · rw [M7.comparisonNoise, M7.itoNoise, ep, eq]
      exact hq' ι
    · rw [M7.comparisonRootDrift, M7.itoRootDrift, ep, ed, funext eq]
      exact hd' r


end QD.Lib.SliceFacts
