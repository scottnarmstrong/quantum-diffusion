module

public import QD.Statements.M7.ContinuationLocal
public import QD.Proofs.FContinuation.Ok
public import QD.Proofs.FContinuation.APieces

/-!
# Proposition 11.5, Step 2: the hypotheses of Lemma 11.3 from the condition of the stop

proof of Proposition 11.5 ("The exact integrated increment `Y` of a centered matrix on one group of roots has zero sums by
Lemma 11.3") and (the localization of the coefficients). Up to the stop of one doubling interval the
condition `okFC` holds, with the tests read with a final time `s_b'`. Where the boxes of these tests are those of the final
time `s_fin` (`hdbl`), the conditions read on the selected trace fields are the hypotheses `Stop` of Lemma 11.3
(the distances of the pair, and at a real parameter the inverses of the relative error, which follow from the distance of the
conjugate pair, `isUnit_real_of_okPair`). So the noise coefficients and the root contributions to the drift of `C°_{τ'}` and
(at `η = 0`) `𝒞_{τ'}`, in the form of `step1_groups`, have zero sums and are localized (`localAt_of_okFC`).

Two uses:
* every path, `s_a ≤ t < s_b`: `okFC … s_b` from the stop, `hdbl` by `doublingStart_eq_of_lt` (`s_b' = s_b`);
* on the event of the statement, `t ≤ σ` (in particular `t = s_b`): `okFC … s_fin` by `okFC_of_hyp` with `s_b := s_fin`, and
  `hdbl` is `rfl` (`s_b' = s_fin`).
-/

@[expose] public section

open Set
open scoped Matrix ComplexConjugate ENNReal

namespace QD.FContinuation

open QD.Lib.BranchSel

open QD.Lib.BranchRegularity QD.Lib.VStarConj

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Zero row and column sums, in the form of Lemma 11.3. -/
def RowColZero (K : Matrix Λ Λ ℂ) : Prop :=
  (∀ x, ∑ y, K x y = 0) ∧ ∀ y, ∑ x, K x y = 0

/-- The localization of Lemma 11.3 for a coefficient `K` of the root `r`, at the scale `h₀`, with `N`. -/
def LocalEntries (n M N : ℕ) (h₀ : ℝ) (r : Root Λ) (K : Matrix Λ Λ ℂ) : Prop :=
  ∀ x y : Λ,
    ((M7.radiusNear h₀ / 100 < (supDist x.1 (Root.site r).1 : ℝ) ∨
        M7.radiusNear h₀ / 100 < (supDist y.1 (Root.site r).1 : ℝ)) →
      ‖K x y‖ ≤ h₀ ^ (-(10 : ℝ) ^ (5 : ℕ))) ∧
    ((M7.radiusFar h₀ / 100 < (supDist x.1 (Root.site r).1 : ℝ) ∨
        M7.radiusFar h₀ / 100 < (supDist y.1 (Root.site r).1 : ℝ)) →
      ‖K x y‖ ≤ ((n : ℝ) + M) ^ (-(N : ℝ)))

/-- Zero sums and localization of noise coefficients `Nc` and root contributions `Dc` to the drift. -/
def CoefOK (n M N : ℕ) (h₀ : ℝ) (Nc : CubeDirection Λ M → Matrix Λ Λ ℂ) (Dc : Root Λ → Matrix Λ Λ ℂ) : Prop :=
  (∀ ι, RowColZero (Nc ι) ∧ LocalEntries n M N h₀ ι.root (Nc ι)) ∧ ∀ r, RowColZero (Dc r) ∧ LocalEntries n M N h₀ r (Dc r)

/-- **The conclusions of Lemma 11.3 used by Step 2**, at the time `s` and horizon `s'`, for the resolvents `G₁`, `G₂`
of the pair `(ζ₁, ζ₂)`: the coefficients of `C°_{τ'}` (`Φ = centredCircMap` of `step1_groups`), and at `η = 0` those of `𝒞_{τ'}`
(`Φ = comparisonMap`). -/
def LocalAt (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (n M N : ℕ) (η h₀ : ℝ) (ζ₁ ζ₂ : ℂ) (s s' : ℝ)
    (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  CoefOK n M N h₀
      (M7.centredCircNoise S 𝒬 (specGap ζ₁ (conj ζ₂)) (vStarPair (mscF ζ₁) (conj (mscF ζ₂))) s s' G₁ G₂)
      (M7.centredCircRootDrift S 𝒬 (specGap ζ₁ (conj ζ₂)) (vStarPair (mscF ζ₁) (conj (mscF ζ₂))) s s' G₁ G₂) ∧
    (η = 0 → CoefOK n M N h₀
      (M7.comparisonNoise S 𝒬 0 (vStarPair (mscBoundary ζ₁.re) (conj (mscBoundary ζ₁.re))) s s' G₁ G₂)
      (M7.comparisonRootDrift S 𝒬 0 (vStarPair (mscBoundary ζ₁.re) (conj (mscBoundary ζ₁.re))) s s' G₁ G₂))

/-- **At a real parameter the distance of the conjugate pair gives the inverses of the relative error**: `T⁰` and
`1 + τX(1 - S)` are invertible (proof of Lemma 11.3). -/
lemma isUnit_real_of_okPair {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (𝒢 : Finpartition Λ)
    {E ε₂ t : ℝ} (hE : E ^ 2 < 4) (hε : 0 < ε₂) (h3 : 3 * ε₂ < (mscBoundary E).im) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hsmall : ε₂ + 2 * (1 - t) < 1) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hpair : okPair c (cellAverage 𝒢) 0 ε₂ t ⟨E, 0⟩ ⟨E, 0⟩ H) :
    IsUnit (realT (cellAverage 𝒢) t E (selF c t ⟨E, 0⟩ H)) ∧
      IsUnit (1 + ((1 - t : ℝ) : ℂ) • (twoRes (selR c t ⟨E, 0⟩ H) (selR c t ⟨E, 0⟩ H)ᴴ * (1 - cplx (walkMatrix c Λ)))) := by
  set m := mscBoundary E
  have hτ : 0 < 1 - t := by linarith
  have hmim : 0 < m.im := by linarith
  have hvn : ‖vStarPair m (conj m)‖ = m.im := by
    rw [vStarPair_conj m, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmim]
  have hv0 : vStarPair m (conj m) ≠ 0 := by rw [← norm_pos_iff, hvn]; exact hmim
  have hd := hpair.1
  rw [mscF_zero, mscLowF_zero, conj_mk_zero] at hd
  unfold distFromWalk at hd
  obtain ⟨hD, hXK⟩ := distOpp_parts hε.le hτ.le hd
  have hgap : specGap (⟨E, 0⟩ : ℂ) ⟨E, 0⟩ = 0 := by simp [specGap]
  rw [hgap, norm_zero, add_zero] at hXK
  have hK : walkKernel (walkMatrix c Λ) t m (conj m) =
      ((1 : ℂ) • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • cplx (walkMatrix c Λ))⁻¹ := by
    have e : walkLambda m (conj m) = 1 := by
      rw [walkLambda, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mscBoundary hE.le]
      simp
    rw [walkKernel, e]
  rw [hK, matOpNorm_eq_norm] at hXK
  have hTn := transformT_zero_near (𝒬 := cellAverage 𝒢) hτ hv0
    (v := traceGap (selF c t ⟨E, 0⟩ H) fun x => conj (selF c t ⟨E, 0⟩ H x)) (d := ε₂ / m.im)
    (by rw [hvn, div_mul_cancel₀ _ hmim.ne']; exact hD)
  have hd3 : ε₂ / m.im < 1 := by rw [div_lt_iff₀ hmim]; linarith
  exact ⟨by rw [realT_eq]; exact QD.Lib.PropagationShared.isUnit_of_norm_sub_one_le hTn hd3, isUnit_one_add_transfer hc hdeg ht0 ht1 hXK hsmall⟩

/-- The stopping bounds of Lemma 11.3 at one parameter from `okZ`, where the boxes of the tests read with `s_b'`
are those read with `s_fin`. -/
lemma stop_of_okZ {c : Cond} {n : ℕ} {J R ε₂ η : ℝ} {𝒢 : Finpartition Λ} {sJ sb' sF : ℝ} {qStar : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {s : ℝ} {z : ℂ} {H H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hdbl : M4.doublingStart (heightLength (1 - sJ) η) (heightLength (1 - sF) η) (heightLength (1 - s) η) =
      M4.doublingStart (heightLength (1 - sJ) η) (heightLength (1 - sb') η) (heightLength (1 - s) η))
    (h : okZ c n J R ε₂ η 𝒢 sJ sb' qStar Cd further s z H H₀) :
    M4.IsStabilityBranch H₀ (walkMatrix c Λ) sJ z (selF c sJ z H₀) ∧
      M4.IsStabilityBranch H (walkMatrix c Λ) s z (selF c s z H) ∧ M4.OffDiagonalBound R H ∧
      M4.BasicBounds n J R (heightLength (1 - s) η) (selR c sJ z H₀) (selR c s z H) ∧
      M4.EvolutionCore (walkMatrix c Λ) s η (mscF z) n R ε₂ (selR c s z H) (selF c s z H) ∧
      M4.ContinuationTests 1 (walkMatrix c Λ) (selF c sJ z H₀) (selR c sJ z H₀) (selR c s z H) n J η s sJ sF qStar Cd
        further := by
  obtain ⟨⟨g₀, hb₀⟩, -, ⟨g, hbt⟩, hBB, hOD, hEv, hT, -⟩ := h
  refine ⟨branchSel_spec ⟨g₀, hb₀⟩, branchSel_spec ⟨g, hbt⟩, hOD, hBB, hEv, ?_⟩
  unfold M4.ContinuationTests at hT ⊢
  rwa [hdbl]

/-- At a real parameter the final time is before `1`. -/
lemma finalTime_lt_one {n : ℕ} (hn : 1 ≤ n) : M7.finalTime n 0 < 1 := by
  have h : 0 < (n : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  simp only [M7.finalTime, ite_true]
  linarith

/-- **The conclusions of Lemma 11.3 along the stop.** At a time `s` of the doubling interval where the condition
`okFC` of the stop holds with the tests read with the final time `s_b'`, and the boxes of these tests are those of `s_fin`
(`hdbl`), the coefficients of `C°_{τ'}` and (at `η = 0`) `𝒞_{τ'}` for the selected resolvents (`G₂ = G(z₂)^*`) have zero sums
and are localized. -/
theorem localAt_of_okFC (hloc : QD.ContinuationLocal.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {Cgrid : ℝ} (hCg : 0 < Cgrid) {qStar : ℕ}
    (hq : (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar) {Cd : ℝ} (hCd : 100 ≤ Cd) {further : List (ℕ × ℝ)}
    (hfur : ∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2) {ν₀ : ℝ} (hν0 : 0 < ν₀) (hν1 : ν₀ ≤ 10 ^ (-16 : ℝ)) :
    ∃ ε₂₀ : ℝ, 0 < ε₂₀ ∧ ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ → ∀ N : ℕ, ∃ J₀ : ℝ, ∀ (M : ℕ) (J : ℝ), J₀ ≤ J →
    ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M → ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * J →
    ∀ (η E₁ E₂ : ℝ) (U : List ℂ), 0 ≤ η → E₁ ∈ Icc a b → E₂ ∈ Icc a b → η ≤ J ^ (-10 : ℝ) →
      (η = 0 → E₁ = E₂ ∧ E₁ ^ 2 < 4 ∧ 3 * ε₂ < (mscBoundary E₁).im ∧ ε₂ + 2 * (1 - timeOf J) < 1) →
      (⟨E₁, η⟩ : ℂ) ∈ U → (⟨E₂, η⟩ : ℂ) ∈ U →
    ∀ (k : ℕ) (sa sb sb' s s' : ℝ), timeOf J ≤ sa → sb ≤ M7.finalTime n η →
      heightLength (1 - sa) η = 2 ^ k * heightLength (1 - timeOf J) η →
      heightLength (1 - sb) η = min (2 * heightLength (1 - sa) η) (heightLength (1 - M7.finalTime n η) η) →
      sa ≤ s → s ≤ s' → s' ≤ sb →
      M4.doublingStart (heightLength (1 - timeOf J) η) (heightLength (1 - M7.finalTime n η) η) (heightLength (1 - s) η) =
        M4.doublingStart (heightLength (1 - timeOf J) η) (heightLength (1 - sb') η) (heightLength (1 - s) η) →
    ∀ H H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      okFC c n J (J ^ ν₀) ε₂ η U 𝒢 (timeOf J) sb' qStar Cd further s H H₀ → IsRangeOne H → IsRangeOne H₀ →
      LocalAt (walkMatrix c Λ) (cellAverage 𝒢) n M N η (heightLength (1 - sa) η) ⟨E₁, η⟩ ⟨E₂, η⟩ s s'
        (selR c s ⟨E₁, η⟩ H) (selR c s ⟨E₂, η⟩ H)ᴴ := by
  obtain ⟨ε₂₀, hε₂₀, hL⟩ := hloc cstar hc0 hc1 a b ha hab hb Cgrid hCg qStar hq Cd hCd further hfur ν₀ hν0 hν1
  refine ⟨ε₂₀, hε₂₀, fun ε₂ hε hεle N => ?_⟩
  obtain ⟨J₀, hJ⟩ := hL ε₂ hε hεle N
  refine ⟨J₀, fun M J hJ₀ n hset Λ _ hΛ c hc hdeg 𝒢 h𝒢 η E₁ E₂ U hη hE₁ hE₂ hηJ hreal hU₁ hU₂ k sa sb sb' s s' hsa
    hsb hka hkb hss hss' hs'b hdbl H H₀ hok hr hr₀ => ?_⟩
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hJ2 : 2 ≤ J := hset.1
  have hn1 : 1 ≤ n := by
    have h90 : (1 : ℝ) ≤ J ^ (90 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    exact_mod_cast h90.trans hset.2.2.2.1
  have hsJ0 : 0 ≤ timeOf J := by
    have : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    unfold timeOf
    linarith
  obtain ⟨hHerm, hHerm₀, hZ⟩ := hok
  have hS₁ := stop_of_okZ hdbl (hZ _ hU₁).1
  have hS₂ := stop_of_okZ hdbl (hZ _ hU₂).1
  have hR : η = 0 → IsUnit (realT (cellAverage 𝒢) s E₁ (selF c s ⟨E₁, η⟩ H)) ∧
      IsUnit (1 + ((1 - s : ℝ) : ℂ) • (twoRes (selR c s ⟨E₁, η⟩ H) (selR c s ⟨E₁, η⟩ H)ᴴ *
        (1 - cplx (walkMatrix c Λ)))) ∧
      relError (walkMatrix c Λ) (1 - s) (realT (cellAverage 𝒢) s E₁ (selF c s ⟨E₁, η⟩ H))
        (twoRes (selR c s ⟨E₁, η⟩ H) (selR c s ⟨E₁, η⟩ H)ᴴ) ≤ ENNReal.ofReal ε₂ ∧
      ∀ Q ∈ 𝒢.parts, √(boxMean Q (fun x => ‖(selF c s ⟨E₁, η⟩ H x).im - (mscBoundary E₁).im‖ ^ 2)) ≤ ε₂ := by
    intro h0
    subst h0
    obtain ⟨-, hE4, h3, hsm⟩ := hreal rfl
    have hs1 : s < 1 := (hss'.trans hs'b).trans_lt ((hsb.trans_lt (finalTime_lt_one hn1)))
    have hu := isUnit_real_of_okPair hc' hdeg 𝒢 hE4 hε h3 (hsJ0.trans (hsa.trans hss)) hs1 (by linarith)
      ((hZ _ hU₁).2 _ hU₁)
    exact ⟨hu.1, hu.2, ((hZ _ hU₁).1.2.2.2.2.2.2.2 rfl)⟩
  have key := hJ M J hJ₀ n hset Λ hΛ c hc hdeg 𝒢 h𝒢 η ⟨E₁, η⟩ ⟨E₂, η⟩ hη rfl rfl hE₁ hE₂ hηJ
    (fun h0 => by rw [(hreal h0).1]) k sa sb s s' hsa hsb hka hkb hss hss' hs'b H₀ H _ _ _ _ hHerm₀ hHerm hr₀ hr
    hS₁ hS₂ ((hZ _ hU₁).2 _ hU₂).1 ((hZ _ hU₁).2 _ hU₂).2 hR
  obtain ⟨-, hzn, hzd, hzc, hln, hlr⟩ := key
  have e₂ : mscLowF (⟨E₂, η⟩ : ℂ) = conj (mscF ⟨E₂, η⟩) := mscLowF_eq hη
  refine ⟨⟨fun ι => ⟨?_, ?_⟩, fun r => ⟨?_, ?_⟩⟩, fun h0 => ?_⟩
  · have := hzn ι; rwa [show (fun z : ℂ => if 0 < z.im then scStieltjes (conj z) else conj (mscBoundary z.re)) ⟨E₂, η⟩ =
      conj (mscF ⟨E₂, η⟩) from e₂] at this
  · have := (hln ι).1; rwa [show (fun z : ℂ => if 0 < z.im then scStieltjes (conj z) else conj (mscBoundary z.re)) ⟨E₂, η⟩ =
      conj (mscF ⟨E₂, η⟩) from e₂] at this
  · have := hzd r; rwa [show (fun z : ℂ => if 0 < z.im then scStieltjes (conj z) else conj (mscBoundary z.re)) ⟨E₂, η⟩ =
      conj (mscF ⟨E₂, η⟩) from e₂] at this
  · have := (hlr r).1; rwa [show (fun z : ℂ => if 0 < z.im then scStieltjes (conj z) else conj (mscBoundary z.re)) ⟨E₂, η⟩ =
      conj (mscF ⟨E₂, η⟩) from e₂] at this
  · subst h0
    obtain ⟨rfl, -⟩ := hreal rfl
    have ev : vStarPair ((fun z : ℂ => if 0 < z.im then scStieltjes z else mscBoundary z.re) ⟨E₁, 0⟩)
        ((fun z : ℂ => if 0 < z.im then scStieltjes (conj z) else conj (mscBoundary z.re)) ⟨E₁, 0⟩) =
        vStarPair (mscBoundary E₁) (conj (mscBoundary E₁)) := by
      change vStarPair (mscF ⟨E₁, 0⟩) (mscLowF ⟨E₁, 0⟩) = _
      rw [mscF_zero, mscLowF_zero]
    obtain ⟨hcn, hcd⟩ := hzc rfl
    refine ⟨fun ι => ⟨?_, ?_⟩, fun r => ⟨?_, ?_⟩⟩
    · have := hcn ι; rwa [ev] at this
    · have := (hln ι).2.2 rfl; rwa [ev] at this
    · have := hcd r; rwa [ev] at this
    · have := (hlr r).2.2 rfl; rwa [ev] at this

end QD.FContinuation
