module

public import QD.Defs.M13.RowsEvent
public import QD.Lib.RealFactors
public import QD.Lib.CrudeMono
public import QD.Lib.GridBoxCells

/-!
# Library: the deterministic part of `RowsEventClaim` (§18.1)

"Take (G1)-(G3) for the datum with empty list at each real reference": a good datum gives the initial estimate of
Definition 10.2 at the real energy. The initial estimate at upper parameters passes to fewer parameters and to a
larger
error, and the events of Proposition 11.7 for the single parameters give the event for the list.
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.Lib.RowsEventCore

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The initial estimate of one entry `(E, η, U)` of the lists: at a real reference (`η = 0`) or at the upper
parameters `U`. -/
def InitAt (S : Matrix Λ Λ ℝ) (Cpr ν₀ Cemp q₀ J μ : ℝ) (𝒢 : Finpartition Λ) (E η : ℝ) (U : List ℂ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  if η = 0 then M6.InitialEstimateReal S Cpr ν₀ Cemp q₀ J μ 𝒢 E H
  else M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ 𝒢 U H

/-- The initial estimate at the parameters `U` with error `μ` gives it at parameters among `U` with a larger error. -/
lemma initialUpper_restrict {S : Matrix Λ Λ ℝ} {Cpr ν₀ Cemp q₀ J μ μ' : ℝ} {𝒢 : Finpartition Λ} {U U' : List ℂ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ 𝒢 U H)
    (hU : ∀ z ∈ U', z ∈ U) (hμ : μ ≤ μ') : M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ' 𝒢 U' H := by
  obtain ⟨hH, hr, gU, hsol, hcrude, hexc, hdist, hdisp⟩ := h
  refine ⟨hH, hr, gU, fun z hz => hsol z (hU z hz), fun z hz => hcrude z (hU z hz), fun z hz Q hQ hbox => ?_,
    fun z₁ h₁ z₂ h₂ => ?_, fun z hz => hdisp z (hU z hz)⟩
  · obtain ⟨h1, h2⟩ := hexc z (hU z hz) Q hQ hbox
    exact ⟨h1.trans hμ, h2.trans hμ⟩
  · obtain ⟨h1, h2⟩ := hdist z₁ (hU z₁ h₁) z₂ (hU z₂ h₂)
    exact ⟨h1.trans (ENNReal.ofReal_le_ofReal hμ), h2.trans hμ⟩

/-- **(G1)-(G3) give the initial estimate at a real energy**: the errors `a` of (G2) and `e` of (G3) and the same-sign
error `M^{-0.43}` of (G1) are below `μ`, and `a` is small compared with the bulk lower bound `√(4 - A²)/2` of `v_*`.
-/
lemma initialReal_of_good {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {𝒢 : Finpartition Λ}
    {Cpr ν₀ Cemp q₀ γ₃ CG J μ E A a e r : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hG : Good (walkMatrix c Λ) Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 [] a e H) (hgrid : IsGridOfLevel (ellOf J) Λ 𝒢)
    (hJ : 1 ≤ J) (hℓ : 0 < ellOf J) (hℓJ : (ellOf J : ℝ) ≤ J) (hν : 0 ≤ ν₀) (hCpr : 0 ≤ Cpr) (hq₀ : 0 ≤ q₀)
    (hE : |E| ≤ A) (hA : A < 2) (hr : 0 ≤ r) (har : a ≤ r) (hrμ : r ≤ μ) (hrv : r / (√(4 - A ^ 2) / 2) < 1)
    (heμ : e ≤ μ) (hsame : (M : ℝ) ^ (-Numbers.sameSignExp) ≤ μ) :
    M6.InitialEstimateReal (walkMatrix c Λ) Cpr ν₀ Cemp q₀ J μ 𝒢 E H := by
  obtain ⟨hH, hrange, g, hbr, ⟨hG1, hG2, hunit, hrel, -⟩, -⟩ := hG
  have hJ0 : 0 < J := one_pos.trans_le hJ
  have hs1 : timeOf J < 1 := sub_lt_self 1 (Real.rpow_pos_of_pos hJ0 _)
  have hsτ : 1 - timeOf J = tauOf J := sub_sub_cancel 1 _
  have hcells : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ r := fun Q hQ =>
    (hG2 Q (𝒢.le hQ) (QD.Lib.GridBoxCells.isBoxWithSidesAtLeast_of_mem_parts hℓ hgrid hQ)).1.trans har
  have hT : ‖realT (cellAverage 𝒢) (timeOf J) E g - 1‖ < 1 :=
    (QD.Lib.RealFactors.norm_realT_sub_one_le 𝒢 hs1 hE hA hr hcells).trans_lt hrv
  have hprofile : ∀ x y : Λ, 0 ≤ profile Cpr q₀ J x.1 y.1 := by
    intro x y
    unfold profile
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
  refine ⟨hH, hrange, g, hbr, ?_, ?_, ?_, hunit, ?_, fun Q hQ => (hcells Q hQ).trans hrμ, ?_⟩
  · exact QD.Lib.CrudeMono.crude_mono hG1.1 hprofile (Real.rpow_pos_of_pos hJ0 _)
      (Real.rpow_le_rpow_of_exponent_le hJ (by linarith))
  · rintro Q hQ ⟨lo, hi, hlh, hbox, hsides⟩
    obtain ⟨-, h1, h2⟩ := hG2 Q hQ ⟨lo, hi, hlh, hbox, fun i => hℓJ.trans (hsides i)⟩
    exact ⟨h1.trans (har.trans hrμ), h2.trans (har.trans hrμ)⟩
  · rw [distSame, add_zero]
    exact hG1.2.1.trans hsame
  · rw [QD.Lib.RealFactors.relNorm_real_eq_relError hc hdeg 𝒢 hs1 hT, hsτ] at hrel
    exact hrel.trans (ENNReal.ofReal_le_ofReal heμ)
  · intro i
    refine (hG1.2.2 i).trans ?_
    unfold Numbers.displacementBound
    norm_num

/-- The initial estimate of an entry gives it for each parameter of the entry. -/
lemma InitAt.singleton {S : Matrix Λ Λ ℝ} {Cpr ν₀ Cemp q₀ J μ E η : ℝ} {𝒢 : Finpartition Λ} {U : List ℂ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : InitAt S Cpr ν₀ Cemp q₀ J μ 𝒢 E η U H) {z : ℂ} (hz : z ∈ U) :
    InitAt S Cpr ν₀ Cemp q₀ J μ 𝒢 E η [z] H := by
  unfold InitAt at h ⊢
  split_ifs at h ⊢
  · exact h
  · exact initialUpper_restrict h (fun w hw => by rwa [List.mem_singleton.1 hw]) le_rfl

/-- The events of Proposition 11.7 for the single parameters of a list give its event. -/
lemma columnsGood_of_singletons {S : Matrix Λ Λ ℝ} {Cm : ℝ} {Csh : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ} {qStar : ℕ} {J : ℝ}
    {n : ℕ} {η : ℝ} {U : List ℂ} {sJ sF : ℝ≥0} {Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : ∀ z ∈ U, M13.ColumnsGood S Cm Csh qStar J n η [z] sJ sF Hs) :
    M13.ColumnsGood S Cm Csh qStar J n η U sJ sF Hs := by
  refine ⟨fun s h1 h2 z hz => (h z hz).1 s h1 h2 z (List.mem_singleton_self z), ?_⟩
  intro s h1 h2 h3 h4 g₀ gs hg₀ hgs z hz
  have key : ∀ (P : ℂ → Prop), P z → ∀ w ∈ [z], P w := fun P hP w hw => by
    rwa [List.mem_singleton.1 hw]
  exact (h z hz).2 s h1 h2 h3 h4 g₀ gs (key _ (hg₀ z hz)) (key _ (hgs z hz)) z (List.mem_singleton_self z)

end QD.Lib.RowsEventCore
