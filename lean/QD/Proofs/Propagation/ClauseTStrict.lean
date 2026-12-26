module

public import QD.Proofs.Propagation.Clauses
public import QD.Proofs.Propagation.BadStart

/-!
# Proposition 11.1: the distance bounds are strict along a tracked path

Source: ("strictly improves all the distance and block bounds for small enough `μ₀` and large `J`") and
  ("every inequality that could cause an exit is strict"). Along a tracked path, at every time `s` of `[s_J, T]`:
the distance to the reference for opposite signs, the distance for equal signs (`clause_dist`) and, at a real parameter, the
relative error (`clause_real` with the initial event) are `< ε_d` with `ε_d = εDist`, from `μ ≤ μ₀` (`cDist_mul_mu0_le`) and
the cap `J ≥ J₀ ≥ (2C/ε_d)^{10}` (`cBig_mul_rpow_le_of_jZero`, `Consts.lean`). These are the strict bounds at a contact time.
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal

namespace QD.Propagation

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)} {c : Cond} {U : List ℂ} {η : ℝ} {n : ℕ}
  {J ν₀ R' ε₂ εd μ : ℝ} {𝒢 : Finpartition Λ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {δ M₁ : ℝ → ℝ}
  {sJ sF T : ℝ≥0} {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- `μ < ε_d/2` for `μ ≤ μ₀`. -/
lemma mu_lt_half_εDist (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) (hμ : μ ≤ mu0 hy B qStar Cd) :
    μ < εDist hy B qStar Cd / 2 := by
  have h1 := cDist_mul_mu0_le hy B qStar Cd
  have h4 : 0 < cDist hy B * mu0 hy B qStar Cd := mul_pos (cDist_pos hy B) (mu0_pos hy B qStar Cd)
  linarith only [h1, h4, hμ]

/-- **`C_dist a μ + C J^{-0.1} < ε_d`** for `0 ≤ a ≤ 1`, `0 ≤ μ ≤ μ₀` and `J ≥ J₀`. -/
lemma dist_bound_lt (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) (q₀ : ℕ) (further : List (ℕ × ℝ)) (ν₀ : ℝ)
    (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) (hμ0 : 0 ≤ μ) (hμ : μ ≤ mu0 hy B qStar Cd) {a : ℝ} (ha1 : a ≤ 1) :
    cDist hy B * a * μ + cBig hy B qStar Cd ν₀ * J ^ (-0.1 : ℝ) < εDist hy B qStar Cd := by
  have h1 := cDist_mul_mu0_le hy B qStar Cd
  have h2 := cDist_pos hy B
  have h3 := mu0_pos hy B qStar Cd
  have h5 := cBig_mul_rpow_le_of_jZero hy B qStar Cd q₀ further ν₀ ν₀ hJ
  have h6 : cDist hy B * (a * μ) ≤ cDist hy B * (1 * μ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha1 hμ0) h2.le
  have h7 : cDist hy B * μ ≤ cDist hy B * mu0 hy B qStar Cd := mul_le_mul_of_nonneg_left hμ h2.le
  linarith only [h1, h3, h5, h6, h7]

/-- `(h(s_J)/h(s))² ≤ 1` for `s_J ≤ s ≤ s_fin`. -/
lemma height_ratio_sq_le {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) {s : ℝ≥0} (h1 : sJ ≤ s) (h2 : s ≤ sF) :
    (heightLength (1 - (sJ : ℝ)) η / heightLength (1 - (s : ℝ)) η) ^ 2 ≤ 1 := by
  have hpos := hst.pos_of_le (NNReal.coe_le_coe.2 h2)
  have hJpos := hst.pos_of_le (NNReal.coe_le_coe.2 (h1.trans h2))
  have hh0 := QD.Lib.Moment.heightLength_pos hJpos
  have hle := QD.Lib.DoublingScales.heightLength_le (NNReal.coe_le_coe.2 h1) hpos
  exact pow_le_one₀ (div_nonneg hh0.le (hh0.trans_le hle).le) ((div_le_one (hh0.trans_le hle)).2 hle)

/-- **The distances are strictly below `ε_d`** along a tracked path (Step 1 with `μ ≤ μ₀`, `J ≥ J₀`). -/
theorem clauseT_dist (hy : Hyps) (hward : QD.WardPairClaim.Stmt) {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF)
    (hM : 0 < M) {q₀ : ℕ} (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ))
    (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) (hεR : εd ≤ contR0 hy B)
    (hβ : ∀ k : ℕ, ((2 : ℝ) ^ k * heightLength (1 - (sJ : ℝ)) η) ^ (-(0.2 : ℝ)) + εd ≤ contR0 hy B)
    (hεd : εd ≤ εDist hy B qStar Cd) (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ mu0 hy B qStar Cd) :
    ∀ s : ℝ≥0, sJ ≤ s → s ≤ T → ∀ gs : ℂ → Λ → ℂ,
      (∀ z ∈ U, M4.IsStabilityBranch (H s) (walkMatrix c Λ) s z (gs z)) → ∀ z₁ ∈ U, ∀ z₂ ∈ U,
        distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) s z₁ (conj z₂) (mscOf z₁) (mscLowOf z₂) (gs z₁)
            (fun x => conj (gs z₂ x))
            (twoRes (shiftedResolvent (H s) (walkMatrix c Λ) s z₁ (gs z₁))
              (shiftedResolvent (H s) (walkMatrix c Λ) s z₂ (gs z₂))ᴴ) <
          ENNReal.ofReal (εDist hy B qStar Cd) ∧
        distSame (1 - s) η (twoRes (shiftedResolvent (H s) (walkMatrix c Λ) s z₁ (gs z₁))
            (shiftedResolvent (H s) (walkMatrix c Λ) s z₂ (gs z₂)))
            (walkKernel (walkMatrix c Λ) s (mscOf z₁) (mscOf z₂)) < εDist hy B qStar Cd := by
  intro s h1 h2 gs hs z₁ hz₁ z₂ hz₂
  obtain ⟨hd, hs'⟩ := clause_dist hy hward hst hM le_rfl hI hTF hT hεR hβ hεd s h1 h2 gs hs z₁ hz₁ z₂ hz₂
  have k1 := dist_bound_lt hy B qStar Cd q₀ further ν₀ hJ hμ0 hμ (height_ratio_sq_le hst h1 (h2.trans hTF))
  have k2 := dist_bound_lt hy B qStar Cd q₀ further ν₀ hJ hμ0 hμ (le_refl (1 : ℝ))
  rw [mul_one] at k2
  exact ⟨hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (εDist_pos hy B qStar Cd)).2 k2), hs'.trans_lt k1⟩

/-- **The relative error at a real parameter is strictly below `ε_d`** along a tracked path (Corollary 5.12 from the
initial relative error `≤ μ`, with `μ ≤ μ₀`, `J ≥ J₀`). -/
theorem clauseT_relErr (hy : Hyps) (hward : QD.WardPairClaim.Stmt) {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF)
    (hM : 0 < M) {q₀ : ℕ} (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ))
    (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H)
    (hεd : εd ≤ εDist hy B qStar Cd) (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ mu0 hy B qStar Cd) :
    ∀ s : ℝ≥0, sJ ≤ s → s ≤ T → η = 0 → ∀ E : ℝ, U = [(E : ℂ)] →
      relError (walkMatrix c Λ) (1 - s) (realT (cellAverage 𝒢) s E (branchOf (walkMatrix c Λ) (H s) s E))
          (twoRes (resOf (walkMatrix c Λ) (H s) s E) (resOf (walkMatrix c Λ) (H s) s E)ᴴ) <
        ENNReal.ofReal (εDist hy B qStar Cd) := by
  intro s h1 h2 h0 E hU
  have hE : (E : ℂ) ∈ U := by rw [hU]; exact List.mem_singleton_self _
  obtain ⟨-, -, g, -, eg, -, hcore, -, -⟩ := mem_stopSet_branchOf hy hst hM (h2.trans hTF) (hT.1 s h1 h2)
  have hbr : ∀ z ∈ U, M4.IsStabilityBranch (H s) (walkMatrix c Λ) s z (branchOf (walkMatrix c Λ) (H s) s z) :=
    fun z hz => eg z hz ▸ (hcore z hz).1
  obtain ⟨-, hI0⟩ := init_data hy hst hM hI
  have hbr₀ : ∀ z ∈ U, M4.IsStabilityBranch (H sJ) (walkMatrix c Λ) sJ z (branchOf (walkMatrix c Λ) (H sJ) sJ z) :=
    fun z hz => (hI0 z hz).1
  have key := (clause_real hy hward hst hM le_rfl hI hTF hT hεd s h1 h2 _ _ hbr₀ hbr h0 E hU).2.2.2
  have hJ0 := (hI0 (E : ℂ) hE).2.2.2.2.2 h0
  rw [Complex.ofReal_re] at hJ0
  have hC := cBig_mul_rpow_le_of_jZero hy B qStar Cd q₀ further ν₀ ν₀ hJ
  have hm := mu_lt_half_εDist hy B qStar Cd hμ
  have hc0 : 0 ≤ cBig hy B qStar Cd ν₀ * J ^ (-0.1 : ℝ) :=
    mul_nonneg (cBig_pos hy B qStar Cd ν₀).le (Real.rpow_nonneg (by linarith only [hst.two_le]) _)
  calc _ ≤ _ := key
    _ ≤ ENNReal.ofReal μ + ENNReal.ofReal (cBig hy B qStar Cd ν₀ * J ^ (-0.1 : ℝ)) := add_le_add hJ0.2.2 le_rfl
    _ = ENNReal.ofReal (μ + cBig hy B qStar Cd ν₀ * J ^ (-0.1 : ℝ)) := (ENNReal.ofReal_add hμ0 hc0).symm
    _ < ENNReal.ofReal (εDist hy B qStar Cd) :=
      (ENNReal.ofReal_lt_ofReal_iff (εDist_pos hy B qStar Cd)).2 (by linarith only [hC, hm])

end QD.Propagation
