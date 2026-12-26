module

public import QD.Lib.RowsTestCore.Net
public import QD.Lib.RowsTestCore.Pair
public import QD.Lib.RowsTestCore.Sizes
public import QD.Lib.RowsTestCore.ImG
public import QD.Lib.PositiveUnique

/-!
# Lemma 18.6, Step 3: the event of the lemma from the bounds on the nets (proof of Lemma 18.6)

* `errVal`: the difference of the two sides of (18.12) without the error term, for given resolvents and inputs; it is a
  form `⟨ψ₂, Q ψ₁⟩` (`errVal_form`), and at a pair of fixed inputs it is `r^{-2}` times the martingale part plus the integral of
  the drift (`errVal_eq_mart`, "Integrating (18.15) gives (18.12) on the nets").
* `test_of_net`: on the event of §18, a bound `β` of `errVal` at the net inputs gives the event of Lemma 18.6 with
  `2 β R ≤ C_t J^{-0.1}` (every input with `U(ψ) = 1` has `‖ψ‖² ≤ R`; the branches at `s_b` and at time one are the selected
  upper solutions).
-/

@[expose] public section

open scoped Matrix NNReal ComplexOrder

namespace QD.Lib.RowsTestCore

open QD.M13 (rowPair signedRes)
open QD.Lib.DiagonalForms (atSite)

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The difference of the two sides of (18.12) without the error term. -/
noncomputable def errVal (r τb : ℝ) (S : Matrix Λ Λ ℝ) (G1₂ G1₁ Gb₂ Gb₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (Xbar : Matrix Λ Λ ℂ) (fr : Λ → ℂ) (ψ₂ ψ₁ : Λ × Fin M → ℂ) : ℂ :=
  ((r ^ 2)⁻¹ : ℂ) * rowPair (rowVector G1₂ G1₁ ψ₂ ψ₁) fr - ((r ^ 2)⁻¹ : ℂ) * rowPair (rowVector Gb₂ Gb₁ ψ₂ ψ₁) fr -
    (τb : ℂ) * rowPair (rowVector Gb₂ Gb₁ ψ₂ ψ₁) (cplx S *ᵥ (((r ^ 2)⁻¹ : ℂ) • (Xbar *ᵥ fr)))

/-- The matrix of the form `errVal`. -/
noncomputable def errMat (r τb : ℝ) (S : Matrix Λ Λ ℝ) (G1₂ G1₁ Gb₂ Gb₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (Xbar : Matrix Λ Λ ℂ) (fr : Λ → ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  ((r ^ 2)⁻¹ : ℂ) • (∑ x, fr x • (G1₂ * siteProj M x * G1₁)) - ((r ^ 2)⁻¹ : ℂ) • (∑ x, fr x • (Gb₂ * siteProj M x * Gb₁)) -
    (τb : ℂ) • (∑ x, (cplx S *ᵥ (((r ^ 2)⁻¹ : ℂ) • (Xbar *ᵥ fr))) x • (Gb₂ * siteProj M x * Gb₁))

lemma errVal_form (r τb : ℝ) (S : Matrix Λ Λ ℝ) (G1₂ G1₁ Gb₂ Gb₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (Xbar : Matrix Λ Λ ℂ) (fr : Λ → ℂ) (ψ₂ ψ₁ : Λ × Fin M → ℂ) :
    errVal r τb S G1₂ G1₁ Gb₂ Gb₁ Xbar fr ψ₂ ψ₁ = star ψ₂ ⬝ᵥ (errMat r τb S G1₂ G1₁ Gb₂ Gb₁ Xbar fr *ᵥ ψ₁) := by
  unfold errVal errMat
  rw [rowPair_rowVector, rowPair_rowVector, rowPair_rowVector, Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub,
    dotProduct_sub, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- **Integrating the cancellation**: at fixed inputs, `errVal` is `r^{-2}` times the martingale part plus the integral of the
drift. -/
lemma errVal_eq_mart (r : ℝ) (D : Pair Λ M) (G₂ G₁ : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    errVal r (1 - D.sb) D.S (G₂ 1) (G₁ 1) (G₂ D.sb) (G₁ D.sb) (D.Xb G₂ G₁) D.fr D.ψ₂ D.ψ₁ =
      ((r ^ 2)⁻¹ : ℂ) * (D.mart G₂ G₁ + timeIntegral (fun s => D.drift G₂ G₁ s) D.sb 1) := by
  unfold errVal Pair.mart
  have hft : D.ft G₂ G₁ D.sb = D.fr + ((1 - D.sb : ℝ) : ℂ) • (cplx D.S *ᵥ (D.Xb G₂ G₁ *ᵥ D.fr)) := by
    unfold Pair.ft adaptedTest
    rw [Matrix.mulVec_mulVec]
  rw [hft, rowPair_add, rowPair_smul, Matrix.mulVec_smul, rowPair_smul]
  simp only [Pair.Y]
  ring

/-- A stability branch at an upper parameter is the selected upper solution. -/
lemma branch_eq_upSel (hM : 0 < M) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ}
    (hz : 0 < z.im) {g : Λ → ℂ} (hg : M4.IsStabilityBranch H (walkMatrix c Λ) t z g) :
    g = upSel (walkMatrix c Λ) t z H :=
  (upSel_eq hM hc hdeg hH ht0 ht1 (hg.resolve_right fun h => hz.ne' h.1)).symm


/-- **The event of Lemma 18.6 from the bounds at the net inputs**. -/
theorem test_of_net {p : M9.Params} {κ : M13.RowsConstants} {μ : ℝ} {c : Cond} (hc : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {j : ℕ} (hM : 0 < M) [Nonempty Λ] {r E Ct ν₁ ν₂ β : ℝ}
    {𝒢 : Finpartition Λ} {𝓛 : List (ℝ × ℝ × List ℂ)} {Ta : Finset ℝ≥0} {Lf : List (EuclideanSpace ℝ (Fin 3) → ℝ)}
    {Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : ∀ s, (Hs s).IsHermitian)
    (hRE : M13.RowsEvent p κ μ c M j Λ ⌈r ^ 4⌉₊ 𝒢 𝓛 Ta Hs) (h0 : (E, 0, [(E : ℂ)]) ∈ 𝓛) (hJ : 1 ≤ lengthJ M p.B j)
    {N : Finset (EuclideanSpace ℂ (Fin M))} (hN : QD.IsSphereNet M (1 / 4) N) (hβ : 0 ≤ β)
    (hfin : 2 * β * lengthJ M p.B j ^ p.ν₀ ≤ Ct * lengthJ M p.B j ^ (-0.1 : ℝ))
    (hent : ∀ e ∈ 𝓛, 0 < e.2.1 → ∀ z ∈ e.2.2, z.im = e.2.1)
    (hsb : ∀ e ∈ 𝓛, 0 < e.2.1 → r ^ 2 * e.2.1 ≤ lengthJ M p.B j ^ ν₁ → lastTime r (lengthJ M p.B j) ν₂ e.2.1 ≤ 1)
    (hnet : ∀ e ∈ 𝓛, 0 < e.2.1 → lengthJ M p.B j ^ (-ν₁) ≤ r ^ 2 * e.2.1 → r ^ 2 * e.2.1 ≤ lengthJ M p.B j ^ ν₁ →
      ∀ z₁ ∈ e.2.2, ∀ z₂ ∈ e.2.2, r ^ 2 * (|z₁.re - E| + |z₂.re - E|) ≤ 2 * lengthJ M p.B j ^ ν₁ → ∀ up₁ up₂ : Bool,
      ∀ f ∈ Lf, ∀ x₀ y : Λ, ∀ w₂ ∈ N, ∀ w₁ ∈ N,
        ‖errVal r (lastTau r (lengthJ M p.B j) ν₂ e.2.1) (walkMatrix c Λ)
          (rawG (walkMatrix c Λ) Hs z₂ up₂ 1) (rawG (walkMatrix c Λ) Hs z₁ up₁ 1)
          (rawG (walkMatrix c Λ) Hs z₂ up₂ (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal)
          (rawG (walkMatrix c Λ) Hs z₁ up₁ (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal)
          (continuation (walkMatrix c Λ) (1 - ((lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal : ℝ))
            (twoRes (rawG (walkMatrix c Λ) Hs z₂ up₂ (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal)
              (rawG (walkMatrix c Λ) Hs z₁ up₁ (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal)))
          (fun x => ((sampleScaled r f x.1 : ℝ) : ℂ)) (atSite x₀ w₂.ofLp) (atSite y w₁.ofLp)‖ ≤ β) :
    M13.RowsTestEvent p Ct ν₁ ν₂ c M j Λ r E 𝓛 Lf Hs := by
  unfold M13.RowsTestEvent
  dsimp only
  intro gE hgE e he hη hlo hhi z₁ hz₁ z₂ hz₂ hre up₁ up₂ gb g1 hgb hg1 f hf x₀ y ψ₂ ψ₁ hψ₂ hψ₁ hU₁ hU₂
  have hzi : ∀ z ∈ e.2.2, 0 < z.im := fun z hz => (hent e he hη z hz).symm ▸ hη
  have hsb1 : (((lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    rw [Real.coe_toNNReal']
    exact max_le (hsb e he hη hhi) zero_le_one
  rw [branch_eq_upSel hM hc hdeg (hH _) (NNReal.coe_nonneg _) hsb1 (hzi z₁ hz₁) (hgb z₁ hz₁),
    branch_eq_upSel hM hc hdeg (hH _) (NNReal.coe_nonneg _) hsb1 (hzi z₂ hz₂) (hgb z₂ hz₂),
    branch_eq_upSel hM hc hdeg (hH _) zero_le_one le_rfl (hzi z₁ hz₁) (hg1 z₁ hz₁),
    branch_eq_upSel hM hc hdeg (hH _) zero_le_one le_rfl (hzi z₂ hz₂) (hg1 z₂ hz₂)]
  -- the crude bounds at `s_J` for the given positive branch
  have htJ := coe_timeOf hJ
  obtain ⟨-, hinitE, -, -, -⟩ := hRE _ h0
  simp only [ite_true] at hinitE
  obtain ⟨-, -, g, hg, hcr, -⟩ := hinitE
  have hg' : IsPositiveBranch (Hs (timeOf (lengthJ M p.B j)).toNNReal) (walkMatrix c Λ)
      (((timeOf (lengthJ M p.B j)).toNNReal : ℝ≥0) : ℝ) E g := by
    rw [htJ]; exact hg
  have hgg := QD.Lib.PositiveUnique.positiveBranch_unique hM (hH _) hc hdeg (NNReal.coe_nonneg _) hgE hg'
  subst hgg
  have hlo' : ∀ x, Matrix.PosSemidef (matImPart (block (shiftedResolvent (Hs (timeOf (lengthJ M p.B j)).toNNReal)
      (walkMatrix c Λ) (((timeOf (lengthJ M p.B j)).toNNReal : ℝ≥0) : ℝ) (E : ℂ) gE) x x) -
        (((lengthJ M p.B j ^ p.ν₀)⁻¹ : ℝ) : ℂ) • 1) := by
    rw [htJ]; exact fun x => (hcr.2.1 x).1
  have hJ0 : 0 < lengthJ M p.B j := zero_lt_one.trans_le hJ
  have hR : 0 < lengthJ M p.B j ^ p.ν₀ := Real.rpow_pos_of_pos hJ0 _
  rw [eq_atSite hψ₂] at hU₂ ⊢
  rw [eq_atSite hψ₁] at hU₁ ⊢
  have hn₂ := sq_le_of_rowForm_eq_one hJ0 hR (hlo' x₀) _ hU₂
  have hn₁ := sq_le_of_rowForm_eq_one hJ0 hR (hlo' y) _ hU₁
  have key : ‖errVal r (lastTau r (lengthJ M p.B j) ν₂ e.2.1) (walkMatrix c Λ)
      (rawG (walkMatrix c Λ) Hs z₂ up₂ 1) (rawG (walkMatrix c Λ) Hs z₁ up₁ 1)
      (rawG (walkMatrix c Λ) Hs z₂ up₂ (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal)
      (rawG (walkMatrix c Λ) Hs z₁ up₁ (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal)
      (continuation (walkMatrix c Λ) (1 - ((lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal : ℝ))
        (twoRes (rawG (walkMatrix c Λ) Hs z₂ up₂ (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal)
          (rawG (walkMatrix c Λ) Hs z₁ up₁ (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal)))
      (fun x => ((sampleScaled r f x.1 : ℝ) : ℂ)) (atSite x₀ (fun o => ψ₂ (x₀, o))) (atSite y (fun o => ψ₁ (y, o)))‖ ≤
      Ct * lengthJ M p.B j ^ (-0.1 : ℝ) := by
    rw [errVal_form, form_atSite]
    refine (form_le_of_net hN _ hβ (fun w hw w' hw' => ?_) _ _).trans ?_
    · have h := hnet e he hη hlo hhi z₁ hz₁ z₂ hz₂ hre up₁ up₂ f hf x₀ y w hw w' hw'
      rwa [errVal_form, form_atSite] at h
    · have h1 : √(∑ o, ‖ψ₂ (x₀, o)‖ ^ 2) * √(∑ o, ‖ψ₁ (y, o)‖ ^ 2) ≤ lengthJ M p.B j ^ p.ν₀ := by
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        calc _ ≤ √(lengthJ M p.B j ^ p.ν₀ * lengthJ M p.B j ^ p.ν₀) :=
              Real.sqrt_le_sqrt (mul_le_mul hn₂ hn₁ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hR.le)
          _ = _ := Real.sqrt_mul_self hR.le
      refine le_trans ?_ hfin
      rw [mul_assoc 2 β, mul_assoc 2 β]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hβ) zero_le_two
  exact key

end QD.Lib.RowsTestCore
