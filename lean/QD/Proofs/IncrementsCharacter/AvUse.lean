module

public import QD.Proofs.IncrementsCharacter.Square
public import QD.Proofs.IncrementsCharacter.Sums
public import QD.Statements.M15.AvNormClaim

/-!
# Lemma 20.5: the passage from the origin to the site of `ψ₂`

`‖X ψ‖² ≤ ∑_o ‖X e_{y,o}‖²` for a unit vector `ψ` at the site `y`; by translation
invariance (x.av-norm) the average of the column at `y` of `X = B · e^{-ir²tH}F₂(H)` is its averaged norm, which is at most
`(sup |χ₂|)² ‖B‖²_av`.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace QD.IncrementsCharacter

open QD.Lib.ColumnParseval QD.Lib.MatrixCalculus QD.Lib.ResolventLimit

variable {M : ℕ}

lemma inner_basis_shift (x y v : Site) (o o' : Fin M) :
    ⟪basisVec x o, (basisVec y o' : Hil M)⟫_ℂ = ⟪basisVec (x + v) o, (basisVec (y + v) o' : Hil M)⟫_ℂ := by
  classical
  have h : ∀ (x y : Site) (o o' : Fin M), ⟪basisVec x o, (basisVec y o' : Hil M)⟫_ℂ =
      if x = y ∧ o = o' then 1 else 0 := by
    intro x y o o'
    rw [inner_basisVec_left, basisVec, lp.single_apply, Pi.single_apply]
    simp only [Prod.mk.injEq]
  rw [h, h]
  simp only [add_left_inj]

/-- **The bound at the site of `ψ`** for a product of two covariant families of operators. -/
lemma integral_apply_le (hAv : AvNormClaim.Stmt) {μc : Measure Cond} {cstar : ℝ} {Rdep : ℕ}
    (hlaw : IsAdmissibleLaw μc cstar Rdep) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Ω → Cond} {H : Ω → Mat M} (hc : P.map c = μc) (hH : IsConditionalHamiltonian M P c H)
    (hgood : ∀ᵐ w ∂P, QD.Lib.ResolventLimit.Good (H w)) (B S : Mat M → Hil M →L[ℂ] Hil M) (hBm : EntryMeasurable B)
    (hSm : EntryMeasurable S) (θ : Site → ℂ) (hθ : ∀ v, ‖θ v‖ = 1)
    (hBcov : ∀ (v : Site) (h : Mat M), QD.Lib.ResolventLimit.Good h → ∀ a b : Site × Fin M,
      ⟪basisVec a.1 a.2, B (shiftH v h) (basisVec b.1 b.2)⟫_ℂ =
        θ v * ⟪basisVec (a.1 + v) a.2, B h (basisVec (b.1 + v) b.2)⟫_ℂ)
    (hScov : ∀ (v : Site) (h : Mat M), QD.Lib.ResolventLimit.Good h → ∀ a b : Site × Fin M,
      ⟪basisVec a.1 a.2, S (shiftH v h) (basisVec b.1 b.2)⟫_ℂ =
        ⟪basisVec (a.1 + v) a.2, S h (basisVec (b.1 + v) b.2)⟫_ℂ)
    {bB bS : ℝ} (hBb : ∀ h, ‖B h‖ ≤ bB) (hSb : ∀ h, ‖S h‖ ≤ bS) (y : Site) (ψ : Hil M) (hψ : ‖ψ‖ = 1)
    (hs : ∀ a, ψ a ≠ 0 → a.1 = y) :
    Integrable (fun w => ‖B (H w) (S (H w) ψ)‖ ^ 2) P ∧
      ∫ w, ‖B (H w) (S (H w) ψ)‖ ^ 2 ∂P ≤ M * bS ^ 2 * ∫ w, colv (B (H w)) ∂P := by
  have hHm : Measurable H := hH.2.1
  have hbS : 0 ≤ bS := (norm_nonneg _).trans (hSb 0)
  have hbB : 0 ≤ bB := (norm_nonneg _).trans (hBb 0)
  have hXm : EntryMeasurable fun h => B h ∘L S h := hBm.comp hSm
  have hXb : ∀ h, ‖B h ∘L S h‖ ≤ bB * bS := fun h =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hBb h) (hSb h) (norm_nonneg _) hbB)
  have hint : Integrable (fun w => ‖B (H w) (S (H w) ψ)‖ ^ 2) P := by
    refine Integrable.of_bound ((measurable_norm_sq_apply hXm ψ).comp hHm).aestronglyMeasurable
      ((bB * bS) ^ 2) (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) (((B (H w) ∘L S (H w)).le_opNorm ψ).trans ?_) 2
    rw [hψ, mul_one]
    exact hXb _
  refine ⟨hint, ?_⟩
  have hM : (M : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    intro h
    subst h
    have h0 : ψ = 0 := by
      ext a
      exact a.2.elim0
    rw [h0, norm_zero] at hψ
    exact zero_ne_one hψ
  obtain ⟨-, hb, hcc, hd⟩ := hAv μc cstar Rdep hlaw M Ω P c H inferInstance hc hH
  set T : Cond × Mat M → Hil M →L[ℂ] Hil M := fun s => B s.2 with hT
  set T₁ : Cond × Mat M → Hil M →L[ℂ] Hil M := fun _ => ContinuousLinearMap.id ℂ (Hil M) with hT₁
  set T₂ : Cond × Mat M → Hil M →L[ℂ] Hil M := fun s => S s.2 with hT₂
  have meas : ∀ X : Mat M → Hil M →L[ℂ] Hil M, EntryMeasurable X → ∀ x z : Site,
      Measurable fun s : Cond × Mat M => siteBlock M (X s.2) x z := fun X hX x z =>
    Measurable.of_eval fun o => Measurable.of_eval fun o' => (hX (x, o) (z, o')).comp measurable_snd
  have c₁ : ∃ θ : Site → ℂ, (∀ v, ‖θ v‖ = 1) ∧ ∀ v : Site, ∀ᵐ w ∂P, ∀ x z : Site,
      siteBlock M (T₁ (translate v (c w), fun a b => H w (a.1 + v, a.2) (b.1 + v, b.2))) x z =
        θ v • siteBlock M (T₁ (c w, H w)) (x + v) (z + v) := by
    refine ⟨fun _ => 1, fun _ => norm_one, fun v => ae_of_all _ fun w x z => ?_⟩
    ext o o'
    rw [one_smul]
    exact inner_basis_shift x z v o o'
  have c₀ : ∃ θ : Site → ℂ, (∀ v, ‖θ v‖ = 1) ∧ ∀ v : Site, ∀ᵐ w ∂P, ∀ x z : Site,
      siteBlock M (T (translate v (c w), fun a b => H w (a.1 + v, a.2) (b.1 + v, b.2))) x z =
        θ v • siteBlock M (T (c w, H w)) (x + v) (z + v) := by
    refine ⟨θ, hθ, fun v => hgood.mono fun w g x z => ?_⟩
    ext o o'
    exact hBcov v (H w) g (x, o) (z, o')
  have c₂ : ∃ θ : Site → ℂ, (∀ v, ‖θ v‖ = 1) ∧ ∀ v : Site, ∀ᵐ w ∂P, ∀ x z : Site,
      siteBlock M (T₂ (translate v (c w), fun a b => H w (a.1 + v, a.2) (b.1 + v, b.2))) x z =
        θ v • siteBlock M (T₂ (c w, H w)) (x + v) (z + v) := by
    refine ⟨fun _ => 1, fun _ => norm_one, fun v => hgood.mono fun w g x z => ?_⟩
    ext o o'
    rw [one_smul]
    exact hScov v (H w) g (x, o) (z, o')
  have hfin : (∀ᵐ w ∂P, Summable fun x : Site => hsNorm (siteBlock M (T (c w, H w)) x 0) ^ 2) ∧
      Integrable (fun w => (M : ℝ)⁻¹ * ∑' x : Site, hsNorm (siteBlock M (T (c w, H w)) x 0) ^ 2) P := by
    refine ⟨ae_of_all _ fun w => (hasSum_column _ 0).summable, ?_⟩
    simp only [hT, colv_eq]
    exact (integrable_colv (μ := P) (T := fun w => B (H w)) (fun a b => (hBm a b).comp hHm) fun w => hBb (H w))
  obtain ⟨hfin₃, hsq⟩ := hd T₁ T T₂ 1 bS (meas _ fun a b => measurable_const) (meas B hBm) (meas S hSm) c₁ c₀ c₂
    (ae_of_all _ fun _ => ContinuousLinearMap.norm_id_le) (ae_of_all _ fun w => hSb (H w)) hfin
  have e₃ : (fun s : Cond × Mat M => T₁ s ∘L T s ∘L T₂ s) = fun s => B s.2 ∘L S s.2 := by
    funext s
    rw [hT₁, hT, hT₂]
    exact ContinuousLinearMap.id_comp _
  rw [e₃] at hfin₃ hsq
  have c₃ : ∃ θ : Site → ℂ, (∀ v, ‖θ v‖ = 1) ∧ ∀ v : Site, ∀ᵐ w ∂P, ∀ x z : Site,
      siteBlock M ((fun s : Cond × Mat M => B s.2 ∘L S s.2)
          (translate v (c w), fun a b => H w (a.1 + v, a.2) (b.1 + v, b.2))) x z =
        θ v • siteBlock M ((fun s : Cond × Mat M => B s.2 ∘L S s.2) (c w, H w)) (x + v) (z + v) :=
    (hb T T₂ c₀ c₂).2
  have hy := ((hcc _ (meas _ hXm) c₃ hfin₃).1 y).2
  have hav : avNormSq P (fun w => B (H w) ∘L S (H w)) ≤ bS ^ 2 * avNormSq P fun w => B (H w) := by
    have h0 : ∀ X : Ω → Hil M →L[ℂ] Hil M, 0 ≤ avNormSq P X := fun X =>
      integral_nonneg fun w => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (tsum_nonneg fun _ => sq_nonneg _)
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    rw [one_mul, mul_pow, Real.sq_sqrt (h0 _), Real.sq_sqrt (h0 _)] at h
    exact h
  have eav : (avNormSq P fun w => B (H w)) = ∫ w, colv (B (H w)) ∂P := by
    simp only [avNormSq, colv_eq]
  have hint' : Integrable (fun w => (M : ℝ) *
      ((M : ℝ)⁻¹ * ∑' x : Site, hsNorm (siteBlock M (B (H w) ∘L S (H w)) x y) ^ 2)) P :=
    (((hcc _ (meas _ hXm) c₃ hfin₃).1 y).1.2).const_mul _
  have hle : ∀ w, ‖B (H w) (S (H w) ψ)‖ ^ 2 ≤ (M : ℝ) *
      ((M : ℝ)⁻¹ * ∑' x : Site, hsNorm (siteBlock M (B (H w) ∘L S (H w)) x y) ^ 2) := by
    intro w
    rw [← mul_assoc, mul_inv_cancel₀ hM, one_mul, tsum_col]
    exact norm_sq_apply_le_of_site (B (H w) ∘L S (H w)) y hψ hs
  refine (integral_mono hint hint' hle).trans ?_
  rw [integral_const_mul, mul_assoc, ← eav]
  exact mul_le_mul_of_nonneg_left (hy.le.trans hav) (Nat.cast_nonneg _)

end QD.IncrementsCharacter
