module

public import QD.Proofs.Wide.Char
public import QD.Proofs.Wide.Arith
public import QD.Statements.M14.Shells
public import QD.Lib.L1Shells
public import QD.Lib.SiteNorm

/-!
# Proposition 22.3, Step 4 on the event: `|charπ_t(q) - charΠ_t(q)| ≤ A r^{-β/16 + β/10⁶}` for `|q| ≤ r^{β/80}`

proof of Proposition 22.2. On the events of Corollary 19.5 and Proposition 21.1 (`I⁰ = I' = [a - δ_max, b + δ_max]`): the blocks of
Proposition 21.1
have the imaginary parts `Y(s)` of the shell bounds (`imBlock_eq`), entries of `Y(s)` are at most `K ≤ r^{β/10⁷}`, sites of
`𝖢⁺` are within `l + 1` of `x₀`, and `δ ∑_k ‖w_k‖² ≤ r^{β/10⁶} Z_H` (Corollary 19.5); with `char_bound` this is the claim, the
constant
`A = (l+2)² n (1 + 2C²(l+1)/π)` depending on the number `n` of orbitals of `𝖢⁺`.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral
open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace QD.Wide

variable {M : ℕ}

/-- The integrand of Proposition 21.1. -/
noncomputable def blocksG (χ₁ χ₂ : ℝ → ℝ) (E δ t : ℝ) (q : R3) (DM : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (Gb : ℝ → Site → Site → Matrix (Fin M) (Fin M) ℂ) (x y : Site) (s : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  ((χ₁ ((s - E) / δ) * χ₂ ((s - E) / δ) * Real.exp (-(|t| * quadForm (DM s) q)) : ℝ) : ℂ) •
    ((2 * I)⁻¹ • (Gb s x y - (Gb s y x)ᴴ))

lemma blockMat_smul_apply {S : Finset Site} (c : ℂ) (T : Hil M →L[ℂ] Hil M) (p p' : S × Fin M) :
    QD.Lib.BlockForm.blockMat S (c • T) p p' = ((c • siteBlock M T p.1.1 p'.1.1 : Matrix (Fin M) (Fin M) ℂ)) p.2 p'.2 := by
  simp only [QD.Lib.BlockForm.blockMat, siteBlock, Matrix.smul_apply, Matrix.of_apply, FunLike.coe_smul, Pi.smul_apply,
    inner_smul_right, smul_eq_mul]

/-- **Identification of the integrand** of Proposition 21.1 with the main coefficient times `Y`. -/
lemma blocksG_apply {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {S : Finset Site} {I' : Set ℝ} {χ : ℝ → ℝ} {E δ t : ℝ}
    (hδ : 0 < δ) (hs : ∀ θ, χ θ ≠ 0 → θ ∈ Set.Ioo (-1) 1) (hI : Set.Icc (E - δ) (E + δ) ⊆ I') {q : R3}
    {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Gb : ℝ → Site → Site → Matrix (Fin M) (Fin M) ℂ}
    {Y : ℝ → Matrix (S × Fin M) (S × Fin M) ℂ} (hY : ∀ s ∈ I', IsImBoundaryMatrix Φ s S (Y s))
    (hGb : ∀ s ∈ I', ∀ x y : S, IsBoundaryBlock Φ s x y (Gb s x y)) (k k' : ℕ) (x y : S) (o o' : Fin M) (s : ℝ) :
    blocksG (monomialProfile k χ) (monomialProfile k' χ) E δ t q D Gb x y s o o' =
      mainCoeff χ (fun s => (Real.exp (-(|t| * quadForm (D s) q)) : ℂ)) E δ k k' s * Y s (x, o) (y, o') := by
  by_cases hsI : s ∈ Set.Icc (E - δ) (E + δ)
  · rw [blocksG, Matrix.smul_apply, imBlock_eq (hY s (hI hsI)) (hGb s (hI hsI)) x y o o', mainCoeff, smul_eq_mul]
    push_cast
    ring
  · rw [mainCoeff_eq_zero hδ hs k k' hsI, zero_mul]
    have h0 : χ ((s - E) / δ) = 0 := by
      by_contra h0
      obtain ⟨h1, h2⟩ := hs _ h0
      rw [lt_div_iff₀ hδ] at h1
      rw [div_lt_iff₀ hδ] at h2
      exact hsI ⟨by linarith, by linarith⟩
    simp [blocksG, monomialProfile, h0]

lemma vecNorm2_sq {ι : Type*} [Fintype ι] (u : ι → ℂ) : vecNorm2 u ^ 2 = ∑ i, ‖u i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)

/-- **Step 4 on the event.** -/
theorem char_event (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt)
    (hMeas : UnboundedSpectral.BorelCalculusMeasures.Stmt) (hSh : QD.Shells.Stmt) {H : Mat M} (hH : IsShellSetting H)
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus (hamOp H).closure Φ) {x₀ : Site} {l : ℕ}
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) {C : ℝ} (hC : ∀ θ, |χ θ| ≤ C)
    {j₁ j₂ E δ : ℝ} (hj₁ : -3 ≤ j₁) (hj₂ : j₂ ≤ 3) (hE₁ : j₁ ≤ E - δ) (hE₂ : E + δ ≤ j₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {K : ℝ} (hK1 : 1 ≤ K)
    {Y : ℝ → Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ}
    (hYsb : ShellBoundsWith H Φ x₀ l K (Set.Icc j₁ j₂) Y)
    (hYim : ∀ s ∈ Set.Icc j₁ j₂, IsImBoundaryMatrix Φ s (shellBall x₀ (l + 1)) (Y s))
    {ψ : Hil M} (hψ : IsLocalPreparation M l x₀ ψ) {μ : Measure ℝ} (hμ : IsSpectralMeasureOfCalculus Φ ψ μ)
    {D DM : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hD : Measurable D) (hpsd : ∀ s, (D s).PosSemidef)
    (hDM : ∀ s ∈ Set.Icc (E - δ) (E + δ), DM s = D s)
    {r β : ℝ} (hr : 1 ≤ r) (hβ : 0 < β) (hβ1 : β < 1 / 10) (hKr : K ≤ r ^ (β / 10 ^ 7))
    (hZ : 0 < filterMass Φ χ E δ ψ)
    (hstar : δ * ∑ k ∈ Finset.range (l + 2), vecNorm2 (shellCoeff H x₀ l E δ ψ k) ^ 2 ≤
      r ^ (β / 10 ^ 6) * filterMass Φ χ E δ ψ)
    {Gb : ℝ → Site → Site → Matrix (Fin M) (Fin M) ℂ}
    (hGb : ∀ s ∈ Set.Icc j₁ j₂, ∀ x y : shellBall x₀ (l + 1), IsBoundaryBlock Φ s x y (Gb s x y))
    (t : ℝ) (q : R3) (hq : ‖q‖ ≤ r ^ (β / 80))
    (hBl : ∀ k < l + 2, ∀ k' < l + 2, ∀ x y : shellBall x₀ (l + 1),
      (∀ o o' : Fin M, Integrable fun s => blocksG (monomialProfile k χ) (monomialProfile k' χ) E δ t q D Gb x y s o o') ∧
      matOpNorm ((δ : ℂ) • siteBlock M (upsilonOp Φ (monomialProfile k χ) (monomialProfile k' χ) E δ r q t) x y -
          (cexp (I * (inner ℝ q (r⁻¹ • Site.toE x) : ℂ)) / (Real.pi : ℂ)) •
            Matrix.of fun o o' => ∫ s, blocksG (monomialProfile k χ) (monomialProfile k' χ) E δ t q D Gb x y s o o') ≤
        δ * r ^ (-(β / 16))) :
    ‖charFun (positionLaw Φ χ E δ r t ψ) q - charFun (mixtureComparison Φ μ χ E δ ψ x₀ DM r t) q‖ ≤
      ((l + 2 : ℕ) ^ 2 * Fintype.card (shellBall x₀ (l + 1) × Fin M) * (1 + 2 * C ^ 2 * (l + 1) / Real.pi)) *
        r ^ (-(β / 16) + β / 10 ^ 6) := by
  have hs := support_of_tsupport hsupp
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hI : Set.Icc (E - δ) (E + δ) ⊆ Set.Icc j₁ j₂ := Set.Icc_subset_Icc hE₁ hE₂
  set g : ℝ → ℂ := fun s => (Real.exp (-(|t| * quadForm (D s) q)) : ℂ) with hg
  have hgm : Measurable g := by
    have hQ : Measurable fun s => quadForm (D s) q := by
      unfold quadForm
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    fun_prop
  have hg1 : ∀ s, ‖g s‖ ≤ 1 := fun s => by
    rw [hg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    have h0 : 0 ≤ quadForm (D s) q := by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.1 (hpsd s)).2 (WithLp.ofLp q)
      rw [star_trivial] at h
      exact h
    positivity
  -- Proposition 19.3 (a)
  obtain ⟨hψe, hid⟩ := hSh.1 M H Φ hH hΦ x₀ l E δ K j₁ j₂ hδ hδ1 hK1 hj₁ hE₁ hE₂ hj₂ Y hYsb ψ hψ
  have hsh := (hid (fun θ => (χ θ : ℂ)) g (by fun_prop) hgm ⟨C, fun θ => by rw [Complex.norm_real]; exact hC θ⟩
    ⟨1, hg1⟩ (fun θ hθ => by
      have h := hs θ (fun h0 => hθ (by rw [h0, Complex.ofReal_zero]))
      constructor <;> nlinarith [h.1, h.2]) ).2
  -- entries of `Y`
  have hYK : ∀ s ∈ Set.Icc (E - δ) (E + δ), ∀ p p', ‖Y s p p'‖ ≤ K := fun s hs' p p' =>
    (QD.Lib.EntryOpNorm.norm_entry_le (Y s) p p').trans (hYsb.2.1.2.1 s (hI hs')).2
  set e : ℝ := δ * r ^ (-(β / 16)) + ‖q‖ * (l + 1) / r / Real.pi * (2 * δ * (C ^ 2 * K)) with he
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have he0 : 0 ≤ e := by positivity
  have hint : ∀ k ∈ Finset.range (l + 2), ∀ k' ∈ Finset.range (l + 2), ∀ p p' : shellBall x₀ (l + 1) × Fin M,
      Integrable fun s => mainCoeff χ g E δ k k' s * Y s p p' := by
    intro k hk k' hk' p p'
    have h := (hBl k (Finset.mem_range.1 hk) k' (Finset.mem_range.1 hk') p.1 p'.1).1 p.2 p'.2
    simp only [blocksG_apply hδ hs hI hYim hGb] at h
    exact h
  have hent : ∀ k < l + 2, ∀ k' < l + 2, ∀ p p' : shellBall x₀ (l + 1) × Fin M,
      ‖QD.Lib.BlockForm.blockMat (shellBall x₀ (l + 1)) ((δ : ℂ) • upsilonOp Φ (monomialProfile k χ) (monomialProfile k' χ) E δ r q t) p p' -
        (cexp (I * (inner ℝ q (r⁻¹ • Site.toE x₀) : ℂ)) / (Real.pi : ℂ)) *
          ∫ s, mainCoeff χ g E δ k k' s * Y s p p'‖ ≤ e := by
    intro k hk k' hk' p p'
    rw [blockMat_smul_apply]
    refine entry_error _ _ q r hr0 p.1.1 x₀ (hBl k hk k' hk' p.1 p'.1).2 p.2 p'.2 _
      (blocksG_apply hδ hs hI hYim hGb k k' p.1 p'.1 p.2 p'.2)
      (norm_integral_main_le hδ hC hs hg1 k k' _ fun s hs' => hYK s hs' p p') ?_
    refine (QD.Lib.SiteNorm.dist_toE_le _ _).trans ?_
    have := QD.Lib.L1Shells.mem_shellBall.1 p.1.2
    exact_mod_cast this
  have hcb := char_bound hAlg hMeas hH hΦ hχ hsupp hC hδ hψe hμ hD hpsd hDM r t q hZ hsh hint he0 hent
  refine hcb.trans ?_
  -- bookkeeping
  have hSw : ∑ k ∈ Finset.range (l + 2), ∑ p, ‖shellCoeff H x₀ l E δ ψ k p‖ ^ 2 =
      ∑ k ∈ Finset.range (l + 2), vecNorm2 (shellCoeff H x₀ l E δ ψ k) ^ 2 := by
    simp only [vecNorm2_sq]
  rw [hSw]
  set W := ∑ k ∈ Finset.range (l + 2), vecNorm2 (shellCoeff H x₀ l E δ ψ k) ^ 2
  set Z := filterMass Φ χ E δ ψ
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => by positivity
  have hqK : K * ‖q‖ / r ≤ r ^ (-(β / 16)) := by
    have h1 : K * ‖q‖ ≤ r ^ (β / 10 ^ 7) * r ^ (β / 80) := mul_le_mul hKr hq (norm_nonneg _) (by positivity)
    rw [div_le_iff₀ hr0]
    refine h1.trans ?_
    rw [← Real.rpow_add hr0]
    calc r ^ (β / 10 ^ 7 + β / 80) ≤ r ^ (-(β / 16) + 1) := rpow_le_rpow_of_le hr (by nlinarith)
      _ = r ^ (-(β / 16)) * r := by rw [Real.rpow_add hr0, Real.rpow_one]
  have he' : e ≤ δ * ((1 + 2 * C ^ 2 * (l + 1) / Real.pi) * r ^ (-(β / 16))) := by
    rw [he]
    have hpi := Real.pi_pos
    have h2 : ‖q‖ * (l + 1) / r / Real.pi * (2 * δ * (C ^ 2 * K)) =
        δ * (2 * C ^ 2 * (l + 1) / Real.pi) * (K * ‖q‖ / r) := by
      field_simp
    rw [h2]
    have h3 : 0 ≤ δ * (2 * C ^ 2 * (l + 1) / Real.pi) := by positivity
    calc δ * r ^ (-(β / 16)) + δ * (2 * C ^ 2 * (l + 1) / Real.pi) * (K * ‖q‖ / r)
        ≤ δ * r ^ (-(β / 16)) + δ * (2 * C ^ 2 * (l + 1) / Real.pi) * r ^ (-(β / 16)) := by gcongr
      _ = _ := by ring
  have hZW : W ≤ r ^ (β / 10 ^ 6) * Z / δ := by
    rw [le_div_iff₀ hδ, mul_comm]
    exact hstar
  set A := (1 + 2 * C ^ 2 * (l + 1) / Real.pi)
  have hA : 0 ≤ A := by positivity
  calc Z⁻¹ * ((l + 2 : ℕ) ^ 2 * (e * Fintype.card (shellBall x₀ (l + 1) × Fin M) * W))
      ≤ Z⁻¹ * ((l + 2 : ℕ) ^ 2 * ((δ * (A * r ^ (-(β / 16)))) * Fintype.card (shellBall x₀ (l + 1) × Fin M) * (r ^ (β / 10 ^ 6) * Z / δ))) := by
        gcongr
    _ = ((l + 2 : ℕ) ^ 2 * Fintype.card (shellBall x₀ (l + 1) × Fin M) * A) * (r ^ (-(β / 16)) * r ^ (β / 10 ^ 6)) *
          (Z⁻¹ * Z) * (δ * δ⁻¹) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hZ.ne', mul_inv_cancel₀ hδ.ne', mul_one, mul_one, ← Real.rpow_add hr0]

end QD.Wide
