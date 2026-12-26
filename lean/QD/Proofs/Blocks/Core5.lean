module

public import QD.Proofs.Blocks.Core4

/-!
# Proposition 21.1, the deterministic core as an operator-norm bound

The sup over unit `u, v` (`QD.Lib.OpNormBilin.matOpNorm_le_of_bilin`) of `core_form`, with the
step-2 bound `hP` supplied by `energy_bound` at every energy of `[a, b]`.
-/

@[expose] public section

open MeasureTheory Complex QD.Lib.DiagonalResolvent UnboundedSpectral QD.Lib.OpNormBilin QD.Lib.DMGood
open scoped InnerProductSpace ComplexConjugate Matrix RealInnerProductSpace ContDiff

namespace QD.Blocks

variable {M : ℕ} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

/-- The bound of `core_form`, with `e₂ = errE2 …`. -/
noncomputable def coreBnd (δ δ' εi K L Cχ Cd R e₂ : ℝ) : ℝ :=
  δ * εi + 2 * δ * (Cχ ^ 2 * (K * (2 * L + 1))) * sF1 / (R * sF) +
    2 * Real.pi * (∫ θ, window θ ^ 2) / sF *
      ((δ / δ' / 2 + 1 / 2) * (Cd ^ 2 * (δ' / δ) ^ 2 * (K * (2 * L + 3) * δ) +
          Cd ^ 2 * (δ' / δ) ^ 2 * (K * (2 * L + 3) * δ)) +
        (Cχ ^ 2 * (K * (2 * L * δ + δ')) + Cχ ^ 2 * (K * (2 * L * δ + δ'))) / (2 * (δ / δ'))) +
    2 * Real.pi / (sF * δ') * (Cχ ^ 2 * (δ' * e₂) * (2 * δ * L))

lemma form_block_eq (S : Matrix (Fin M) (Fin M) ℂ) (δ : ℝ) (c : ℂ) {g : ℝ → Matrix (Fin M) (Fin M) ℂ}
    (hg : ∀ o o', Integrable fun s => g s o o') (u v : Fin M → ℂ) :
    star u ⬝ᵥ (((δ : ℂ) • S - c • Matrix.of fun o o' => ∫ s, g s o o') *ᵥ v) =
      (δ : ℂ) * (star u ⬝ᵥ (S *ᵥ v)) - c * ∫ s, star u ⬝ᵥ (g s *ᵥ v) := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, form_integral hg]

/-- **The deterministic core**: on the resolvent event, with the Proposition 20.1 increments and sums and the
Proposition 21.4 clauses at
every energy of `[a, b]`, the block of `δΥ_q(t)` minus the conclusion's main term is at most any `B ≥ coreBnd …`. -/
theorem core_block (hAlg : BorelCalculusAlgebra.Stmt) (hMeas : BorelCalculusMeasures.Stmt) (hFrz : QD.Freeze.Stmt)
    {H : Mat M} (hΦ : IsBorelCalculus (hamOp H).closure Φ)
    {a' b' a b K Csupp : ℝ} {r : ℕ} (hr : 0 < r) (hK : 0 ≤ K) (hres : ResGood a' b' K Csupp M r H)
    {x y : Site} (hx : Site.norm x ≤ Csupp * r) (hy : Site.norm y ≤ Csupp * r)
    {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁) (hχ₁c : HasCompactSupport χ₁) (hχ₂ : ContDiff ℝ ∞ χ₂)
    (hχ₂c : HasCompactSupport χ₂) {Cχ Cd L : ℝ} (hL0 : 0 ≤ L)
    (hC₁ : ∀ θ, |χ₁ θ| ≤ Cχ) (hC₂ : ∀ θ, |χ₂ θ| ≤ Cχ) (hD₁ : ∀ θ, |deriv χ₁ θ| ≤ Cd) (hD₂ : ∀ θ, |deriv χ₂ θ| ≤ Cd)
    (hL₁ : tsupport χ₁ ⊆ Set.Icc (-L) L) (hL₂ : tsupport χ₂ ⊆ Set.Icc (-L) L)
    {E δ δ' : ℝ} (hδ' : 0 < δ') (hδδ' : δ' ≤ δ)
    (hadm : ∀ θ ∈ tsupport χ₁ ∪ tsupport χ₂, E + δ * θ ∈ Set.Icc a b)
    (ha : a' + δ' ≤ a) (hb : b + 2 * δ' ≤ b') (hab : a ≤ b)
    {q : R3} {t : ℝ} {R εi : ℝ} (hR : 0 < R) (hεi : 0 ≤ εi)
    (hinc : ∀ t', |t - t'| ≤ R / ((r : ℝ) ^ 2 * δ') →
      matOpNorm (siteBlock M (upsilonOp Φ χ₁ χ₂ E δ r q t' - upsilonOp Φ χ₁ χ₂ E δ r q t) x y) ≤ εi)
    {DM : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Gb : ℝ → Site → Site → Matrix (Fin M) (Fin M) ℂ}
    {g : ℝ → Matrix (Fin M) (Fin M) ℂ} (hg : ∀ o o', Integrable fun s => g s o o')
    (hgdef : ∀ s, g s = ((χ₁ ((s - E) / δ) * χ₂ ((s - E) / δ) * Real.exp (-(|t| * quadForm (DM s) q)) : ℝ) : ℂ) •
      ((2 * I)⁻¹ • (Gb s x y - (Gb s y x)ᴴ)))
    {ρ h T εN sfar Qb Rf : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hh1 : h ≤ 1) (hrr : 1 ≤ (r : ℝ) ^ 2 * δ') (ht : |t| ≤ T)
    {qk : R3} (hq : ‖q - qk‖ ≤ h) (hQ : ‖q‖ ≤ Qb)
    (hux : ‖(r : ℝ)⁻¹ • Site.toE x‖ ≤ ρ / 4) (hRfar : Rf + Csupp * r ≤ r * ρ / 2) (hsfar : 0 ≤ sfar)
    (hDM : ∀ s ∈ Set.Icc a b, GoodDM (DM s))
    (hGb : ∀ s ∈ Set.Icc a b, IsBoundaryBlock Φ s x y (Gb s x y) ∧ IsBoundaryBlock Φ s y x (Gb s y x))
    (hN : ∀ s ∈ Set.Icc a b, ∀ f ∈ [(fun _ => (1 : ℝ)), cosTest zeta ρ qk, sinTest zeta ρ qk],
      Integrable (gNar (DM s) f t ((r : ℝ) ^ 2 * δ') ((r : ℝ)⁻¹ • Site.toE x)) ∧
      ∃ Bxy Byx : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ s x y Bxy ∧ IsBoundaryBlock Φ s y x Byx ∧
        matOpNorm (siteBlock M (Φ (filterFn window s δ') ∘L evol Φ (-((r : ℝ) ^ 2 * t)) ∘L
            siteMultiplier M (fun z => ((sampleScaled (r : ℝ) f z : ℝ) : ℂ)) ∘L evol Φ ((r : ℝ) ^ 2 * t) ∘L
              Φ (filterFn window s δ')) x y -
          (((δ' / (2 * Real.pi ^ 2) : ℝ) : ℂ) *
            ∫ s', gNar (DM s) f t ((r : ℝ) ^ 2 * δ') ((r : ℝ)⁻¹ • Site.toE x) s') •
            ((2 * I)⁻¹ • (Bxy - Byxᴴ))) ≤ δ' * εN)
    (hsx : ∀ s ∈ Set.Icc a b, Summable (fun z => if Rf < Site.norm (z - x) then
        (1 + Site.norm (z - x) / r) ^ (0 : ℝ) *
        hsNorm (siteBlock M (evol Φ ((r : ℝ) ^ 2 * t) ∘L Φ (filterFn window s δ')) z x) ^ 2 else 0) ∧
      ∑' z, (if Rf < Site.norm (z - x) then (1 + Site.norm (z - x) / r) ^ (0 : ℝ) *
        hsNorm (siteBlock M (evol Φ ((r : ℝ) ^ 2 * t) ∘L Φ (filterFn window s δ')) z x) ^ 2 else 0) ≤ δ' * sfar)
    (hsy : ∀ s ∈ Set.Icc a b, Summable (fun z => if Rf < Site.norm (z - y) then
        (1 + Site.norm (z - y) / r) ^ (0 : ℝ) *
        hsNorm (siteBlock M (evol Φ ((r : ℝ) ^ 2 * t) ∘L Φ (filterFn window s δ')) z y) ^ 2 else 0) ∧
      ∑' z, (if Rf < Site.norm (z - y) then (1 + Site.norm (z - y) / r) ^ (0 : ℝ) *
        hsNorm (siteBlock M (evol Φ ((r : ℝ) ^ 2 * t) ∘L Φ (filterFn window s δ')) z y) ^ 2 else 0) ≤ δ' * sfar)
    {Bf : ℝ} (hBf0 : 0 ≤ Bf)
    (hBf : coreBnd δ δ' εi K L Cχ Cd R (errE2 sfar h ρ (2 * K) εN T Qb ((r : ℝ) ^ 2 * δ')) ≤ Bf) :
    matOpNorm ((δ : ℂ) • siteBlock M (upsilonOp Φ χ₁ χ₂ E δ r q t) x y -
        (cexp (I * (inner ℝ q ((r : ℝ)⁻¹ • Site.toE x) : ℂ)) / (Real.pi : ℂ)) •
          Matrix.of fun o o' => ∫ s, g s o o') ≤ Bf := by
  refine matOpNorm_le_of_bilin _ hBf0 fun u v hu hv => ?_
  have hP : ∀ s ∈ Set.Icc a b, _ := fun s hs => energy_bound hAlg hMeas hΦ hr hK hres hx hy u v hu hv hs hδ' ha hb
    hρ hh hh1 hrr ht (hDM s hs) hq hQ hux hRfar (hGb s hs).1 (hGb s hs).2 (hN s hs) (hsx s hs) (hsy s hs) hsfar |>.2
  have he₂ : 0 ≤ errE2 sfar h ρ (2 * K) εN T Qb ((r : ℝ) ^ 2 * δ') := by
    have := (norm_nonneg _).trans (hP a ⟨le_rfl, hab⟩)
    exact nonneg_of_mul_nonneg_right (by linarith) hδ'
  rw [form_block_eq _ _ _ hg, bilin_siteBlock]
  have hc := core_form hAlg hMeas hFrz hΦ hr hK hres hx hy u v hu hv hχ₁ hχ₁c hχ₂ hχ₂c hL0 hC₁ hC₂ hD₁ hD₂ hL₁ hL₂
    hδ' hδδ' hadm ha hb q t hR hεi hinc hg hgdef he₂ hP
  refine le_trans (le_of_eq ?_) (hc.trans hBf)
  congr 1
  rw [div_eq_mul_inv]
  ring

end QD.Blocks
