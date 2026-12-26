module

public import QD.Proofs.Blocks.Core2
public import QD.Statements.M15.Freeze

/-!
# Proposition 21.1, the deterministic core (steps 3-4 at one pair of unit vectors)

proof of Proposition 21.1. On the resolvent event, Proposition 20.2 writes the averaged form of `Υ` as the frozen form,
`freeze_replace` (with `τ = δ/δ'`) replaces `U` by `W`, the step-2 bound `hP` at every energy of `[a, b]` is integrated,
and `chain_bound` (increments of `Y` from Proposition 20.1, the bound `|Y| ≤ Y_b` from the masses) concludes.
-/

@[expose] public section

open MeasureTheory Complex QD.Lib.DiagonalResolvent UnboundedSpectral
open scoped InnerProductSpace ComplexConjugate Matrix RealInnerProductSpace ContDiff

namespace QD.Blocks

variable {M : ℕ} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

lemma iSup_sq_le {χ : ℝ → ℝ} {Cd : ℝ} (hD : ∀ θ, |deriv χ θ| ≤ Cd) : (⨆ θ, |deriv χ θ|) ^ 2 ≤ Cd ^ 2 := by
  have hbdd : BddAbove (Set.range fun θ => |deriv χ θ|) := ⟨Cd, by rintro _ ⟨θ, rfl⟩; exact hD θ⟩
  have h0 : 0 ≤ ⨆ θ, |deriv χ θ| := le_ciSup_of_le hbdd 0 (abs_nonneg _)
  exact pow_le_pow_left₀ h0 (ciSup_le hD) 2

lemma window_abs_le (θ : ℝ) : |window θ| ≤ 1 := by
  rw [abs_of_nonneg (window_nonneg θ)]; exact window_le_one θ

lemma filter_prod_eq_zero {χ₁ χ₂ : ℝ → ℝ} {L E δ : ℝ} (hδ : 0 < δ) (hL₁ : tsupport χ₁ ⊆ Set.Icc (-L) L) {s : ℝ}
    (hs : s ∉ Set.Icc (E - δ * L) (E + δ * L)) :
    ((χ₁ ((s - E) / δ) * χ₂ ((s - E) / δ) : ℝ) : ℂ) = 0 := by
  have h : χ₁ ((s - E) / δ) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hm => hs ?_
    have h := hL₁ hm
    have h1 : δ * (-L) ≤ δ * ((s - E) / δ) := mul_le_mul_of_nonneg_left h.1 hδ.le
    have h2 : δ * ((s - E) / δ) ≤ δ * L := mul_le_mul_of_nonneg_left h.2 hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at h1 h2
    exact ⟨by linarith, by linarith⟩
  rw [h, zero_mul, Complex.ofReal_zero]

lemma mem_of_filter_prod_ne {χ₁ χ₂ : ℝ → ℝ} {a b E δ : ℝ} (hδ : 0 < δ)
    (hadm : ∀ θ ∈ tsupport χ₁ ∪ tsupport χ₂, E + δ * θ ∈ Set.Icc a b) {s : ℝ}
    (hs : ((χ₁ ((s - E) / δ) * χ₂ ((s - E) / δ) : ℝ) : ℂ) ≠ 0) : s ∈ Set.Icc a b := by
  have h : χ₁ ((s - E) / δ) ≠ 0 := fun h => hs (by rw [h, zero_mul, Complex.ofReal_zero])
  have hm := hadm _ (Or.inl (subset_tsupport _ (Function.mem_support.mpr h)))
  rwa [mul_div_cancel₀ _ hδ.ne', add_sub_cancel] at hm

/-- **The deterministic core** at a pair of unit vectors: on the resolvent event, from the Proposition 20.1
increments and the
step-2 bound `hP` at every energy of `[a, b]`, the form of `δΥ_q(t)_{xy} - (e^{iq·x/r}/π)∫g` is bounded. -/
theorem core_form (hAlg : BorelCalculusAlgebra.Stmt) (hMeas : BorelCalculusMeasures.Stmt) (hFrz : QD.Freeze.Stmt)
    {H : Mat M} (hΦ : IsBorelCalculus (hamOp H).closure Φ)
    {a' b' a b K Csupp : ℝ} {r : ℕ} (hr : 0 < r) (hK : 0 ≤ K) (hres : ResGood a' b' K Csupp M r H)
    {x y : Site} (hx : Site.norm x ≤ Csupp * r) (hy : Site.norm y ≤ Csupp * r)
    (u v : EuclideanSpace ℂ (Fin M)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁) (hχ₁c : HasCompactSupport χ₁) (hχ₂ : ContDiff ℝ ∞ χ₂)
    (hχ₂c : HasCompactSupport χ₂) {Cχ Cd L : ℝ} (hL0 : 0 ≤ L)
    (hC₁ : ∀ θ, |χ₁ θ| ≤ Cχ) (hC₂ : ∀ θ, |χ₂ θ| ≤ Cχ) (hD₁ : ∀ θ, |deriv χ₁ θ| ≤ Cd) (hD₂ : ∀ θ, |deriv χ₂ θ| ≤ Cd)
    (hL₁ : tsupport χ₁ ⊆ Set.Icc (-L) L) (hL₂ : tsupport χ₂ ⊆ Set.Icc (-L) L)
    {E δ δ' : ℝ} (hδ' : 0 < δ') (hδδ' : δ' ≤ δ)
    (hadm : ∀ θ ∈ tsupport χ₁ ∪ tsupport χ₂, E + δ * θ ∈ Set.Icc a b)
    (ha : a' + δ' ≤ a) (hb : b + 2 * δ' ≤ b')
    (q : R3) (t : ℝ) {R εi : ℝ} (hR : 0 < R) (hεi : 0 ≤ εi)
    (hinc : ∀ t', |t - t'| ≤ R / ((r : ℝ) ^ 2 * δ') →
      matOpNorm (siteBlock M (upsilonOp Φ χ₁ χ₂ E δ r q t' - upsilonOp Φ χ₁ χ₂ E δ r q t) x y) ≤ εi)
    {DM : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Gb : ℝ → Site → Site → Matrix (Fin M) (Fin M) ℂ}
    {g : ℝ → Matrix (Fin M) (Fin M) ℂ} (hg : ∀ o o', Integrable fun s => g s o o')
    (hgdef : ∀ s, g s = ((χ₁ ((s - E) / δ) * χ₂ ((s - E) / δ) * Real.exp (-(|t| * quadForm (DM s) q)) : ℝ) : ℂ) •
      ((2 * I)⁻¹ • (Gb s x y - (Gb s y x)ᴴ)))
    {e₂ : ℝ} (he₂ : 0 ≤ e₂)
    (hP : ∀ s ∈ Set.Icc a b, ‖⟪evol Φ ((r : ℝ) ^ 2 * t) (Φ (filterFn window s δ') (vecAt x u.ofLp)),
        phaseMultiplier M q r (evol Φ ((r : ℝ) ^ 2 * t) (Φ (filterFn window s δ') (vecAt y v.ofLp)))⟫_ℂ -
      ((δ' / (2 * Real.pi ^ 2) : ℝ) : ℂ) * (sF : ℂ) * eChar (DM s) q t ((r : ℝ)⁻¹ • Site.toE x) *
        (star u.ofLp ⬝ᵥ (((2 * I)⁻¹ • (Gb s x y - (Gb s y x)ᴴ)) *ᵥ v.ofLp))‖ ≤ δ' * e₂) :
    ‖(δ : ℂ) * ⟪vecAt x u.ofLp, upsilonOp Φ χ₁ χ₂ E δ r q t (vecAt y v.ofLp)⟫_ℂ -
      ((Real.pi : ℂ))⁻¹ * (cexp (I * (inner ℝ q ((r : ℝ)⁻¹ • Site.toE x) : ℂ)) *
        ∫ s, star u.ofLp ⬝ᵥ (g s *ᵥ v.ofLp))‖ ≤
      δ * εi + 2 * δ * (Cχ ^ 2 * (K * (2 * L + 1))) * sF1 / (R * sF) +
        2 * Real.pi * (∫ θ, window θ ^ 2) / sF *
          ((δ / δ' / 2 + 1 / 2) * (Cd ^ 2 * (δ' / δ) ^ 2 * (K * (2 * L + 3) * δ) +
              Cd ^ 2 * (δ' / δ) ^ 2 * (K * (2 * L + 3) * δ)) +
            (Cχ ^ 2 * (K * (2 * L * δ + δ')) + Cχ ^ 2 * (K * (2 * L * δ + δ'))) / (2 * (δ / δ'))) +
        2 * Real.pi / (sF * δ') * (Cχ ^ 2 * (δ' * e₂) * (2 * δ * L)) := by
  have hδ : 0 < δ := hδ'.trans_le hδδ'
  have hrr : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  set ψ₁ := vecAt x u.ofLp
  set ψ₂ := vecAt y v.ofLp
  set e : ℝ := Real.exp (-(12 * (M : ℝ) ^ (0.9 : ℝ)))
  have he : 0 < e := Real.exp_pos _
  obtain ⟨μx, hfx, hsx, hnx, hμx⟩ := exists_spec_good hMeas hres hΦ hx u hu
  obtain ⟨μy, hfy, hsy, hny, hμy⟩ := exists_spec_good hMeas hres hΦ hy v hv
  have adm₁ : ∀ θ ∈ tsupport χ₁, E + δ * θ ∈ Set.Icc a b := fun θ h => hadm θ (Or.inl h)
  have adm₂ : ∀ θ ∈ tsupport χ₂, E + δ * θ ∈ Set.Icc a b := fun θ h => hadm θ (Or.inr h)
  have hCχ : 0 ≤ Cχ := (abs_nonneg _).trans (hC₁ 0)
  -- masses
  have m₁ : ‖Φ (filterFn χ₁ E δ) ψ₁‖ ^ 2 ≤ Cχ ^ 2 * (K * (2 * L * δ + δ')) :=
    mass_le hnx hμx hK he hχ₁.continuous hC₁ hL₁ hL0 hδ adm₁ hδ' (by linarith) (by linarith)
  have m₂ : ‖Φ (filterFn χ₂ E δ) ψ₂‖ ^ 2 ≤ Cχ ^ 2 * (K * (2 * L * δ + δ')) :=
    mass_le hny hμy hK he hχ₂.continuous hC₂ hL₂ hL0 hδ adm₂ hδ' (by linarith) (by linarith)
  have mK : Cχ ^ 2 * (K * (2 * L * δ + δ')) ≤ Cχ ^ 2 * (K * (2 * L + 1)) * δ := by
    have h1 : 2 * L * δ + δ' ≤ (2 * L + 1) * δ := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hK
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg Cχ)
    linarith
  -- Proposition 20.2
  obtain ⟨Kw, hKw⟩ := contDiff_window.lipschitzWith_of_hasCompactSupport hasCompactSupport_window
    (n := ∞) (by simp)
  obtain ⟨hF1, hF2⟩ := hFrz M H Φ hΦ E δ δ' hδ' hδδ' window contDiff_window tsupport_window_subset
    integral_window_sq_pos t r hrr
  obtain ⟨hU₁, hW₁, hUe₁, hUW₁⟩ := hF1 ψ₁ χ₁ hχ₁ hχ₁c
  obtain ⟨hU₂, hW₂, hUe₂, hUW₂⟩ := hF1 ψ₂ χ₂ hχ₂ hχ₂c
  obtain ⟨hlhs, hrhs, hFeq⟩ := hF2 ψ₁ ψ₂ χ₁ χ₂ hχ₁ hχ₁c hχ₂ hχ₂c q
  have hτ : 0 < δ / δ' := div_pos hδ hδ'
  have hrep := freeze_replace hAlg hΦ hKw window_abs_le hχ₁.continuous hχ₂.continuous E δ hδ' r t q ψ₁ ψ₂ hτ
    hU₁ hW₁ hU₂ hW₂ hlhs
  have hpos : 0 < δ' * ∫ θ, window θ ^ 2 := mul_pos hδ' integral_window_sq_pos
  -- the step-2 integral
  set F : ℝ → ℂ := fun s => ((χ₁ ((s - E) / δ) * χ₂ ((s - E) / δ) : ℝ) : ℂ)
  set P : ℝ → ℂ := fun s => ⟪evol Φ ((r : ℝ) ^ 2 * t) (Φ (filterFn window s δ') ψ₁),
    phaseMultiplier M q r (evol Φ ((r : ℝ) ^ 2 * t) (Φ (filterFn window s δ') ψ₂))⟫_ℂ
  set Rr : ℝ → ℂ := fun s => ((δ' / (2 * Real.pi ^ 2) : ℝ) : ℂ) * (sF : ℂ) *
    eChar (DM s) q t ((r : ℝ)⁻¹ • Site.toE x) * (star u.ofLp ⬝ᵥ (((2 * I)⁻¹ • (Gb s x y - (Gb s y x)ᴴ)) *ᵥ v.ofLp))
  have hWform : ∀ s, ⟪freezeW Φ χ₁ window E δ δ' r t ψ₁ s,
      phaseMultiplier M q r (freezeW Φ χ₂ window E δ δ' r t ψ₂ s)⟫_ℂ = F s * P s :=
    fun s => form_freezeW χ₁ χ₂ window E δ δ' r t q ψ₁ ψ₂ s
  have hRform : ∀ s, F s * Rr s = ((δ' / (2 * Real.pi ^ 2) : ℝ) : ℂ) * (sF : ℂ) *
      cexp (I * (inner ℝ q ((r : ℝ)⁻¹ • Site.toE x) : ℂ)) * (star u.ofLp ⬝ᵥ (g s *ᵥ v.ofLp)) := fun s => by
    rw [hgdef s]; exact main_term_eq χ₁ χ₂ E δ _ (DM s) q t _ _ _ _ s
  have hFP : Integrable fun s => F s * P s := by
    have h := hrep.1
    unfold freezeMeasure at h
    rw [integrable_smul_measure (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpos).ne')] at h
    exact h.congr (Filter.Eventually.of_forall hWform)
  have hFR : Integrable fun s => F s * Rr s := by
    exact ((integrable_form hg u.ofLp v.ofLp).const_mul (((δ' / (2 * Real.pi ^ 2) : ℝ) : ℂ) * (sF : ℂ) *
      cexp (I * (inner ℝ q ((r : ℝ)⁻¹ • Site.toE x) : ℂ)))).congr
      (Filter.Eventually.of_forall fun s => (hRform s).symm)
  have hS := norm_integral_sub_le hFP hFR (α := E - δ * L) (β := E + δ * L)
    (fun s hs => filter_prod_eq_zero hδ hL₁ hs)
    (fun s => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) hCχ)
    (fun s hs => hP s (mem_of_filter_prod_ne hδ hadm hs)) (mul_nonneg hδ'.le he₂) (sq_nonneg _)
    (by nlinarith)
  have hQ : ∫ s, F s * Rr s = ((δ' * sF / (2 * Real.pi ^ 2) : ℝ) : ℂ) *
      (cexp (I * (inner ℝ q ((r : ℝ)⁻¹ • Site.toE x) : ℂ)) * ∫ s, star u.ofLp ⬝ᵥ (g s *ᵥ v.ofLp)) := by
    simp_rw [hRform]
    rw [integral_const_mul]
    push_cast
    ring
  rw [hQ] at hS
  -- chain
  refine (chain_bound (w := fun s => ‖fhat s‖ ^ 2) (fun s => sq_nonneg _) integrable_fhat_sq
    integrable_fhat_sq_mul_abs (sF := sF) rfl integral_fhat_sq_pos (sF1 := sF1) rfl
    (εC := (δ / δ' / 2 + 1 / 2) * (Cd ^ 2 * (δ' / δ) ^ 2 * (K * (2 * L + 3) * δ) +
              Cd ^ 2 * (δ' / δ) ^ 2 * (K * (2 * L + 3) * δ)) +
            (Cχ ^ 2 * (K * (2 * L * δ + δ')) + Cχ ^ 2 * (K * (2 * L * δ + δ'))) / (2 * (δ / δ')))
    (εS := Cχ ^ 2 * (δ' * e₂) * (2 * δ * L))
    (Y := fun t' => ⟪ψ₁, upsilonOp Φ χ₁ χ₂ E δ r q t' ψ₂⟫_ℂ) (t := t) (κ := (r : ℝ) ^ 2 * δ') hR hεi
    (Yb := Cχ ^ 2 * (K * (2 * L + 1))) (by positivity) hδ hδ' (I2 := ∫ θ, window θ ^ 2) integral_window_sq_pos
    hrhs ?_ ?_ hFeq ?_ (integral_freezeMeasure δ' window hpos fun s => ⟪freezeW Φ χ₁ window E δ δ' r t ψ₁ s,
      phaseMultiplier M q r (freezeW Φ χ₂ window E δ δ' r t ψ₂ s)⟫_ℂ) ?_).trans_eq (by ring)
  · intro s hs
    refine norm_Y_sub_le (hinc _ ?_) u v hu hv
    rw [sub_sub_cancel, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (r : ℝ) ^ 2 * δ')]
    exact div_le_div_of_nonneg_right hs (by positivity)
  · intro t'
    refine (norm_Y_le hAlg hΦ χ₁ χ₂ hδ r q t' ψ₁ ψ₂).trans ?_
    have h2 : ‖Φ (filterFn χ₁ E δ) ψ₁‖ * ‖Φ (filterFn χ₂ E δ) ψ₂‖ ≤ Cχ ^ 2 * (K * (2 * L + 1)) * δ := by
      nlinarith [sq_nonneg (‖Φ (filterFn χ₁ E δ) ψ₁‖ - ‖Φ (filterFn χ₂ E δ) ψ₂‖)]
    calc δ⁻¹ * (‖Φ (filterFn χ₁ E δ) ψ₁‖ * ‖Φ (filterFn χ₂ E δ) ψ₂‖)
        ≤ δ⁻¹ * (Cχ ^ 2 * (K * (2 * L + 1)) * δ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Cχ ^ 2 * (K * (2 * L + 1)) := by field_simp
  · refine hrep.2.trans ?_
    have hd₁ := (hUW₁ μx hsx).trans (mul_le_mul (mul_le_mul_of_nonneg_right (iSup_sq_le hD₁) (sq_nonneg _))
      (freeze_set_le hμx hK he hL₁ hL0 hδ hδ' hδδ' adm₁ ha hb) ENNReal.toReal_nonneg (by positivity))
    have hd₂ := (hUW₂ μy hsy).trans (mul_le_mul (mul_le_mul_of_nonneg_right (iSup_sq_le hD₂) (sq_nonneg _))
      (freeze_set_le hμy hK he hL₂ hL0 hδ hδ' hδδ' adm₂ ha hb) ENNReal.toReal_nonneg (by positivity))
    rw [hUe₁, hUe₂]
    unfold filterMass
    gcongr
  · simp only [hWform]
    exact hS.trans_eq (by ring)

end QD.Blocks
