module

public import QD.Statements.M1.M1Sums
public import QD.Lib.CellAverage
public import QD.Lib.Eigenbasis
public import QD.Lib.RelNorm
public import QD.Lib.RelNormForms
public import QD.Lib.Walk
public import QD.Lib.PairBounds
public import QD.Lib.FContinuationShared
public import QD.Lib.BranchRegularity.Limit
public import QD.Lib.M8TailShared
public import QD.Proofs.M8Distances.RelDeriv

/-!
# Lemma 13.8, Step 3 (Step 3 ): the diagonal removed in centering, and the distance split

"Thus (6.28) and the block bound for the diagonal give `ℓ_in^{-0.015}` in the distance. On the other intervals
`η_j h² > 3/4` throughout. The whole-cube bound suffices there." The distance `distOpp` reads the comparison matrix
`C_τ`, while the group increments of Step 3 are those of the centred matrix `C°_τ = C_τ - α_τ diag(T_τᵗ𝟙)`; the diagonal is
the second bound of (5.29) (`QD.M1Sums.Stmt` "The diagonal removed in centering has relative change at most
`C‖∂g‖_∞`").

* `relNorm_le_of_floor`: a form above `r > 0` bounds the relative norm by `‖Y‖/r`.
* `relNorm_energyForm_le`: `‖Y‖_{ℰ_{τ,a}} ≤ (a + τ)/a ‖Y‖` (the whole-cube bound; `a = η`, `η > 3τ` gives `4/3`).
* `relNorm_centredC_diag_le` (`hSums`; the split is `relNorm_centredC_sub_le`): at the conjugate pair `(z, z̄)`,
  `z = E + iη`, for two Ward pairs,
  `‖[C_τ]‖_ℰ ≤ ‖[C°_τ]‖_ℰ + C‖𝒬[v]‖`.
* `distOpp_le_split` (`hSums`): with `‖[v]‖_∞ ≤ δ`, `dist_τ ≤ (1 + C)δ + (τ + η)‖[X]‖ + ‖[C°_τ]‖_ℰ`.
* `norm_traceGap_sub_le`: the trace gap `v = Im g` of the conjugate pair changes by at most the diagonal block change.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M8Distances

/-- **A form above `r > 0` bounds the relative norm by `‖Y‖/r`.** -/
lemma relNorm_le_of_floor {σ : Type*} [Fintype σ] [DecidableEq σ] {Φ Y : Matrix σ σ ℂ} {r : ℝ} (hr : 0 < r)
    (hΦ : ∀ f : σ → ℂ, r * ∑ x, ‖f x‖ ^ 2 ≤ (star f ⬝ᵥ (Φ *ᵥ f)).re) :
    relNorm Φ Y ≤ ENNReal.ofReal (matOpNorm Y / r) := by
  have hY : 0 ≤ ‖Y‖ := norm_nonneg _
  have hsr : 0 < √r := Real.sqrt_pos.2 hr
  refine QD.Lib.RelNormForms.relNorm_le_of_norm_form_le (div_nonneg hY hr.le) fun f w => ?_
  have hsq : ∀ g : σ → ℂ, QD.Lib.nv g ≤ QD.Lib.RelNormForms.formLen Φ g / √r := by
    intro g
    have e : QD.Lib.nv g = √(∑ x, ‖g x‖ ^ 2) := by
      rw [QD.Lib.nv, EuclideanSpace.norm_eq]
    rw [e, le_div_iff₀ hsr, mul_comm, ← Real.sqrt_mul hr.le]
    exact Real.sqrt_le_sqrt (hΦ g)
  calc ‖star f ⬝ᵥ (Y *ᵥ w)‖ ≤ ‖Y‖ * QD.Lib.nv f * QD.Lib.nv w := QD.Lib.dot_le Y f w
    _ ≤ ‖Y‖ * (QD.Lib.RelNormForms.formLen Φ f / √r) * (QD.Lib.RelNormForms.formLen Φ w / √r) := by
        have h0 := QD.Lib.RelNormForms.formLen_nonneg Φ f
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hsq f) hY) (hsq w) (norm_nonneg _)
          (mul_nonneg hY (div_nonneg h0 hsr.le))
    _ = ‖Y‖ / r * QD.Lib.RelNormForms.formLen Φ f * QD.Lib.RelNormForms.formLen Φ w := by
        rw [show ‖Y‖ * (QD.Lib.RelNormForms.formLen Φ f / √r) * (QD.Lib.RelNormForms.formLen Φ w / √r) =
          ‖Y‖ * QD.Lib.RelNormForms.formLen Φ f * QD.Lib.RelNormForms.formLen Φ w / (√r * √r) by ring,
          Real.mul_self_sqrt hr.le]
        ring

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The whole-cube bound for the relative norm**: `‖Y‖_{ℰ_{τ,a}} ≤ (a + τ)/a ‖Y‖` for `a > 0`, `τ ≥ 0`. -/
lemma relNorm_energyForm_le {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {τ a : ℝ} (ha : 0 < a)
    (hτ : 0 ≤ τ) (Y : Matrix Λ Λ ℂ) :
    relNorm (energyForm (walkMatrix c Λ) τ a) Y ≤ ENNReal.ofReal ((a + τ) / a * matOpNorm Y) := by
  obtain ⟨-, -, -, -, -, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hc hdeg
  have hr : 0 < a / (a + τ) := div_pos ha (by linarith)
  refine (relNorm_le_of_floor hr (QD.Lib.energyForm_lower hL ha hτ)).trans_eq ?_
  congr 1
  field_simp

/-- **The diagonal removed in centering** (proof of Lemma 13.8; (5.29), `QD.M1Sums.Stmt`): at the conjugate pair
`(z, z̄)`, `z = E + iη` (`0 < η ≤ 1`), for two Ward pairs `(v, X)`, `(v', X')` at `τ = 1 - s`, the relative change of `C_τ`
is at most that of `C°_τ` plus `C‖𝒬[v]‖`. -/
theorem relNorm_centredC_diag_le (hSums : QD.M1Sums.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η → η ≤ 1 → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    ∀ (v : Λ → ℂ) (X : Matrix Λ Λ ℂ) (v' : Λ → ℂ) (X' : Matrix Λ Λ ℂ),
      WardPair (walkMatrix c Λ) (1 - s) (specGap ⟨E, η⟩ (conj ⟨E, η⟩)) v X →
      WardPair (walkMatrix c Λ) (1 - s) (specGap ⟨E, η⟩ (conj ⟨E, η⟩)) v' X' →
      let S := walkMatrix c Λ
      let 𝒬 := cellAverage 𝒢
      let Δ := specGap ⟨E, η⟩ (conj ⟨E, η⟩)
      let vs := vStarPair (scStieltjes ⟨E, η⟩) (scStieltjes (conj ⟨E, η⟩))
      relNorm (energyForm S (1 - s) ‖Δ‖)
          (centredC S (1 - s) X (transformT 𝒬 (1 - s) Δ vs v) - centredC S (1 - s) X' (transformT 𝒬 (1 - s) Δ vs v')) ≤
        relNorm (energyForm S (1 - s) ‖Δ‖) (centredCirc S (1 - s) Δ vs X (transformT 𝒬 (1 - s) Δ vs v) -
          centredCirc S (1 - s) Δ vs X' (transformT 𝒬 (1 - s) Δ vs v')) +
        ENNReal.ofReal (C * ‖𝒬 *ᵥ (v - v')‖) := by
  obtain ⟨C, hC, h⟩ := hSums cstar hc0 hc1 a b ha hab hb
  refine ⟨C, hC, fun Λ hΛ c hc hdeg 𝒢 E η hE hη hη1 s hs0 hs1 v X v' X' hW hW' => ?_⟩
  intro S 𝒬 Δ vs
  have hz : (⟨E, -η⟩ : ℂ) = conj ⟨E, η⟩ := Complex.ext (by simp) (by simp)
  have hΔ : ‖Δ‖ = η := QD.Lib.M8TailShared.norm_specGap_conj (z := ⟨E, η⟩) hη.le
  have key := h Λ hΛ c hc hdeg 𝒢 E E η hE hE hη.le hη1 s hs0 hs1
  simp only [hη, ↓reduceIte, hz] at key
  have hW₁ := (key (by rw [hΔ]; linarith) v X hW).2 v' X' hW'
  exact (relNorm_centredC_sub_le _ S (1 - s) Δ vs X' X _ _).trans (add_le_add le_rfl hW₁.2.2)

/-- **The distance split** (proof of Lemma 13.8): for two Ward pairs at the conjugate pair with
`‖vₓ - v'ₓ‖ ≤ δ`,
`dist_τ ≤ (1 + C)δ + (τ + η)‖X - X'‖ + ‖[C°_τ]‖_ℰ`, with `C` of `relNorm_centredC_diag_le`. -/
theorem distOpp_le_split (hSums : QD.M1Sums.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η → η ≤ 1 → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    ∀ (v : Λ → ℂ) (X : Matrix Λ Λ ℂ) (v' : Λ → ℂ) (X' : Matrix Λ Λ ℂ),
      WardPair (walkMatrix c Λ) (1 - s) (specGap ⟨E, η⟩ (conj ⟨E, η⟩)) v X →
      WardPair (walkMatrix c Λ) (1 - s) (specGap ⟨E, η⟩ (conj ⟨E, η⟩)) v' X' →
      ∀ δ : ℝ, 0 ≤ δ → (∀ x, ‖v x - v' x‖ ≤ δ) →
      let S := walkMatrix c Λ
      let 𝒬 := cellAverage 𝒢
      let Δ := specGap ⟨E, η⟩ (conj ⟨E, η⟩)
      let vs := vStarPair (scStieltjes ⟨E, η⟩) (scStieltjes (conj ⟨E, η⟩))
      distOpp S 𝒬 (1 - s) Δ vs v X v' X' ≤
        ENNReal.ofReal ((1 + C) * δ) + ENNReal.ofReal ((1 - s + η) * matOpNorm (X - X')) +
          relNorm (energyForm S (1 - s) ‖Δ‖) (centredCirc S (1 - s) Δ vs X (transformT 𝒬 (1 - s) Δ vs v) -
            centredCirc S (1 - s) Δ vs X' (transformT 𝒬 (1 - s) Δ vs v')) := by
  obtain ⟨C, hC, h⟩ := relNorm_centredC_diag_le hSums hc0 hc1 ha hab hb
  refine ⟨C, hC, fun Λ hΛ c hc hdeg 𝒢 E η hE hη hη1 s hs0 hs1 v X v' X' hW hW' δ hδ hv => ?_⟩
  intro S 𝒬 Δ vs
  have hΔ : ‖Δ‖ = η := QD.Lib.M8TailShared.norm_specGap_conj (z := ⟨E, η⟩) hη.le
  have hr := h Λ hΛ c hc hdeg 𝒢 E η hE hη hη1 s hs0 hs1 v X v' X' hW hW'
  dsimp only at hr
  have hv' : ∀ x, ‖(v - v') x‖ ≤ δ := fun x => hv x
  have h1 : matOpNorm (Matrix.diagonal (fun x => v x - v' x) * 𝒬) ≤ δ := by
    have := QD.Lib.norm_mul_le_of (QD.Lib.norm_diagonal_le hδ hv) (QD.Lib.PairBounds.norm_cellAverage_le 𝒢)
    rwa [mul_one] at this
  have h2 : ‖𝒬 *ᵥ (v - v')‖ ≤ δ :=
    (pi_norm_le_iff_of_nonneg hδ).2 fun x => QD.Lib.FContinuationShared.norm_cellAverage_mulVec_apply_le 𝒢 hv' x
  unfold distOpp
  rw [hΔ] at hr ⊢
  calc _ ≤ ENNReal.ofReal δ + ENNReal.ofReal ((1 - s + η) * matOpNorm (X - X')) +
        (relNorm (energyForm S (1 - s) η) (centredCirc S (1 - s) Δ vs X (transformT 𝒬 (1 - s) Δ vs v) -
          centredCirc S (1 - s) Δ vs X' (transformT 𝒬 (1 - s) Δ vs v')) + ENNReal.ofReal (C * δ)) := by
        gcongr
        exact hr.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h2 hC.le)))
    _ = _ := by
        rw [show (1 + C) * δ = δ + C * δ by ring, ENNReal.ofReal_add hδ (mul_nonneg hC.le hδ)]
        ring

/-- **The trace gap changes by at most the diagonal block change**: for `g = ⟨G⟩`, `g' = ⟨G'⟩`, the trace gaps of the
conjugate pair, `vₓ = (gₓ - ḡₓ)/(2i) = Im gₓ`, satisfy `‖vₓ - v'ₓ‖ ≤ ‖(G - G')ₓₓ‖`. -/
lemma norm_traceGap_sub_le (hM : 0 < M) {G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g g' : Λ → ℂ}
    (hg : ∀ x, g x = siteTrace G x) (hg' : ∀ x, g' x = siteTrace G' x) (x : Λ) :
    ‖traceGap g (fun y => conj (g y)) x - traceGap g' (fun y => conj (g' y)) x‖ ≤ matOpNorm (block (G - G') x x) := by
  have e : ∀ w : ℂ, (w - conj w) / (2 * Complex.I) = (w.im : ℂ) := fun w => by
    rw [Complex.sub_conj]
    push_cast
    field_simp
  have hs : siteTrace (G - G') x = g x - g' x := by
    rw [hg, hg']
    simp only [siteTrace, Matrix.sub_apply, Finset.sum_sub_distrib]
    ring
  simp only [traceGap, e]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_im]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [← hs]
  exact QD.Lib.BranchRegularity.norm_siteTrace_le hM (G - G') x

end QD.M8Distances
