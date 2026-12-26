module

public import QD.Defs.M15.Upsilon
public import QD.Lib.CalcEvol
public import UnboundedSpectral.Statements.BorelCalculusAlgebra

/-!
# Lemma 20.5: the difference as a commutator (Step 1)

For one Borel calculus `Φ`: with `w₁ = e^{-ir²t'H}F₁ψ₁`, `w₂ = e^{-ir²tH}F₂ψ₂` and
`T = (e^{-iuH} - c)F₀(H)`, `u = r²(t' - t)`, `⟨ψ₁, (Υ_q(t') - Υ_q(t))ψ₂⟩ = δ^{-1}⟨w₁, [Ψ_q, T]w₂⟩`; and the bounds of `T`,
also column by column, from `F₀(H)`.
-/

@[expose] public section

open UnboundedSpectral
open scoped InnerProductSpace ComplexConjugate

namespace QD.IncrementsCharacter

variable {M : ℕ} {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {f g g₀ : ℝ → ℂ}

/-- The character `s ↦ e^{-its}`. -/
noncomputable def esymb (t s : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (t : ℂ) * (s : ℂ)))

lemma norm_esymb (t s : ℝ) : ‖esymb t s‖ = 1 := by
  rw [esymb, Complex.norm_exp]
  simp

lemma continuous_esymb (t : ℝ) : Continuous (esymb t) := by
  unfold esymb
  fun_prop

lemma esymb_add (t t' s : ℝ) : esymb t s * esymb t' s = esymb (t + t') s := by
  rw [esymb, esymb, esymb, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_esymb_sub_le (u s E : ℝ) : ‖esymb u s - esymb u E‖ ≤ |u| * |s - E| := by
  have e : esymb u s - esymb u E = esymb u E * (Complex.exp (Complex.I * ((-(u * (s - E)) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, esymb, esymb, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, norm_esymb, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq ?_
  rw [norm_neg, Real.norm_eq_abs, abs_mul]

/-! ### The algebra of one calculus -/

lemma calc_comp (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) (hf : Measurable f)
    (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) :
    Φ f ∘L Φ g = Φ (f * g) :=
  (((hAlg (Hil M) _ _ hΦ).2 f g hf hfb hg hgb).2.2.1).symm

lemma calc_norm_le (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) (hf : Measurable f) {C : ℝ}
    (hfb : ∀ s, ‖f s‖ ≤ C) : ‖Φ f‖ ≤ C :=
  ((hAlg (Hil M) _ _ hΦ).2 f f hf ⟨C, hfb⟩ hf ⟨C, hfb⟩).2.2.2.2 C hfb

lemma calc_adjoint (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) (hf : Measurable f)
    (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) : ContinuousLinearMap.adjoint (Φ f) = Φ fun s => conj (f s) :=
  (((hAlg (Hil M) _ _ hΦ).2 f f hf hfb hf hfb).2.2.2.1).symm

/-- `Φ((e^{-iu·} - c)g) = (e^{-iuH} - c)g(H)`. -/
lemma calc_shifted (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) (hg : Measurable g)
    (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) (u : ℝ) (c : ℂ) :
    Φ (fun s => (esymb u s - c) * g s) = (Φ (esymb u) - c • ContinuousLinearMap.id ℂ (Hil M)) ∘L Φ g := by
  obtain ⟨C, hC⟩ := hgb
  have h1 : Measurable (esymb u * g) := (continuous_esymb u).measurable.mul hg
  have h1b : ∀ s, ‖(esymb u * g) s‖ ≤ C := fun s => by
    rw [Pi.mul_apply, norm_mul, norm_esymb, one_mul]
    exact hC s
  have h2 : Measurable ((-c) • g) := hg.const_smul (-c)
  have h2b : ∀ s, ‖((-c) • g) s‖ ≤ ‖c‖ * C := fun s => by
    rw [Pi.smul_apply, norm_smul, norm_neg]
    exact mul_le_mul_of_nonneg_left (hC s) (norm_nonneg _)
  have e : (fun s => (esymb u s - c) * g s) = esymb u * g + (-c) • g := by
    funext s
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hadd := ((hAlg (Hil M) _ _ hΦ).2 _ _ h1 ⟨C, h1b⟩ h2 ⟨_, h2b⟩).1
  have hsmul := ((hAlg (Hil M) _ _ hΦ).2 g g hg ⟨C, hC⟩ hg ⟨C, hC⟩).2.1 (-c)
  rw [e, hadd, hsmul, ← calc_comp hAlg hΦ (continuous_esymb u).measurable ⟨1, fun s => (norm_esymb u s).le⟩ hg
    ⟨C, hC⟩, ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, neg_smul,
    ← sub_eq_add_neg]

/-- **The bounds of `(e^{-iuH} - c)F₀(H)` from those of `F₀(H)`**: if `|e^{-ius} - c| ≤ B` where `F₀` does not vanish, then
`‖Tv‖ ≤ B ‖F₀(H)v‖`. -/
lemma norm_shifted_apply_le (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) (hg : Measurable g)
    (hgb : ∀ s, ‖g s‖ ≤ 1) (u : ℝ) (c : ℂ) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ s, g s ≠ 0 → ‖esymb u s - c‖ ≤ B)
    (v : Hil M) : ‖Φ (fun s => (esymb u s - c) * g s) v‖ ≤ B * ‖Φ g v‖ := by
  set k : ℝ → ℂ := {s | g s ≠ 0}.indicator fun s => esymb u s - c with hk
  have hkm : Measurable k :=
    ((continuous_esymb u).measurable.sub_const c).indicator (hg (measurableSet_singleton (0 : ℂ)).compl)
  have hkb : ∀ s, ‖k s‖ ≤ B := by
    intro s
    by_cases h : g s ≠ 0
    · rw [hk, Set.indicator_of_mem (show s ∈ {s | g s ≠ 0} from h)]
      exact hB s h
    · rw [hk, Set.indicator_of_notMem (show s ∉ {s | g s ≠ 0} from h), norm_zero]
      exact hB0
  have e : (fun s => (esymb u s - c) * g s) = k * g := by
    funext s
    by_cases h : g s ≠ 0
    · rw [Pi.mul_apply, hk, Set.indicator_of_mem (show s ∈ {s | g s ≠ 0} from h)]
    · rw [Pi.mul_apply, not_not.1 h, mul_zero, mul_zero]
  rw [e, ← calc_comp hAlg hΦ hkm ⟨B, hkb⟩ hg ⟨1, hgb⟩, ContinuousLinearMap.comp_apply]
  exact ((Φ k).le_opNorm _).trans (mul_le_mul_of_nonneg_right (calc_norm_le hAlg hΦ hkm hkb) (norm_nonneg _))

/-- The evolved filtered vector `e^{-iτH}g(H)ψ`, as the calculus of one function. -/
lemma norm_evolved_le (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) (hg : Measurable g)
    (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) (τ : ℝ) (v : Hil M) : ‖Φ (esymb τ * g) v‖ ≤ ‖Φ g v‖ := by
  have hb : ∀ s, ‖esymb τ s‖ ≤ 1 := fun s => (norm_esymb τ s).le
  rw [← calc_comp hAlg hΦ (continuous_esymb τ).measurable ⟨1, hb⟩ hg hgb, ContinuousLinearMap.comp_apply]
  refine ((Φ (esymb τ)).le_opNorm _).trans ?_
  exact (mul_le_mul_of_nonneg_right (calc_norm_le hAlg hΦ (continuous_esymb τ).measurable hb)
    (norm_nonneg _)).trans_eq (one_mul _)

/-- `⟨ψ₁, F₁^* e^{iτH} Ψ e^{-iτH} F₂ ψ₂⟩ = ⟨e^{-iτH}F₁ψ₁, Ψ e^{-iτH}F₂ψ₂⟩`. -/
lemma inner_conjugated (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) (hf : Measurable f)
    (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) (τ : ℝ)
    (P : Hil M →L[ℂ] Hil M) (ψ₁ ψ₂ : Hil M) :
    ⟪ψ₁, (ContinuousLinearMap.adjoint (Φ f) ∘L evol Φ (-τ) ∘L P ∘L evol Φ τ ∘L Φ g) ψ₂⟫_ℂ =
      ⟪Φ (esymb τ * f) ψ₁, P (Φ (esymb τ * g) ψ₂)⟫_ℂ := by
  have hb : ∀ t : ℝ, ∃ C : ℝ, ∀ s, ‖esymb t s‖ ≤ C := fun t => ⟨1, fun s => (norm_esymb t s).le⟩
  have ev : ∀ t, evol Φ t = Φ (esymb t) := fun t => rfl
  have h1 : ContinuousLinearMap.adjoint (Φ (esymb τ)) = Φ (esymb (-τ)) := by
    rw [calc_adjoint hAlg hΦ (continuous_esymb τ).measurable (hb τ)]
    exact congrArg Φ (funext fun s => QD.Lib.CalcEvol.conj_phase τ s)
  have h2 : ∀ v, Φ (esymb τ) (Φ g v) = Φ (esymb τ * g) v := fun v => by
    rw [← calc_comp hAlg hΦ (continuous_esymb τ).measurable (hb τ) hg hgb]
    rfl
  have h3 : ∀ v, Φ (esymb τ) (Φ f v) = Φ (esymb τ * f) v := fun v => by
    rw [← calc_comp hAlg hΦ (continuous_esymb τ).measurable (hb τ) hf hfb]
    rfl
  simp only [ContinuousLinearMap.comp_apply, ev]
  rw [ContinuousLinearMap.adjoint_inner_right, ← h1, ContinuousLinearMap.adjoint_inner_right, h2, h3]

/-- **The difference as a commutator** (proof of Lemma 20.5): the scalar `c` cancels, since `F₀` equals one on the
supports of
`F₁` and `F₂`. -/
lemma inner_upsilon_sub (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) (χ₀ χ₁ χ₂ : ℝ → ℝ) (E δ r : ℝ)
    (q : R3) (t t' : ℝ) (c : ℂ) (hm₀ : Measurable (filterFn χ₀ E δ)) (hb₀ : ∃ C : ℝ, ∀ s, ‖filterFn χ₀ E δ s‖ ≤ C)
    (hm₁ : Measurable (filterFn χ₁ E δ)) (hb₁ : ∃ C : ℝ, ∀ s, ‖filterFn χ₁ E δ s‖ ≤ C)
    (hm₂ : Measurable (filterFn χ₂ E δ)) (hb₂ : ∃ C : ℝ, ∀ s, ‖filterFn χ₂ E δ s‖ ≤ C)
    (h₁ : ∀ s, filterFn χ₀ E δ s * filterFn χ₁ E δ s = filterFn χ₁ E δ s)
    (h₂ : ∀ s, filterFn χ₀ E δ s * filterFn χ₂ E δ s = filterFn χ₂ E δ s) (ψ₁ ψ₂ : Hil M) :
    let w₁ := Φ (esymb (r ^ 2 * t') * filterFn χ₁ E δ) ψ₁
    let w₂ := Φ (esymb (r ^ 2 * t) * filterFn χ₂ E δ) ψ₂
    let T := Φ fun s => (esymb (r ^ 2 * (t' - t)) s - c) * filterFn χ₀ E δ s
    ⟪ψ₁, (upsilonOp Φ χ₁ χ₂ E δ r q t' - upsilonOp Φ χ₁ χ₂ E δ r q t) ψ₂⟫_ℂ =
      (δ : ℂ)⁻¹ * ⟪w₁, (phaseMultiplier M q r ∘L T - T ∘L phaseMultiplier M q r) w₂⟫_ℂ := by
  intro w₁ w₂ T
  set u : ℝ := r ^ 2 * (t' - t) with hu
  set g₀ := filterFn χ₀ E δ with hg₀
  set g₁ := filterFn χ₁ E δ with hg₁
  set g₂ := filterFn χ₂ E δ with hg₂
  set Ps := phaseMultiplier M q r with hPs
  have hpm : ∀ (τ : ℝ) (g : ℝ → ℂ), Measurable g → Measurable (esymb τ * g) := fun τ g hg =>
    (continuous_esymb τ).measurable.mul hg
  have hpb : ∀ (τ : ℝ) (g : ℝ → ℂ), (∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) → ∃ C : ℝ, ∀ s, ‖(esymb τ * g) s‖ ≤ C := by
    intro τ g ⟨C, hC⟩
    exact ⟨C, fun s => by
      rw [Pi.mul_apply, norm_mul, norm_esymb, one_mul]
      exact hC s⟩
  obtain ⟨C₀, hC₀⟩ := hb₀
  have htm : ∀ (v : ℝ) (d : ℂ), Measurable fun s => (esymb v s - d) * g₀ s := fun v d =>
    ((continuous_esymb v).measurable.sub_const d).mul hm₀
  have htb : ∀ (v : ℝ) (d : ℂ), ∃ C : ℝ, ∀ s, ‖(esymb v s - d) * g₀ s‖ ≤ C := fun v d =>
    ⟨(1 + ‖d‖) * C₀, fun s => by
      rw [norm_mul]
      refine mul_le_mul ((norm_sub_le _ _).trans ?_) (hC₀ s) (norm_nonneg _) (add_nonneg zero_le_one (norm_nonneg _))
      rw [norm_esymb]⟩
  have key : ∀ (v τ : ℝ) (d : ℂ) (g : ℝ → ℂ), Measurable g → (∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) →
      (∀ s, g₀ s * g s = g s) → ∀ ψ : Hil M,
      Φ (fun s => (esymb v s - d) * g₀ s) (Φ (esymb τ * g) ψ) =
        Φ (esymb (v + τ) * g) ψ - d • Φ (esymb τ * g) ψ := by
    intro v τ d g hg hgb h ψ
    have e : (fun s => (esymb v s - d) * g₀ s) * (esymb τ * g) = esymb (v + τ) * g + (-d) • (esymb τ * g) := by
      funext s
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      rw [← esymb_add]
      linear_combination (esymb v s - d) * esymb τ s * h s
    have hsm : Measurable ((-d) • (esymb τ * g)) := (hpm τ g hg).const_smul (-d)
    have hsb : ∃ C : ℝ, ∀ s, ‖((-d) • (esymb τ * g)) s‖ ≤ C := by
      obtain ⟨C, hC⟩ := hpb τ g hgb
      exact ⟨‖d‖ * C, fun s => by
        rw [Pi.smul_apply, norm_smul, norm_neg]
        exact mul_le_mul_of_nonneg_left (hC s) (norm_nonneg _)⟩
    have hadd := ((hAlg (Hil M) _ _ hΦ).2 _ _ (hpm (v + τ) g hg) (hpb (v + τ) g hgb) hsm hsb).1
    have hsmul := ((hAlg (Hil M) _ _ hΦ).2 _ _ (hpm τ g hg) (hpb τ g hgb) (hpm τ g hg) (hpb τ g hgb)).2.1 (-d)
    rw [← ContinuousLinearMap.comp_apply, calc_comp hAlg hΦ (htm v d) (htb v d) (hpm τ g hg) (hpb τ g hgb), e, hadd,
      hsmul, add_apply, smul_apply, neg_smul, ← sub_eq_add_neg]
  have hT2 : T w₂ = Φ (esymb (r ^ 2 * t') * g₂) ψ₂ - c • w₂ := by
    have h := key u (r ^ 2 * t) c g₂ hm₂ hb₂ h₂ ψ₂
    rwa [show u + r ^ 2 * t = r ^ 2 * t' by rw [hu]; ring] at h
  have hadj : ContinuousLinearMap.adjoint T = Φ fun s => (esymb (-u) s - conj c) * g₀ s := by
    change ContinuousLinearMap.adjoint (Φ fun s => (esymb u s - c) * g₀ s) = _
    rw [calc_adjoint hAlg hΦ (htm u c) (htb u c)]
    refine congrArg Φ (funext fun s => ?_)
    have hr : conj (g₀ s) = g₀ s := by
      rw [hg₀, filterFn, Complex.conj_ofReal]
    have hce : conj (esymb u s) = esymb (-u) s := QD.Lib.CalcEvol.conj_phase u s
    rw [map_mul, map_sub, hce, hr]
  have hT1 : ContinuousLinearMap.adjoint T w₁ = Φ (esymb (r ^ 2 * t) * g₁) ψ₁ - conj c • w₁ := by
    rw [hadj]
    have h := key (-u) (r ^ 2 * t') (conj c) g₁ hm₁ hb₁ h₁ ψ₁
    rwa [show -u + r ^ 2 * t' = r ^ 2 * t by rw [hu]; ring] at h
  have hU : ∀ τ : ℝ, ⟪ψ₁, upsilonOp Φ χ₁ χ₂ E δ r q τ ψ₂⟫_ℂ =
      (δ : ℂ)⁻¹ * ⟪Φ (esymb (r ^ 2 * τ) * g₁) ψ₁, Ps (Φ (esymb (r ^ 2 * τ) * g₂) ψ₂)⟫_ℂ := by
    intro τ
    rw [upsilonOp, smul_apply, inner_smul_right, inner_conjugated hAlg hΦ hm₁ hb₁ hm₂ hb₂]
  have h4 : ⟪w₁, T (Ps w₂)⟫_ℂ = ⟪Φ (esymb (r ^ 2 * t) * g₁) ψ₁, Ps w₂⟫_ℂ - c * ⟪w₁, Ps w₂⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hT1, inner_sub_left, inner_smul_left, Complex.conj_conj]
  rw [sub_apply, inner_sub_right, hU, hU, ← mul_sub, sub_apply, inner_sub_right, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hT2, h4, map_sub, map_smul, inner_sub_right, inner_smul_right]
  congr 1
  change _ = ⟪w₁, Ps (Φ (esymb (r ^ 2 * t') * g₂) ψ₂)⟫_ℂ - c * ⟪w₁, Ps w₂⟫_ℂ -
    (⟪Φ (esymb (r ^ 2 * t) * g₁) ψ₁, Ps w₂⟫_ℂ - c * ⟪w₁, Ps w₂⟫_ℂ)
  ring

end QD.IncrementsCharacter
