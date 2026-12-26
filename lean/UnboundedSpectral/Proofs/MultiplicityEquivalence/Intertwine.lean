module

public import UnboundedSpectral.Proofs.MultiplicityEquivalence.Construct
public import UnboundedSpectral.Proofs.BorelCalculusMeasures
public import UnboundedSpectral.Proofs.BorelCalculusAlgebra
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Rank form ⇒ standard form: intertwining

`⟪W y, g • X n⟫ = ⟪y, Φ (1_I g) b n⟫` (true at `y = b m` by the polarized density formula, then by density);
`W (Φ f (b n)) = f • X n` (the three inner products of `W (Φ f (b n))` and `f • X n` all equal `⟪b n, Φ (1_I |f|²) b n⟫`);
then every `v` by density and a.e. convergent subsequences.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace UnboundedSpectral.MultiplicityEquivalence

/-- An a.e. identity `F₁ k = c • F₂ k` passes to `L²` limits. -/
theorem ae_eq_smul_of_tendsto {μ : Measure ℝ} {F₁ F₂ : ℕ → Lp L2N 2 μ} {G₁ G₂ : Lp L2N 2 μ}
    (h₁ : Tendsto F₁ atTop (𝓝 G₁)) (h₂ : Tendsto F₂ atTop (𝓝 G₂)) (c : ℝ → ℂ)
    (h : ∀ k, (F₁ k : ℝ → L2N) =ᵐ[μ] fun s => c s • (F₂ k : ℝ → L2N) s) :
    (G₁ : ℝ → L2N) =ᵐ[μ] fun s => c s • (G₂ : ℝ → L2N) s := by
  obtain ⟨ns₁, hns₁, hae₂⟩ := (tendstoInMeasure_of_tendsto_Lp h₂).exists_seq_tendsto_ae
  obtain ⟨ns₂, hns₂, hae₁⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h₁.comp hns₁.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hae₁, hae₂, ae_all_iff.2 h] with s hs1 hs2 hs3
  have hs2' := (hs2.comp hns₂.tendsto_atTop).const_smul (c s)
  refine tendsto_nhds_unique hs1 ?_
  have hfun : (fun k => ((F₁ ∘ ns₁) (ns₂ k) : ℝ → L2N) s) = (fun k => c s • (F₂ (ns₁ (ns₂ k)) : ℝ → L2N) s) :=
    funext fun k => hs3 _
  rw [hfun]
  exact hs2'

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace CoreHyp

variable {A : E →ₗ.[ℂ] E} {Φ : (ℝ → ℂ) → E →L[ℂ] E} {b : ℕ → E} {I : Set ℝ} {ρ : ℕ → ℕ → ℝ → ℂ}
  (H : CoreHyp A Φ b I ρ)
include H

theorem memLp_smul_fib (n : ℕ) {g : ℝ → ℂ} (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) :
    MemLp (fun s => g s • fib (fun i j => ρ i j s) n) 2 (volume.restrict I) := by
  obtain ⟨C, hC⟩ := hgb
  exact (memLp_top_of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)).smul (H.memLp_fib n)

/-- The class of `g • x n` in `L²(I; ℓ²)`. -/
noncomputable def gX (n : ℕ) {g : ℝ → ℂ} (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) : L2I I :=
  (H.memLp_smul_fib n hg hgb).toLp _

theorem coeFn_gX (n : ℕ) {g : ℝ → ℂ} (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) :
    (H.gX n hg hgb : ℝ → L2N) =ᵐ[volume.restrict I] fun s => g s • fib (fun i j => ρ i j s) n :=
  MemLp.coeFn_toLp _

/-- The polarized density formula at a pair of family vectors. -/
theorem inner_indicator_b (m n : ℕ) {g : ℝ → ℂ} (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) :
    ⟪b m, Φ (I.indicator g) (b n)⟫_ℂ = ∫ s in I, g s * ρ m n s :=
  inner_indicator_pair H.hΦ H.hcalc H.hP H.hI (H.hρm m m) (H.hρm m n) (H.hρm n m) (H.hρm n n) (H.hρ m m).1
    (H.hρ m n).1 (H.hρ n m).1 (H.hρ n n).1 (H.hρ m m).2 (H.hρ m n).2 (H.hρ n m).2 (H.hρ n n).2 hg hgb

theorem inner_X_gX (m n : ℕ) {g : ℝ → ℂ} (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) :
    ⟪H.X m, H.gX n hg hgb⟫_ℂ = ⟪b m, Φ (I.indicator g) (b n)⟫_ℂ := by
  rw [H.inner_indicator_b m n hg hgb, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [H.coeFn_X m, H.coeFn_gX n hg hgb, H.ae_inner_fib] with s h1 h2 h3
  rw [h1, h2, inner_smul_right, h3]

/-- **`⟪W y, g • X n⟫ = ⟪y, Φ (1_I g) b n⟫`.** -/
theorem inner_W_gX (n : ℕ) {g : ℝ → ℂ} (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) (y : E) :
    ⟪H.W y, H.gX n hg hgb⟫_ℂ = ⟪y, Φ (I.indicator g) (b n)⟫_ℂ := by
  refine H.denseRange_T₁.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun c => ?_
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => rw [map_add, map_add, inner_add_left, inner_add_left, h₁, h₂]
  | single m a =>
    rw [Finsupp.linearCombination_single, map_smul, inner_smul_left, inner_smul_left, H.W_b, H.inner_X_gX]

theorem calc_mul_proj {f : ℝ → ℂ} (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) (v : E) :
    Φ (I.indicator 1) (Φ f v) = Φ (I.indicator f) v := by
  have h1 : ∀ s, ‖I.indicator (1 : ℝ → ℂ) s‖ ≤ 1 := fun s => by
    by_cases hs : s ∈ I <;> simp [hs]
  have hm : Measurable (I.indicator (1 : ℝ → ℂ)) := measurable_const.indicator H.hI
  have hmul := ((H.hAlg E A Φ H.hΦ).2 _ f hm ⟨1, h1⟩ hf hfb).2.2.1
  have hfun : I.indicator (1 : ℝ → ℂ) * f = I.indicator f := by
    funext s
    by_cases hs : s ∈ I <;> simp [hs]
  rw [hfun] at hmul
  rw [hmul]
  rfl

theorem inner_calc_indicator {f : ℝ → ℂ} (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) (v : E) :
    ⟪Φ f v, Φ (I.indicator f) v⟫_ℂ = ⟪v, Φ (I.indicator ((fun s => conj (f s)) * f)) v⟫_ℂ := by
  rw [BorelCalculusMeasures.inner_apply_apply H.hAlg H.hΦ hf hfb (hf.indicator H.hI) (bounded_indicator_of hfb)]
  congr 3
  funext s
  by_cases hs : s ∈ I <;> simp [hs]

/-- **`W (Φ f (b n)) = f • X n`.** -/
theorem W_calc_b (n : ℕ) {f : ℝ → ℂ} (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) :
    H.W (Φ f (b n)) = H.gX n hf hfb := by
  set g₀ : ℝ → ℂ := (fun s => conj (f s)) * f with hg₀
  have hg₀m : Measurable g₀ := (BorelCalculusAlgebra.measurable_conj hf).mul hf
  have hg₀b : ∃ C : ℝ, ∀ s, ‖g₀ s‖ ≤ C :=
    BorelCalculusAlgebra.bounded_mul_real (BorelCalculusMeasures.bounded_conj hfb) hfb
  set K := ⟪b n, Φ (I.indicator g₀) (b n)⟫_ℂ with hKdef
  have ha : ⟪H.W (Φ f (b n)), H.W (Φ f (b n))⟫_ℂ = K := by
    rw [H.inner_W, H.calc_mul_proj hf hfb, H.inner_calc_indicator hf hfb]
  have hb : ⟪H.W (Φ f (b n)), H.gX n hf hfb⟫_ℂ = K := by
    rw [H.inner_W_gX, H.inner_calc_indicator hf hfb]
  have hc : ⟪H.gX n hf hfb, H.gX n hf hfb⟫_ℂ = K := by
    rw [hKdef, inner_indicator_self H.hΦ H.hcalc H.hP H.hI (H.hρm n n) (H.hρ n n).1 (H.hρ n n).2 hg₀m hg₀b, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [H.coeFn_gX n hf hfb, H.ae_inner_fib] with s h1 h2
    rw [h1, inner_smul_left, inner_smul_right, h2, hg₀, Pi.mul_apply, mul_assoc]
  have hK : conj K = K := by rw [← ha, inner_conj_symm]
  have hz : ⟪H.W (Φ f (b n)) - H.gX n hf hfb, H.W (Φ f (b n)) - H.gX n hf hfb⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, ha, hb, hc, ← inner_conj_symm, hb, hK]
    ring
  exact sub_eq_zero.1 (inner_self_eq_zero.1 hz)

theorem W_calc_T {f : ℝ → ℂ} (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) (c : ℕ →₀ ℂ) :
    (H.W (Φ f (Finsupp.linearCombination ℂ b c)) : ℝ → L2N) =ᵐ[volume.restrict I]
      fun s => f s • (H.W (Finsupp.linearCombination ℂ b c) : ℝ → L2N) s := by
  induction c using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero]
    filter_upwards [Lp.coeFn_zero (E := L2N) (p := 2) (μ := volume.restrict I)] with s hs
    rw [hs, Pi.zero_apply, smul_zero]
  | add c₁ c₂ h₁ h₂ =>
    simp only [map_add]
    filter_upwards [Lp.coeFn_add (H.W (Φ f (Finsupp.linearCombination ℂ b c₁)))
      (H.W (Φ f (Finsupp.linearCombination ℂ b c₂))), Lp.coeFn_add (H.W (Finsupp.linearCombination ℂ b c₁))
      (H.W (Finsupp.linearCombination ℂ b c₂)), h₁, h₂] with s e1 e2 e3 e4
    rw [e1, e2, Pi.add_apply, Pi.add_apply, e3, e4, smul_add]
  | single m a =>
    simp only [Finsupp.linearCombination_single, map_smul, H.W_b, H.W_calc_b m hf hfb]
    filter_upwards [Lp.coeFn_smul a (H.gX m hf hfb), Lp.coeFn_smul a (H.X m), H.coeFn_gX m hf hfb,
      H.coeFn_X m] with s e1 e2 e3 e4
    rw [e1, e2, Pi.smul_apply, Pi.smul_apply, e3, e4, smul_comm]

/-- **Intertwining: `W (Φ f v) = f • W v`.** -/
theorem W_calc {f : ℝ → ℂ} (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) (v : E) :
    (H.W (Φ f v) : ℝ → L2N) =ᵐ[volume.restrict I] fun s => f s • (H.W v : ℝ → L2N) s := by
  have hv : v ∈ closure (Set.range (Finsupp.linearCombination ℂ b)) := by
    rw [H.denseRange_T₁.closure_range]
    trivial
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hv
  choose c hc using hu
  have h₂ : Tendsto (fun k => H.W (u k)) atTop (𝓝 (H.W v)) := (H.W.continuous.tendsto v).comp hlim
  have h₁ : Tendsto (fun k => H.W (Φ f (u k))) atTop (𝓝 (H.W (Φ f v))) :=
    ((H.W.comp (Φ f)).continuous.tendsto v).comp hlim
  refine ae_eq_smul_of_tendsto h₁ h₂ f fun k => ?_
  rw [← hc k]
  exact H.W_calc_T hf hfb (c k)

end CoreHyp

end UnboundedSpectral.MultiplicityEquivalence
