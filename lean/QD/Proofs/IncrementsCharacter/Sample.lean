module

public import QD.Defs.M15.Upsilon
public import QD.Defs.Model.Conductance
public import QD.Lib.GoodGaussian
public import QD.Lib.AnnealedLaw
public import QD.Lib.CubeEntries
public import QD.Lib.MatrixCalculus
public import QD.Proofs.IncrementsCharacter.Algebra

/-!
# Lemma 20.5: the samples

Almost every sample `H` is a good matrix, for which the canonical Borel calculus
`psi H` exists; averages over the model are obtained from averages over the conditional law; and the filters of (20.1).
-/

@[expose] public section

open MeasureTheory UnboundedSpectral
open scoped InnerProductSpace ContDiff ENNReal

namespace QD.IncrementsCharacter

open QD.Lib.ResolventLimit QD.Lib.MatrixCalculus

variable {M : ℕ}

/-! ### Almost every sample is good -/

lemma ae_good_field {μc : Measure Cond} {cstar : ℝ} {Rdep : ℕ} (hlaw : IsAdmissibleLaw μc cstar Rdep) :
    ∀ᵐ cf ∂μc, ∀ᵐ A ∂hamLaw M cf, QD.Lib.ResolventLimit.Good A := by
  obtain ⟨-, hc0, -, -, -, -, hell⟩ := hlaw
  refine hell.mono fun cf h => ?_
  exact QD.Lib.GoodGaussian.ae_good_hamLaw_of_walk_le cf (B := 1) fun x y =>
    QD.Lib.CubeEntries.walk_le_one (fun x j => hc0.le.trans (h.1 x j)) h.2 x y

lemma ae_good_sample {μc : Measure Cond} {cstar : ℝ} {Rdep : ℕ} (hlaw : IsAdmissibleLaw μc cstar Rdep)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {c : Ω → Cond} {H : Ω → Mat M} (hc : P.map c = μc)
    (hH : IsConditionalHamiltonian M P c H) : ∀ᵐ w ∂P, QD.Lib.ResolventLimit.Good (H w) := by
  have hS : MeasurableSet {A : Mat M | ¬ QD.Lib.ResolventLimit.Good A} := measurableSet_good.compl
  have h := QD.Lib.AnnealedLaw.measure_preimage_eq_mixture hH hS
  rw [ae_iff]
  change P (H ⁻¹' {A : Mat M | ¬ QD.Lib.ResolventLimit.Good A}) = 0
  rw [h, hc]
  refine (lintegral_congr_ae ((ae_good_field (M := M) hlaw).mono fun cf hcf => ?_)).trans lintegral_zero
  exact ae_iff.1 hcf

/-- An annealed bound for a nonnegative function of `H`. -/
lemma integral_annealed {μc : Measure Cond} [IsProbabilityMeasure μc] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {c : Ω → Cond} {H : Ω → Mat M} (hc : P.map c = μc) (hH : IsConditionalHamiltonian M P c H) (f : Mat M → ℝ)
    (hf : Measurable f) (hf0 : ∀ A, 0 ≤ f A) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᵐ cf ∂μc, Integrable f (hamLaw M cf) ∧ ∫ A, f A ∂hamLaw M cf ≤ B) : ∫ w, f (H w) ∂P ≤ B := by
  have h1 : ∫⁻ w, ENNReal.ofReal (f (H w)) ∂P ≤ ENNReal.ofReal B := by
    refine QD.Lib.AnnealedLaw.annealed (g := fun A => ENNReal.ofReal (f A)) hH hc hf.ennreal_ofReal
      (h.mono fun cf hcf => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal hcf.1 (ae_of_all _ hf0)]
    exact ENNReal.ofReal_le_ofReal hcf.2
  have hm : AEStronglyMeasurable (fun w => f (H w)) P := (hf.comp hH.2.1).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => hf0 (H w)) hm]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq (ENNReal.toReal_ofReal hB)

/-! ### The canonical calculus on every matrix -/

lemma entryMeasurable_psi {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    EntryMeasurable fun h : Mat M => psi h f :=
  fun a b => measurable_entry_psi a b hf hc

/-- A norm bound of `psi h f` for every matrix (`psi` vanishes on the bad ones). -/
lemma norm_psi_le (hAlg : BorelCalculusAlgebra.Stmt) (h : Mat M) {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ s, ‖f s‖ ≤ C) : ‖psi h f‖ ≤ C := by
  by_cases g : QD.Lib.ResolventLimit.Good h
  · exact calc_norm_le hAlg (psi_calc g) hf hC
  · rw [psi_bad g, norm_zero]
    exact hC0

/-! ### The filters -/

variable {χ : ℝ → ℝ} {E δ L : ℝ}

lemma continuous_filterFn (hχ : Continuous χ) : Continuous (filterFn χ E δ) := by
  unfold filterFn
  exact Complex.continuous_ofReal.comp (hχ.comp ((continuous_id.sub continuous_const).div_const δ))

lemma abs_sub_le_of_filterFn_ne (hs : tsupport χ ⊆ Set.Icc (-L) L) (hδ : 0 < δ) {s : ℝ}
    (h : filterFn χ E δ s ≠ 0) : |s - E| ≤ δ * L := by
  have h1 : χ ((s - E) / δ) ≠ 0 := fun k => h (by rw [filterFn, k, Complex.ofReal_zero])
  have h2 := hs (subset_tsupport χ h1)
  rw [Set.mem_Icc, le_div_iff₀ hδ, div_le_iff₀ hδ] at h2
  rw [abs_le]
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

lemma hasCompactSupport_filterFn (hs : tsupport χ ⊆ Set.Icc (-L) L) (hδ : 0 < δ) :
    HasCompactSupport (filterFn χ E δ) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := E - δ * L) (b := E + δ * L)) fun s hs' => ?_
  by_contra h
  have k := abs_le.1 (abs_sub_le_of_filterFn_ne hs hδ h)
  exact hs' ⟨by linarith [k.1], by linarith [k.2]⟩

lemma norm_filterFn_le {b : ℝ} (h : ∀ θ, |χ θ| ≤ b) (s : ℝ) : ‖filterFn χ E δ s‖ ≤ b := by
  rw [filterFn, Complex.norm_real, Real.norm_eq_abs]
  exact h _

/-- **The window of the plateau** (proof of Lemma 20.5): the margins and the support bound of a cutoff of the supports of
`χ₁, χ₂`
supported within `min(margin, 1)/2` of them. -/
lemma cover_window {margin : ℝ} (hmargin : 0 < margin) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {χ₀ χ₁ χ₂ : ℝ → ℝ}
    (hs₁ : tsupport χ₁ ⊆ Set.Icc (-L) L) (hs₂ : tsupport χ₂ ⊆ Set.Icc (-L) L)
    (ha₁ : IsAdmissibleCenter margin χ₁ E δ) (ha₂ : IsAdmissibleCenter margin χ₂ E δ)
    (hcov : ∀ θ ∈ tsupport χ₀, ∃ a ∈ tsupport χ₁ ∪ tsupport χ₂, ∃ b ∈ tsupport χ₁ ∪ tsupport χ₂,
      a - min margin 1 / 2 ≤ θ ∧ θ ≤ b + min margin 1 / 2) :
    tsupport χ₀ ⊆ Set.Icc (-(|L| + 1)) (|L| + 1) ∧ IsAdmissibleCenter (min margin 1 / 4) χ₀ E δ ∧
      ∀ θ ∈ tsupport χ₀, E + δ * θ ∈ Set.Icc (-2 + min margin 1 / 4) (2 - min margin 1 / 4) := by
  set mg := min margin 1 with hmg
  have hmg0 : 0 < mg := lt_min hmargin one_pos
  have hmg1 : mg ≤ 1 := min_le_right _ _
  have hmgm : mg ≤ margin := min_le_left _ _
  have key : ∀ a ∈ tsupport χ₁ ∪ tsupport χ₂, -L ≤ a ∧ a ≤ L ∧ -2 + mg < E + δ * a ∧ E + δ * a < 2 - mg := by
    intro a ha
    have h : (-L ≤ a ∧ a ≤ L) ∧ ∀ u : ℝ, |u| ≤ margin → E + δ * a + u ∈ Set.Ioo (-2 : ℝ) 2 := by
      rcases ha with ha | ha
      exacts [⟨hs₁ ha, ha₁ a ha⟩, ⟨hs₂ ha, ha₂ a ha⟩]
    have h1 := h.2 (-mg) (by rwa [abs_neg, abs_of_pos hmg0])
    have h2 := h.2 mg (by rwa [abs_of_pos hmg0])
    exact ⟨h.1.1, h.1.2, by linarith [h1.1], by linarith [h2.2]⟩
  have win : ∀ θ ∈ tsupport χ₀, (-(|L| + 1) ≤ θ ∧ θ ≤ |L| + 1) ∧ -2 + mg / 2 < E + δ * θ ∧
      E + δ * θ < 2 - mg / 2 := by
    intro θ hθ
    obtain ⟨a, ha, b, hb, h1, h2⟩ := hcov θ hθ
    obtain ⟨a1, -, a3, -⟩ := key a ha
    obtain ⟨-, b2, -, b4⟩ := key b hb
    have hL := le_abs_self L
    have d1 : δ * (mg / 2) ≤ mg / 2 := mul_le_of_le_one_left (by positivity) hδ1
    have d2 := mul_le_mul_of_nonneg_left h1 hδ0.le
    have d3 := mul_le_mul_of_nonneg_left h2 hδ0.le
    rw [mul_sub] at d2
    rw [mul_add] at d3
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  refine ⟨fun θ hθ => (win θ hθ).1, fun θ hθ u hu => ?_, fun θ hθ => ?_⟩
  · obtain ⟨-, h1, h2⟩ := win θ hθ
    have k := abs_le.1 hu
    exact ⟨by linarith [k.1], by linarith [k.2]⟩
  · obtain ⟨-, h1, h2⟩ := win θ hθ
    exact ⟨by linarith, by linarith⟩

end QD.IncrementsCharacter
