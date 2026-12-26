module

public import QD.Statements.M5.M5GaussianClaim
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Proof of `QD.M5GaussianClaim.Stmt` (`M5GaussianClaim`)

§9.5: `ς(Z)^a ≤ b^{ak} exp(a Tr(Z^*Z)/(2b²))` for every `b ≥ 1`, the trace is at most `C/M` times a
sum of at most `Ck M` standard Gaussian squares by the degree bound, and the Gaussian integral is explicit. Both choices of `Z` are
blocks of `H'` with the columns at the orbitals of `Ω`, so one estimate with arbitrary rows covers them.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal ComplexOrder

namespace QD.M5GaussianClaim

lemma max_one_sqrt_le {b l : ℝ} (hb : 1 ≤ b) (hl : 0 ≤ l) : max 1 √l ≤ b * Real.exp (l / (2 * b ^ 2)) := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have he : 1 ≤ Real.exp (l / (2 * b ^ 2)) := Real.one_le_exp (by positivity)
  refine max_le (one_le_mul_of_one_le_of_one_le hb he) ?_
  set x := √l / b with hx
  have h1 : x ≤ Real.exp (x ^ 2 / 2) :=
    le_trans (by nlinarith only [sq_nonneg (x - 1)]) (Real.add_one_le_exp _)
  have h2 : x ^ 2 / 2 = l / (2 * b ^ 2) := by
    rw [hx, div_pow, Real.sq_sqrt hl]
    ring
  rw [h2, hx, div_le_iff₀ hb0] at h1
  rwa [mul_comm]

lemma varsigma_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (Z : Matrix m n ℂ) {b : ℝ} (hb : 1 ≤ b) :
    varsigma Z ≤ b ^ Fintype.card n * Real.exp ((∑ j, ∑ i, ‖Z i j‖ ^ 2) / (2 * b ^ 2)) := by
  set h := Matrix.isHermitian_conjTranspose_mul_self Z
  have htr : ∑ j, h.eigenvalues j = ∑ j, ∑ i, ‖Z i j‖ ^ 2 := by
    have := congrArg Complex.re h.trace_eq_sum_eigenvalues
    simpa [Matrix.trace, Matrix.mul_apply, Complex.sq_norm, Complex.normSq_apply] using this.symm
  unfold varsigma
  refine (Finset.prod_le_prod₀ (s := Finset.univ) (g := fun j => b * Real.exp (h.eigenvalues j / (2 * b ^ 2)))
    (fun _ _ => zero_le_one.trans (le_max_left _ _))
    fun j _ => max_one_sqrt_le hb ((Matrix.posSemidef_conjTranspose_mul_self Z).eigenvalues_nonneg j)).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum, ← Finset.sum_div, htr]

lemma varsigma_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (Z : Matrix m n ℂ) : 0 ≤ varsigma Z :=
  Finset.prod_nonneg fun _ _ => zero_le_one.trans (le_max_left _ _)

lemma inv_sqrt_one_sub_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) : (√(1 - 2 * s))⁻¹ ≤ Real.exp (2 * s) := by
  have hpos : 0 < 1 - 2 * s := by linarith
  have h2 : Real.exp (-(4 * s)) ≤ 1 - 2 * s := by
    rw [Real.exp_neg]
    refine inv_le_of_inv_le₀ hpos ?_
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith only [h0, h1]
  have h3 : Real.exp (-(2 * s)) ≤ √(1 - 2 * s) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq, ← Real.exp_add]
    exact le_of_eq_of_le (by ring_nf) h2
  rw [Real.exp_neg] at h3
  exact inv_le_of_inv_le₀ (Real.exp_pos _) h3

lemma exp_sq_gaussian {s : ℝ} (hs : s < 1 / 2) :
    Integrable (fun x => Real.exp (s * x ^ 2)) (gaussianReal 0 1) ∧
      ∫ x, Real.exp (s * x ^ 2) ∂gaussianReal 0 1 = (√(1 - 2 * s))⁻¹ := by
  have hb : 0 < 1 / 2 - s := by linarith
  have hfun : (fun x => gaussianPDFReal 0 1 x * Real.exp (s * x ^ 2)) =
      fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - s) * x ^ 2) := by
    funext x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  constructor
  · rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF]
    simp only [mul_comm (Real.exp _)]
    rw [hfun]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul]
    rw [hfun, integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_inv]
    congr 1
    have h1 : 1 - 2 * s ≠ 0 := by linarith
    have h2 : 1 / 2 - s ≠ 0 := hb.ne'
    field_simp

lemma lintegral_exp_sum_sq {κ : Type*} [Fintype κ] (s : κ → ℝ) (h0 : ∀ p, 0 ≤ s p) (h1 : ∀ p, s p ≤ 1 / 4) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (∑ p, s p * g p ^ 2)) ∂(Measure.pi fun _ : κ => gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.exp (∑ p, 2 * s p)) := by
  have hs : ∀ p, s p < 1 / 2 := fun p => (h1 p).trans_lt (by norm_num)
  simp only [Real.exp_sum]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (f := fun p x => Real.exp (s p * x ^ 2)) fun p => (exp_sq_gaussian (hs p)).1)
    (ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_fintype_prod_eq_prod (f := fun p x => Real.exp (s p * x ^ 2))]
  refine Finset.prod_le_prod₀ (fun p _ => integral_nonneg fun _ => (Real.exp_pos _).le) fun p _ => ?_
  rw [(exp_sq_gaussian (hs p)).2]
  exact inv_sqrt_one_sub_le (h0 p) (h1 p)

section Graph

variable {σ : Type*} [Fintype σ] [DecidableEq σ] (G : SimpleGraph σ) [DecidableRel G.Adj] {M Δ : ℕ}

/-- The pairs of orbitals (row in `R`, column at a site of `Ω`) whose entry does not vanish identically. -/
def nearPairs (R : Finset (σ × Fin M)) (Ω : Finset σ) : Finset ((σ × Fin M) × (σ × Fin M)) :=
  (R ×ˢ orbitalsOf M Ω).filter fun p => p.1.1 = p.2.1 ∨ G.Adj p.1.1 p.2.1

lemma card_nearPairs_le (hΔ : ∀ x, G.degree x ≤ Δ) (R : Finset (σ × Fin M)) (Ω : Finset σ) :
    (nearPairs G R Ω).card ≤ (orbitalsOf M Ω).card * ((Δ + 1) * M) := by
  have hsub : nearPairs G R Ω ⊆ (orbitalsOf M Ω).biUnion fun c =>
      (insert c.1 (G.neighborFinset c.1) ×ˢ (Finset.univ : Finset (Fin M))).image fun r => (r, c) := by
    intro p hp
    rw [nearPairs, Finset.mem_filter, Finset.mem_product] at hp
    refine Finset.mem_biUnion.2 ⟨p.2, hp.1.2, Finset.mem_image.2 ⟨p.1, ?_, rfl⟩⟩
    refine Finset.mem_product.2 ⟨Finset.mem_insert.2 ?_, Finset.mem_univ _⟩
    rcases hp.2 with h | h
    · exact Or.inl h
    · exact Or.inr ((G.mem_neighborFinset _ _).2 h.symm)
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun c _ => ?_)
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  refine Nat.mul_le_mul_right _ ((Finset.card_insert_le _ _).trans ?_)
  rw [G.card_neighborFinset_eq_degree]
  exact Nat.add_le_add_right (hΔ _) 1

end Graph

lemma norm_sq_gaussMatOfNoise {ι : Type*} (sd : ι → ι → ℝ) (g : ι × ι → ℝ) (r c : ι) :
    ‖gaussMatOfNoise sd g r c‖ ^ 2 = sd r c ^ 2 / 2 * (g (r, c) ^ 2 + g (c, r) ^ 2) := by
  rw [Complex.sq_norm, gaussMatOfNoise, Complex.normSq_mul, Complex.normSq_ofReal, mul_comm Complex.I,
    Complex.normSq_add_mul_I]
  ring

lemma measurable_gaussMatOfNoise {ι : Type*} (sd : ι → ι → ℝ) : Measurable (gaussMatOfNoise sd) := by
  refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
  unfold gaussMatOfNoise
  fun_prop

/-- The moment bound for a block of `H'` with arbitrary rows and the columns at the orbitals of `Ω`. -/
lemma lintegral_varsigma_rpow_le {σ : Type*} [Fintype σ] [DecidableEq σ] (G : SimpleGraph σ) [DecidableRel G.Adj]
    {M Δ : ℕ} (hM : 1 ≤ M) (hΔ : ∀ x, G.degree x ≤ Δ) {cg Cg a b : ℝ} (hcg : 0 < cg) (hCg : cg ≤ Cg) (ha : 0 < a)
    (hb : 1 ≤ b) (hab : 2 * a * Cg ≤ b ^ 2) {μ : Measure (Matrix (σ × Fin M) (σ × Fin M) ℂ)}
    (hμ : M5.IsBlockGaussianLaw G cg Cg M μ) (R : Finset (σ × Fin M)) (Ω : Finset σ) :
    ∫⁻ H, ENNReal.ofReal (varsigma (rectBlock H R (orbitalsOf M Ω)) ^ a) ∂μ ≤
      ENNReal.ofReal (Real.exp ((a * Real.log b + (Δ + 1) / 2) * (M * Ω.card))) := by
  obtain ⟨v, -, hdiag, hadj, hzero, rfl⟩ := hμ
  set C := orbitalsOf M Ω with hC
  set k := C.card with hk
  have hkM : (k : ℝ) = M * Ω.card := by
    rw [hk, hC, orbitalsOf, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hCg0 : 0 < Cg := hcg.trans_le hCg
  have hv : ∀ x y, 0 ≤ v x y ∧ v x y ≤ if x = y ∨ G.Adj x y then Cg / M else 0 := by
    intro x y
    have hc : 0 ≤ cg / M := by positivity
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left (Or.inl rfl)]
      exact ⟨hc.trans (hdiag x).1, (hdiag x).2⟩
    by_cases hA : G.Adj x y
    · rw [ite_eq_left (Or.inr hA)]
      exact ⟨hc.trans (hadj x y hA).1, (hadj x y hA).2⟩
    rw [ite_eq_right (not_or.2 ⟨hxy, hA⟩), hzero x y hxy hA]
    exact ⟨le_rfl, le_rfl⟩
  set S := nearPairs G R Ω with hS
  set t : ℝ := a * Cg / (4 * b ^ 2 * M) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht8 : t ≤ 1 / 8 := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    rw [ht, div_le_iff₀ (by positivity)]
    nlinarith only [hab, mul_le_mul_of_nonneg_left hM1 (sq_nonneg b)]
  set w : (σ × Fin M) × (σ × Fin M) → ℝ := fun p => (if p ∈ S then 1 else 0) + if p.swap ∈ S then 1 else 0 with hw
  have hw0 : ∀ p, 0 ≤ w p := fun p => by
    simp only [hw]
    positivity
  have hw2 : ∀ p, w p ≤ 2 := fun p => by
    simp only [hw]
    split_ifs <;> norm_num
  have hsumw : ∑ p, w p = 2 * S.card := by
    have h1 : ∑ p, (if p ∈ S then (1 : ℝ) else 0) = S.card := by
      rw [Finset.sum_boole, Finset.filter_univ_mem]
    have h2 : ∑ p : (σ × Fin M) × (σ × Fin M), (if p.swap ∈ S then (1 : ℝ) else 0) = S.card := by
      rw [← h1]
      exact Equiv.sum_comp (Equiv.prodComm _ _) fun p => if p ∈ S then (1 : ℝ) else 0
    simp only [hw, Finset.sum_add_distrib, h1, h2]
    ring
  have hquad : ∀ g : (σ × Fin M) × (σ × Fin M) → ℝ, ∑ p, w p * g p ^ 2 = ∑ p ∈ S, (g p ^ 2 + g p.swap ^ 2) := by
    intro g
    have h1 : ∑ p, (if p ∈ S then g p ^ 2 else 0) = ∑ p ∈ S, g p ^ 2 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have h2 : ∑ p, (if p.swap ∈ S then g p ^ 2 else 0) = ∑ p ∈ S, g p.swap ^ 2 := by
      rw [← Finset.univ_inter S, ← Finset.sum_ite_mem]
      exact (Equiv.sum_comp (Equiv.prodComm _ _)
        fun p => if p ∈ S then g p.swap ^ 2 else 0).symm ▸ by simp [Prod.swap]
    simp only [hw, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, h1, h2]
  set sd : σ × Fin M → σ × Fin M → ℝ := fun x y => √(v x.1 y.1) with hsd
  have htr : ∀ g : (σ × Fin M) × (σ × Fin M) → ℝ,
      ∑ j : C, ∑ i : R, ‖rectBlock (gaussMatOfNoise sd g) R C i j‖ ^ 2 ≤ Cg / (2 * M) * ∑ p, w p * g p ^ 2 := by
    intro g
    have h1 : ∑ j : C, ∑ i : R, ‖rectBlock (gaussMatOfNoise sd g) R C i j‖ ^ 2 =
        ∑ p ∈ R ×ˢ C, ‖gaussMatOfNoise sd g p.1 p.2‖ ^ 2 := by
      rw [Finset.sum_product_right, ← Finset.sum_coe_sort C]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_coe_sort R fun i => ‖gaussMatOfNoise sd g i j‖ ^ 2
    rw [h1, hquad, hS, nearPairs, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [norm_sq_gaussMatOfNoise, hsd]
    simp only [Real.sq_sqrt (hv _ _).1]
    have h2 := (hv p.1.1 p.2.1).2
    split_ifs at h2 ⊢
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← div_div, div_right_comm]
      linarith only [h2]
    · rw [le_antisymm h2 (hv _ _).1, zero_div, zero_mul, mul_zero]
  set F : Matrix (σ × Fin M) (σ × Fin M) ℂ → ℝ≥0∞ := fun H => ENNReal.ofReal
    (b ^ (a * k) * Real.exp (a / (2 * b ^ 2) * ∑ j : C, ∑ i : R, ‖rectBlock H R C i j‖ ^ 2)) with hF
  have hFm : Measurable F := by
    have : ∀ (i : R) (j : C), Measurable fun H : Matrix (σ × Fin M) (σ × Fin M) ℂ => rectBlock H R C i j :=
      fun i j => (measurable_pi_apply j.1).comp (measurable_pi_apply i.1)
    fun_prop
  have hpt : ∀ H, ENNReal.ofReal (varsigma (rectBlock H R C) ^ a) ≤ F H := by
    intro H
    refine ENNReal.ofReal_le_ofReal ?_
    refine (Real.rpow_le_rpow (varsigma_nonneg _) (varsigma_le _ hb) ha.le).trans_eq ?_
    rw [Fintype.card_coe, ← hk, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.rpow_natCast_mul hb0.le,
      mul_comm (k : ℝ), ← Real.exp_mul]
    ring_nf
  refine (lintegral_mono hpt).trans ?_
  rw [gaussMatLaw, lintegral_map hFm (measurable_gaussMatOfNoise _)]
  have hle : ∀ g, F (gaussMatOfNoise sd g) ≤
      ENNReal.ofReal (b ^ (a * k)) * ENNReal.ofReal (Real.exp (∑ p, t * w p * g p ^ 2)) := by
    intro g
    rw [hF, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
    refine (mul_le_mul_of_nonneg_left (htr g) (by positivity)).trans_eq ?_
    simp only [mul_assoc t, ← Finset.mul_sum]
    rw [ht]
    ring
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (lintegral_exp_sum_sq (fun p => t * w p) (fun p => mul_nonneg ht0 (hw0 p)) fun p =>
    (mul_le_mul ht8 (hw2 p) (hw0 p) (by norm_num)).trans_eq (by norm_num)) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_def_of_pos hb0, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have hcard : (S.card : ℝ) ≤ k * ((Δ + 1) * M) := by
    exact_mod_cast card_nearPairs_le G hΔ R Ω
  have h4 : ∑ p, 2 * (t * w p) = 4 * t * S.card := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsumw]
    ring
  have h5 : 4 * t * S.card ≤ (Δ + 1) / 2 * k := by
    refine (mul_le_mul_of_nonneg_left hcard (by positivity)).trans ?_
    have h6 : 4 * t * (k * ((Δ + 1) * M)) = a * Cg / b ^ 2 * ((Δ + 1) * k) := by
      rw [ht]
      field_simp
    have h7 : a * Cg / b ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hab]
    rw [h6]
    exact (mul_le_mul_of_nonneg_right h7 (by positivity)).trans_eq (by ring)
  rw [h4, ← hkM]
  linarith only [h5]

theorem proof : QD.M5GaussianClaim.Stmt := by
  intro cg Cg hcg hCg Δ a ha
  have hCg0 : 0 < Cg := hcg.trans_le hCg
  set b : ℝ := 1 + 2 * a * Cg with hbdef
  have h2 : 0 ≤ 2 * a * Cg := by positivity
  have hb : 1 ≤ b := by linarith
  have hab : 2 * a * Cg ≤ b ^ 2 := by nlinarith only [hbdef, h2, hb]
  have hlog : 0 ≤ Real.log b := Real.log_nonneg hb
  refine ⟨a * Real.log b + (Δ + 1) / 2, by positivity, 1, ?_⟩
  intro M hM σ _ _ G _ hΔ μ hμ Ω
  exact ⟨lintegral_varsigma_rpow_le G hM hΔ hcg hCg ha hb hab hμ _ Ω,
    lintegral_varsigma_rpow_le G hM hΔ hcg hCg ha hb hab hμ _ Ω⟩

end QD.M5GaussianClaim
