module

public import QD.Proofs.M5Minors.YMoment
public import QD.Proofs.M5Minors.Cont

/-!
# The two moments (9.2), in noise coordinates
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder ENNReal

namespace QD.M5Minors

open QD.Lib.VarsigmaCont QD.Lib.GaussMatrix

section Setup

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The coordinates of the block `I × I` of the noise. -/
def inner2 (I : Finset ι) : Finset (ι × ι) := I ×ˢ I

/-- The compression of `H'` to `I`. -/
noncomputable def Aof (sd : ι → ι → ℝ) (I : Finset ι) (g : ι × ι → ℝ) : Matrix I I ℂ :=
  compress (gaussMatOfNoise sd g) I

/-- The exterior part of the Schur formula for `𝒦`. -/
noncomputable def Fof (sd : ι → ι → ℝ) (z : ℂ) (I : Finset ι) (g : ι × ι → ℝ) : Matrix I I ℂ :=
  -(z • 1) - rectBlock (gaussMatOfNoise sd g) I Iᶜ * deletedResolvent (gaussMatOfNoise sd g) z I *
    rectBlock (gaussMatOfNoise sd g) Iᶜ I

omit [Fintype ι] in
lemma ext_piecewise (sd : ι → ι → ℝ) (I : Finset ι) (g h : ι × ι → ℝ) :
    exteriorEntries I (gaussMatOfNoise sd ((inner2 I).piecewise h g)) = exteriorEntries I (gaussMatOfNoise sd g) := by
  funext p
  obtain ⟨⟨a, b⟩, hab⟩ := p
  refine gauss_piecewise_notMem sd (fun k => ?_) (fun k => ?_) g h
  · exact hab (Finset.mem_product.1 k)
  · exact hab (Finset.mem_product.1 k).symm

lemma Fof_piecewise (sd : ι → ι → ℝ) (z : ℂ) (I : Finset ι) (g h : ι × ι → ℝ) :
    Fof sd z I ((inner2 I).piecewise h g) = Fof sd z I g := by
  have key : ∀ a b : ι, a ∉ I ∨ b ∉ I →
      gaussMatOfNoise sd ((inner2 I).piecewise h g) a b = gaussMatOfNoise sd g a b := by
    intro a b hab
    have h1 := congrFun (ext_piecewise sd I g h) ⟨(a, b), fun k => hab.elim (fun c => c k.1) fun c => c k.2⟩
    exact h1
  have h1 : rectBlock (gaussMatOfNoise sd ((inner2 I).piecewise h g)) I Iᶜ =
      rectBlock (gaussMatOfNoise sd g) I Iᶜ := by
    ext a b
    exact key _ _ (Or.inr (Finset.mem_compl.1 b.2))
  have h2 : rectBlock (gaussMatOfNoise sd ((inner2 I).piecewise h g)) Iᶜ I =
      rectBlock (gaussMatOfNoise sd g) Iᶜ I := by
    ext a b
    exact key _ _ (Or.inl (Finset.mem_compl.1 a.2))
  have h3 : compress (gaussMatOfNoise sd ((inner2 I).piecewise h g)) Iᶜ = compress (gaussMatOfNoise sd g) Iᶜ := by
    ext a b
    exact key _ _ (Or.inl (Finset.mem_compl.1 a.2))
  simp only [Fof, deletedResolvent, h1, h2, h3]

omit [Fintype ι] in
lemma Aof_piecewise (sd : ι → ι → ℝ) (I : Finset ι) (g h : ι × ι → ℝ) :
    Aof sd I ((inner2 I).piecewise h g) = Aof sd I h := by
  ext a b
  exact gauss_piecewise_mem sd (Finset.mem_product.2 ⟨a.2, b.2⟩) (Finset.mem_product.2 ⟨b.2, a.2⟩) g h

omit [DecidableEq ι] in
lemma measurable_Aof (sd : ι → ι → ℝ) (I : Finset ι) (a b : I) : Measurable fun g => Aof sd I g a b :=
  measurable_gauss sd _ _

lemma measurable_Fof (sd : ι → ι → ℝ) (z : ℂ) (I : Finset ι) (a b : I) : Measurable fun g => Fof sd z I g a b := by
  have h1 : ∀ (s t : Finset ι) (i : s) (j : t), Measurable fun g => rectBlock (gaussMatOfNoise sd g) s t i j :=
    fun s t i j => measurable_gauss sd _ _
  have h2 : ∀ i j : (Iᶜ : Finset ι), Measurable fun g => deletedResolvent (gaussMatOfNoise sd g) z I i j := by
    intro i j
    exact measurable_entries_inv (A := fun g => compress (gaussMatOfNoise sd g) Iᶜ - z • 1)
      (fun i j => (measurable_gauss sd _ _).sub_const _) i j
  have h3 := measurable_entries_mul (measurable_entries_mul (h1 I Iᶜ) h2) (h1 Iᶜ I) a b
  exact h3.const_sub _

/-- The facts of `M5ImaginaryClaim` for one realization. -/
lemma imag_facts (hImag : QD.M5ImaginaryClaim.Stmt) {sd : ι → ι → ℝ} (hsd : ∀ a b, sd a b = sd b a) {z : ℂ}
    (hz : 0 < z.im) (I : Finset ι) (g : ι × ι → ℝ) :
    IsUnit (compressedResolvent (gaussMatOfNoise sd g) z I).det ∧
    compressionInverse (gaussMatOfNoise sd g) z I = Aof sd I g + Fof sd z I g ∧
    (compressionGamma (gaussMatOfNoise sd g) z I - (z.im : ℂ) • (1 : Matrix I I ℂ)).PosSemidef ∧
    matImPart (compressedResolvent (gaussMatOfNoise sd g) z I) =
      (compressedResolvent (gaussMatOfNoise sd g) z I)ᴴ * compressionGamma (gaussMatOfNoise sd g) z I *
        compressedResolvent (gaussMatOfNoise sd g) z I ∧
    matImPart (compressedResolvent (gaussMatOfNoise sd g) z I) =
      compressedResolvent (gaussMatOfNoise sd g) z I * compressionGamma (gaussMatOfNoise sd g) z I *
        (compressedResolvent (gaussMatOfNoise sd g) z I)ᴴ ∧
    (-matImPart (Fof sd z I g) - (z.im : ℂ) • (1 : Matrix I I ℂ)).PosSemidef := by
  obtain ⟨_, _, h3, h4, h5, h6, h7, _⟩ := hImag.1 ι _ (gauss_isHermitian hsd g) z hz I
  have h8 : compressionInverse (gaussMatOfNoise sd g) z I = Aof sd I g + Fof sd z I g := by
    rw [h4, Aof, Fof]
    abel
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).1 h3, h8, h5, h6, h7, ?_⟩
  have hA : (Aof sd I g).IsHermitian := (gauss_isHermitian hsd g).submatrix _
  rwa [compressionGamma, h8, matImPart_add_isHermitian hA] at h5

end Setup

/-- The first moment of (9.2), with a measurable majorant. -/
lemma y_moment (hBlock : QD.M5Block.Stmt) (hGroups : QD.M5Groups.Stmt) (hImag : QD.M5ImaginaryClaim.Stmt)
    (hMulti : QD.Multiaffine.Stmt) (cg Cg : ℝ) (hcg : 0 < cg) (hC : cg ≤ Cg) :
    ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (G : SimpleGraph σ)
      (sd : σ × Fin M → σ × Fin M → ℝ), M5.IsBlockGaussianLaw G cg Cg M (gaussMatLaw sd) →
      (∀ a b : σ × Fin M, sd a b = sd b a) → ∀ z : ℂ, 0 < z.im → ∀ Ω : Finset σ,
      ∃ Φ : ((σ × Fin M) × (σ × Fin M) → ℝ) → ℝ≥0∞, Measurable Φ ∧
        (∀ g, ENNReal.ofReal (varsigma (compressedResolvent (gaussMatOfNoise sd g) z (orbitalsOf M Ω)) ^ (1 / 8 : ℝ)) ≤
          Φ g) ∧
        ∫⁻ g, Φ g ∂stdGaussianVec ((σ × Fin M) × (σ × Fin M)) ≤ ENNReal.ofReal (Real.exp (C * (M * Ω.card))) := by
  obtain ⟨C, hCpos, M₀, hS⟩ := shift_moment hBlock hGroups cg Cg hcg hC
  refine ⟨C, hCpos, M₀, ?_⟩
  intro M hM σ _ _ G sd hlaw hsd z hz Ω
  obtain ⟨I, hI⟩ : ∃ I, I = orbitalsOf M Ω := ⟨_, rfl⟩
  set Φ : ((σ × Fin M) × (σ × Fin M) → ℝ) → ℝ≥0∞ := fun g =>
    (‖(Aof sd (orbitalsOf M Ω) g + Fof sd z (orbitalsOf M Ω) g - Complex.I • 1).det‖ₑ /
      ‖(Aof sd (orbitalsOf M Ω) g + Fof sd z (orbitalsOf M Ω) g).det‖ₑ) ^ (1 / 8 : ℝ) with hΦ
  have hent : ∀ i j, Measurable fun g => (Aof sd (orbitalsOf M Ω) g + Fof sd z (orbitalsOf M Ω) g) i j :=
    fun i j => (measurable_Aof sd _ i j).add (measurable_Fof sd z _ i j)
  have hΦm : Measurable Φ := by
    refine (Measurable.div ?_ ?_).pow_const _
    · exact (measurable_entries_det fun i j => (hent i j).sub_const _).enorm
    · exact (measurable_entries_det hent).enorm
  refine ⟨Φ, hΦm, ?_, ?_⟩
  · intro g
    obtain ⟨hu, hK, hG, hY1, _, hF⟩ := imag_facts hImag hsd hz (orbitalsOf M Ω) g
    obtain ⟨Y, hY⟩ : ∃ Y, Y = compressedResolvent (gaussMatOfNoise sd g) z (orbitalsOf M Ω) := ⟨_, rfl⟩
    have hKY : (Aof sd (orbitalsOf M Ω) g + Fof sd z (orbitalsOf M Ω) g) * Y = 1 := by
      rw [← hK, hY, compressionInverse, Matrix.nonsing_inv_mul _ hu]
    have hΓ : (compressionGamma (gaussMatOfNoise sd g) z (orbitalsOf M Ω)).PosSemidef := by
      have h := hG.add (Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 hz.le))
      rwa [sub_add_cancel] at h
    have him : (matImPart Y).PosSemidef := by
      rw [hY, hY1]
      exact hΓ.conjTranspose_mul_mul_same _
    obtain ⟨_, _, _, _, h3⟩ := hMulti
    obtain ⟨h4, h5⟩ := h3 _ Y him
    have h6 : varsigma Y ≤ ‖(1 - Complex.I • Y).det‖ :=
      le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (h4.trans h5)
    rw [← hY]
    obtain ⟨K, hKdef⟩ : ∃ K, K = Aof sd (orbitalsOf M Ω) g + Fof sd z (orbitalsOf M Ω) g := ⟨_, rfl⟩
    rw [← hKdef] at hKY
    have h7 : (1 - Complex.I • Y).det * K.det = (K - Complex.I • 1).det := by
      rw [← Matrix.det_mul]
      congr 1
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, mul_eq_one_comm.1 hKY]
    have h8 : K.det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det hKY
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
    have h9 : varsigma Y ≤ ‖(K - Complex.I • 1).det‖ / ‖K.det‖ := by
      rw [le_div_iff₀ (norm_pos_iff.2 h8), ← h7, norm_mul]
      exact mul_le_mul_of_nonneg_right h6 (norm_nonneg _)
    simp only [hΦ, ← hKdef]
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_div_of_pos (norm_pos_iff.2 h8),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (vs_nonneg _) h9 (by norm_num))
  · obtain ⟨_, hr⟩ : True ∧ ∫⁻ g, Φ g ∂stdGaussianVec ((σ × Fin M) × (σ × Fin M)) =
        ∫⁻ g, ∫⁻ h, Φ ((inner2 (orbitalsOf M Ω)).piecewise h g) ∂stdGaussianVec ((σ × Fin M) × (σ × Fin M))
          ∂stdGaussianVec ((σ × Fin M) × (σ × Fin M)) := ⟨trivial, lintegral_resample _ hΦm⟩
    rw [hr]
    refine (lintegral_mono fun g => ?_).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one] :
        ∫⁻ _ : (σ × Fin M) × (σ × Fin M) → ℝ, ENNReal.ofReal (Real.exp (C * (M * Ω.card)))
          ∂stdGaussianVec ((σ × Fin M) × (σ × Fin M)) = ENNReal.ofReal (Real.exp (C * (M * Ω.card))))
    obtain ⟨_, _, _, _, _, hF⟩ := imag_facts hImag hsd hz (orbitalsOf M Ω) g
    have hb := hS M hM σ G sd hlaw Ω (Fof sd z (orbitalsOf M Ω) g) z.im hz hF hsd
    have hmp := measurePreserving_restrict (ι' := orbitalsOf M Ω) (ι := σ × Fin M) (f := Subtype.val)
      Subtype.val_injective
    have hm : Measurable fun h : orbitalsOf M Ω × orbitalsOf M Ω → ℝ =>
        (‖(gaussMatOfNoise (fun a b : orbitalsOf M Ω => sd a.1 b.1) h + Fof sd z (orbitalsOf M Ω) g -
          Complex.I • 1).det‖ₑ / ‖(gaussMatOfNoise (fun a b : orbitalsOf M Ω => sd a.1 b.1) h +
            Fof sd z (orbitalsOf M Ω) g).det‖ₑ) ^ (1 / 8 : ℝ) := by
      have he : ∀ i j, Measurable fun h : orbitalsOf M Ω × orbitalsOf M Ω → ℝ =>
          (gaussMatOfNoise (fun a b : orbitalsOf M Ω => sd a.1 b.1) h + Fof sd z (orbitalsOf M Ω) g) i j :=
        fun i j => (measurable_gauss _ i j).add_const _
      refine (Measurable.div ?_ ?_).pow_const _
      · exact (measurable_entries_det fun i j => (he i j).sub_const _).enorm
      · exact (measurable_entries_det he).enorm
    rw [← hmp.lintegral_comp hm] at hb
    refine le_of_eq_of_le (lintegral_congr fun h => ?_) hb
    simp only [hΦ, Aof_piecewise, Fof_piecewise]
    rfl

lemma mem_outer {σ : Type} [Fintype σ] (G : SimpleGraph σ) (Ω : Finset σ) (y : σ) :
    y ∈ outerBoundary G Ω ↔ y ∉ Ω ∧ ∃ x ∈ Ω, G.Adj x y := by
  unfold outerBoundary
  simp

lemma outer_card {σ : Type} [Fintype σ] (G : SimpleGraph σ) [DecidableRel G.Adj] (Δ : ℕ) (hΔ : ∀ x, G.degree x ≤ Δ)
    (Ω : Finset σ) : (outerBoundary G Ω).card ≤ Δ * Ω.card := by
  classical
  have h : outerBoundary G Ω ⊆ Ω.biUnion fun x => G.neighborFinset x := by
    intro y hy
    obtain ⟨_, x, hx, hxy⟩ := (mem_outer G Ω y).1 hy
    exact Finset.mem_biUnion.2 ⟨x, hx, (G.mem_neighborFinset x y).2 hxy⟩
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans ?_)
  rw [mul_comm, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_
  rw [G.card_neighborFinset_eq_degree]
  exact hΔ x

lemma dlt_measurable {X : Type*} [MeasurableSpace X] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : X → Matrix m n ℂ} (hA : ∀ i j, Measurable fun x => A x i j) : Measurable fun x => dlt (A x) := by
  unfold dlt
  refine (Complex.measurable_re.comp (measurable_entries_det fun i j => ?_)).sqrt
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact (Finset.measurable_fun_sum _ fun k _ => (continuous_star.measurable.comp (hA k i)).mul (hA k j)).const_add _

/-- `ofReal (dlt Z ^ a)` against `ς`. -/
lemma ofReal_dlt_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (Z : Matrix m n ℂ) {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (dlt Z ^ a) ≤
      ENNReal.ofReal ((2 ^ Fintype.card n) ^ a) * ENNReal.ofReal (varsigma Z ^ a) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (vs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Real.sqrt_nonneg _) (dlt_le_vs _) ha)

lemma two_pow_rpow_le {n m : ℕ} {a : ℝ} (_ha : 0 ≤ a) (ha1 : a ≤ 1) (h : n ≤ m) :
    ((2 : ℝ) ^ n) ^ a ≤ Real.exp m := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  calc ((2 : ℝ) ^ n) ^ a ≤ ((2 : ℝ) ^ n) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) ha1
    _ = 2 ^ n := Real.rpow_one _
    _ ≤ Real.exp 1 ^ m := (pow_le_pow_right₀ one_le_two h).trans (pow_le_pow_left₀ zero_le_two h2 _)
    _ = Real.exp m := Real.exp_one_pow m

/-- The second moment of (9.2) (the one of `ς(𝒦)`), with a measurable majorant. -/
lemma k_moment (hBlock : QD.M5Block.Stmt) (hGroups : QD.M5Groups.Stmt) (hImag : QD.M5ImaginaryClaim.Stmt)
    (hMulti : QD.Multiaffine.Stmt) (hGauss : QD.M5GaussianClaim.Stmt) (hSum : QD.M5SumClaim.Stmt)
    (cg Cg Cz : ℝ) (hcg : 0 < cg) (hC : cg ≤ Cg) (Δ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (G : SimpleGraph σ)
      [DecidableRel G.Adj], (∀ x, G.degree x ≤ Δ) → ∀ v : σ → σ → ℝ, (∀ x y, v x y = v y x) →
      (∀ x, cg / M ≤ v x x ∧ v x x ≤ Cg / M) → (∀ x y, G.Adj x y → cg / M ≤ v x y ∧ v x y ≤ Cg / M) →
      (∀ x y, x ≠ y → ¬ G.Adj x y → v x y = 0) →
      ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ Cz → ∀ Ω : Finset σ,
      ∃ Ψ : ((σ × Fin M) × (σ × Fin M) → ℝ) → ℝ≥0∞, Measurable Ψ ∧
        (∀ g, ENNReal.ofReal (varsigma (compressionInverse (gaussMatOfNoise (fun a b : σ × Fin M => √(v a.1 b.1)) g) z
          (orbitalsOf M Ω)) ^ (1 / 8 : ℝ)) ≤ Ψ g) ∧
        ∫⁻ g, Ψ g ∂stdGaussianVec ((σ × Fin M) × (σ × Fin M)) ≤ ENNReal.ofReal (Real.exp (C * (M * Ω.card))) := by
  obtain ⟨CY, hCY, MY, hY⟩ := y_moment hBlock hGroups hImag hMulti cg Cg hcg hC
  obtain ⟨Ca, hCa, Ma, hGa⟩ := hGauss cg Cg hcg hC Δ (1 / 8) (by norm_num)
  obtain ⟨Cb, hCb, Mb, hGb⟩ := hGauss cg Cg hcg hC Δ (1 / 4) (by norm_num)
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = 4 * max 1 Cz := ⟨_, rfl⟩
  have hc1 : 1 ≤ c0 := by
    rw [hc0]
    have := le_max_left 1 Cz
    linarith
  refine ⟨c0 + 1 + Ca + Δ + Cb + Δ + CY * Δ, by positivity, max MY (max Ma Mb), ?_⟩
  intro M hM σ _ _ G _ hΔ v hv hvd hva hv0 z hz hzC Ω
  have hMY : MY ≤ M := (le_max_left _ _).trans hM
  have hMa : Ma ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hMb : Mb ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  obtain ⟨sd, hsdd⟩ : ∃ sd : σ × Fin M → σ × Fin M → ℝ, sd = fun a b => √(v a.1 b.1) := ⟨_, rfl⟩
  have hsd : ∀ a b, sd a b = sd b a := fun a b => by rw [hsdd]; simp only [hv a.1 b.1]
  have hlaw : M5.IsBlockGaussianLaw G cg Cg M (gaussMatLaw sd) := ⟨v, hv, hvd, hva, hv0, by rw [hsdd]⟩
  simp only [← hsdd]
  -- the exterior graph
  obtain ⟨G', hG'⟩ : ∃ G' : SimpleGraph {y : σ // y ∉ Ω}, G' = G.comap Subtype.val := ⟨_, rfl⟩
  obtain ⟨Ω', hΩ'⟩ : ∃ Ω' : Finset {y : σ // y ∉ Ω},
      Ω' = (outerBoundary G Ω).subtype (fun y => y ∉ Ω) := ⟨_, rfl⟩
  have hout : ∀ y ∈ outerBoundary G Ω, y ∉ Ω := fun y hy => ((mem_outer G Ω y).1 hy).1
  have hΩ'c : Ω'.card = (outerBoundary G Ω).card := by
    rw [hΩ', Finset.card_subtype, Finset.filter_true_of_mem hout]
  have hΩ'le : Ω'.card ≤ Δ * Ω.card := hΩ'c ▸ outer_card G Δ hΔ Ω
  obtain ⟨emb, hemb⟩ : ∃ emb : {y : σ // y ∉ Ω} × Fin M → σ × Fin M, emb = fun p => (p.1.1, p.2) := ⟨_, rfl⟩
  have hembi : Function.Injective emb := by
    intro a b h
    rw [hemb] at h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2
  obtain ⟨sd', hsd'd⟩ : ∃ sd' : {y : σ // y ∉ Ω} × Fin M → {y : σ // y ∉ Ω} × Fin M → ℝ,
      sd' = fun a b => sd (emb a) (emb b) := ⟨_, rfl⟩
  have hsd' : ∀ a b, sd' a b = sd' b a := fun a b => by rw [hsd'd]; exact hsd _ _
  have hlaw' : M5.IsBlockGaussianLaw G' cg Cg M (gaussMatLaw sd') := by
    refine ⟨fun x y => v x.1 y.1, fun x y => hv _ _, fun x => hvd _, fun x y h => hva _ _ (by rw [hG'] at h; exact h),
      fun x y hxy h => hv0 _ _ (fun k => hxy (Subtype.ext k)) (by rw [hG'] at h; exact h), ?_⟩
    rw [hsd'd, hsdd, hemb]
  obtain ⟨Φ, hΦm, hΦle, hΦint⟩ := hY M hMY _ G' sd' hlaw' hsd' z hz Ω'
  obtain ⟨I, hI⟩ : ∃ I : Finset (σ × Fin M), I = orbitalsOf M Ω := ⟨_, rfl⟩
  obtain ⟨I', hI'⟩ : ∃ I' : Finset ({y : σ // y ∉ Ω} × Fin M), I' = orbitalsOf M Ω' := ⟨_, rfl⟩
  rw [← hI]
  obtain ⟨res, hres⟩ : ∃ res : ((σ × Fin M) × (σ × Fin M) → ℝ) →
      (({y : σ // y ∉ Ω} × Fin M) × ({y : σ // y ∉ Ω} × Fin M) → ℝ), res = fun g p => g (Prod.map emb emb p) :=
    ⟨_, rfl⟩
  have hmp : MeasurePreserving res (stdGaussianVec _) (stdGaussianVec _) := by
    rw [hres]
    exact measurePreserving_restrict hembi
  set B : ((σ × Fin M) × (σ × Fin M) → ℝ) → Matrix I I' ℂ :=
    fun g => (gaussMatOfNoise sd g).submatrix Subtype.val (fun b : I' => emb b.1) with hB
  set Y' : ((σ × Fin M) × (σ × Fin M) → ℝ) → Matrix I' I' ℂ :=
    fun g => compressedResolvent (gaussMatOfNoise sd' (res g)) z I' with hY'
  have hBm : ∀ g i j, B g i j = gaussMatOfNoise sd g i.1 (emb j.1) := fun _ _ _ => rfl
  have hnotI : ∀ p, emb p ∉ I := by
    intro p h
    rw [hI] at h
    have h1 := (Finset.mem_product.1 h).1
    rw [hemb] at h1
    exact p.1.2 h1
  have hcompl : ∀ a : σ × Fin M, a ∈ (Iᶜ : Finset _) → a.1 ∉ Ω := by
    intro a ha h
    exact Finset.mem_compl.1 ha (by rw [hI]; exact Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩)
  obtain ⟨e, he⟩ : ∃ e : {y : σ // y ∉ Ω} × Fin M ≃ (Iᶜ : Finset (σ × Fin M)), ∀ p, (e p).1 = emb p := by
    refine ⟨Equiv.ofBijective (fun p => ⟨emb p, Finset.mem_compl.2 (hnotI p)⟩)
      ⟨fun a b h => hembi (congrArg Subtype.val h), fun a => ?_⟩, fun p => rfl⟩
    exact ⟨(⟨a.1.1, hcompl _ a.2⟩, a.1.2), Subtype.ext (by simp [hemb])⟩
  -- the Schur formula through the exterior boundary
  have hK : ∀ g, compressionInverse (gaussMatOfNoise sd g) z I =
      Aof sd I g + (-z) • (1 : Matrix I I ℂ) + -(B g * Y' g * (B g)ᴴ) := by
    intro g
    obtain ⟨_, h2, _⟩ := imag_facts hImag hsd hz I g
    have hH := gauss_isHermitian hsd g
    have hD : (deletedResolvent (gaussMatOfNoise sd g) z I).submatrix e e =
        matResolvent (gaussMatOfNoise sd' (res g)) z := by
      have h1 : (compress (gaussMatOfNoise sd g) Iᶜ - z • 1).submatrix e e =
          gaussMatOfNoise sd' (res g) - z • 1 := by
        ext a b
        simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, e.injective.eq_iff,
          compress, rectBlock, he, hsd'd, hres, gaussMatOfNoise, Prod.map]
      rw [deletedResolvent, matResolvent, matResolvent, ← h1, Matrix.inv_submatrix_equiv]
    have hzero : ∀ (a : I) (p : {y : σ // y ∉ Ω} × Fin M), p ∉ I' → gaussMatOfNoise sd g a.1 (emb p) = 0 := by
      intro a p hp
      have haΩ : a.1.1 ∈ Ω := by
        have h1 := a.2
        simp only [hI] at h1
        exact (Finset.mem_product.1 h1).1
      have hne : a.1.1 ≠ p.1.1 := fun h => p.1.2 (h ▸ haΩ)
      have hnadj : ¬ G.Adj a.1.1 p.1.1 := by
        intro h
        refine hp ?_
        rw [hI']
        refine Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩
        rw [hΩ', Finset.mem_subtype, mem_outer]
        exact ⟨p.1.2, _, haΩ, h⟩
      have h0 : sd a.1 (emb p) = 0 := by
        rw [hsdd, hemb]
        simp only
        rw [hv0 _ _ hne hnadj, Real.sqrt_zero]
      simp [gaussMatOfNoise, h0]
    have hprod : rectBlock (gaussMatOfNoise sd g) I Iᶜ * deletedResolvent (gaussMatOfNoise sd g) z I *
        rectBlock (gaussMatOfNoise sd g) Iᶜ I = B g * Y' g * (B g)ᴴ := by
      obtain ⟨R, hR⟩ : ∃ R : Matrix I ({y : σ // y ∉ Ω} × Fin M) ℂ,
          R = (gaussMatOfNoise sd g).submatrix Subtype.val emb := ⟨_, rfl⟩
      have h1 : rectBlock (gaussMatOfNoise sd g) I Iᶜ = R.submatrix id e.symm := by
        ext a b
        have h := he (e.symm b)
        rw [e.apply_symm_apply] at h
        simp only [rectBlock, hR, Matrix.submatrix_apply, id_eq, h]
      have h2 : rectBlock (gaussMatOfNoise sd g) Iᶜ I = Rᴴ.submatrix e.symm id := by
        ext b a
        have h := he (e.symm b)
        rw [e.apply_symm_apply] at h
        simp only [rectBlock, hR, Matrix.submatrix_apply, Matrix.conjTranspose_apply, id_eq, ← h]
        exact (hH.apply _ _).symm
      have h3 : deletedResolvent (gaussMatOfNoise sd g) z I =
          (matResolvent (gaussMatOfNoise sd' (res g)) z).submatrix e.symm e.symm := by
        rw [← hD, Matrix.submatrix_submatrix]
        simp
      rw [h1, h2, h3, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
      obtain ⟨D, hDd⟩ : ∃ D, D = matResolvent (gaussMatOfNoise sd' (res g)) z := ⟨_, rfl⟩
      have h4 : R * D = B g * D.submatrix (Subtype.val : I' → _) id := by
        ext a q
        simp only [Matrix.mul_apply, hR, hBm, Matrix.submatrix_apply, id_eq]
        exact (Fintype.sum_of_injective (Subtype.val : I' → _) Subtype.val_injective _ _
          (fun p hp => by rw [hzero a p (by simpa using hp), zero_mul]) fun _ => rfl).symm
      have h5 : D.submatrix (Subtype.val : I' → _) id * Rᴴ = Y' g * (B g)ᴴ := by
        ext a b
        simp only [Matrix.mul_apply, hR, hB, hY', Matrix.submatrix_apply, Matrix.conjTranspose_apply, id_eq,
          compressedResolvent, compress, rectBlock, ← hDd]
        refine (Fintype.sum_of_injective (Subtype.val : I' → _) Subtype.val_injective _ _
          (fun p hp => ?_) fun _ => rfl).symm
        rw [hzero b p (by simpa using hp), star_zero, mul_zero]
      rw [← hDd, h4, Matrix.mul_assoc, h5, ← Matrix.mul_assoc]
    rw [h2, Fof, hprod, neg_smul]
    abel
  have hcardI : Fintype.card I = M * Ω.card := by
    subst hI
    exact card_orbitals M Ω
  have hcardI' : Fintype.card I' ≤ Δ * (M * Ω.card) := by
    have h1 : Fintype.card I' = M * Ω'.card := by
      subst hI'
      exact card_orbitals M Ω'
    rw [h1, mul_left_comm]
    exact Nat.mul_le_mul_left _ hΩ'le
  set k : ℕ := M * Ω.card with hk
  have hkr : (M : ℝ) * Ω.card = k := by rw [hk, Nat.cast_mul]
  -- the three factors
  set fa : ((σ × Fin M) × (σ × Fin M) → ℝ) → ℝ≥0∞ := fun g => ENNReal.ofReal (dlt (Aof sd I g) ^ (1 / 8 : ℝ))
    with hfa
  set fb : ((σ × Fin M) × (σ × Fin M) → ℝ) → ℝ≥0∞ := fun g => ENNReal.ofReal (dlt (B g) ^ (1 / 4 : ℝ)) with hfb
  set fy : ((σ × Fin M) × (σ × Fin M) → ℝ) → ℝ≥0∞ := fun g => ENNReal.ofReal (dlt (Y' g) ^ (1 / 8 : ℝ)) with hfy
  have hYm : ∀ i j, Measurable fun h => compressedResolvent (gaussMatOfNoise sd' h) z I' i j := fun i j =>
    measurable_entries_inv (A := fun h => gaussMatOfNoise sd' h - z • 1)
      (fun i j => (measurable_gauss sd' _ _).sub_const _) _ _
  have ham : Measurable fa := ((dlt_measurable fun i j => measurable_Aof sd I i j).pow_const _).ennreal_ofReal
  have hbm : Measurable fb :=
    ((dlt_measurable (A := B) fun i j => measurable_gauss sd _ _).pow_const _).ennreal_ofReal
  have hym : Measurable fy :=
    (((dlt_measurable hYm).comp hmp.measurable).pow_const _).ennreal_ofReal
  obtain ⟨c1, hc1d⟩ : ∃ c1 : ℝ, c1 = c0 ^ k := ⟨_, rfl⟩
  refine ⟨fun g => ENNReal.ofReal c1 * (fa g * (fb g * fy g)), (ham.mul (hbm.mul hym)).const_mul _, ?_, ?_⟩
  · intro g
    have h1 : varsigma (compressionInverse (gaussMatOfNoise sd g) z I) ≤
        c1 * (varsigma (Aof sd I g) * (varsigma (B g) ^ 2 * varsigma (Y' g))) := by
      have s1 := hSum.2 I I (Aof sd I g + (-z) • (1 : Matrix I I ℂ)) (-(B g * Y' g * (B g)ᴴ))
      have s2 := hSum.2 I I (Aof sd I g) ((-z) • (1 : Matrix I I ℂ))
      have s3 := hSum.1 I I' I (B g * Y' g) (B g)ᴴ
      have s4 := hSum.1 I I' I' (B g) (Y' g)
      rw [vs_neg, min_self, hcardI] at s1
      rw [min_self, hcardI, vs_scalar, norm_neg, hcardI] at s2
      rw [vs_conjTranspose] at s3
      rw [hK]
      have s5 : varsigma (B g * Y' g * (B g)ᴴ) ≤ varsigma (B g) ^ 2 * varsigma (Y' g) := by
        refine s3.trans ((mul_le_mul_of_nonneg_right s4 (vs_nonneg _)).trans_eq ?_)
        ring
      have s6 : varsigma (Aof sd I g + (-z) • (1 : Matrix I I ℂ)) ≤
          2 ^ k * varsigma (Aof sd I g) * max 1 Cz ^ k := by
        refine s2.trans ?_
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (max_le_max le_rfl hzC) _) ?_
        exact mul_nonneg (by positivity) (vs_nonneg _)
      refine s1.trans ?_
      have s7 := mul_le_mul (mul_le_mul_of_nonneg_left s6 (by positivity : (0 : ℝ) ≤ 2 ^ k)) s5 (vs_nonneg _)
        (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) (vs_nonneg _)) (by positivity)))
      refine s7.trans_eq ?_
      have h4 : c1 = 2 ^ k * 2 ^ k * max 1 Cz ^ k := by
        rw [hc1d, hc0, ← mul_pow, ← mul_pow]
        norm_num
      rw [h4]
      ring
    have h2 : varsigma (compressionInverse (gaussMatOfNoise sd g) z I) ≤
        c1 * (dlt (Aof sd I g) * (dlt (B g) ^ 2 * dlt (Y' g))) := by
      have hc1' : 0 ≤ c1 := by rw [hc1d]; positivity
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hc1')
      refine mul_le_mul (vs_le_dlt _) (mul_le_mul (pow_le_pow_left₀ (vs_nonneg _) (vs_le_dlt _) 2) (vs_le_dlt _)
        (vs_nonneg _) (by positivity)) (mul_nonneg (by positivity) (vs_nonneg _)) (Real.sqrt_nonneg _)
    have hc1' : 1 ≤ c1 := hc1d ▸ one_le_pow₀ hc1
    have hc18 : c1 ^ (1 / 8 : ℝ) ≤ c1 := by
      refine (Real.rpow_le_rpow_of_exponent_le hc1' (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    have hda : 0 ≤ dlt (Aof sd I g) := Real.sqrt_nonneg _
    have hdb : 0 ≤ dlt (B g) := Real.sqrt_nonneg _
    have hdy : 0 ≤ dlt (Y' g) := Real.sqrt_nonneg _
    have h3 : (dlt (B g) ^ 2) ^ (1 / 8 : ℝ) = dlt (B g) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (dlt (B g)) 2, ← Real.rpow_mul hdb]
      norm_num
    simp only [hfa, hfb, hfy]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hdb _), ← ENNReal.ofReal_mul (Real.rpow_nonneg hda _),
      ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (vs_nonneg _) h2 (by norm_num)).trans ?_)
    rw [Real.mul_rpow (by linarith) (by positivity), Real.mul_rpow hda (by positivity),
      Real.mul_rpow (by positivity) hdy, h3]
    exact mul_le_mul_of_nonneg_right hc18 (by positivity)
  · have hBI : ∀ g h, fb ((inner2 I).piecewise h g) = fb g := by
      intro g h
      have : B ((inner2 I).piecewise h g) = B g := by
        ext a b
        have h1 := congrFun (ext_piecewise sd I g h) ⟨(a.1, emb b.1), fun c => hnotI _ c.2⟩
        exact h1
      simp only [hfb, this]
    have hres1 : ∀ g h, res ((inner2 I).piecewise h g) = res g := by
      intro g h
      rw [hres]
      funext p
      exact Finset.piecewise_eq_of_notMem _ _ _ fun c => hnotI _ (Finset.mem_product.1 c).1
    have hYI : ∀ g h, fy ((inner2 I).piecewise h g) = fy g := by
      intro g h
      simp only [hfy, hY', hres1]
    have hAI : ∀ g h, fa ((inner2 I).piecewise h g) = fa h := by
      intro g h
      simp only [hfa, Aof_piecewise]
    have hsplit1 : ∫⁻ g, fa g * (fb g * fy g) ∂stdGaussianVec _ =
        (∫⁻ g, fa g ∂stdGaussianVec _) * ∫⁻ g, fb g * fy g ∂stdGaussianVec _ :=
      lintegral_mul_of_disjoint (inner2 I) ham (hbm.mul hym) hAI fun g h => by rw [hBI, hYI]
    have hsplit2 : ∫⁻ g, fy g * fb g ∂stdGaussianVec _ =
        (∫⁻ g, fy g ∂stdGaussianVec _) * ∫⁻ g, fb g ∂stdGaussianVec _ := by
      refine lintegral_mul_of_disjoint (inner2 Iᶜ) hym hbm (fun g h => ?_) fun g h => ?_
      · have : res ((inner2 Iᶜ).piecewise h g) = res h := by
          rw [hres]
          funext p
          exact Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_product.2
            ⟨Finset.mem_compl.2 (hnotI _), Finset.mem_compl.2 (hnotI _)⟩)
        simp only [hfy, hY', this]
      · have : B ((inner2 Iᶜ).piecewise h g) = B g := by
          ext a b
          refine gauss_piecewise_notMem sd (fun c => ?_) (fun c => ?_) g h
          · exact Finset.mem_compl.1 (Finset.mem_product.1 c).1 a.2
          · exact Finset.mem_compl.1 (Finset.mem_product.1 c).2 a.2
        simp only [hfb, this]
    have hA : ∫⁻ g, fa g ∂stdGaussianVec _ ≤ ENNReal.ofReal (Real.exp (k + Ca * k)) := by
      have hG := (hGa M hMa σ G hΔ _ hlaw Ω).1
      rw [← hI, hkr] at hG
      have h1 : ∫⁻ g, ENNReal.ofReal (varsigma (Aof sd I g) ^ (1 / 8 : ℝ)) ∂stdGaussianVec _ ≤
          ENNReal.ofReal (Real.exp (Ca * k)) := by
        refine le_trans (le_of_eq ?_) hG
        exact (lintegral_map (measurable_vs_rpow (X := Matrix (σ × Fin M) (σ × Fin M) ℂ) (fun H => compress H I)
          (fun i j => (measurable_pi_apply j.1).comp (measurable_pi_apply i.1)) _)
          (continuous_gauss sd).measurable).symm
      calc ∫⁻ g, fa g ∂stdGaussianVec _
          ≤ ∫⁻ g, ENNReal.ofReal (Real.exp k) * ENNReal.ofReal (varsigma (Aof sd I g) ^ (1 / 8 : ℝ))
              ∂stdGaussianVec _ := by
            refine lintegral_mono fun g => (ofReal_dlt_le _ (by norm_num)).trans ?_
            gcongr
            exact two_pow_rpow_le (by norm_num) (by norm_num) hcardI.le
        _ ≤ ENNReal.ofReal (Real.exp k) * ENNReal.ofReal (Real.exp (Ca * k)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            gcongr
        _ = ENNReal.ofReal (Real.exp (k + Ca * k)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have hBint : ∫⁻ g, fb g ∂stdGaussianVec _ ≤ ENNReal.ofReal (Real.exp ((Δ * k : ℕ) + Cb * k)) := by
      have hG := (hGb M hMb σ G hΔ _ hlaw Ω).2
      rw [← hI, hkr] at hG
      obtain ⟨J, hJ⟩ : ∃ J, J = orbitalsOf M (outerBoundary G Ω) := ⟨_, rfl⟩
      rw [← hJ] at hG
      obtain ⟨f, hf⟩ : ∃ f : I' ≃ J, ∀ b, (f b).1 = emb b.1 := by
        have h1 : ∀ b : I', emb b.1 ∈ J := by
          intro b
          have h2 := b.2
          simp only [hI'] at h2
          have h3 := (Finset.mem_product.1 h2).1
          rw [hΩ', Finset.mem_subtype] at h3
          rw [hJ, hemb]
          exact Finset.mem_product.2 ⟨h3, Finset.mem_univ _⟩
        refine ⟨Equiv.ofBijective (fun b => ⟨emb b.1, h1 b⟩)
          ⟨fun a b h => Subtype.ext (hembi (congrArg Subtype.val h)), fun a => ?_⟩, fun b => rfl⟩
        have h2 := a.2
        simp only [hJ] at h2
        have h3 := (Finset.mem_product.1 h2).1
        have h4 := hout _ h3
        refine ⟨⟨(⟨a.1.1, h4⟩, a.1.2), ?_⟩, Subtype.ext (by simp [hemb])⟩
        rw [hI']
        refine Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩
        rw [hΩ', Finset.mem_subtype]
        exact h3
      have hvsB : ∀ g, varsigma (B g) = varsigma (rectBlock (gaussMatOfNoise sd g) J I) := by
        intro g
        have h1 : (B g)ᴴ = (rectBlock (gaussMatOfNoise sd g) J I).submatrix f (Equiv.refl I) := by
          ext b a
          have h2 := (gauss_isHermitian hsd g).apply (emb b.1) a.1
          simp only [hB, Matrix.conjTranspose_apply, Matrix.submatrix_apply, rectBlock, hf, Equiv.refl_apply]
          exact h2
        rw [← vs_conjTranspose, h1, vs_reindex]
      have h1 : ∫⁻ g, ENNReal.ofReal (varsigma (B g) ^ (1 / 4 : ℝ)) ∂stdGaussianVec _ ≤
          ENNReal.ofReal (Real.exp (Cb * k)) := by
        refine le_trans (le_of_eq ?_) hG
        refine (lintegral_congr fun g => by rw [hvsB]).trans (lintegral_map
          (measurable_vs_rpow (X := Matrix (σ × Fin M) (σ × Fin M) ℂ) (fun H => rectBlock H J I)
            (fun i j => (measurable_pi_apply j.1).comp (measurable_pi_apply i.1)) _)
          (continuous_gauss sd).measurable).symm
      calc ∫⁻ g, fb g ∂stdGaussianVec _
          ≤ ∫⁻ g, ENNReal.ofReal (Real.exp (Δ * k : ℕ)) * ENNReal.ofReal (varsigma (B g) ^ (1 / 4 : ℝ))
              ∂stdGaussianVec _ := by
            refine lintegral_mono fun g => (ofReal_dlt_le _ (by norm_num)).trans ?_
            gcongr
            exact two_pow_rpow_le (by norm_num) (by norm_num) hcardI'
        _ ≤ ENNReal.ofReal (Real.exp (Δ * k : ℕ)) * ENNReal.ofReal (Real.exp (Cb * k)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            gcongr
        _ = ENNReal.ofReal (Real.exp ((Δ * k : ℕ) + Cb * k)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have hYint : ∫⁻ g, fy g ∂stdGaussianVec _ ≤ ENNReal.ofReal (Real.exp ((Δ * k : ℕ) + CY * (Δ * k : ℕ))) := by
      have h1 : ∫⁻ g, Φ (res g) ∂stdGaussianVec _ ≤ ENNReal.ofReal (Real.exp (CY * (Δ * k : ℕ))) := by
        rw [hmp.lintegral_comp hΦm]
        refine hΦint.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hCY.le)))
        have h2 : M * Ω'.card ≤ Δ * k := by
          rw [hk, mul_left_comm]
          exact Nat.mul_le_mul_left _ hΩ'le
        exact_mod_cast h2
      calc ∫⁻ g, fy g ∂stdGaussianVec _
          ≤ ∫⁻ g, ENNReal.ofReal (Real.exp (Δ * k : ℕ)) * Φ (res g) ∂stdGaussianVec _ := by
            refine lintegral_mono fun g => (ofReal_dlt_le _ (by norm_num)).trans ?_
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal (two_pow_rpow_le (by norm_num) (by norm_num) hcardI')) ?_
            have h2 := hΦle (res g)
            rwa [← hI'] at h2
        _ ≤ ENNReal.ofReal (Real.exp (Δ * k : ℕ)) * ENNReal.ofReal (Real.exp (CY * (Δ * k : ℕ))) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            gcongr
        _ = ENNReal.ofReal (Real.exp ((Δ * k : ℕ) + CY * (Δ * k : ℕ))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have hcomm : ∫⁻ g, fb g * fy g ∂stdGaussianVec _ = ∫⁻ g, fy g * fb g ∂stdGaussianVec _ :=
      lintegral_congr fun g => mul_comm _ _
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hsplit1, hcomm, hsplit2]
    refine (mul_le_mul' le_rfl (mul_le_mul' hA (mul_le_mul' hYint hBint))).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← ENNReal.ofReal_mul (by rw [hc1d]; positivity), hkr]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : c1 ≤ Real.exp (c0 * k) := by
      rw [hc1d, mul_comm, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp c0; linarith) _
    refine (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring

end QD.M5Minors
