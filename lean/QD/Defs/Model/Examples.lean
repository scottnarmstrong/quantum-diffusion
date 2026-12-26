module

public import QD.Defs.Model.Hamiltonian
public import QD.Defs.Model.Homogenized
public import QD.Defs.Model.Semicircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Examples for the definitions of `QD.Defs.Model`

Every definition of `Lattice`, `Conductance`, `Homogenized`, `Hamiltonian` and `Semicircle` is exhibited on a concrete object.
The central example is the case of Theorem 1: the law `δ_{κ}` of the constant conductance field `κ ∈ (0, 1/12]` satisfies
(C1)–(C3) with `c_* = κ`, `R_dep = 1`; its homogenized matrix is `κ Id_3` ("For constant conductances `κ` the gradients vanish and
`ā = κ Id_3`", §1.2); and `(c, H) = (κ, H)` with `H` of law `hamLaw M (constCond κ)` satisfies (H) and (1.1).
The semicircle law has no mass above `2` and total mass `1`, and `|m_sc(z)| ≤ 1/|Im z|` off the real axis.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped InnerProductSpace

namespace QD.ModelExamples

/-! ### Lattice -/

example : Site.norm1 (coordVec 0) = 1 := by
  simp [Site.norm1, coordVec, Fin.sum_univ_three]

example : Site.norm 0 = 0 := by
  simp [Site.norm, Site.toE]
  rfl

example (M : ℕ) (x : Site) (o : Fin M) : siteBasis M (x, o) = basisVec x o := rfl

theorem basisVec_mem_finSupp {M : ℕ} (x : Site) (o : Fin M) : basisVec x o ∈ finSupp M := by
  refine (Set.finite_singleton (x, o)).subset fun a ha => ?_
  by_contra h
  exact ha (lp.single_apply_ne (E := fun _ : Site × Fin M => ℂ) 2 (x, o) 1 h)

example {M : ℕ} : (0 : Hil M) ∈ finSupp M := (finSupp M).zero_mem

example {M : ℕ} (x : Site) (o : Fin M) : siteProjection M x (basisVec x o) = basisVec x o :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨o, rfl⟩)

/-! ### Conductances and (C1)–(C3) -/

example : Bond.endpoints (0, 0) = {0, coordVec 0} := by
  simp [Bond.endpoints]

example (κ : ℝ) (x : Site) : (constCond κ).degree x = 6 * κ := by
  simp [Cond.degree, constCond]
  ring

example (κ : ℝ) (z : Site) : translate z (constCond κ) = constCond κ := rfl

example (κ : ℝ) (x : Site) : walk (constCond κ) x x = 1 - 6 * κ := by
  simp [walk, Cond.degree, constCond]
  ring

theorem measurable_translate (z : Site) : Measurable (translate z) := by
  unfold translate
  fun_prop

theorem const_isStationary (κ : ℝ) : IsStationary (Measure.dirac (constCond κ)) := fun z => by
  rw [Measure.map_dirac' (measurable_translate z)]
  rfl

theorem dirac_indepFun {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] (c₀ : Cond) {f : Cond → β} {g : Cond → γ}
    (hf : Measurable f) (hg : Measurable g) : IndepFun f g (Measure.dirac c₀) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  rw [Measure.dirac_apply' _ ((hf hs).inter (hg ht)), Measure.dirac_apply' _ (hf hs), Measure.dirac_apply' _ (hg ht)]
  by_cases h1 : c₀ ∈ f ⁻¹' s <;> by_cases h2 : c₀ ∈ g ⁻¹' t <;> simp [Set.indicator, h1, h2]

theorem const_hasFiniteRange (κ : ℝ) (R : ℕ) : HasFiniteRange R (Measure.dirac (constCond κ)) := by
  intro B₁ B₂ _
  refine dirac_indepFun _ ?_ ?_
  · fun_prop
  · fun_prop

theorem const_isElliptic {κ : ℝ} (hκ : κ ≤ 1 / 12) : IsElliptic κ (Measure.dirac (constCond κ)) := by
  rw [IsElliptic, ae_dirac_eq, eventually_pure]
  refine ⟨fun _ _ => le_rfl, fun x => ?_⟩
  simp only [Cond.degree, constCond, Fin.sum_univ_three]
  linarith

/-- Constant conductances `κ ∈ (0, 1/12]` satisfy (C1)–(C3) with `c_* = κ` and `R_dep = 1` (§4). -/
theorem const_isAdmissibleLaw {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 12) :
    IsAdmissibleLaw (Measure.dirac (constCond κ)) κ 1 :=
  ⟨inferInstance, h0, h1, le_rfl, const_isStationary κ, const_hasFiniteRange κ 1, const_isElliptic h1⟩

/-! ### The homogenized matrix -/

example (f : Cond → ℝ) (κ : ℝ) : statGrad f (constCond κ) = 0 := by
  funext j
  exact sub_self (f (constCond κ))

theorem gradientFields_const (κ : ℝ) : gradientFields (Measure.dirac (constCond κ)) = {0} := by
  ext u
  simp only [gradientFields, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, -, -, hu⟩
    rw [Lp.eq_zero_iff_ae_eq_zero]
    rw [EventuallyEq, ae_dirac_eq, eventually_pure] at hu ⊢
    rw [hu]
    funext j
    exact sub_self (f (constCond κ))
  · rintro rfl
    refine ⟨fun _ => 0, measurable_const, ⟨0, fun _ => by simp⟩, ?_⟩
    filter_upwards [Lp.coeFn_zero (Fin 3 → ℝ) 2 (Measure.dirac (constCond κ))] with c hc
    rw [hc]
    funext j
    simp [statGrad]

/-- For constant conductances `κ` the stationary gradients vanish and `ā = κ Id_3` (§1.2). -/
theorem const_isHomogenizedMatrix (κ : ℝ) :
    IsHomogenizedMatrix (Measure.dirac (constCond κ)) (κ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  refine ⟨Matrix.isSymm_one.smul κ, fun ξ => ?_⟩
  have hcl : closure (gradientFields (Measure.dirac (constCond κ))) = {0} := by
    rw [gradientFields_const, closure_singleton]
  have hval : ∀ u : closure (gradientFields (Measure.dirac (constCond κ))),
      ahomEnergy (Measure.dirac (constCond κ)) ξ (u.1 : Cond → Fin 3 → ℝ) =
        ∑ j : Fin 3, κ * ξ j ^ 2 := by
    intro u
    have hu : u.1 = 0 := (Set.ext_iff.mp hcl u.1).mp u.2
    have hae := Lp.coeFn_zero (Fin 3 → ℝ) 2 (Measure.dirac (constCond κ))
    rw [← hu] at hae
    rw [EventuallyEq, ae_dirac_eq, eventually_pure] at hae
    rw [ahomEnergy, integral_dirac, hae]
    simp [constCond]
  have : Nonempty (closure (gradientFields (Measure.dirac (constCond κ)))) := by
    rw [hcl]
    exact ⟨⟨0, rfl⟩⟩
  rw [ahomQuad, iInf_congr hval, ciInf_const]
  simp [dotProduct, Matrix.smul_mulVec, Fin.sum_univ_three]
  ring

/-! ### The Hamiltonian -/

theorem column_zero {M : ℕ} (b : Site × Fin M) : column (0 : Mat M) b = 0 := by
  unfold column
  split_ifs with h
  · ext a
    rfl
  · rfl

/-- The zero matrix acts as the zero operator on the finitely supported vectors. -/
example {M : ℕ} (v : (hamOp (0 : Mat M)).domain) : hamOp (0 : Mat M) v = 0 := by
  change ∑ᶠ b, (v : Hil M) b • column (0 : Mat M) b = 0
  simp [column_zero]

example {M : ℕ} : (hamOp (0 : Mat M)).domain = finSupp M := rfl

theorem walk_symm (c : Cond) (x y : Site) : walk c x y = walk c y x := by
  unfold walk
  by_cases h : x = y
  · subst h
    rfl
  · simp only [h, Ne.symm h, ↓reduceIte, Cond.bond]
    exact Finset.sum_congr rfl fun j _ => add_comm _ _

/-- `c_xy = c_yx` (§1.2). -/
example (c : Cond) (x y : Site) : c.bond x y = c.bond y x :=
  Finset.sum_congr rfl fun _ _ => add_comm _ _

example (M : ℕ) (c : Cond) (a b : Site × Fin M) : entrySd M c a b = entrySd M c b a := by
  rw [entrySd, entrySd, walk_symm]

/-- `hamOfNoise` produces Hermitian matrices: `H_ba = conj H_ab`. -/
example (M : ℕ) (c : Cond) (g : (Site × Fin M) × (Site × Fin M) → ℝ) (a b : Site × Fin M) :
    hamOfNoise M c g b a = starRingEnd ℂ (hamOfNoise M c g a b) := by
  simp only [hamOfNoise, entrySd, walk_symm c b.1 a.1, map_mul, Complex.conj_ofReal, map_add, Complex.conj_I]
  push_cast
  ring

/-- On the diagonal, `hamOfNoise` is real: `H_aa = σ_aa g(a, a)`. -/
example (M : ℕ) (c : Cond) (g : (Site × Fin M) × (Site × Fin M) → ℝ) (a : Site × Fin M) :
    hamOfNoise M c g a a = ((entrySd M c a a * g (a, a) : ℝ) : ℂ) := by
  simp only [hamOfNoise, sub_self, Complex.ofReal_zero, mul_zero, add_zero]
  push_cast
  ring

theorem measurable_hamOfNoise (M : ℕ) (c : Cond) : Measurable (hamOfNoise M c) := by
  unfold hamOfNoise
  fun_prop

instance hamLaw.instIsProbabilityMeasure (M : ℕ) (c : Cond) : IsProbabilityMeasure (hamLaw M c) := by
  unfold hamLaw
  infer_instance

/-- Wegner's model: the identity on matrices, under `hamLaw M (constCond κ)`. -/
example (κ : ℝ) (M : ℕ) : IsWegnerHamiltonian κ M (hamLaw M (constCond κ)) id :=
  ⟨measurable_id, Measure.map_id⟩

/-- (H) with the constant field `κ`: `c` constant and `H` the identity on matrices, under `hamLaw M (constCond κ)`. -/
example (κ : ℝ) (M : ℕ) :
    IsConditionalHamiltonian M (hamLaw M (constCond κ)) (fun _ => constCond κ) id := by
  classical
  refine ⟨measurable_const, measurable_id, fun A B _ hB => ?_⟩
  rw [Measure.map_const, measure_univ, one_smul, restrict_dirac]
  by_cases h : constCond κ ∈ A
  · simp [h, lintegral_dirac]
  · simp [h]

/-! ### The semicircle law and matrix blocks -/

example : semicircleLaw (Set.Ioi 2) = 0 := by
  rw [semicircleLaw, withDensity_apply _ measurableSet_Ioi]
  refine (setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_).trans (lintegral_zero)
  have hs2 : (2 : ℝ) < s := hs
  have : 4 - s ^ 2 ≤ 0 := by nlinarith
  simp [Real.sqrt_eq_zero'.mpr this]

/-- The semicircle law has mass `1`. -/
theorem semicircleLaw_univ : semicircleLaw Set.univ = 1 := by
  set f : ℝ → ℝ := fun s => Real.sqrt (4 - s ^ 2) / (2 * Real.pi) with hf
  have hzero : ∀ s ∉ Set.Icc (-2 : ℝ) 2, f s = 0 := by
    intro s hs
    have : 4 - s ^ 2 ≤ 0 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with h | h <;> nlinarith
    simp [hf, Real.sqrt_eq_zero'.mpr this]
  have hint : Integrable f := (by fun_prop : Continuous f).integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc hzero)
  have hc : ∀ u : ℝ, Real.sqrt (4 - (2 * u) ^ 2) = 2 * Real.sqrt (1 - u ^ 2) := by
    intro u
    rw [show (4 : ℝ) - (2 * u) ^ 2 = 2 ^ 2 * (1 - u ^ 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have h2 : ∫ s in (-2 : ℝ)..2, Real.sqrt (4 - s ^ 2) = 2 * Real.pi := by
    have := intervalIntegral.integral_comp_mul_left (fun s : ℝ => Real.sqrt (4 - s ^ 2)) (c := 2)
      (by norm_num) (a := -1) (b := 1)
    simp only [hc, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq] at this
    norm_num at this
    linarith
  have hI : ∫ s, f s = 1 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num), hf, intervalIntegral.integral_div, h2]
    field_simp
  rw [semicircleLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun s => by positivity), hI,
    ENNReal.ofReal_one]

/-- `|m_sc(z)| ≤ 1/|Im z|` off the real axis. -/
example (z : ℂ) (hz : z.im ≠ 0) : ‖scStieltjes z‖ ≤ |z.im|⁻¹ := by
  have : IsProbabilityMeasure semicircleLaw := ⟨semicircleLaw_univ⟩
  refine (norm_integral_le_of_norm_le_const (C := |z.im|⁻¹) (Filter.Eventually.of_forall fun s => ?_)).trans ?_
  · rw [norm_inv]
    refine inv_anti₀ (abs_pos.2 hz) ?_
    calc |z.im| = |((s : ℂ) - z).im| := by simp
      _ ≤ ‖(s : ℂ) - z‖ := Complex.abs_im_le_norm _
  · simp

example : mscBoundary 0 = Complex.I := by
  have h : Real.sqrt (4 - (0 : ℝ) ^ 2) = 2 := by
    rw [show (4 : ℝ) - 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [mscBoundary, h]
  push_cast
  ring

example {M : ℕ} (x : Site) : siteBlock M (ContinuousLinearMap.id ℂ (Hil M)) x x = 1 := by
  ext o o'
  simp only [siteBlock, Matrix.of_apply, ContinuousLinearMap.id_apply, basisVec, lp.inner_single_left,
    lp.single_apply, Matrix.one_apply]
  by_cases h : o = o'
  · subst h
    simp
  · simp [h]

example : matImPart (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  simp [matImPart]

example : matOpNorm (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  simp [matOpNorm]

end QD.ModelExamples
