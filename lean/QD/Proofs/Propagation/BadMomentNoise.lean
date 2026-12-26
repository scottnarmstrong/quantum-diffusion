module

public import QD.Proofs.Propagation.BadMoment
public import QD.Lib.PairIncrement
public import QD.Lib.ItoTools
public import QD.Lib.BranchRegularity.ClosedBounds
public import QD.Lib.BranchRegularity.Thresholds

/-!
# Proposition 11.1, Step 2: the noise of the damped moment is progressive and square integrable

§7.6 ((7.47) "up to a stopping time"), as read by `ExistDampedMoment`: the noise
`1_{s_in < t ≤ τ} h^{-202} (X'_ι)^{[200eᵢ]}` of the pair `(G₁, G₂)` (`QD.Propagation.dampedNoise`) is progressive when `G₁, G₂`
are and `τ` is a stopping time (`progressive_dampedNoise`); on a path along which the pair noise `X'_ι` is continuous on
`[s_in, τ]` (`continuousOn_pairNoise`, for continuous resolvents with invertible Jacobians), it is bounded there and vanishes
elsewhere, so it is locally square integrable (`sq_dampedNoise`). Together: `NoiseOK` (`noiseOK_of`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix NNReal

namespace QD.Propagation

open QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}

/-! ### Measurability -/

section Meas

variable {α : Type*} [MeasurableSpace α]

lemma measM_pairNoise (S : Matrix Λ Λ ℝ) {s : α → ℝ} (hs : Measurable s)
    {G₁ G₂ : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h₁ : MeasM G₁) (h₂ : MeasM G₂) (ι : CubeDirection Λ M) :
    MeasM fun a => pairNoise S (s a) (G₁ a) (G₂ a) ι :=
  (measM_twoRes (measM_resolventNoise S hs h₁ ι) h₂).add (measM_twoRes h₁ (measM_resolventNoise S hs h₂ ι))

lemma measM_siteDisplace (k : Fin 3 → ℕ) {Z : α → Matrix Λ Λ ℂ} (hZ : MeasM Z) :
    MeasM fun a => siteDisplace k (Z a) := fun x y => by
  change Measurable fun a => (displacementMonomial k (x.1 - y.1) : ℂ) * Z a x y
  exact measurable_const.mul (hZ x y)

end Meas

variable {ℱ : Filtration ℝ≥0 mΩ}

/-- **The noise of (7.47) is progressive.** -/
theorem progressive_dampedNoise (S : Matrix Λ Λ ℝ) (η : ℝ) (i : Fin 3) (sIn : ℝ≥0) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0)) {G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h₁ : IsStronglyProgressive ℱ fun t ω => Matrix.of.symm (G₁ t ω))
    (h₂ : IsStronglyProgressive ℱ fun t ω => Matrix.of.symm (G₂ t ω)) (ι : CubeDirection Λ M) :
    IsStronglyProgressive ℱ (dampedNoise S η i sIn τ G₁ G₂ ι) := by
  intro j
  have hset := QD.Lib.ItoTools.measurableSet_le_stoppingTime hτ j
  have hm₁ := measurable_of_progressive h₁ j
  have hm₂ := measurable_of_progressive h₂ j
  have ht := measurable_time (ℱ := ℱ) j
  let : MeasurableSpace Ω := ℱ j
  have hG : ∀ {G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ},
      Measurable (fun p : Set.Iic j × Ω => Matrix.of.symm (G p.1 p.2)) → MeasM fun p : Set.Iic j × Ω => G p.1 p.2 :=
    fun hm x y => (measurable_pi_apply y).comp ((measurable_pi_apply x).comp hm)
  have hN := measM_siteDisplace (Pi.single i 200) (measM_pairNoise S ht (hG hm₁) (hG hm₂) ι)
  have hc : Measurable fun p : Set.Iic j × Ω => ((((heightLength (1 - ((p.1 : ℝ≥0) : ℝ)) η ^ 202)⁻¹ : ℝ) : ℂ)) := by
    refine Complex.continuous_ofReal.measurable.comp (Measurable.inv (Measurable.pow_const ?_ _))
    unfold heightLength
    exact (((measurable_const.sub ht).add measurable_const).pow_const _)
  have hS : MeasurableSet {p : Set.Iic j × Ω | sIn < (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ τ p.2} := by
    have h1 : MeasurableSet {p : Set.Iic j × Ω | sIn < (p.1 : ℝ≥0)} :=
      measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst)
    refine (h1.inter hset).congr ?_
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, WithTop.coe_le_coe]
  have hentry : ∀ x y, Measurable fun p : Set.Iic j × Ω => dampedNoise S η i sIn τ G₁ G₂ ι p.1 p.2 x y := by
    intro x y
    have e : (fun p : Set.Iic j × Ω => dampedNoise S η i sIn τ G₁ G₂ ι p.1 p.2 x y) = fun p =>
        if p ∈ {p : Set.Iic j × Ω | sIn < (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ τ p.2} then
          (((heightLength (1 - ((p.1 : ℝ≥0) : ℝ)) η ^ 202)⁻¹ : ℝ) : ℂ) *
            siteDisplace (Pi.single i 200) (pairNoise S (p.1 : ℝ≥0) (G₁ p.1 p.2) (G₂ p.1 p.2) ι) x y
        else 0 := by
      funext p
      simp only [dampedNoise, Set.mem_ofPred_eq]
      split_ifs <;> simp
    rw [e]
    exact Measurable.ite hS (hc.mul (hN x y)) measurable_const
  have hmeas : Measurable fun p : Set.Iic j × Ω => Matrix.of.symm (dampedNoise S η i sIn τ G₁ G₂ ι p.1 p.2) :=
    measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => hentry x y
  have hof : Continuous fun A : Λ → Λ → ℂ => (Matrix.of A : Matrix Λ Λ ℂ) := continuous_id
  exact hof.comp_stronglyMeasurable hmeas.stronglyMeasurable

/-! ### Square integrability -/

/-- The pair noise of continuous resolvents with invertible Jacobians is continuous. -/
lemma continuousOn_pairNoise (S : Matrix Λ Λ ℝ) (ι : CubeDirection Λ M) {A : Set ℝ} {s : ℝ → ℝ} (hs : Continuous s)
    {G₁ G₂ : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h₁ : ContinuousOn G₁ A) (h₂ : ContinuousOn G₂ A)
    (hu₁ : ∀ r ∈ A, IsUnit (1 - ((1 - s r : ℝ) : ℂ) • (twoRes (G₁ r) (G₁ r) * cplx S)))
    (hu₂ : ∀ r ∈ A, IsUnit (1 - ((1 - s r : ℝ) : ℂ) • (twoRes (G₂ r) (G₂ r) * cplx S))) :
    ContinuousOn (fun r => pairNoise S (s r) (G₁ r) (G₂ r) ι) A := by
  have hn₁ := continuousOn_resolventNoise S ι hs h₁ hu₁
  have hn₂ := continuousOn_resolventNoise S ι hs h₂ hu₂
  have c2 := QD.Lib.BranchRegularity.continuous_twoRes₂ (Λ := Λ) (M := M)
  have a1 : ContinuousOn (fun r => twoRes (resolventNoise S (s r) (G₁ r) ι) (G₂ r)) A :=
    c2.comp_continuousOn (f := fun r => (resolventNoise S (s r) (G₁ r) ι, G₂ r)) (hn₁.prodMk h₂)
  have a2 : ContinuousOn (fun r => twoRes (G₁ r) (resolventNoise S (s r) (G₂ r) ι)) A :=
    c2.comp_continuousOn (f := fun r => (G₁ r, resolventNoise S (s r) (G₂ r) ι)) (h₁.prodMk hn₂)
  exact a1.add a2

/-- **The noise of (7.47) is locally square integrable** along a path on which the pair noise is continuous on the
stopped interval. -/
theorem sq_dampedNoise (S : Matrix Λ Λ ℝ) {η : ℝ} (i : Fin 3) {sIn : ℝ≥0} {τ : Ω → ℝ≥0}
    {G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ω : Ω}
    (hpos : ∀ (u : ℝ≥0), sIn ≤ u → u ≤ τ ω → 0 < 1 - (u : ℝ) + η)
    (hcont : ∀ ι, ContinuousOn (fun t : ℝ => pairNoise S (t.toNNReal : ℝ) (G₁ t.toNNReal ω) (G₂ t.toNNReal ω) ι)
      (Set.Icc (sIn : ℝ) (τ ω))) :
    ∀ ι (t : ℝ≥0) (p q : Λ),
      IntervalIntegrable (fun s : ℝ => ‖dampedNoise S η i sIn τ G₁ G₂ ι s.toNNReal ω p q‖ ^ 2) volume 0 t := by
  intro ι t p q
  set a : ℝ := (sIn : ℝ)
  set b : ℝ := (τ ω : ℝ)
  set g : ℝ → ℝ := fun s => ‖(((heightLength (1 - (s.toNNReal : ℝ)) η ^ 202)⁻¹ : ℝ) : ℂ) *
    siteDisplace (Pi.single i 200) (pairNoise S (s.toNNReal : ℝ) (G₁ s.toNNReal ω) (G₂ s.toNNReal ω) ι) p q‖ ^ 2 with hg
  have hgc : ContinuousOn g (Set.Icc a b) := by
    have hcoef : ContinuousOn (fun s : ℝ => (heightLength (1 - (s.toNNReal : ℝ)) η ^ 202)⁻¹) (Set.Icc a b) := by
      intro s hs
      have hs0 : 0 ≤ s := sIn.coe_nonneg.trans hs.1
      have hu1 : sIn ≤ s.toNNReal := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs0]; exact hs.1
      have hu2 : s.toNNReal ≤ τ ω := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs0]; exact hs.2
      have hp := hpos _ hu1 hu2
      have hh : ContinuousAt (fun s : ℝ => heightLength (1 - (s.toNNReal : ℝ)) η) s :=
        ContinuousAt.comp (f := fun s : ℝ => (s.toNNReal : ℝ)) (g := fun s : ℝ => heightLength (1 - s) η)
          (QD.Lib.BranchRegularity.continuousAt_heightLength hp)
          (NNReal.continuous_coe.comp continuous_real_toNNReal).continuousAt
      have hne : heightLength (1 - (s.toNNReal : ℝ)) η ^ 202 ≠ 0 :=
        pow_ne_zero _ (QD.Lib.BranchRegularity.heightLength_pos hp).ne'
      exact ((hh.pow 202).inv₀ hne).continuousWithinAt
    have hentry : ContinuousOn (fun s : ℝ => siteDisplace (Pi.single i 200)
        (pairNoise S (s.toNNReal : ℝ) (G₁ s.toNNReal ω) (G₂ s.toNNReal ω) ι) p q) (Set.Icc a b) := by
      have h := (QD.Lib.BranchRegularity.continuous_siteDisplace (Λ := Λ) (Pi.single i 200)).comp_continuousOn (hcont ι)
      exact (continuous_apply q).comp_continuousOn ((continuous_apply p).comp_continuousOn h)
    exact ((Complex.continuous_ofReal.comp_continuousOn hcoef).mul hentry).norm.pow 2
  have hint : IntervalIntegrable ((Set.Ioc a b).indicator g) volume 0 t := by
    have h1 : IntegrableOn g (Set.Ioc a b) := (hgc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact ((integrable_indicator_iff measurableSet_Ioc).2 h1).intervalIntegrable
  refine (intervalIntegrable_congr fun s hs => ?_).1 hint
  have hs0 : 0 ≤ s := by
    rcases le_total (0 : ℝ) t with h | h
    · rw [Set.uIoc_of_le h] at hs; exact hs.1.le
    · rw [Set.uIoc_of_ge h] at hs; exact (NNReal.coe_nonneg t).trans hs.1.le
  have hiff : s ∈ Set.Ioc a b ↔ sIn < s.toNNReal ∧ s.toNNReal ≤ τ ω := by
    rw [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal s hs0]
  by_cases hm : s ∈ Set.Ioc a b
  · rw [Set.indicator_of_mem hm]
    simp only [dampedNoise, ite_eq_left (hiff.1 hm), hg, Matrix.smul_apply, smul_eq_mul]
  · rw [Set.indicator_of_notMem hm]
    simp only [dampedNoise, ite_eq_right (mt hiff.2 hm), Matrix.zero_apply, norm_zero]
    norm_num

/-- **`NoiseOK`** from progressive resolvents and, almost surely, a continuous pair noise on the stopped interval. -/
theorem noiseOK_of {P : Measure Ω} (S : Matrix Λ Λ ℝ) {η : ℝ} (i : Fin 3) {sIn : ℝ≥0} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0)) {G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h₁ : IsStronglyProgressive ℱ fun t ω => Matrix.of.symm (G₁ t ω))
    (h₂ : IsStronglyProgressive ℱ fun t ω => Matrix.of.symm (G₂ t ω))
    (hpos : ∀ ω (u : ℝ≥0), sIn ≤ u → u ≤ τ ω → 0 < 1 - (u : ℝ) + η)
    (hcont : ∀ᵐ ω ∂P, ∀ ι, ContinuousOn
      (fun t : ℝ => pairNoise S (t.toNNReal : ℝ) (G₁ t.toNNReal ω) (G₂ t.toNNReal ω) ι) (Set.Icc (sIn : ℝ) (τ ω))) :
    NoiseOK P ℱ S η i sIn τ G₁ G₂ :=
  ⟨progressive_dampedNoise S η i sIn hτ h₁ h₂, hcont.mono fun ω hω => sq_dampedNoise S i (hpos ω) hω⟩

end QD.Propagation
