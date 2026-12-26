module

public import QD.Statements.M11.M11Inputs
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Independence.Integration

/-!
# Lemma 16.8: the covariances of a field of input radius `R_in` vanish beyond `2R_in + 2 + R_dep` (proof of Lemma 16.8)

The restrictions of the inputs to two balls of radius `R_in + 1` at distance greater than `R_dep` are independent
(Lemma 16.4). A field of input radius `R_in` does not change when the inputs outside the ball are set to zero; since
it is
only almost everywhere measurable, and the zeroed inputs have a law singular with respect to that of the inputs, a
measurable
function of the restriction which agrees with it almost everywhere is taken from the conditional law of the inputs given
the
restriction.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace QD.M11Projection

/-- An integrable function which factors through a measurable map `r` of a standard Borel space into itself agrees
almost
everywhere with a measurable function of `r`. -/
lemma exists_measurable_factor {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {r : Ω → Ω} (hr : Measurable r) {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (hfr : ∀ ω, f (r ω) = f ω) : ∃ g : Ω → ℝ, Measurable g ∧ f =ᵐ[P] fun ω => g (r ω) := by
  set f' := hf.mk f with hf'
  have hm : Measurable f' := hf.stronglyMeasurable_mk.measurable
  set κ := condDistrib id r P with hκ
  set g : Ω → ℝ := fun v => ∫ ω, f' ω ∂κ v with hg
  have hgm : Measurable g := (StronglyMeasurable.integral_kernel hf.stronglyMeasurable_mk).measurable
  set N := toMeasurable P {ω | f ω ≠ f' ω} with hN
  have hN0 : P N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 hf.ae_eq_mk
  have hjoint : P.map (fun ω => (r ω, ω)) = P.map r ⊗ₘ κ := (compProd_map_condDistrib hr.aemeasurable
      aemeasurable_id).symm
  have hpair : Measurable fun ω => (r ω, ω) := hr.prodMk measurable_id
  have hQm : MeasurableSet {p : Ω × Ω | r p.2 = p.1 ∧ p.2 ∉ N} :=
    (measurableSet_eq_fun (hr.comp measurable_snd) measurable_fst).inter
      (measurable_snd (measurableSet_toMeasurable _ _).compl)
  have hQ : ∀ᵐ p ∂(P.map r ⊗ₘ κ), r p.2 = p.1 ∧ p.2 ∉ N := by
    rw [← hjoint, ae_map_iff hpair.aemeasurable hQm]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω
    exact ⟨rfl, hω⟩
  have hconst : ∀ᵐ v ∂(P.map r), ∀ᵐ ω ∂κ v, f' ω = g v := by
    filter_upwards [(Measure.ae_compProd_iff hQm).1 hQ] with v hv
    have h : ∀ᵐ ω ∂κ v, f' ω = f v := by
      filter_upwards [hv] with ω hω
      have h1 : f ω = f' ω := by
        by_contra h
        exact hω.2 (subset_toMeasurable P _ h)
      rw [← h1, ← hfr ω, hω.1]
    have h2 : g v = f v := by
      rw [hg]
      change ∫ ω, f' ω ∂κ v = f v
      rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]
    rwa [h2]
  have hSm : MeasurableSet {p : Ω × Ω | f' p.2 = g p.1} :=
    measurableSet_eq_fun (hm.comp measurable_snd) (hgm.comp measurable_fst)
  have h := (Measure.ae_compProd_iff hSm).2 hconst
  rw [← hjoint, ae_map_iff hpair.aemeasurable hSm] at h
  exact ⟨g, hgm, hf.ae_eq_mk.trans h⟩

variable {M : ℕ}

/-- The lattice directions carried by the set of sites `S` (the bond directions by both endpoints). -/
def dirIn (S : Set Site) : LatticeDirection M → Prop
  | .inl (x, _) => x ∈ S
  | .inr (.inl (p, _)) => p.1.1 ∈ S
  | .inr (.inr ((x, j), _)) => x ∈ S ∧ x + coordVec j ∈ S

open Classical in
/-- The inputs with all coordinates outside `S` set to zero. -/
noncomputable def restr (S : Set Site) (ω : Input M) : Input M :=
  (fun x j => if x ∈ S ∧ x + coordVec j ∈ S then ω.1 x j else 0, fun ι => if dirIn S ι then ω.2 ι else 0)

lemma measurable_restr (S : Set Site) : Measurable (restr (M := M) S) := by
  classical
  refine Measurable.prodMk (Measurable.of_eval fun x => Measurable.of_eval fun j => ?_) (Measurable.of_eval fun ι => ?_)
  · split_ifs
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply x).comp measurable_fst)
    · exact measurable_const
  · split_ifs
    · exact (measurable_pi_apply ι).comp measurable_snd
    · exact measurable_const

/-- Restricting after translating by `x` is translating after restricting to the translated set. -/
lemma restr_inputShift (x : Site) (S : Set Site) (ω : Input M) :
    restr S (inputShift x ω) = inputShift x (restr {y | y - x ∈ S} ω) := by
  classical
  refine Prod.ext ?_ (funext fun ι => ?_)
  · funext y j
    refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    change y ∈ S ∧ y + coordVec j ∈ S ↔ y + x - x ∈ S ∧ y + x + coordVec j - x ∈ S
    rw [add_sub_cancel_right, add_right_comm, add_sub_cancel_right]
  · refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    rcases ι with ⟨y, a⟩ | ⟨⟨⟨y, a, b⟩, h⟩, r⟩ | ⟨⟨y, j⟩, a, b, r⟩
    · change y ∈ S ↔ y + x - x ∈ S
      rw [add_sub_cancel_right]
    · change y ∈ S ↔ y + x - x ∈ S
      rw [add_sub_cancel_right]
    · change y ∈ S ∧ y + coordVec j ∈ S ↔ y + x - x ∈ S ∧ y + x + coordVec j - x ∈ S
      rw [add_sub_cancel_right, add_right_comm, add_sub_cancel_right]

lemma norm_coordVec (j : Fin 3) : Site.norm (coordVec j) = 1 := by
  have h : Site.toE (coordVec j) = EuclideanSpace.single j (1 : ℝ) := by
    refine PiLp.ext fun i => ?_
    by_cases hi : i = j
    · subst hi
      simp [Site.toE, coordVec]
    · simp [Site.toE, coordVec, hi]
  rw [Site.norm, h, PiLp.norm_single, norm_one]

lemma toE_add (x y : Site) : Site.toE (x + y) = Site.toE x + Site.toE y := by
  refine PiLp.ext fun i => ?_
  simp [Site.toE]

lemma toE_sub (x y : Site) : Site.toE (x - y) = Site.toE x - Site.toE y := by
  refine PiLp.ext fun i => ?_
  simp [Site.toE]

/-- A field of input radius `R` does not change when the inputs outside the ball of radius `R + 1` are set to zero. -/
lemma eq_restr_ball {Rin : ℝ} {f : Input M → ℝ} (hf : HasInputRadius Rin f) (ω : Input M) :
    f (restr {y | Site.norm y ≤ Rin + 1} ω) = f ω := by
  classical
  have hmem : ∀ y : Site, Site.norm y ≤ Rin → Site.norm y ≤ Rin + 1 := fun y h => by linarith
  have hadd : ∀ (y : Site) (j : Fin 3), Site.norm y ≤ Rin → Site.norm (y + coordVec j) ≤ Rin + 1 := by
    intro y j h
    refine le_trans ?_ (add_le_add h (norm_coordVec j).le)
    unfold Site.norm
    rw [toE_add]
    exact norm_add_le _ _
  have hsub : ∀ (y : Site) (j : Fin 3), Site.norm (y + coordVec j) ≤ Rin → Site.norm y ≤ Rin + 1 := by
    intro y j h
    refine le_trans ?_ (add_le_add h (norm_coordVec j).le)
    unfold Site.norm
    rw [toE_add]
    refine (le_of_eq (congrArg _ (add_sub_cancel_right (Site.toE y) (Site.toE (coordVec j))).symm)).trans ?_
    exact norm_sub_le _ _
  have hbond : ∀ (y : Site) (j : Fin 3), Site.norm y ≤ Rin ∨ Site.norm (y + coordVec j) ≤ Rin →
      Site.norm y ≤ Rin + 1 ∧ Site.norm (y + coordVec j) ≤ Rin + 1 := by
    intro y j h
    rcases h with h | h
    · exact ⟨hmem _ h, hadd _ _ h⟩
    · exact ⟨hsub _ _ h, hmem _ h⟩
  refine (hf ω _ ⟨fun y j h => ?_, fun ι h => ?_⟩).symm
  · simp only [sub_zero] at h
    exact (ite_eq_left (show y ∈ {y | Site.norm y ≤ Rin + 1} ∧ y + coordVec j ∈ {y | Site.norm y ≤ Rin + 1} from
      hbond y j h)).symm
  · refine (ite_eq_left ?_).symm
    rcases ι with ⟨y, a⟩ | ⟨⟨⟨y, a, b⟩, hab⟩, r⟩ | ⟨⟨y, j⟩, a, b, r⟩
    · simp only [LatticeDirection.IsNear, sub_zero] at h
      exact hmem _ h
    · simp only [LatticeDirection.IsNear, sub_zero] at h
      exact hmem _ h
    · simp only [LatticeDirection.IsNear, sub_zero] at h
      exact hbond y j h

/-- **Vanishing of the covariances** (proof of Lemma 16.8): beyond the distance `2R_in + 2 + R_dep` the values of a
field of
input radius
`R_in` are independent. -/
lemma indepFun_shift (hin : QD.M11Inputs.Stmt) {μ : Measure Cond} {cstar : ℝ} {Rdep : ℕ} (hμ : IsAdmissibleLaw μ
    cstar Rdep)
    (hM : 1 ≤ M) [IsProbabilityMeasure (inputLaw μ : Measure (Input M))]
    (hsh : ∀ z, MeasurePreserving (inputShift z) (inputLaw μ : Measure (Input M)) (inputLaw μ))
    {Rin : ℝ} {f : Input M → ℝ} (hf : HasInputRadius Rin f) (hfm : AEStronglyMeasurable f (inputLaw μ)) {x : Site}
    (hx : 2 * Rin + 2 + Rdep < Site.norm x) : IndepFun f (fun ω => f (inputShift x ω)) (inputLaw μ) := by
  set S : Set Site := {y | Site.norm y ≤ Rin + 1} with hS
  set A : Fin 2 → Set Site := ![S, {y | y - x ∈ S}] with hA
  have hfar : ∀ a ∈ S, ∀ b, b - x ∈ S → (Rdep : ℝ) < Site.norm (a - b) := by
    intro a ha b hb
    have ha' : Site.norm a ≤ Rin + 1 := ha
    have hb' : Site.norm (b - x) ≤ Rin + 1 := hb
    have h : Site.norm x ≤ Site.norm (a - b) + Site.norm a + Site.norm (b - x) := by
      unfold Site.norm
      have e : Site.toE x = -Site.toE (a - b) + Site.toE a - Site.toE (b - x) := by
        rw [toE_sub, toE_sub]
        abel
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
      rw [norm_neg]
    linarith
  have hsymm : ∀ a b : Site, Site.norm (a - b) = Site.norm (b - a) := by
    intro a b
    unfold Site.norm
    rw [toE_sub, toE_sub, norm_sub_rev]
  have hdist : ∀ k k', k ≠ k' → ∀ a ∈ A k, ∀ b ∈ A k', (Rdep : ℝ) < Site.norm (a - b) := by
    intro k k' hk a ha b hb
    fin_cases k <;> fin_cases k'
    · exact (hk rfl).elim
    · exact hfar a ha b hb
    · rw [hsymm]
      exact hfar b hb a ha
    · exact (hk rfl).elim
  have hind : iIndepFun (fun k => restr (M := M) (A k)) (inputLaw μ) := by
    classical
    have h := (hin μ cstar Rdep hμ M hM).2.2 2 A hdist
    refine (congrArg (fun F => iIndepFun F (inputLaw μ : Measure (Input M))) ?_).mp h
    funext k ω
    refine Prod.ext rfl (funext fun ι => ?_)
    rcases ι with ⟨y, a⟩ | ⟨p, r⟩ | ⟨⟨y, j⟩, r⟩ <;> rfl
  have h01 : IndepFun (restr (M := M) S) (restr (M := M) {y | y - x ∈ S}) (inputLaw μ) :=
    hind.indepFun (i := 0) (j := 1) (by decide)
  obtain ⟨g, hg, hfg⟩ := exists_measurable_factor (measurable_restr (M := M) S) hfm (eq_restr_ball hf)
  have h := h01.comp hg (hg.comp (hsh x).measurable)
  refine h.congr hfg.symm ?_
  refine Filter.EventuallyEq.symm (((hsh x).quasiMeasurePreserving.ae_eq_comp hfg).trans
    (Filter.Eventually.of_forall fun ω => ?_))
  exact congrArg g (restr_inputShift x S ω)

end QD.M11Projection
