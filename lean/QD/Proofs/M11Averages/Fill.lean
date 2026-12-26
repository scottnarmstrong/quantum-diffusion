module

public import QD.Statements.M11.M11Inputs
public import QD.Lib.HomogStat
public import QD.Lib.M11CorrectorFields.Agree
public import QD.Lib.ResponseWeight
public import QD.Lib.InputRestr

/-!
# Lemma 16.10: restriction to the enlargement of a box

"The distance between the vertex sets of their inputs is at least `J^{125} - 2J^{123} - 2 > R_dep`. Lemma 16.4
therefore gives mutual independence within the class." A field of input radius `R` evaluated on a box `Q` is a function of the
restriction (in the sense of Lemma 16.4) of the inputs to the enlargement `A` of `Q` by `R + 1`: fill the bonds outside `A`
with `c_*` (`fill`); on (C3) inputs the filled input is again (C3) and agrees with the input near every site of `Q`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace QD.M11Averages

open QD.Lib.M11CorrectorFields QD.Lib.HomogStat QD.Lib.ResponseWeight QD.Lib.InputRestr

variable {M : ℕ}

/-- The sites within distance `R + 1` of `Q`. -/
def enlSet (R : ℝ) (Q : Finset Site) : Set Site :=
  {y | ∃ x ∈ Q, Site.norm (y - x) ≤ R + 1}

/-- The independence clause of Lemma 16.4. -/
def IndepHyp (P : Measure (Input M)) (Rdep : ℕ) : Prop :=
  ∀ (K : ℕ) (A : Fin K → Set Site),
    (∀ k k', k ≠ k' → ∀ x ∈ A k, ∀ y ∈ A k', (Rdep : ℝ) < Site.norm (x - y)) →
    iIndepFun (fun k => restr (A k)) P

lemma indepHyp_of (h : QD.M11Inputs.Stmt) {μ : Measure Cond} {cstar : ℝ} {Rdep : ℕ} (hμ : IsAdmissibleLaw μ cstar Rdep)
    (hM : 1 ≤ M) : IndepHyp (inputLaw μ : Measure (Input M)) Rdep :=
  fun K A hA => (h μ cstar Rdep hμ M hM).2.2 K A hA

open Classical in
/-- The bonds outside `A` filled with `c_*`. -/
noncomputable def fill (cstar : ℝ) (A : Set Site) (z : (Site → Fin 3 → ℝ) × (LatticeDirection M → ℝ)) : Input M :=
  (fun x j => if x ∈ A ∧ x + coordVec j ∈ A then z.1 x j else cstar, z.2)

lemma measurable_fill (cstar : ℝ) (A : Set Site) : Measurable (fill (M := M) cstar A) := by
  refine Measurable.prodMk (Measurable.of_eval fun x => Measurable.of_eval fun j => ?_) measurable_snd
  by_cases h : x ∈ A ∧ x + coordVec j ∈ A
  · simp only [ite_eq_left h]
    exact (measurable_pi_apply j).comp ((measurable_pi_apply x).comp measurable_fst)
  · simp only [ite_eq_right h]
    exact measurable_const

lemma fill_cond_le {cstar : ℝ} {A : Set Site} {ω : Input M} (hω : ω ∈ C3Set cstar) (x : Site) (j : Fin 3) :
    cstar ≤ (fill cstar A (restr A ω)).1 x j ∧ (fill cstar A (restr A ω)).1 x j ≤ ω.1 x j := by
  by_cases h : x ∈ A ∧ x + coordVec j ∈ A
  · simp only [fill, restr, ite_eq_left h]
    exact ⟨hω.1 x j, le_rfl⟩
  · simp only [fill, ite_eq_right h]
    exact ⟨le_rfl, hω.1 x j⟩

/-- The filled restriction of a (C3) input is (C3). -/
lemma fill_mem_C3Set {cstar : ℝ} {A : Set Site} {ω : Input M} (hω : ω ∈ C3Set cstar) :
    fill cstar A (restr A ω) ∈ C3Set cstar := by
  refine ⟨fun x j => (fill_cond_le hω x j).1, fun x => le_trans ?_ (hω.2 x)⟩
  unfold Cond.degree
  exact Finset.sum_le_sum fun j _ => add_le_add (fill_cond_le hω x j).2 (fill_cond_le hω _ j).2

lemma mem_enlSet {R : ℝ} {Q : Finset Site} {x y : Site} (hx : x ∈ Q) (h : Site.norm y ≤ R + 1) :
    y + x ∈ enlSet R Q :=
  ⟨x, hx, by rwa [add_sub_cancel_right]⟩

lemma norm_le_of_near {R : ℝ} {y : Site} {j : Fin 3} (h : Site.norm (y - 0) ≤ R ∨ Site.norm (y + coordVec j - 0) ≤ R) :
    Site.norm y ≤ R + 1 ∧ Site.norm (y + coordVec j) ≤ R + 1 := by
  rw [sub_zero, sub_zero] at h
  have h1 := siteNorm_add_le y (coordVec j)
  have h2 := siteNorm_add_le (y + coordVec j) (-coordVec j)
  rw [add_neg_cancel_right, siteNorm_neg, siteNorm_coordVec] at h2
  rw [siteNorm_coordVec] at h1
  rcases h with h | h
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

/-- The filled restriction to the enlargement of `Q` agrees with the input near every site of `Q`. -/
lemma agree_fill {R cstar : ℝ} {Q : Finset Site} (ω : Input M) {x : Site} (hx : x ∈ Q) :
    InputsAgreeNear R 0 (inputShift x ω) (inputShift x (fill cstar (enlSet R Q) (restr (enlSet R Q) ω))) := by
  have hb : ∀ (y : Site) (j : Fin 3), (Site.norm (y - 0) ≤ R ∨ Site.norm (y + coordVec j - 0) ≤ R) →
      y + x ∈ enlSet R Q ∧ y + x + coordVec j ∈ enlSet R Q := fun y j h => by
    obtain ⟨h1, h2⟩ := norm_le_of_near h
    refine ⟨mem_enlSet hx h1, ?_⟩
    rw [show y + x + coordVec j = y + coordVec j + x by abel]
    exact mem_enlSet hx h2
  refine ⟨fun y j h => ?_, fun ι h => ?_⟩
  · change ω.1 (y + x) j = (fill cstar (enlSet R Q) (restr (enlSet R Q) ω)).1 (y + x) j
    simp only [fill, restr, ite_eq_left (hb y j h)]
  · change ω.2 (LatticeDirection.shift x ι) = (restr (enlSet R Q) ω).2 (LatticeDirection.shift x ι)
    have hd : dirIn (enlSet R Q) (LatticeDirection.shift x ι) := by
      rcases ι with ⟨y, a⟩ | ⟨p, b⟩ | ⟨⟨y, j⟩, b⟩
      · have h' : Site.norm (y - 0) ≤ R := h
        rw [sub_zero] at h'
        exact mem_enlSet hx (by linarith)
      · have h' : Site.norm (p.1.1 - 0) ≤ R := h
        rw [sub_zero] at h'
        exact mem_enlSet hx (by linarith)
      · exact hb y j h
    simp only [restr, ite_eq_left hd]

/-- A field of input radius `R` on `Q` is unchanged by the filled restriction to the enlargement of `Q`. -/
lemma eq_fill {V : Type*} {R cstar : ℝ} {F : Input M → V} (hF : HasInputRadius R F) {Q : Finset Site} (ω : Input M)
    {x : Site} (hx : x ∈ Q) :
    F (inputShift x (fill cstar (enlSet R Q) (restr (enlSet R Q) ω))) = F (inputShift x ω) :=
  (hF _ _ (agree_fill ω hx)).symm

/-- Enlargements of boxes separated by `d > 2(R + 1) + R_dep` in one coordinate are at distance greater than `R_dep`. -/
lemma enlSet_sep {R d Rdep : ℝ} {Q Q' : Finset Site} {i : Fin 3}
    (hsep : ∀ x ∈ Q, ∀ y ∈ Q', d ≤ |((x i - y i : ℤ) : ℝ)|) (hd : 2 * (R + 1) + Rdep < d) :
    ∀ u ∈ enlSet R Q, ∀ v ∈ enlSet R Q', Rdep < Site.norm (u - v) := by
  rintro u ⟨x, hx, hu⟩ v ⟨y, hy, hv⟩
  have h1 := hsep x hx y hy
  have h2 : |((x i - y i : ℤ) : ℝ)| ≤ Site.norm (x - y) := by
    have := abs_coord_le_norm (x - y) i
    simpa using this
  have e : x - y = -(u - x) + (u - v) + (v - y) := by abel
  have h3 := siteNorm_add_le (-(u - x) + (u - v)) (v - y)
  have h4 := siteNorm_add_le (-(u - x)) (u - v)
  rw [siteNorm_neg] at h4
  rw [← e] at h3
  linarith

end QD.M11Averages
