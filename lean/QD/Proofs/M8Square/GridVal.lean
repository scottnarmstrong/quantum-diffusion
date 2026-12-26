module

public import QD.Proofs.M8Square.GridLeft
public import QD.Proofs.M8Square.GridX

/-!
# Lemma 13.10, item (1''): the values of the concrete grid

`GridData X Kc`: the regularized families of all stretches (`exists_gridFam` on `gridA`) and the stops `ρ_i`
(`exists_gridRho`). On it the objects of `GridIdent`: the events `E = gridE`, `E' i = E i ∩ gridC i`, the values
`x = Setting.xval` at the grid points, `w = 1_{a_k ≤ u ≤ ρ_k} φ_j(u, freePath)`, the clamped stopped value `z`, `y_i = z_i(a_{i+1})`,
for the parameters `j ≤ j_fin` (`0` for the others, which no claim reads), and the null set `N₀ = ⋃ N i`.
Here: nonnegativity, the identification with the values `packV` of `stretch_pack` and the integrability fields of `GridPart`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.RegularStop QD.Lib.BranchSel QD.Lib.M8ParamMk QD.Lib.M8SquareShared

variable {d : Det}

/-- The regularized families and the stops of all stretches of the concrete grid. -/
structure GridData (X : Setting d) (Kc : DriftConsts) where
  N : ℕ → Set X.Ω
  W' : Fam X
  ρ : ℕ → X.Ω → ℝ≥0
  hF : ∀ i, FamFacts X (N i) (W' i) (gridA d i) (gridA d (i + 1))
  hρ : ∀ i, (∀ ω, gridA d i ≤ ρ i ω ∧ ρ i ω ≤ gridA d (i + 1)) ∧
    (i < gridK d → PackOut X Kc (N i) (gridE X W' (gridA d) i ∩ gridC X W' (gridA d) i) (gridA d i)
      (gridA d (i + 1)) (gridStop X W' i) (ρ i)) ∧
    (gridK d ≤ i → ρ i = fun _ => gridA d i)

/-- The values at the grid points (for `j ≤ j_fin`). -/
noncomputable def gridX (X : Setting d) (Kc : DriftConsts) (j i : ℕ) (ω : X.Ω) : ℝ :=
  if j ≤ d.jfin then X.xval Kc.Cf j (gridA d i) ω else 0

lemma val_nonneg {Kc : DriftConsts} (hn : NumHyp d Kc) (j : ℕ) {t : ℝ≥0} (ht : (t : ℝ) < 1)
    (H : Matrix (d.Λ × Fin d.M) (d.Λ × Fin d.M) ℂ) : 0 ≤ d.val Kc.Cf j t H :=
  stretchVal_nonneg _ _ hn.hCf.le _ (by linarith [hn.hη j]) _

lemma gridX_nonneg (X : Setting d) {Kc : DriftConsts} (hn : NumHyp d Kc) (j i : ℕ) (ω : X.Ω) : 0 ≤ gridX X Kc j i ω := by
  unfold gridX Setting.xval
  split_ifs <;> first | exact le_rfl | exact val_nonneg hn j (gridA_lt_one hn i) _

namespace GridData

variable {X : Setting d} {Kc : DriftConsts} (g : GridData X Kc)

/-- The events. -/
abbrev E : ℕ → Set X.Ω := gridE X g.W' (gridA d)

/-- The events with the clauses at the start. -/
abbrev E' (i : ℕ) : Set X.Ω := g.E i ∩ gridC X g.W' (gridA d) i

/-- The null set. -/
def N₀ : Set X.Ω := ⋃ i, g.N i

/-- The values inside the stretches, before the stop. -/
noncomputable def w (j k : ℕ) (u : ℝ≥0) (ω : X.Ω) : ℝ :=
  if j ≤ d.jfin then
    (if gridA d k ≤ u ∧ u ≤ g.ρ k ω then d.val Kc.Cf j u (freePath d.S d.ℓ d.ℓin X.What X.Ytilde (gridA d k) u ω)
      else 0)
  else 0

/-- The stopped values, clamped to the stretch. -/
noncomputable def z (j k : ℕ) (u : ℝ≥0) (ω : X.Ω) : ℝ :=
  if j ≤ d.jfin then d.val Kc.Cf j (max (gridA d k) (min u (g.ρ k ω)))
    (freePath d.S d.ℓ d.ℓin X.What X.Ytilde (gridA d k) (max (gridA d k) (min u (g.ρ k ω))) ω) else 0

/-- The values at the ends of the stretches. -/
noncomputable def y (j i : ℕ) (ω : X.Ω) : ℝ := g.z j i (gridA d (i + 1)) ω

lemma null_N₀ : X.P' g.N₀ = 0 := measure_iUnion_null fun i => (g.hF i).isNull

lemma not_mem_N {ω : X.Ω} (h : ω ∉ g.N₀) (i : ℕ) : ω ∉ g.N i := fun h' => h (Set.mem_iUnion.2 ⟨i, h'⟩)

lemma off {ω : X.Ω} (h : ω ∉ g.N₀) (i : ℕ) : ∀ k t, g.W' i k t ω = X.What k t ω := (g.hF i).off ω (g.not_mem_N h i)

variable (hn : NumHyp d Kc)
include hn

lemma ρ_lt_one (k : ℕ) (ω : X.Ω) : (g.ρ k ω : ℝ) < 1 :=
  (NNReal.coe_le_coe.2 ((g.hρ k).1 ω).2).trans_lt (gridA_lt_one hn (k + 1))

lemma z_nonneg (j k : ℕ) (u : ℝ≥0) (ω : X.Ω) : 0 ≤ g.z j k u ω := by
  unfold z
  split_ifs
  · refine val_nonneg hn j ?_ _
    rcases le_total (gridA d k) (min u (g.ρ k ω)) with h | h
    · rw [max_eq_right h]
      exact (NNReal.coe_le_coe.2 (min_le_right _ _)).trans_lt (g.ρ_lt_one hn k ω)
    · rw [max_eq_left h]
      exact gridA_lt_one hn k
  · exact le_rfl

lemma w_le_z (j k : ℕ) (u : ℝ≥0) (ω : X.Ω) : g.w j k u ω ≤ g.z j k u ω := by
  unfold w
  split_ifs with hj h
  · have hm : max (gridA d k) (min u (g.ρ k ω)) = u := by rw [min_eq_left h.2, max_eq_right h.1]
    unfold z
    simp only [hj, ↓reduceIte, hm, le_refl]
  · exact g.z_nonneg hn j k u ω
  · exact g.z_nonneg hn j k u ω

omit hn in
/-- The clamped time is the stop of the clamp to the stretch. -/
lemma clamp_eq {a b r u : ℝ≥0} (har : a ≤ r) (hrb : r ≤ b) : max a (min u r) = min (max a (min u b)) r := by
  rcases le_total u a with h | h
  · rw [max_eq_left ((min_le_left _ _).trans h), max_eq_left ((min_le_left _ _).trans h), min_eq_left har]
  · rcases le_total u b with h' | h'
    · rw [min_eq_left h', max_eq_right h, max_eq_right (le_min h har)]
    · rw [min_eq_right h', max_eq_right (har.trans hrb), min_eq_right hrb, min_eq_right (hrb.trans h'),
        max_eq_right har]

omit hn in
/-- For `j ≤ j_fin`, the stopped value is `packV` at the stop of the clamped time. -/
lemma z_eq_pack {j : ℕ} (hj : j ≤ d.jfin) (k : ℕ) (u : ℝ≥0) (ω : X.Ω) :
    g.z j k u ω = packV X Kc (gridA d k) j (min (max (gridA d k) (min u (gridA d (k + 1)))) (g.ρ k ω)) ω := by
  unfold z
  simp only [hj, ↓reduceIte]
  rw [clamp_eq ((g.hρ k).1 ω).1 ((g.hρ k).1 ω).2]

omit hn in
/-- For `j ≤ j_fin` and `u` in the stretch, `w` is the value of `stretch_pack` before the stop. -/
lemma w_eq_pack {j : ℕ} (hj : j ≤ d.jfin) (k : ℕ) {u : ℝ≥0} (hu : gridA d k ≤ u) (ω : X.Ω) :
    g.w j k u ω = if u ≤ g.ρ k ω then packV X Kc (gridA d k) j u ω else 0 := by
  unfold w
  simp only [hj, ↓reduceIte, hu, true_and]

omit hn in
lemma w_eq_zero (j k : ℕ) {u : ℝ≥0} (hu : u < gridA d k ∨ gridA d (k + 1) < u) (ω : X.Ω) : g.w j k u ω = 0 := by
  unfold w
  have : ¬ (gridA d k ≤ u ∧ u ≤ g.ρ k ω) := by
    rintro ⟨h1, h2⟩
    rcases hu with h | h
    · exact absurd h1 (not_le.2 h)
    · exact absurd (h2.trans ((g.hρ k).1 ω).2) (not_le.2 h)
  split_ifs <;> rfl

end GridData

/-- The comparison path at a fixed time is measurable. -/
lemma Setting.measurable_cmp (X : Setting d) (hL : 1 ≤ d.ℓin) (hLℓ : d.ℓin ≤ d.ℓ) (s : ℝ≥0) :
    Measurable fun ω => M8.comparisonPath d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) s := by
  have h1 := (QD.Lib.M8Stretch.measurable_corrConst (Hh := X.Hhat) X.ℱ' hL hLℓ X.hY s).mono (X.ℱ'.le s) le_rfl
  have h2 : Measurable fun ω => X.Hhat ω s :=
    QD.Lib.M8Stretch.measurable_hermitianBM _ fun i => (X.hLaw.2.1.2.2.2.1 i _).mono (X.ℱ'.le _) le_rfl
  refine @Measurable.of_eval_matrix _ _ ℂ _ X.Ω _ _ fun a b => ?_
  have := (@Measurable.eval_matrix _ _ ℂ _ X.Ω _ a b _ h1).add (@Measurable.eval_matrix _ _ ℂ _ X.Ω _ a b _ h2)
  convert this using 1
  funext x
  simp only [Matrix.sub_apply, Pi.add_apply, sub_add_cancel]

lemma measurableSet_upper {Ω : Type} {mΩ : MeasurableSpace Ω} {H : Ω → Matrix (d.Λ × Fin d.M) (d.Λ × Fin d.M) ℂ}
    (hH : Measurable H) (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    MeasurableSet {ω | ∃ g, IsUpperSolution (H ω) d.S s z g} := by
  have e : {ω | ∃ g, IsUpperSolution (H ω) d.S s z g} = H ⁻¹' {H | ∃ g, M4.IsStabilityBranch H d.S s z g} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun ⟨g, hg⟩ => ⟨g, Or.inl hg⟩, fun h => ⟨_, (upperSel_iff hz _).2 h⟩⟩
  rw [e]
  exact hH (measurableSet_exists_branch _ s z)

namespace GridData

variable {X : Setting d} {Kc : DriftConsts} (g : GridData X Kc) (hstab : QD.Stability.Stmt) (hD : DetHyp d)
  (hn : NumHyp d Kc)

include hstab hD hn in
lemma measurableSet_E (i : ℕ) : MeasurableSet (g.E i) :=
  (filt₂ X.P' X.ℱ').le _ _ (measurableSet_gridE X hstab hD hn.hbox hn.hM (by linarith [hn.hLℓ, hn.one_le_ℓin])
    hn.one_le_ℓin hn.hLℓ hn.hη (fun i => (g.hF i).brown.2.2.2.1) (fun i => (g.hF i).cont) gridA_mono
    (fun i => (gridA_Icc hn i).1) (gridA_lt_one hn) i)

include hstab hD hn in
lemma measurableSet_E' (i : ℕ) : MeasurableSet (g.E' i) :=
  (filt₂ X.P' X.ℱ').le _ _ (measurableSet_gridE' X hstab hD hn g.hF i)

lemma E_succ_subset (k : ℕ) : g.E (k + 1) ⊆ g.E' k := fun _ h => h.1

lemma integrable_w (j k : ℕ) (u : ℝ≥0) (hk : k < gridK d) : Integrable ((g.E' k).indicator (g.w j k u)) X.P' := by
  by_cases hj : j ≤ d.jfin
  · by_cases hu : gridA d k ≤ u ∧ u ≤ gridA d (k + 1)
    · have e : g.w j k u = fun ω => if u ≤ g.ρ k ω then packV X Kc (gridA d k) j u ω else 0 :=
        funext (g.w_eq_pack hj k hu.1)
      rw [e]
      exact (((g.hρ k).2.1 hk).2.2.2.2 j hj u hu.1 hu.2).1
    · have hu' : u < gridA d k ∨ gridA d (k + 1) < u := by
        by_contra h
        push Not at h
        exact hu h
      have e : g.w j k u = 0 := funext (g.w_eq_zero j k hu')
      rw [e, Set.indicator_zero']
      exact integrable_zero _ _ _
  · have e : g.w j k u = 0 := funext fun ω => by simp only [w, hj, ↓reduceIte, Pi.zero_apply]
    rw [e, Set.indicator_zero']
    exact integrable_zero _ _ _

lemma integrable_z (j k : ℕ) (u : ℝ≥0) (hk : k < gridK d) : Integrable ((g.E' k).indicator (g.z j k u)) X.P' := by
  by_cases hj : j ≤ d.jfin
  · have e : g.z j k u = fun ω =>
        packV X Kc (gridA d k) j (min (max (gridA d k) (min u (gridA d (k + 1)))) (g.ρ k ω)) ω :=
      funext (g.z_eq_pack hj k u)
    rw [e]
    have hab : gridA d k ≤ gridA d (k + 1) := gridA_mono (Nat.le_succ k)
    exact (((g.hρ k).2.1 hk).2.2.2.2 j hj _ (le_max_left _ _) (max_le hab (min_le_right _ _))).2.1
  · have e : g.z j k u = 0 := funext fun ω => by simp only [z, hj, ↓reduceIte, Pi.zero_apply]
    rw [e, Set.indicator_zero']
    exact integrable_zero _ _ _

lemma integrable_y (j k : ℕ) (hk : k < gridK d) : Integrable ((g.E' k).indicator (g.y j k)) X.P' :=
  g.integrable_z j k _ hk

include hstab hD hn in
lemma integrable_x (j i : ℕ) (hi : i ≤ gridK d) : Integrable ((g.E i).indicator (gridX X Kc j i)) X.P' := by
  by_cases hj : j ≤ d.jfin
  · have hL := hn.one_le_ℓin
    set cmp := fun ω => M8.comparisonPath d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) (gridA d i)
    set B := {ω | ∃ g, IsUpperSolution (cmp ω) d.S (gridA d i) (M8.param d.E d.ℓ j) g}
    have hcm : Measurable cmp := X.measurable_cmp hL hn.hLℓ _
    have hz : 0 < (M8.param d.E d.ℓ j).im := by rw [param_im]; exact hn.hη j
    have hB : MeasurableSet B := measurableSet_upper hcm _ hz
    have hf : Integrable ((g.E i ∩ B).indicator fun ω => d.val Kc.Cf j (gridA d i) (cmp ω)) X.P' := by
      have := X.isProbabilityMeasure_P'
      refine integrable_stretchVal_of_upper hstab hD.hc0 hD.hc1 hn.hbox hD.hcond hD.hdeg hn.hM d.Λobs Kc.Cf (hn.hη j)
        _ (gridA_lt_one hn i).le hcm (fun ω => isHermitian_comparisonPath hL
          (fun _ => isHermitian_hermitianBM _ X.What _ ω) (X.hYH ω) _) ((g.measurableSet_E hstab hD hn i).inter hB)
        measure_empty fun ω hω _ => ?_
      obtain ⟨g', hg'⟩ := hω.2
      exact ⟨g', by rw [← param_eq_mk]; exact hg'⟩
    have e : (g.E i).indicator (gridX X Kc j i) = (g.E i).indicator fun ω => open Classical in
        if ω ∈ B then d.val Kc.Cf j (gridA d i) (cmp ω) else
          d.val Kc.Cf j (gridA d i) (M8.comparisonPathLeft d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) (gridA d i)) := by
      congr 1
      funext ω
      simp only [gridX, hj, ↓reduceIte, Setting.xval]
      rfl
    rw [e]
    cases i with
    | zero =>
      have h0 : ((gridA d 0 : ℝ≥0) : ℝ) = d.s₀ := by rw [gridA_coe hn, grid_gridSet_zero hL hn.hs₀F.le]
      have eL : ∀ ω, M8.comparisonPathLeft d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) (gridA d 0) =
          hatPath d.S X.What ω d.s₀ := fun ω => by
        rw [h0]
        exact QD.Lib.M8Path.comparisonPathLeft_startTime hL hn.hLℓ
      refine integrable_ite_of hB g.null_N₀ hf (h := fun ω => d.val Kc.Cf j (gridA d 0) (hatPath d.S X.What ω d.s₀)) ?_
        fun ω _ _ _ => by rw [eL]
      have := X.isProbabilityMeasure_P'
      refine integrable_stretchVal_of_upper hstab hD.hc0 hD.hc1 hn.hbox hD.hcond hD.hdeg hn.hM d.Λobs Kc.Cf (hn.hη j)
        _ (gridA_lt_one hn 0).le ((X.measurable_hat_start h0.ge).mono ((filt₂ X.P' X.ℱ').le _) le_rfl)
        (fun ω => isHermitian_hermitianBM _ X.What _ ω) (g.measurableSet_E hstab hD hn 0) measure_empty
        fun ω hω _ => ⟨branchSel d.S d.s₀ (M8.param d.E d.ℓ j) (hatPath d.S X.What ω d.s₀), ?_⟩
      rw [h0, ← param_eq_mk]
      exact (hω : ω ∈ gridE₀ X g.W' (gridA d)).1.2 j hj
    | succ k =>
      have hk : k < gridK d := by omega
      have hh : Integrable ((g.E (k + 1)).indicator (g.y j k)) X.P' := by
        have := (g.integrable_y j k hk).indicator (g.measurableSet_E hstab hD hn (k + 1))
        rwa [Set.indicator_indicator, Set.inter_eq_left.2 (g.E_succ_subset k)] at this
      refine integrable_ite_of hB g.null_N₀ hf hh fun ω hω hN _ => ?_
      have hρ := gridRho_eq_end X hstab hD hn g.hF (fun i => ⟨(g.hρ i).2.1, (g.hρ i).2.2⟩) k hω (g.not_mem_N hN k)
      have := gridVal_end_eq_left X hn hk j hρ
      simp only [y, z, hj, ↓reduceIte]
      exact this.symm
  · have e : gridX X Kc j i = 0 := funext fun ω => by simp only [gridX, hj, ↓reduceIte, Pi.zero_apply]
    rw [e, Set.indicator_zero']
    exact integrable_zero _ _ _

include hstab hD hn in
lemma integrable_x' (j i : ℕ) (hi : i < gridK d) : Integrable ((g.E' i).indicator (gridX X Kc j i)) X.P' := by
  have := (g.integrable_x hstab hD hn j i hi.le).indicator (g.measurableSet_E' hstab hD hn i)
  rwa [Set.indicator_indicator, Set.inter_eq_left.2 Set.inter_subset_left] at this

include hstab hD hn in
lemma integrable_jump (j i : ℕ) (hi : i ≤ gridK d) :
    Integrable ((g.E i).indicator fun ω => |gridX X Kc j i ω - prevVal (gridX X Kc j) (g.y j) i ω|) X.P' :=
  integrable_jump_of (g.measurableSet_E hstab hD hn i) (fun k hk => hk ▸ g.E_succ_subset k)
    (g.integrable_x hstab hD hn j i hi) fun k hk => g.integrable_y j k (by omega)

end GridData

end QD.M8Square
