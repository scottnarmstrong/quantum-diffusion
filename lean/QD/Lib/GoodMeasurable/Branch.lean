module

public import QD.Lib.UpperMeasurable
public import QD.Lib.DistOppLimit

/-!
# Library: measurable trace fields over a random walk and a random input

The positive branch at a real energy and the upper solution at an upper parameter, for a walk `S` and an input `H` that both
depend measurably on a sample, are cut out by closed conditions inside open sets of the space of data `(S, H, g)`
(`BranchData`). Hence the samples with a branch whose trace field lies in an open set form a measurable set
(`measurableSet_exists_mem`), and where the trace field is unique it is a measurable function of the sample
(`exists_measurable_sel`). Unlike `QD.Lib.BranchMeasurable` and `QD.Lib.PositiveUnique`, the walk varies with the sample:
in Lemma 16.7 and Proposition 17.1 it is the walk of the random conductances (proof of Proposition 16.3,
proof of Proposition 17.1).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Matrix

namespace QD.Lib.GoodMeasurable

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The data `(S, H, g)`: a walk, an input and a trace field, as functions. -/
abbrev BranchData (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) : Type :=
  (Λ → Λ → ℝ) × ((Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ))

/-- The data of a walk, an input and a trace field. -/
def toData (S : Matrix Λ Λ ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : BranchData Λ M :=
  (Matrix.of.symm S, (Matrix.of.symm H, g))

/-- The matrix `H - z - τ diag(S g)` of the data. -/
def dataArg (s : ℝ) (z : ℂ) (p : BranchData Λ M) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  shiftedArg (Matrix.of p.2.1) (Matrix.of p.1) s z p.2.2

lemma continuous_dataArg (s : ℝ) (z : ℂ) : Continuous (dataArg (Λ := Λ) (M := M) s z) := by
  have hS : Continuous fun p : BranchData Λ M => (cplx (Matrix.of p.1) : Matrix Λ Λ ℂ) :=
    (show Continuous fun p : BranchData Λ M => (Matrix.of p.1 : Matrix Λ Λ ℝ) from continuous_fst).matrix_map
      Complex.continuous_ofReal
  have hD : Continuous fun p : BranchData Λ M =>
      (orbDiag (cplx (Matrix.of p.1) *ᵥ p.2.2) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
    unfold orbDiag
    refine Continuous.matrix_diagonal (continuous_pi fun q => ?_)
    exact (continuous_apply q.1).comp (hS.matrix_mulVec (continuous_snd.comp continuous_snd))
  have hH : Continuous fun p : BranchData Λ M => (Matrix.of p.2.1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
    continuous_fst.comp continuous_snd
  have hD' : Continuous fun p : BranchData Λ M => ((1 - s : ℝ) : ℂ) •
      (orbDiag (cplx (Matrix.of p.1) *ᵥ p.2.2) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
    (continuous_const_smul _).comp hD
  unfold dataArg shiftedArg
  exact (hH.sub continuous_const).sub hD'

lemma isOpen_isUnit_dataArg (s : ℝ) (z : ℂ) : IsOpen {p : BranchData Λ M | IsUnit (dataArg s z p)} :=
  QD.Lib.BranchMeasurable.isOpen_isUnit_matrix.preimage (continuous_dataArg s z)

lemma continuousOn_inv_dataArg (s : ℝ) (z : ℂ) :
    ContinuousOn (fun p : BranchData Λ M => (dataArg s z p)⁻¹) {p | IsUnit (dataArg s z p)} := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  exact (QD.Lib.DistOppLimit.tendsto_inv_of_isUnit ((continuous_dataArg s z).tendsto p) hp :)

/-- The equation of the trace field passes to limits at which `H - z - τ diag(S g)` is invertible. -/
lemma siteTrace_eq_of_tendsto {s : ℝ} {z : ℂ} {x : ℕ → BranchData Λ M} {p : BranchData Λ M}
    (hxp : Tendsto x atTop (𝓝 p)) (hu : IsUnit (dataArg s z p))
    (h : ∀ k y, (x k).2.2 y = siteTrace (dataArg s z (x k))⁻¹ y) (y : Λ) :
    p.2.2 y = siteTrace (dataArg s z p)⁻¹ y := by
  have htr : Continuous fun G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => siteTrace G y := by
    unfold siteTrace
    exact continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_id.matrix_elem _ _)
  have h1 : Tendsto (fun k => siteTrace (dataArg s z (x k))⁻¹ y) atTop (𝓝 (siteTrace (dataArg s z p)⁻¹ y)) :=
    (htr.tendsto _).comp (QD.Lib.DistOppLimit.tendsto_inv_of_isUnit (((continuous_dataArg s z).tendsto p).comp hxp) hu)
  have h2 : Tendsto (fun k => (x k).2.2 y) atTop (𝓝 (p.2.2 y)) :=
    (((continuous_apply y).comp (continuous_snd.comp continuous_snd)).tendsto p).comp hxp
  exact tendsto_nhds_unique h2 (h1.congr fun k => (h k y).symm)

variable {α : Type*} [MeasurableSpace α]

/-- **Existence with a trace field in an open set is measurable** for data cut out by a closed condition inside an open set. -/
lemma measurableSet_exists_mem {A V : Set (BranchData Λ M)} (hV : IsOpen V) (hAV : A ⊆ V)
    (hA : ∀ (x : ℕ → BranchData Λ M) (p : BranchData Λ M), (∀ k, x k ∈ A) → Tendsto x atTop (𝓝 p) → p ∈ V → p ∈ A)
    {S : α → Matrix Λ Λ ℝ} {H : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hS : Measurable S) (hH : Measurable H)
    {O : Set (Λ → ℂ)} (hO : IsOpen O) :
    MeasurableSet {a | ∃ g ∈ O, toData (S a) (H a) g ∈ A} := by
  let π : BranchData Λ M → (Λ → Λ → ℝ) × (Λ × Fin M → Λ × Fin M → ℂ) := fun p => (p.1, p.2.1)
  have hπ : Continuous π := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hO' : IsOpen {p : BranchData Λ M | p.2.2 ∈ O} := hO.preimage (continuous_snd.comp continuous_snd)
  have hB : MeasurableSet (π '' (A ∩ {p | p.2.2 ∈ O})) := by
    refine QD.Lib.BranchMeasurable.measurableSet_image_of_seqClosed (hV.inter hO')
      (fun p hp => ⟨hAV hp.1, hp.2⟩) ?_ hπ
    intro x p hx hxp hpV
    exact ⟨hA x p (fun k => (hx k).1) hxp hpV.1, hpV.2⟩
  have hφ : Measurable fun a => ((Matrix.of.symm (S a) : Λ → Λ → ℝ),
      (Matrix.of.symm (H a) : Λ × Fin M → Λ × Fin M → ℂ)) := hS.prodMk hH
  refine (hφ hB).congr ?_
  ext a
  simp only [mem_preimage, mem_image, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨p, ⟨hpA, hpO⟩, hpe⟩
    refine ⟨p.2.2, hpO, ?_⟩
    have h1 : p.1 = Matrix.of.symm (S a) := congrArg Prod.fst hpe
    have h2 : p.2.1 = Matrix.of.symm (H a) := congrArg Prod.snd hpe
    have e : p = toData (S a) (H a) p.2.2 := Prod.ext h1 (Prod.ext h2 rfl)
    rwa [e] at hpA
  · rintro ⟨g, hgO, hg⟩
    exact ⟨toData (S a) (H a) g, ⟨hg, hgO⟩, rfl⟩

/-- **A measurable selection of the trace field** on a measurable set of samples where it is unique: it is the trace field
there whenever one exists. -/
lemma exists_measurable_sel {A V : Set (BranchData Λ M)} (hV : IsOpen V) (hAV : A ⊆ V)
    (hA : ∀ (x : ℕ → BranchData Λ M) (p : BranchData Λ M), (∀ k, x k ∈ A) → Tendsto x atTop (𝓝 p) → p ∈ V → p ∈ A)
    {S : α → Matrix Λ Λ ℝ} {H : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hS : Measurable S) (hH : Measurable H)
    {G : Set α} (hG : MeasurableSet G)
    (huniq : ∀ a ∈ G, ∀ g g', toData (S a) (H a) g ∈ A → toData (S a) (H a) g' ∈ A → g = g') :
    ∃ b : α → Λ → ℂ, Measurable b ∧ ∀ a ∈ G, ∀ g, toData (S a) (H a) g ∈ A → b a = g := by
  classical
  let b : α → Λ → ℂ := fun a => if h : a ∈ G ∧ ∃ g, toData (S a) (H a) g ∈ A then h.2.choose else 0
  have hb : ∀ a ∈ G, ∀ g, toData (S a) (H a) g ∈ A → b a = g := by
    intro a ha g hg
    simp only [b]
    split_ifs with h
    · exact huniq a ha _ _ h.2.choose_spec hg
    · exact absurd ⟨ha, g, hg⟩ h
  refine ⟨b, measurable_of_isOpen fun O hO => ?_, hb⟩
  have e : b ⁻¹' O = (G ∩ {a | ∃ g ∈ O, toData (S a) (H a) g ∈ A}) ∪
      ((G ∩ {a | ∃ g ∈ (univ : Set (Λ → ℂ)), toData (S a) (H a) g ∈ A})ᶜ ∩ {_a | (0 : Λ → ℂ) ∈ O}) := by
    ext a
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_univ, true_and]
    by_cases h : a ∈ G ∧ ∃ g, toData (S a) (H a) g ∈ A
    · obtain ⟨ha, g, hg⟩ := h
      rw [hb a ha g hg]
      constructor
      · exact fun hO => Or.inl ⟨ha, g, hO, hg⟩
      · rintro (⟨-, g', hg'O, hg'⟩ | ⟨hn, -⟩)
        · rwa [huniq a ha g g' hg hg']
        · exact absurd ⟨ha, g, hg⟩ hn
    · have e0 : b a = 0 := by
        simp only [b]
        split_ifs
        rfl
      rw [e0]
      constructor
      · exact fun hO => Or.inr ⟨h, hO⟩
      · rintro (⟨ha, g, -, hg⟩ | ⟨-, hO⟩)
        · exact absurd ⟨ha, g, hg⟩ h
        · exact hO
  rw [e]
  exact (hG.inter (measurableSet_exists_mem hV hAV hA hS hH hO)).union
    ((hG.inter (measurableSet_exists_mem hV hAV hA hS hH isOpen_univ)).compl.inter (MeasurableSet.const _))

/-! ### The positive branch and the upper solution -/

/-- The data on the positive branch at the real energy `E` at time `s`. -/
def posSet (s E : ℝ) : Set (BranchData Λ M) :=
  {p | IsPositiveBranch (Matrix.of p.2.1) (Matrix.of p.1) s E p.2.2}

/-- The open conditions of the positive branch. -/
def posOpen (s E : ℝ) : Set (BranchData Λ M) :=
  {p | IsUnit (dataArg s (E : ℂ) p) ∧ (∀ x, 0 < (Matrix.of p.1 *ᵥ fun y => (p.2.2 y).im) x) ∧
    IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (dataArg s (E : ℂ) p)⁻¹ (dataArg s (E : ℂ) p)⁻¹ * cplx (Matrix.of p.1)))}

lemma isOpen_posOpen (s E : ℝ) : IsOpen (posOpen (Λ := Λ) (M := M) s E) := by
  have hmat : ContinuousOn (fun p : BranchData Λ M =>
      (1 - ((1 - s : ℝ) : ℂ) • (twoRes (dataArg s (E : ℂ) p)⁻¹ (dataArg s (E : ℂ) p)⁻¹ *
        cplx (Matrix.of p.1)))) {p | IsUnit (dataArg s (E : ℂ) p)} := by
    have hS : Continuous fun p : BranchData Λ M => (cplx (Matrix.of p.1) : Matrix Λ Λ ℂ) :=
      (show Continuous fun p : BranchData Λ M => (Matrix.of p.1 : Matrix Λ Λ ℝ) from continuous_fst).matrix_map
        Complex.continuous_ofReal
    refine continuousOn_const.sub ((continuous_const_smul (((1 - s : ℝ) : ℂ))).comp_continuousOn ?_)
    exact ((QD.Lib.BranchRegularity.continuous_twoRes.comp_continuousOn (continuousOn_inv_dataArg s _)).mul
      hS.continuousOn)
  have hpos : IsOpen {p : BranchData Λ M | ∀ x, 0 < (Matrix.of p.1 *ᵥ fun y => (p.2.2 y).im) x} := by
    simp only [ofPred_forall]
    refine isOpen_iInter_of_finite fun x => isOpen_lt continuous_const ?_
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finsetSum _ fun y _ => ?_
    fun_prop
  have e : posOpen (Λ := Λ) (M := M) s E = ({p | IsUnit (dataArg s (E : ℂ) p)} ∩ (fun p : BranchData Λ M =>
      (1 - ((1 - s : ℝ) : ℂ) • (twoRes (dataArg s (E : ℂ) p)⁻¹ (dataArg s (E : ℂ) p)⁻¹ *
        cplx (Matrix.of p.1)))) ⁻¹' {A | IsUnit A}) ∩
      {p | ∀ x, 0 < (Matrix.of p.1 *ᵥ fun y => (p.2.2 y).im) x} := by
    ext p
    simp only [posOpen, mem_ofPred_eq, mem_inter_iff, mem_preimage]
    tauto
  rw [e]
  exact (hmat.isOpen_inter_preimage (isOpen_isUnit_dataArg s _)
    QD.Lib.BranchMeasurable.isOpen_isUnit_matrix).inter hpos

lemma posSet_subset (s E : ℝ) : posSet (Λ := Λ) (M := M) s E ⊆ posOpen s E :=
  fun _ hp => ⟨hp.2.1.1, hp.2.2.1, hp.2.2.2⟩

lemma posSet_closed (s E : ℝ) (x : ℕ → BranchData Λ M) (p : BranchData Λ M) (hx : ∀ k, x k ∈ posSet s E)
    (hxp : Tendsto x atTop (𝓝 p)) (hpV : p ∈ posOpen s E) : p ∈ posSet s E :=
  ⟨(hx 0).1, ⟨hpV.1, siteTrace_eq_of_tendsto hxp hpV.1 fun k => (hx k).2.1.2⟩, hpV.2.1, hpV.2.2⟩

/-- The data of upper solutions at `z` at time `s`. -/
def upperSet (s : ℝ) (z : ℂ) : Set (BranchData Λ M) :=
  {p | IsUpperSolution (Matrix.of p.2.1) (Matrix.of p.1) s z p.2.2}

lemma upperSet_subset (s : ℝ) (z : ℂ) : upperSet (Λ := Λ) (M := M) s z ⊆ {p | IsUnit (dataArg s z p)} :=
  fun _ hp => hp.2.1.1

lemma upperSet_closed (s : ℝ) (z : ℂ) (x : ℕ → BranchData Λ M) (p : BranchData Λ M) (hx : ∀ k, x k ∈ upperSet s z)
    (hxp : Tendsto x atTop (𝓝 p)) (hpV : p ∈ {p : BranchData Λ M | IsUnit (dataArg s z p)}) : p ∈ upperSet s z := by
  refine ⟨(hx 0).1, ⟨hpV, siteTrace_eq_of_tendsto hxp hpV fun k => (hx k).2.1.2⟩, fun y => ?_⟩
  have hc : Continuous fun q : BranchData Λ M => (q.2.2 y).im :=
    Complex.continuous_im.comp ((continuous_apply y).comp (continuous_snd.comp continuous_snd))
  exact ge_of_tendsto' ((hc.tendsto p).comp hxp) fun k => (hx k).2.2 y

/-- **The samples with a positive branch form a measurable set.** -/
lemma measurableSet_exists_positiveBranch {S : α → Matrix Λ Λ ℝ} {H : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hS : Measurable S) (hH : Measurable H) (s E : ℝ) :
    MeasurableSet {a | ∃ g, IsPositiveBranch (H a) (S a) s E g} := by
  have h := measurableSet_exists_mem (isOpen_posOpen s E) (posSet_subset s E) (posSet_closed s E) hS hH isOpen_univ
  simp only [mem_univ, true_and] at h
  exact h

/-- **The samples with an upper solution form a measurable set.** -/
lemma measurableSet_exists_upper {S : α → Matrix Λ Λ ℝ} {H : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hS : Measurable S) (hH : Measurable H) (s : ℝ) (z : ℂ) :
    MeasurableSet {a | ∃ g, IsUpperSolution (H a) (S a) s z g} := by
  have h := measurableSet_exists_mem (isOpen_isUnit_dataArg s z) (upperSet_subset s z) (upperSet_closed s z) hS hH
    isOpen_univ
  simp only [mem_univ, true_and] at h
  exact h

/-- **A measurable positive branch** on a measurable set of samples where it is unique. -/
lemma exists_measurable_positiveBranch {S : α → Matrix Λ Λ ℝ} {H : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hS : Measurable S) (hH : Measurable H) (s E : ℝ) {G : Set α} (hG : MeasurableSet G)
    (huniq : ∀ a ∈ G, ∀ g g', IsPositiveBranch (H a) (S a) s E g → IsPositiveBranch (H a) (S a) s E g' → g = g') :
    ∃ b : α → Λ → ℂ, Measurable b ∧ ∀ a ∈ G, ∀ g, IsPositiveBranch (H a) (S a) s E g → b a = g :=
  exists_measurable_sel (isOpen_posOpen s E) (posSet_subset s E) (posSet_closed s E) hS hH hG huniq

/-- **A measurable upper solution** on a measurable set of samples where it is unique. -/
lemma exists_measurable_upper {S : α → Matrix Λ Λ ℝ} {H : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hS : Measurable S) (hH : Measurable H) (s : ℝ) (z : ℂ) {G : Set α} (hG : MeasurableSet G)
    (huniq : ∀ a ∈ G, ∀ g g', IsUpperSolution (H a) (S a) s z g → IsUpperSolution (H a) (S a) s z g' → g = g') :
    ∃ b : α → Λ → ℂ, Measurable b ∧ ∀ a ∈ G, ∀ g, IsUpperSolution (H a) (S a) s z g → b a = g :=
  exists_measurable_sel (isOpen_isUnit_dataArg s z) (upperSet_subset s z) (upperSet_closed s z) hS hH hG huniq

end QD.Lib.GoodMeasurable
