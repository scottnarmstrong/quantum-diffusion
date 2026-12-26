module

public import QD.Lib.GoodMeasurable.Branch
public import QD.Lib.GoodMeasurable.Clauses
public import QD.Lib.HomogStat
public import QD.Lib.PositiveUnique

/-!
# Library: `𝖦𝗈𝗈𝖽_J(H'; 𝔡; 𝖺, 𝖾)` is null measurable in the inputs

The event `QD.GoodAtLevel … c j E 𝒢 Z a e H'` of Definition 3.2, with the
conductances `c` and the cube input `H' = cubeInputOf c w Λ s_J` of the standardized Gaussian values `w` (§16.2, proof of
Proposition 16.1), is a
null measurable set of inputs `ω = (c, w)` for the law `inputLaw μ` of an admissible field. This is the measurability needed to
integrate conditional failure bounds over the field: Proposition 16.3 and Proposition 17.1.

Proof: on the (C3) inputs (`QD.Lib.HomogStat.C3Set`, of full measure) the positive branch and the upper solutions are unique
(`QD.Lib.PositiveUnique.positiveBranch_unique`, `QD.Lib.UpperUniqueHermitian.upperSolution_unique`), so the existential
quantifiers of Definition 3.2 over trace fields are evaluated at measurable selections (`QD.Lib.GoodMeasurable.Branch`), and
the
clauses are measurable conditions on them (`QD.Lib.GoodMeasurable.Clauses`).
-/

@[expose] public section

open MeasureTheory Set

namespace QD.Lib.GoodMeasurable

open QD.Lib.PairIncrement QD.Lib.CoordSymmetry

variable {α : Type*} [MeasurableSpace α] {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **Definition 3.2 on a measurable set of samples with unique trace fields is measurable**, for a measurable walk and
input. -/
theorem measurableSet_inter_good {S : α → Matrix Λ Λ ℝ} {H : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hS : Measurable S) (hH : Measurable H) {G : Set α} (hG : MeasurableSet G) (Cpr ν₀ Cemp q₀ γ₃ CG J E : ℝ)
    (𝒢 : Finpartition Λ) (Z : List ℂ) (a e : ℝ)
    (hpos : ∀ x ∈ G, ∀ g g', IsPositiveBranch (H x) (S x) (timeOf J) E g →
      IsPositiveBranch (H x) (S x) (timeOf J) E g' → g = g')
    (hup : ∀ z, ∀ x ∈ G, ∀ g g', IsUpperSolution (H x) (S x) (timeOf J) z g →
      IsUpperSolution (H x) (S x) (timeOf J) z g' → g = g') :
    MeasurableSet (G ∩ {x | Good (S x) Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 Z a e (H x)}) := by
  obtain ⟨pb, hpbm, hpb⟩ := exists_measurable_positiveBranch hS hH (timeOf J) E hG hpos
  have hU : ∀ z, ∃ b : α → Λ → ℂ, Measurable b ∧ ∀ x ∈ G, ∀ g, IsUpperSolution (H x) (S x) (timeOf J) z g → b x = g :=
    fun z => exists_measurable_upper hS hH (timeOf J) z hG (hup z)
  choose ub hubm hub using hU
  have hHM : MeasM H := measM_of_measurable hH
  have hM : MeasurableSet ({x | (H x).IsHermitian ∧ IsRangeOne (H x)} ∩
      {x | ∃ g, IsPositiveBranch (H x) (S x) (timeOf J) E g} ∩
      {x | RegularClauses (S x) Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 a e (H x) (pb x)} ∩
      {x | ∀ z ∈ Z, ∃ g, IsUpperSolution (H x) (S x) (timeOf J) z g} ∩
      {x | GoodClauses (S x) Cpr ν₀ Cemp q₀ CG J E 𝒢 Z (H x) (pb x) fun z => ub z x}) :=
    ((((measurableSet_hermitian_rangeOne hHM).inter (measurableSet_exists_positiveBranch hS hH _ _)).inter
      (measurableSet_regularClauses hS hHM hpbm _ _ _ _ _ _ _ _ 𝒢 a e)).inter
      (mset_forall_mem_list Z fun z => measurableSet_exists_upper hS hH _ z)).inter
      (measurableSet_goodClauses hS hHM hpbm (gZ := fun x z => ub z x) hubm _ _ _ _ _ _ _ 𝒢 Z)
  refine (hG.inter hM).congr ?_
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, ⟨⟨⟨⟨hHx, hR⟩, g, hg⟩, hrc⟩, hex⟩, hgc⟩
    have e : pb x = g := hpb x hx g hg
    refine ⟨hx, hHx, hR, g, hg, e ▸ hrc, fun z => ub z x, fun z hz => ?_, e ▸ hgc⟩
    obtain ⟨g', hg'⟩ := hex z hz
    change IsUpperSolution (H x) (S x) (timeOf J) z (ub z x)
    rwa [hub z x hx g' hg']
  · rintro ⟨hx, hHx, hR, g, hg, hrc, gZ, hgZ, hgc⟩
    have e : pb x = g := hpb x hx g hg
    refine ⟨hx, ⟨⟨⟨⟨hHx, hR⟩, g, hg⟩, e ▸ hrc⟩, fun z hz => ⟨gZ z, hgZ z hz⟩⟩, e ▸ ?_⟩
    exact goodClauses_congr (fun z hz => (hub z x hx _ (hgZ z hz)).symm) hgc

lemma measurable_walkMatrix_input : Measurable fun ω : Input M => walkMatrix ω.1 Λ :=
  Measurable.of_eval fun u => Measurable.of_eval fun v =>
    QD.Lib.UpperMeasurable.measurable_walkMatrix measurable_fst u v

lemma measurable_cubeInput (s : ℝ) : Measurable fun ω : Input M => cubeInputOf ω.1 ω.2 Λ s :=
  measurable_of_measM (QD.Lib.UpperMeasurable.measM_cubeInput measurable_fst measurable_snd s)

/-- **Definition 3.2 is null measurable in the inputs** `ω = (c, w)`, with the walk of `c` on `Λ` and the cube
input
`H' = cubeInputOf c w Λ s_J`, for the law of the inputs of an admissible field, at any `J` with `s_J ∈ [0, 1]`. -/
theorem nullMeasurableSet_good {μ : Measure Cond} {cstar : ℝ} {Rdep : ℕ} (hμ : IsAdmissibleLaw μ cstar Rdep)
    (hM : 0 < M) (Cpr ν₀ Cemp q₀ γ₃ CG J E : ℝ) (𝒢 : Finpartition Λ) (Z : List ℂ) (a e : ℝ) (hs0 : 0 ≤ timeOf J)
    (hs1 : timeOf J ≤ 1) :
    NullMeasurableSet {ω : Input M | Good (walkMatrix ω.1 Λ) Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 Z a e
      (cubeInputOf ω.1 ω.2 Λ (timeOf J))} (inputLaw μ) := by
  obtain ⟨-, hc0, -, -, -, -, hell⟩ := hμ
  set G := QD.Lib.HomogStat.C3Set (M := M) cstar
  have hc : ∀ ω ∈ G, ∀ x j, 0 ≤ ω.1 x j := fun ω hω x j => hc0.le.trans (hω.1 x j)
  have hT := measurableSet_inter_good (measurable_walkMatrix_input (Λ := Λ)) (measurable_cubeInput (timeOf J))
    (QD.Lib.HomogStat.measurableSet_C3Set cstar) Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 Z a e
    (fun ω hω g g' h h' => QD.Lib.PositiveUnique.positiveBranch_unique hM
      (QD.Lib.UpperMeasurable.isHermitian_cubeInput ω.1 ω.2 _) (hc ω hω) hω.2 hs0 h h')
    (fun z ω hω g g' h h' => QD.Lib.UpperUniqueHermitian.upperSolution_unique hM
      (QD.Lib.UpperMeasurable.isHermitian_cubeInput ω.1 ω.2 _) (hc ω hω) hω.2 hs0 hs1 h h')
  have hae : ∀ᵐ ω ∂(inputLaw μ : Measure (Input M)), ω ∈ G := QD.Lib.HomogStat.ae_fst hell
  refine hT.nullMeasurableSet.congr ?_
  filter_upwards [hae] with ω hω
  change (ω ∈ G ∧ _) = _
  simp only [hω, true_and]
  rfl

/-- **`𝖦𝗈𝗈𝖽_J(H'; 𝔡; 𝖺, 𝖾)` at level `j` is null measurable in the inputs** `ω = (c, w)`, `H' = cubeInputOf c w Λ s_J`
(the form `NeedGoodMeasurable` of Proposition 17.1 ). -/
theorem nullMeasurableSet_goodAtLevel : ∀ (μ : Measure Cond) (cstar : ℝ) (Rdep : ℕ), IsAdmissibleLaw μ cstar Rdep →
    ∀ (Cpr ν₀ Cemp q₀ B γ₃ CG : ℝ) (M : ℕ), 0 < M → 1 < B →
    ∀ (j n : ℕ) (Λ : Finset Site), IsCubeOfSide Λ n → 18 ≤ lengthJ M B j →
    ∀ (E : ℝ) (𝒢 : Finpartition Λ) (Z : List ℂ), (∀ z ∈ Z, 0 < z.im) → ∀ a e : ℝ,
      NullMeasurableSet {ω : Input M | GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG ω.1 j E 𝒢 Z a e
        (cubeInputOf ω.1 ω.2 Λ (timeOf (lengthJ M B j)))} (inputLaw μ) := by
  intro μ cstar Rdep hμ Cpr ν₀ Cemp q₀ B γ₃ CG M hM _ j n Λ _ hJ E 𝒢 Z _ a e
  have hJ1 : (1 : ℝ) ≤ lengthJ M B j := le_trans (by norm_num) hJ
  have hr0 : 0 ≤ lengthJ M B j ^ (-2 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hJ1) _
  have hr1 : lengthJ M B j ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hs0 : 0 ≤ timeOf (lengthJ M B j) := by
    unfold timeOf
    linarith
  have hs1 : timeOf (lengthJ M B j) ≤ 1 := by
    unfold timeOf
    linarith
  exact nullMeasurableSet_good hμ hM Cpr ν₀ Cemp q₀ γ₃ CG (lengthJ M B j) E 𝒢 Z a e hs0 hs1

end QD.Lib.GoodMeasurable
