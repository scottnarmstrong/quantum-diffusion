module

public import QD.Proofs.M9Imaginary.LowRank
public import QD.Proofs.M9Imaginary.Minor
public import QD.Proofs.M9Imaginary.Noise

/-!
# Lemma 14.7, Step 1: all minors on the sites of the correction

The sites of the correction are known at `s_{J_-}`; the increments after `s_{J_-}` are fresh.
A union over all minors of order `a` of the time-one resolvent on the orbitals of these sites (`minor_event`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder ENNReal NNReal
open QD.Lib.M6Path (input coords)

namespace QD.M9Imaginary

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The sites carrying a nonzero entry of `V`, in a row or in a column: the paper's `𝒜`. -/
noncomputable def sitesOf (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Finset Λ :=
  haveI := Classical.decEq ℂ
  Finset.univ.filter fun x => ∃ o y o', V (x, o) (y, o') ≠ 0 ∨ V (y, o') (x, o) ≠ 0

lemma mem_sitesOf {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {x : Λ} :
    x ∈ sitesOf V ↔ ∃ o y o', V (x, o) (y, o') ≠ 0 ∨ V (y, o') (x, o) ≠ 0 := by
  simp [sitesOf]

/-- `V` is supported on its sites. -/
lemma ind_sitesOf (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ind (orbOf M (sitesOf V)) * V * ind (orbOf M (sitesOf V)) = V := by
  ext p q
  rw [ind_compress_apply]
  split_ifs with h
  · rfl
  by_contra hne
  exact h ⟨mem_orbOf.2 (mem_sitesOf.2 ⟨p.2, q.1, q.2, Or.inl (Ne.symm hne)⟩),
    mem_orbOf.2 (mem_sitesOf.2 ⟨q.2, p.1, p.2, Or.inr (Ne.symm hne)⟩)⟩

/-- The number of sites of `V` is at most that of a set carrying its entries. -/
lemma card_sitesOf_le {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {A : Finset (Fin 3 → ℤ)}
    (h : ∀ x y : Λ × Fin M, V x y ≠ 0 → x.1.1 ∈ A ∧ y.1.1 ∈ A) : (sitesOf V).card ≤ A.card := by
  refine Finset.card_le_card_of_injOn (fun x => x.1) (fun x hx => ?_) Subtype.val_injective.injOn
  obtain ⟨o, y, o', h1 | h1⟩ := mem_sitesOf.1 hx
  · exact (h _ _ h1).1
  · exact (h _ _ h1).2

lemma measurableSet_sitesOf {α : Type*} [MeasurableSpace α] {V : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hV : ∀ p q, Measurable fun u => V u p q) (𝒜 : Finset Λ) : MeasurableSet {u | sitesOf (V u) = 𝒜} := by
  have h0 : ∀ p q, MeasurableSet {u | V u p q ≠ 0} := fun p q => (hV p q (measurableSet_singleton 0)).compl
  have h1 : ∀ x, MeasurableSet {u | x ∈ sitesOf (V u)} := by
    intro x
    simp only [mem_sitesOf, Set.ofPred_exists, Set.ofPred_or]
    exact MeasurableSet.iUnion fun o => MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun o' =>
      (h0 _ _).union (h0 _ _)
  have e : {u | sitesOf (V u) = 𝒜} = ⋂ x, {u | x ∈ sitesOf (V u) ↔ x ∈ 𝒜} := by
    ext u
    rw [Set.mem_iInter]
    exact Finset.ext_iff
  rw [e]
  refine MeasurableSet.iInter fun x => ?_
  by_cases hx : x ∈ 𝒜
  · simp only [hx, iff_true]
    exact h1 x
  · simp only [hx, iff_false]
    exact (h1 x).compl

/-- **The union over all minors** (proof of Lemma 14.7). `V` is the correction as a function of the coordinates
at `sJ`. -/
lemma minor_event (hE : QD.ExteriorPowerFormula.Stmt) (hF : QD.M5FreshClaim.Stmt) {C : ℝ} (hC : 0 ≤ C)
    (hmom : ∀ (σg : ℝ) (k : ℕ) (m s : Fin k → ℝ), 0 < σg → (∀ i, σg ≤ s i) →
      ∀ Ψ : Matrix (Fin k) (Fin k) ℂ, (-matImPart Ψ).PosSemidef →
        (∀ᵐ x ∂(Measure.pi fun i => gaussianReal (m i) (Real.toNNReal (s i ^ 2))),
          IsUnit (Matrix.diagonal (fun i => ((x i : ℝ) : ℂ)) + Ψ)) ∧
        ∫⁻ x, ENNReal.ofReal (varsigma (Matrix.diagonal (fun i => ((x i : ℝ) : ℂ)) + Ψ)⁻¹ ^ (1 / 2 : ℝ))
          ∂(Measure.pi fun i => gaussianReal (m i) (Real.toNNReal (s i ^ 2))) ≤
        ENNReal.ofReal ((1 + C * σg ^ (-(1 / 2 : ℝ))) ^ k))
    (S : Matrix Λ Λ ℝ) {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) {sJ : ℝ≥0} (hsJ : sJ ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) (hσS : ∀ x, σ ≤ √(S x x / M) * √((1 - sJ : ℝ≥0) : ℝ))
    {V : (CubeDirection Λ M → ℝ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hV : ∀ p q, Measurable fun u => V u p q)
    {z : ℂ} (hz : 0 < z.im) {a : ℕ} {t Nb : ℝ} (ht : 0 < t) (hNb : 0 ≤ Nb) :
    P {ω | ((orbOf M (sitesOf (V (coords W sJ ω)))).card : ℝ) ≤ Nb ∧
        ∃ f g : Fin a ↪ orbOf M (sitesOf (V (coords W sJ ω))),
          t ≤ ‖((matResolvent (input S (coords W 1 ω)) z).submatrix (fun i => (f i).1) (fun i => (g i).1)).det‖} ≤
      ENNReal.ofReal (Nb ^ (2 * a) * ((1 + C * σ ^ (-(1 / 2 : ℝ))) ^ (2 * a) / √t)) := by
  classical
  have : IsProbabilityMeasure P := hW.1
  obtain ⟨hu, hd, hlaw⟩ := noise_law (Λ := Λ) hW hsJ
  set b : ℝ := (1 + C * σ ^ (-(1 / 2 : ℝ))) ^ (2 * a) / √t with hb
  have hb0 : 0 ≤ b := div_nonneg (pow_nonneg (add_nonneg zero_le_one (mul_nonneg hC (Real.rpow_nonneg hσ.le _))) _)
    (Real.sqrt_nonneg _)
  set ud : Ω → (CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ) :=
    fun ω => (coords W sJ ω, fun ι => W ι.toLattice 1 ω - W ι.toLattice sJ ω) with hud
  have hudm : Measurable ud := hu.prodMk hd
  set D : Finset Λ → Set ((CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ)) := fun 𝒜 =>
    ⋃ f : Fin a ↪ orbOf M 𝒜, ⋃ g : Fin a ↪ orbOf M 𝒜,
      {p | t ≤ ‖((matResolvent (input S (p.1 + p.2)) z).submatrix (fun i => (f i).1) (fun i => (g i).1)).det‖} with hD
  set B : Set ((CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ)) :=
    {p | ((orbOf M (sitesOf (V p.1))).card : ℝ) ≤ Nb ∧ p ∈ D (sitesOf (V p.1))} with hB
  have hDm : ∀ 𝒜, MeasurableSet (D 𝒜) := by
    intro 𝒜
    refine MeasurableSet.iUnion fun f => MeasurableSet.iUnion fun g => ?_
    have h1 : Measurable fun p : (CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ) =>
        input S (p.1 + p.2) - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
      refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
      have hc := (QD.Lib.M6Path.continuous_input (M := M) S).comp (continuous_fst.add continuous_snd
        : Continuous fun p : (CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ) => p.1 + p.2)
      exact ((hc.matrix_elem i j).sub continuous_const).measurable
    have h2 := QD.Lib.ItoTools.measurable_matinv h1
    have h3 := QD.Lib.ItoTools.measurable_matdet (A := fun p : (CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ) =>
      (matResolvent (input S (p.1 + p.2)) z).submatrix (fun i => (f i).1) (fun i => (g i).1)) fun i j =>
      (measurable_pi_apply (g j).1).comp ((measurable_pi_apply (f i).1).comp h2)
    exact measurableSet_le measurable_const h3.norm
  have hBm : MeasurableSet B := by
    have e : B = ⋃ 𝒜 : Finset Λ, ({p | sitesOf (V p.1) = 𝒜} ∩
        ({p | ((orbOf M 𝒜).card : ℝ) ≤ Nb} ∩ D 𝒜)) := by
      ext p
      simp only [hB, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_eq_left']
    rw [e]
    refine MeasurableSet.iUnion fun 𝒜 => ?_
    exact ((measurableSet_sitesOf hV 𝒜).preimage measurable_fst).inter
      ((MeasurableSet.const _).inter (hDm 𝒜))
  have hsec : ∀ u : CubeDirection Λ M → ℝ,
      Measure.pi (fun _ : CubeDirection Λ M => gaussianReal 0 (1 - sJ)) (Prod.mk u ⁻¹' B) ≤
        ENNReal.ofReal (Nb ^ (2 * a) * b) := by
    intro u
    by_cases hc : ((orbOf M (sitesOf (V u))).card : ℝ) ≤ Nb
    swap
    · have e : Prod.mk u ⁻¹' B = ∅ := Set.eq_empty_of_forall_notMem fun d h => hc h.1
      rw [e, measure_empty]
      exact zero_le
    set 𝒜 := sitesOf (V u)
    have e : Prod.mk u ⁻¹' B ⊆ ⋃ fg : (Fin a ↪ orbOf M 𝒜) × (Fin a ↪ orbOf M 𝒜),
        {d | t ≤ ‖((matResolvent (input S (u + d)) z).submatrix (fun i => (fg.1 i).1) (fun i => (fg.2 i).1)).det‖} := by
      intro d h
      obtain ⟨f, h1⟩ := Set.mem_iUnion.1 h.2
      obtain ⟨g, h2⟩ := Set.mem_iUnion.1 h1
      exact Set.mem_iUnion.2 ⟨(f, g), h2⟩
    have h1 : ∀ fg : (Fin a ↪ orbOf M 𝒜) × (Fin a ↪ orbOf M 𝒜),
        Measure.pi (fun _ : CubeDirection Λ M => gaussianReal 0 (1 - sJ))
          {d | t ≤ ‖((matResolvent (input S (u + d)) z).submatrix (fun i => (fg.1 i).1) (fun i => (fg.2 i).1)).det‖} ≤
          ENNReal.ofReal b := fun fg =>
      minor_tail hE hF hC hmom S hσ hσS u hz (fg.1.trans (Function.Embedding.subtype _))
        (fg.2.trans (Function.Embedding.subtype _)) ht
    refine (measure_mono e).trans ((measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun fg _ => h1 fg).trans ?_))
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hb0)
    have h2 : (Fintype.card (Fin a ↪ orbOf M 𝒜) : ℝ) ≤ Nb ^ a := by
      have h3 : Fintype.card (Fin a ↪ orbOf M 𝒜) ≤ (orbOf M 𝒜).card ^ a := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
        exact Nat.descFactorial_le_pow _ _
      exact (Nat.cast_le.2 h3).trans ((Nat.cast_pow _ _).trans_le (pow_le_pow_left₀ (Nat.cast_nonneg _) hc a))
    rw [Nat.cast_mul, two_mul, pow_add]
    exact mul_le_mul h2 h2 (Nat.cast_nonneg _) (pow_nonneg hNb _)
  have hsub : {ω | ((orbOf M (sitesOf (V (coords W sJ ω)))).card : ℝ) ≤ Nb ∧
      ∃ f g : Fin a ↪ orbOf M (sitesOf (V (coords W sJ ω))),
        t ≤ ‖((matResolvent (input S (coords W 1 ω)) z).submatrix (fun i => (f i).1) (fun i => (g i).1)).det‖} ⊆
      ud ⁻¹' B := by
    rintro ω ⟨h1, f, g, h2⟩
    have e : coords W sJ ω + (fun ι : CubeDirection Λ M => W ι.toLattice 1 ω - W ι.toLattice sJ ω) = coords W 1 ω :=
      funext fun ι => add_sub_cancel _ _
    refine ⟨h1, Set.mem_iUnion.2 ⟨f, Set.mem_iUnion.2 ⟨g, ?_⟩⟩⟩
    change t ≤ ‖((matResolvent (input S (coords W sJ ω + _)) z).submatrix _ _).det‖
    rw [e]
    exact h2
  refine (measure_mono hsub).trans ?_
  have : IsProbabilityMeasure (P.map fun ω (ι : CubeDirection Λ M) => W ι.toLattice sJ ω) :=
    (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).2 inferInstance
  rw [← Measure.map_apply hudm hBm]
  change (P.map fun ω => (fun ι : CubeDirection Λ M => W ι.toLattice sJ ω,
    fun ι : CubeDirection Λ M => W ι.toLattice 1 ω - W ι.toLattice sJ ω)) B ≤ _
  rw [hlaw, Measure.prod_apply hBm]
  exact (lintegral_mono hsec).trans_eq (by rw [lintegral_const, measure_univ, mul_one])

end QD.M9Imaginary
