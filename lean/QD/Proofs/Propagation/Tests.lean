module

public import QD.Proofs.Propagation.Margin
public import QD.Lib.BranchRegularity.ClosedTests
public import QD.Lib.BranchRegularity.Thresholds

/-!
# Proposition 11.1, Step 3: the tests with a factor below one persist just after a time

proof of Proposition 11.1 ("It gives the factor `3/4` ... Consequently every inequality that could cause an exit is
strict") ("Within each interval the maxima in the tests are continuous, including the maxima over the unit
spheres"). If the tests for the continuation hold at a time `t` with right sides multiplied by `θ < 1`, and `U(ψ) > 0` on the unit
sphere (true under the basic bounds), then they hold with `θ = 1` at every time just after `t`, for a resolvent right-continuous
at `t`. The tests are finitely many strict inequalities between functions continuous in the resolvent, the length `h` and the
unit vector: finitely many sites, tested multi-indices (fixed `|k|`), orientations and boxes (subsets of `Λ`, of the doubling
interval at `t`, which does not change just after `t`); the unit sphere is compact.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix ComplexOrder

namespace QD.Propagation

open QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The unit sphere of `ℂ^M` is compact. -/
lemma isCompact_unitVec : IsCompact {ψ : Fin M → ℂ | M3.IsUnitVec ψ} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hc : Continuous fun ψ : Fin M → ℂ => M3.euclidNormSq ψ := by
      unfold M3.euclidNormSq
      exact continuous_finsetSum _ fun i _ => (continuous_norm.comp (continuous_apply i)).pow 2
    exact isClosed_eq hc continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin M → ℂ)) (r := 1)).subset fun ψ hψ => ?_
    have hψ' : ∑ j, ‖ψ j‖ ^ 2 = 1 := hψ
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : ‖ψ i‖ ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun j => ‖ψ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      linarith
    nlinarith [norm_nonneg (ψ i)]

/-- Under the basic bounds `U(ψ) ≥ R⁻¹` on the unit sphere. -/
lemma inv_le_testU {n : ℕ} {L R h : ℝ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hb : M4.BasicBounds n L R h G₀ G)
    (x₀ : Λ) {ψ : Fin M → ℂ} (hψ : M3.IsUnitVec ψ) : R⁻¹ ≤ M4.testU G₀ x₀ ψ := by
  have h1 := ((hb.2.2 x₀).1).dotProduct_mulVec_nonneg ψ
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul] at h1
  have h2 : star ψ ⬝ᵥ ψ = ((M3.euclidNormSq ψ : ℝ) : ℂ) := by
    simp only [M3.euclidNormSq, dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  rw [h2, show M3.euclidNormSq ψ = 1 from hψ] at h1
  have h3 := (Complex.nonneg_iff.1 h1).1
  simp only [Complex.sub_re, Complex.ofReal_one, smul_eq_mul, mul_one, Complex.ofReal_re] at h3
  unfold M4.testU
  linarith

/-- Under the basic bounds with `R > 0`, `U(ψ) > 0` on the unit sphere. -/
lemma testU_pos_of_basicBounds {n : ℕ} {L R h : ℝ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hR : 0 < R)
    (hb : M4.BasicBounds n L R h G₀ G) (x₀ : Λ) {ψ : Fin M → ℂ} (hψ : M3.IsUnitVec ψ) : 0 < M4.testU G₀ x₀ ψ :=
  (inv_pos.2 hR).trans_le (inv_le_testU hb x₀ hψ)

/-- The column weight is jointly continuous in the resolvent and the vector. -/
lemma continuous_columnWeight₂ (x₀ x : Λ) :
    Continuous fun p : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × (Fin M → ℂ) => M3.columnWeight p.1 x₀ p.2 x := by
  unfold M3.columnWeight M3.euclidNormSq
  refine continuous_finsetSum _ fun i _ => ?_
  refine (continuous_norm.comp ?_).pow 2
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => ((continuous_apply j).comp ((continuous_apply i).comp
    ((continuous_block (M := M) x x₀).comp continuous_fst))).mul ((continuous_apply j).comp continuous_snd)

/-- `U(ψ)` is continuous in the vector. -/
lemma continuous_testU_vec (G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) :
    Continuous fun ψ : Fin M → ℂ => M4.testU G₀ x₀ ψ := by
  unfold M4.testU
  exact Complex.continuous_re.comp (continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id))

/-! ### The tested pairs as a finite family -/

/-- The families of the continuation: `(C, a, q)` for the base family and each further family. -/
noncomputable def famList (Cd : ℝ) (qstar : ℕ) (further : List (ℕ × ℝ)) : List (ℝ × ℝ × ℕ) :=
  (Cd, M3.baseLengthExp, qstar) :: further.map fun F => (F.2, M3.furtherLengthExp, F.1)

/-- The multi-indices of order `q`, a finite set. -/
def multiIdx (q : ℕ) : Finset (Fin 3 → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (q + 1)).filter fun k => multiIndexAbs k = q

lemma mem_multiIdx {q : ℕ} {k : Fin 3 → ℕ} : k ∈ multiIdx q ↔ multiIndexAbs k = q := by
  simp only [multiIdx, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have : k i ≤ multiIndexAbs k := by
    unfold multiIndexAbs
    exact Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

lemma mem_continuationTested_iff {J h hJ : ℝ} {qstar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)}
    {p : (ℕ → ℝ) × (Fin 3 → ℕ)} : p ∈ M4.continuationTested J h hJ qstar Cd further ↔
      ∃ φ ∈ famList Cd qstar further,
        p.1 = M3.familyDenominators (M3.familyLength φ.1 φ.2.1 J h hJ) ∧ p.2 ∈ multiIdx φ.2.2 := by
  simp only [M4.continuationTested, Set.mem_ofPred_eq, famList, List.mem_cons, List.mem_map, mem_multiIdx]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨F, hF, h1, h2⟩)
    · exact ⟨_, Or.inl rfl, h1, h2⟩
    · exact ⟨_, Or.inr ⟨F, hF, rfl⟩, h1, h2⟩
  · rintro ⟨φ, (rfl | ⟨F, hF, rfl⟩), h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨F, hF, h1, h2⟩

lemma famList_pos {Cd : ℝ} {qstar : ℕ} {further : List (ℕ × ℝ)} (hCd : 0 < Cd) (hfur : ∀ F ∈ further, 0 < F.2) :
    ∀ φ ∈ famList Cd qstar further, 0 < φ.1 := by
  intro φ hφ
  simp only [famList, List.mem_cons, List.mem_map] at hφ
  rcases hφ with rfl | ⟨F, hF, rfl⟩
  · exact hCd
  · exact hfur F hF

/-- A property of all tested pairs holds eventually once it holds eventually for each family and multi-index. -/
lemma eventually_forall_tested {α : Type*} {l : Filter α} {hf : α → ℝ} {J hJ : ℝ} {qstar : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {Q : α → (ℕ → ℝ) → (Fin 3 → ℕ) → Prop}
    (h : ∀ φ ∈ famList Cd qstar further, ∀ k ∈ multiIdx φ.2.2,
      ∀ᶠ a in l, Q a (M3.familyDenominators (M3.familyLength φ.1 φ.2.1 J (hf a) hJ)) k) :
    ∀ᶠ a in l, ∀ p ∈ M4.continuationTested J (hf a) hJ qstar Cd further, Q a p.1 p.2 := by
  have h' : ∀ᶠ a in l, ∀ φ ∈ (famList Cd qstar further).toFinset, ∀ k ∈ multiIdx φ.2.2,
      Q a (M3.familyDenominators (M3.familyLength φ.1 φ.2.1 J (hf a) hJ)) k :=
    (eventually_all_finset _).2 fun φ hφ => (eventually_all_finset _).2 fun k hk => h φ (List.mem_toFinset.1 hφ) k hk
  filter_upwards [h'] with a ha p hp
  obtain ⟨φ, hφ, h1, h2⟩ := mem_continuationTested_iff.1 hp
  have := ha φ (List.mem_toFinset.2 hφ) p.2 h2
  rw [← h1] at this
  exact this

/-! ### Continuity in the resolvent and the length -/

/-- The normalized displacement with the denominators of a family is continuous in `(G, h)` at `h > 0`. -/
lemma continuousAt_odn {C a J hJ : ℝ} (hC : 0 < C) (k : Fin 3 → ℕ) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {h : ℝ}
    (hh : 0 < h) :
    ContinuousAt (fun q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × ℝ =>
      orbDisplaceNorm (M3.familyDenominators (M3.familyLength C a J q.2 hJ)) k q.1) (G, h) := by
  simp only [orbDisplaceNorm, M3.familyDenominators]
  have hne : (M3.familyLength C a J h hJ) ^ multiIndexAbs k ≠ 0 := pow_ne_zero _ (familyLength_pos hC hh).ne'
  have hfl : ContinuousAt (fun q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × ℝ => M3.familyLength C a J q.2 hJ) (G, h) :=
    ContinuousAt.comp (g := fun u => M3.familyLength C a J u hJ) (f := Prod.snd) (continuousAt_familyLength hh)
      continuousAt_snd
  have h1 : ContinuousAt (fun q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × ℝ =>
      (((M3.familyLength C a J q.2 hJ ^ multiIndexAbs k : ℝ) : ℂ))⁻¹) (G, h) :=
    (Complex.continuous_ofReal.continuousAt.comp (hfl.pow _)).inv₀
      (by change ((M3.familyLength C a J h hJ ^ multiIndexAbs k : ℝ) : ℂ) ≠ 0; exact_mod_cast hne)
  exact h1.smul ((continuous_orbDisplace k).continuousAt.comp continuousAt_fst)

/-- Composition of a jointly continuous function with a map continuous at a point, in the first variable. -/
lemma continuousAt_comp_left {D Z Y R : Type*} [TopologicalSpace D] [TopologicalSpace Z] [TopologicalSpace Y]
    [TopologicalSpace R] {F : Z → Y → R} (hF : Continuous fun p : Z × Y => F p.1 p.2) {φ : D → Z} {d : D}
    (hφ : ContinuousAt φ d) (y : Y) : ContinuousAt (fun p : D × Y => F (φ p.1) p.2) (d, y) :=
  hF.continuousAt.comp (f := fun p : D × Y => (φ p.1, p.2))
    ((hφ.comp (f := Prod.fst) continuousAt_fst).prodMk continuousAt_snd)

/-- A bound with factor `θ < 1` and positive continuous right side holds with factor one nearby. -/
lemma eventually_le_one_mul {α : Type*} [TopologicalSpace α] {f w : α → ℝ} {a₀ : α} {θ : ℝ} (hθ : θ < 1)
    (hf : ContinuousAt f a₀) (hw : ContinuousAt w a₀) (hpos : 0 < w a₀) (hle : f a₀ ≤ θ * w a₀) :
    ∀ᶠ a in 𝓝 a₀, f a ≤ 1 * w a :=
  (hf.eventually_lt hw (lt_of_le_mul hθ hpos hle)).mono fun a ha => by rw [one_mul]; exact ha.le

/-- The tests for the continuation in one orientation, as a function of the resolvent `G'` and the length `h`. -/
def oneTests (θ : ℝ) (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (J hJ : ℝ) (qstar : ℕ)
    (Cd : ℝ) (further : List (ℕ × ℝ)) (𝒦 : Set (Finset (Fin 3 → ℤ))) (G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (h : ℝ) : Prop :=
  (∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ →
      M4.FourthPowerTest θ (M4.wCont (M3.familyLength Cd M3.baseLengthExp J h hJ) (M4.testU G₀ x₀ ψ)) G' x₀ ψ ∧
        ∀ p ∈ M4.continuationTested J h hJ qstar Cd further,
          M4.ColumnTest θ h S g₀ G₀ (orbDisplaceNorm p.1 p.2 G') x₀ ψ) ∧
    ∀ p ∈ M4.continuationTested J h hJ qstar Cd further, M4.BlockTest θ (M4.bCont J h) (orbDisplaceNorm p.1 p.2 G') ∧
      ∀ Λ' ∈ 𝒦, M4.SchattenTest θ (M4.fCont h) h (10 ^ 9) (M4.weightedDisplaced S g₀ p.1 p.2 G') Λ'

variable {θ : ℝ} {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {J hJ : ℝ} {qstar : ℕ}
  {Cd : ℝ} {further : List (ℕ × ℝ)} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {h : ℝ}

/-- The fourth-power tests at one site. -/
lemma eventually_fourth (hθ : θ < 1) (hCd : 0 < Cd) (hU : ∀ x₀ ψ, M3.IsUnitVec ψ → 0 < M4.testU G₀ x₀ ψ)
    (hh : 0 < h) (x₀ : Λ)
    (hA : ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ →
      M4.FourthPowerTest θ (M4.wCont (M3.familyLength Cd M3.baseLengthExp J h hJ) (M4.testU G₀ x₀ ψ)) G x₀ ψ) :
    ∀ᶠ q in 𝓝 (G, h), ∀ ψ ∈ {ψ : Fin M → ℂ | M3.IsUnitVec ψ},
      ∑ x, M3.columnWeight q.1 x₀ ψ x ^ 2 ≤ M3.familyLength Cd M3.baseLengthExp J q.2 hJ * M4.testU G₀ x₀ ψ ^ 2 := by
  have hle : ∀ ψ ∈ {ψ : Fin M → ℂ | M3.IsUnitVec ψ}, ∑ x, M3.columnWeight G x₀ ψ x ^ 2 ≤
      θ * (M3.familyLength Cd M3.baseLengthExp J h hJ * M4.testU G₀ x₀ ψ ^ 2) := by
    intro ψ hψ
    have hψ' : M3.IsUnitVec ψ := hψ
    have h1 := hA ψ hψ'
    unfold M4.FourthPowerTest M4.wCont at h1
    exact h1
  have hc1 : ∀ ψ : Fin M → ℂ, ContinuousAt (fun p : (Matrix (Λ × Fin M) (Λ × Fin M) ℂ × ℝ) × (Fin M → ℂ) =>
      ∑ x, M3.columnWeight p.1.1 x₀ p.2 x ^ 2) ((G, h), ψ) := fun ψ =>
    (continuous_finsetSum _ fun x _ => ((continuous_columnWeight₂ x₀ x).comp
      (continuous_fst.fst.prodMk continuous_snd)).pow 2).continuousAt
  have hc2 : ∀ ψ : Fin M → ℂ, ContinuousAt (fun p : (Matrix (Λ × Fin M) (Λ × Fin M) ℂ × ℝ) × (Fin M → ℂ) =>
      M3.familyLength Cd M3.baseLengthExp J p.1.2 hJ * M4.testU G₀ x₀ p.2 ^ 2) ((G, h), ψ) := fun ψ =>
    ((ContinuousAt.comp (g := fun u => M3.familyLength Cd M3.baseLengthExp J u hJ) (f := fun p :
      (Matrix (Λ × Fin M) (Λ × Fin M) ℂ × ℝ) × (Fin M → ℂ) => p.1.2) (continuousAt_familyLength hh)
      (continuous_fst.snd.continuousAt)).mul ((((continuous_testU_vec G₀ x₀).comp continuous_snd).pow 2).continuousAt))
  exact eventually_forall_le_of_le_mul (a₀ := (G, h)) (K := {ψ : Fin M → ℂ | M3.IsUnitVec ψ})
    (f := fun (q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × ℝ) (ψ : Fin M → ℂ) => ∑ x, M3.columnWeight q.1 x₀ ψ x ^ 2)
    (w := fun (q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × ℝ) (ψ : Fin M → ℂ) =>
      M3.familyLength Cd M3.baseLengthExp J q.2 hJ * M4.testU G₀ x₀ ψ ^ 2) isCompact_unitVec hθ
    (fun ψ _ => hc1 ψ) (fun ψ _ => hc2 ψ) (fun ψ hψ => mul_pos (familyLength_pos hCd hh) (pow_pos (hU x₀ ψ hψ) 2))
    hle

/-- The column tests at one site, family and multi-index. -/
lemma eventually_column {C a : ℝ} (hθ : θ < 1) (hC : 0 < C) (hU : ∀ x₀ ψ, M3.IsUnitVec ψ → 0 < M4.testU G₀ x₀ ψ)
    (hh : 0 < h) (x₀ : Λ) (k : Fin 3 → ℕ)
    (hA : ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ → M4.ColumnTest θ h S g₀ G₀
      (orbDisplaceNorm (M3.familyDenominators (M3.familyLength C a J h hJ)) k G) x₀ ψ) :
    ∀ᶠ q in 𝓝 (G, h), ∀ ψ ∈ {ψ : Fin M → ℂ | M3.IsUnitVec ψ},
      ∑ x, M4.weightField S g₀ x * M3.columnWeight
        (orbDisplaceNorm (M3.familyDenominators (M3.familyLength C a J q.2 hJ)) k q.1) x₀ ψ x ≤
        q.2 ^ 2 * M4.testU G₀ x₀ ψ := by
  have hodn := continuousAt_odn (a := a) (J := J) (hJ := hJ) hC k (G := G) hh
  have hle : ∀ ψ ∈ {ψ : Fin M → ℂ | M3.IsUnitVec ψ}, ∑ x, M4.weightField S g₀ x * M3.columnWeight
        (orbDisplaceNorm (M3.familyDenominators (M3.familyLength C a J h hJ)) k G) x₀ ψ x ≤
        θ * (h ^ 2 * M4.testU G₀ x₀ ψ) := by
    intro ψ hψ
    have hψ' : M3.IsUnitVec ψ := hψ
    have h1 := hA ψ hψ'
    unfold M4.ColumnTest at h1
    exact h1
  have hc1 : ∀ ψ : Fin M → ℂ, ContinuousAt (fun p : (Matrix (Λ × Fin M) (Λ × Fin M) ℂ × ℝ) × (Fin M → ℂ) =>
      ∑ x, M4.weightField S g₀ x * M3.columnWeight
        (orbDisplaceNorm (M3.familyDenominators (M3.familyLength C a J p.1.2 hJ)) k p.1.1) x₀ p.2 x)
      ((G, h), ψ) := by
    intro ψ
    have hF : Continuous fun p : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × (Fin M → ℂ) =>
        ∑ x, M4.weightField S g₀ x * M3.columnWeight p.1 x₀ p.2 x :=
      continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_columnWeight₂ x₀ x)
    exact continuousAt_comp_left (F := fun (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ψ : Fin M → ℂ) =>
      ∑ x, M4.weightField S g₀ x * M3.columnWeight Z x₀ ψ x) hF hodn ψ
  have hc2 : ∀ ψ : Fin M → ℂ, ContinuousAt (fun p : (Matrix (Λ × Fin M) (Λ × Fin M) ℂ × ℝ) × (Fin M → ℂ) =>
      p.1.2 ^ 2 * M4.testU G₀ x₀ p.2) ((G, h), ψ) := fun ψ =>
    ((continuous_fst.snd.pow 2).mul ((continuous_testU_vec G₀ x₀).comp continuous_snd)).continuousAt
  exact eventually_forall_le_of_le_mul (a₀ := (G, h)) (K := {ψ : Fin M → ℂ | M3.IsUnitVec ψ})
    (f := fun (q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × ℝ) (ψ : Fin M → ℂ) => ∑ x, M4.weightField S g₀ x *
      M3.columnWeight (orbDisplaceNorm (M3.familyDenominators (M3.familyLength C a J q.2 hJ)) k q.1) x₀ ψ x)
    (w := fun (q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × ℝ) (ψ : Fin M → ℂ) => q.2 ^ 2 * M4.testU G₀ x₀ ψ)
    isCompact_unitVec hθ (fun ψ _ => hc1 ψ) (fun ψ _ => hc2 ψ) (fun ψ hψ => mul_pos (pow_pos hh 2) (hU x₀ ψ hψ)) hle

/-- The block tests at one family and multi-index and one pair of sites. -/
lemma eventually_block {C a : ℝ} (hθ : θ < 1) (hJ0 : 0 < J) (hC : 0 < C) (hh : 0 < h) (k : Fin 3 → ℕ) (x y : Λ)
    (hB : matOpNorm (block (orbDisplaceNorm (M3.familyDenominators (M3.familyLength C a J h hJ)) k G) x y) ≤
      θ * M4.bCont J h) :
    ∀ᶠ q in 𝓝 (G, h),
      matOpNorm (block (orbDisplaceNorm (M3.familyDenominators (M3.familyLength C a J q.2 hJ)) k q.1) x y) ≤
        1 * M4.bCont J q.2 := by
  have hsnd : ContinuousAt (fun q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × ℝ => q.2) (G, h) := continuousAt_snd
  have hb : ContinuousAt (fun q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × ℝ => M4.bCont J q.2) (G, h) := by
    unfold M4.bCont
    exact continuousAt_const.mul (hsnd.rpow_const (Or.inl hh.ne'))
  have hbpos : 0 < M4.bCont J h := mul_pos (Real.rpow_pos_of_pos hJ0 _) (Real.rpow_pos_of_pos hh _)
  have hodn := continuousAt_odn (a := a) (J := J) (hJ := hJ) hC k (G := G) hh
  exact eventually_le_one_mul hθ ((continuous_matOpNorm.comp (continuous_block x y)).continuousAt.comp hodn) hb
    hbpos hB

/-- The Schatten tests at one family, multi-index and box. -/
lemma eventually_schatten {C a : ℝ} (hθ : θ < 1) (hC : 0 < C) (hh : 0 < h) (k : Fin 3 → ℕ) (Λ' : Finset (Fin 3 → ℤ))
    (hB : M4.SchattenTest θ (M4.fCont h) h (10 ^ 9)
      (M4.weightedDisplaced S g₀ (M3.familyDenominators (M3.familyLength C a J h hJ)) k G) Λ') :
    ∀ᶠ q in 𝓝 (G, h), M4.SchattenTest 1 (M4.fCont q.2) q.2 (10 ^ 9)
      (M4.weightedDisplaced S g₀ (M3.familyDenominators (M3.familyLength C a J q.2 hJ)) k q.1) Λ' := by
  have hsnd : ContinuousAt (fun q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × ℝ => q.2) (G, h) := continuousAt_snd
  have hf : ContinuousAt (fun q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × ℝ => M4.fCont q.2 * q.2 ^ 2) (G, h) := by
    unfold M4.fCont
    exact (hsnd.rpow_const (Or.inl hh.ne')).mul (hsnd.pow 2)
  have hfpos : 0 < M4.fCont h * h ^ 2 := mul_pos (Real.rpow_pos_of_pos hh _) (pow_pos hh 2)
  have hodn := continuousAt_odn (a := a) (J := J) (hJ := hJ) hC k (G := G) hh
  have hW : ContinuousAt (fun q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × ℝ =>
      M4.weightedDisplaced S g₀ (M3.familyDenominators (M3.familyLength C a J q.2 hJ)) k q.1) (G, h) :=
    ContinuousAt.comp (g := fun p : (Λ → ℂ) × Matrix (Λ × Fin M) (Λ × Fin M) ℂ =>
        (orbDiag (fun x => ((√(M4.weightField S p.1 x) : ℝ) : ℂ)) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) * p.2 *
          orbDiag (fun x => ((√(M4.weightField S p.1 x) : ℝ) : ℂ)))
      (f := fun q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × ℝ =>
        (g₀, orbDisplaceNorm (M3.familyDenominators (M3.familyLength C a J q.2 hJ)) k q.1))
      (continuous_weightedDisplaced_aux (M := M) S).continuousAt (continuousAt_const.prodMk hodn)
  have hp : (0 : ℝ) < 2 * (10 ^ 9 : ℕ) := by norm_num
  have hsn := continuous_schattenNorm (m := Λ × Fin M) (n := Λ × Fin M) hp
  exact eventually_le_one_mul hθ
    (((hsn.comp (continuous_const.matrix_mul continuous_id)).continuousAt.comp hW).max
      ((hsn.comp (continuous_id.matrix_mul continuous_const)).continuousAt.comp hW)) hf hfpos
    hB

/-- Assembly of the fourth-power and column tests. -/
lemma eventually_fourth_column
    (hev1 : ∀ x₀ : Λ, ∀ᶠ q in 𝓝 (G, h), ∀ ψ ∈ {ψ : Fin M → ℂ | M3.IsUnitVec ψ},
      ∑ x, M3.columnWeight q.1 x₀ ψ x ^ 2 ≤ M3.familyLength Cd M3.baseLengthExp J q.2 hJ * M4.testU G₀ x₀ ψ ^ 2)
    (hev2 : ∀ x₀ : Λ, ∀ φ ∈ famList Cd qstar further, ∀ k ∈ multiIdx φ.2.2,
      ∀ᶠ q in 𝓝 (G, h), ∀ ψ ∈ {ψ : Fin M → ℂ | M3.IsUnitVec ψ},
        ∑ x, M4.weightField S g₀ x * M3.columnWeight
          (orbDisplaceNorm (M3.familyDenominators (M3.familyLength φ.1 φ.2.1 J q.2 hJ)) k q.1) x₀ ψ x ≤
          q.2 ^ 2 * M4.testU G₀ x₀ ψ) :
    ∀ᶠ q in 𝓝 (G, h), ∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ →
      M4.FourthPowerTest 1 (M4.wCont (M3.familyLength Cd M3.baseLengthExp J q.2 hJ) (M4.testU G₀ x₀ ψ)) q.1 x₀ ψ ∧
        ∀ p ∈ M4.continuationTested J q.2 hJ qstar Cd further,
          M4.ColumnTest 1 q.2 S g₀ G₀ (orbDisplaceNorm p.1 p.2 q.1) x₀ ψ := by
  have h1 := eventually_all.2 hev1
  have h2 : ∀ x₀ : Λ, ∀ᶠ q in 𝓝 (G, h), ∀ p ∈ M4.continuationTested J q.2 hJ qstar Cd further,
      ∀ ψ ∈ {ψ : Fin M → ℂ | M3.IsUnitVec ψ}, ∑ x, M4.weightField S g₀ x * M3.columnWeight
        (orbDisplaceNorm p.1 p.2 q.1) x₀ ψ x ≤ q.2 ^ 2 * M4.testU G₀ x₀ ψ := by
    intro x₀
    have := eventually_forall_tested (l := 𝓝 (G, h)) (J := J) (hJ := hJ) (qstar := qstar) (Cd := Cd)
      (further := further) (hf := fun q => q.2)
      (Q := fun q γ k => ∀ ψ ∈ {ψ : Fin M → ℂ | M3.IsUnitVec ψ}, ∑ x, M4.weightField S g₀ x * M3.columnWeight
        (orbDisplaceNorm γ k q.1) x₀ ψ x ≤ q.2 ^ 2 * M4.testU G₀ x₀ ψ) (by
          intro φ hφ k hk
          exact hev2 x₀ φ hφ k hk)
    exact this
  replace h2 := eventually_all.2 h2
  filter_upwards [h1, h2] with q hq1 hq2 x₀ ψ hψ
  refine ⟨?_, fun p hp => ?_⟩
  · unfold M4.FourthPowerTest M4.wCont
    rw [one_mul]
    exact hq1 x₀ ψ hψ
  · unfold M4.ColumnTest
    rw [one_mul]
    exact hq2 x₀ p hp ψ hψ

/-- Assembly of the block and Schatten tests. -/
lemma eventually_block_schatten {𝒦 : Set (Finset (Fin 3 → ℤ))} (h𝒦 : 𝒦.Finite)
    (hev3 : ∀ φ ∈ famList Cd qstar further, ∀ k ∈ multiIdx φ.2.2, ∀ x y : Λ, ∀ᶠ q in 𝓝 (G, h),
      matOpNorm (block (orbDisplaceNorm (M3.familyDenominators (M3.familyLength φ.1 φ.2.1 J q.2 hJ)) k q.1) x y) ≤
        1 * M4.bCont J q.2)
    (hev4 : ∀ φ ∈ famList Cd qstar further, ∀ k ∈ multiIdx φ.2.2, ∀ Λ' ∈ 𝒦, ∀ᶠ q in 𝓝 (G, h),
      M4.SchattenTest 1 (M4.fCont q.2) q.2 (10 ^ 9)
        (M4.weightedDisplaced S g₀ (M3.familyDenominators (M3.familyLength φ.1 φ.2.1 J q.2 hJ)) k q.1) Λ') :
    ∀ᶠ q in 𝓝 (G, h), ∀ p ∈ M4.continuationTested J q.2 hJ qstar Cd further,
      M4.BlockTest 1 (M4.bCont J q.2) (orbDisplaceNorm p.1 p.2 q.1) ∧
        ∀ Λ' ∈ 𝒦, M4.SchattenTest 1 (M4.fCont q.2) q.2 (10 ^ 9) (M4.weightedDisplaced S g₀ p.1 p.2 q.1) Λ' := by
  have := eventually_forall_tested (l := 𝓝 (G, h)) (J := J) (hJ := hJ) (qstar := qstar) (Cd := Cd)
    (further := further) (hf := fun q => q.2)
    (Q := fun q γ k => M4.BlockTest 1 (M4.bCont J q.2) (orbDisplaceNorm γ k q.1) ∧
      ∀ Λ' ∈ 𝒦, M4.SchattenTest 1 (M4.fCont q.2) q.2 (10 ^ 9) (M4.weightedDisplaced S g₀ γ k q.1) Λ') (by
        intro φ hφ k hk
        have h3 : ∀ᶠ q in 𝓝 (G, h), ∀ x y : Λ, matOpNorm (block (orbDisplaceNorm
            (M3.familyDenominators (M3.familyLength φ.1 φ.2.1 J q.2 hJ)) k q.1) x y) ≤ 1 * M4.bCont J q.2 :=
          eventually_all.2 fun x => eventually_all.2 fun y => hev3 φ hφ k hk x y
        have h4 : ∀ᶠ q in 𝓝 (G, h), ∀ Λ' ∈ 𝒦, M4.SchattenTest 1 (M4.fCont q.2) q.2 (10 ^ 9)
            (M4.weightedDisplaced S g₀ (M3.familyDenominators (M3.familyLength φ.1 φ.2.1 J q.2 hJ)) k q.1) Λ' :=
          (h𝒦.eventually_all).2 fun Λ' hΛ' => hev4 φ hφ k hk Λ' hΛ'
        filter_upwards [h3, h4] with q hq3 hq4
        exact ⟨hq3, hq4⟩)
  exact this

/-- **One orientation: the tests with a factor `θ < 1` give the tests with factor one near `(G, h)`.** -/
theorem eventually_oneTests (hθ : θ < 1) (hJ0 : 0 < J) (hCd : 0 < Cd) (hfur : ∀ F ∈ further, 0 < F.2)
    {𝒦 : Set (Finset (Fin 3 → ℤ))} (h𝒦 : 𝒦.Finite) (hU : ∀ x₀ ψ, M3.IsUnitVec ψ → 0 < M4.testU G₀ x₀ ψ)
    (hh : 0 < h) (hT : oneTests θ S g₀ G₀ J hJ qstar Cd further 𝒦 G h) :
    ∀ᶠ q in 𝓝 (G, h), oneTests 1 S g₀ G₀ J hJ qstar Cd further 𝒦 q.1 q.2 := by
  obtain ⟨hA, hB⟩ := hT
  have hL := famList_pos (qstar := qstar) hCd hfur
  have hmem : ∀ φ ∈ famList Cd qstar further, ∀ k ∈ multiIdx φ.2.2,
      (M3.familyDenominators (M3.familyLength φ.1 φ.2.1 J h hJ), k) ∈ M4.continuationTested J h hJ qstar Cd further :=
    fun φ hφ k hk => mem_continuationTested_iff.2 ⟨φ, hφ, rfl, hk⟩
  have hev1 := fun x₀ => eventually_fourth (J := J) (hJ := hJ) (G := G) hθ hCd hU hh x₀ fun ψ hψ => (hA x₀ ψ hψ).1
  have hev2 := fun x₀ φ (hφ : φ ∈ famList Cd qstar further) k (hk : k ∈ multiIdx φ.2.2) =>
    eventually_column (S := S) (g₀ := g₀) (C := φ.1) (a := φ.2.1) hθ (hL φ hφ) hU hh x₀ k fun ψ hψ =>
      (hA x₀ ψ hψ).2 (M3.familyDenominators (M3.familyLength φ.1 φ.2.1 J h hJ), k) (hmem φ hφ k hk)
  have hev3 := fun φ (hφ : φ ∈ famList Cd qstar further) k (hk : k ∈ multiIdx φ.2.2) x y =>
    eventually_block (C := φ.1) (a := φ.2.1) hθ hJ0 (hL φ hφ) hh k x y
      ((hB (M3.familyDenominators (M3.familyLength φ.1 φ.2.1 J h hJ), k) (hmem φ hφ k hk)).1 x y)
  have hev4 := fun φ (hφ : φ ∈ famList Cd qstar further) k (hk : k ∈ multiIdx φ.2.2) Λ' (hΛ' : Λ' ∈ 𝒦) =>
    eventually_schatten (S := S) (g₀ := g₀) (C := φ.1) (a := φ.2.1) hθ (hL φ hφ) hh k Λ'
      ((hB (M3.familyDenominators (M3.familyLength φ.1 φ.2.1 J h hJ), k) (hmem φ hφ k hk)).2 Λ' hΛ')
  have hA' := eventually_fourth_column (S := S) (g₀ := g₀) (G₀ := G₀) (J := J) (hJ := hJ) (qstar := qstar) (Cd := Cd)
    (further := further) (G := G) (h := h) hev1 hev2
  have hB' := eventually_block_schatten (S := S) (g₀ := g₀) (J := J) (hJ := hJ) (qstar := qstar) (Cd := Cd)
    (further := further) (G := G) (h := h) h𝒦 hev3 hev4
  filter_upwards [hA', hB'] with q hq1 hq2
  exact ⟨hq1, hq2⟩

/-- The boxes of a doubling interval are finitely many (subsets of `Λ`). -/
lemma finite_continuationBoxes (n : ℕ) (h₀ : ℝ) : {Λ' | M4.IsContinuationBox Λ n h₀ Λ'}.Finite :=
  (Λ.powerset.finite_toSet).subset fun _ hΛ' => Finset.mem_coe.2 (Finset.mem_powerset.2 hΛ'.1)

/-- **The tests lemma.** If the tests for the continuation hold at `t` with factor `θ < 1`, `U(ψ) > 0` on the unit sphere
and the resolvent is right-continuous at `t`, the tests with factor one hold at every time just after `t`. -/
theorem eventually_continuationTests (hθ : θ < 1) {n : ℕ} {η sIn sFin : ℝ} (hJ0 : 0 < J) (hCd : 0 < Cd)
    (hfur : ∀ F ∈ further, 0 < F.2) (hU : ∀ x₀ ψ, M3.IsUnitVec ψ → 0 < M4.testU G₀ x₀ ψ)
    {Gt : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {t : ℝ} (hin : sIn ≤ t) (hpos : 0 < 1 - t + η)
    (hG : Tendsto Gt (𝓝[>] t) (𝓝 (Gt t)))
    (hT : M4.ContinuationTests θ S g₀ G₀ (Gt t) n J η t sIn sFin qstar Cd further) :
    ∀ᶠ s in 𝓝[>] t, M4.ContinuationTests 1 S g₀ G₀ (Gt s) n J η s sIn sFin qstar Cd further := by
  set hJ' := heightLength (1 - timeOf J) η
  set K := {Λ' | M4.IsContinuationBox Λ n (M4.doublingStart (heightLength (1 - sIn) η) (heightLength (1 - sFin) η)
    (heightLength (1 - t) η)) Λ'}
  have hh := heightLength_pos hpos
  have hT' : ∀ G' ∈ ({Gt t, (Gt t)ᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      oneTests θ S g₀ G₀ J hJ' qstar Cd further K G' (heightLength (1 - t) η) := hT
  have h1 := eventually_oneTests (S := S) (g₀ := g₀) hθ hJ0 hCd hfur (finite_continuationBoxes n _) hU hh
    (hT' _ (Or.inl rfl))
  have h2 := eventually_oneTests (S := S) (g₀ := g₀) hθ hJ0 hCd hfur (finite_continuationBoxes n _) hU hh
    (hT' _ (Or.inr rfl))
  have hht : Tendsto (fun s => heightLength (1 - s) η) (𝓝[>] t) (𝓝 (heightLength (1 - t) η)) :=
    (continuousAt_heightLength hpos).tendsto.mono_left nhdsWithin_le_nhds
  have hd1 : Tendsto (fun s => (Gt s, heightLength (1 - s) η)) (𝓝[>] t) (𝓝 (Gt t, heightLength (1 - t) η)) :=
    hG.prodMk_nhds hht
  have hd2 : Tendsto (fun s => ((Gt s)ᴴ, heightLength (1 - s) η)) (𝓝[>] t)
      (𝓝 ((Gt t)ᴴ, heightLength (1 - t) η)) :=
    (((continuous_id.matrix_conjTranspose).tendsto _).comp hG).prodMk_nhds hht
  filter_upwards [hd1.eventually h1, hd2.eventually h2, eventually_doublingStart_eq hin hpos] with s hs1 hs2 hs3
  have hK : {Λ' | M4.IsContinuationBox Λ n (M4.doublingStart (heightLength (1 - sIn) η) (heightLength (1 - sFin) η)
      (heightLength (1 - s) η)) Λ'} = K := by rw [hs3]
  change ∀ G' ∈ ({Gt s, (Gt s)ᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
    oneTests 1 S g₀ G₀ J hJ' qstar Cd further {Λ' | M4.IsContinuationBox Λ n (M4.doublingStart
      (heightLength (1 - sIn) η) (heightLength (1 - sFin) η) (heightLength (1 - s) η)) Λ'} G' (heightLength (1 - s) η)
  rw [hK]
  rintro G' (rfl | rfl)
  · exact hs1
  · exact hs2

end QD.Propagation
