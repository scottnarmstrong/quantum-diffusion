module

public import QD.Lib.StatLattice

/-!
# Library: the forms `B^Λ` and `B_J` are continuous in fields vanishing off a finite set

On the fields vanishing off a finite set `S`, the quadratic forms of `B^Λ` (§16.3) and of `B_J`
 are bilinear forms at the diagonal (`cube_exists_bilin`; `QD.Lib.StatLattice.exists_bilin`), hence by
`QD.Lib.StatLattice.quad_expand` polynomials in the values of the field on `S`, and their polarizations are continuous in the
fields (`continuous_cubeB`, `continuous_statFormB`). For `B^Λ` only the boxes of the merged partition of the cube with an index
in the finite range of the side intervals are nonempty (`cubeBox_eq_empty`), so the sum over the pairs of boxes is finite.
-/

@[expose] public section

open Set

namespace QD.Lib.M11FailMeasurable

open QD.Lib.StatLattice

/-- The boxes of the merged partition of the cube with an index outside the range of the side intervals are empty. -/
lemma cubeBox_eq_empty {a t m : Site} {n L : ℕ}
    (h : m ∉ Finset.Icc (fun i => sideLo (a i) (t i) n L) fun i => sideHi (a i) (t i) n L) : cubeBox a n t L m = ∅ := by
  have hi : ∃ i, ¬ (sideLo (a i) (t i) n L ≤ m i ∧ m i ≤ sideHi (a i) (t i) n L) := by
    by_contra hc
    push Not at hc
    exact h (Finset.mem_Icc.2 ⟨fun i => (hc i).1, fun i => (hc i).2⟩)
  obtain ⟨i, hi⟩ := hi
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  have hxi := Fintype.mem_piFinset.1 hx i
  unfold sideInterval at hxi
  simp only [hi, ite_false] at hxi
  exact Finset.notMem_empty _ hxi

lemma meansTerm_eq_zero_of_empty {J : ℝ} {boxes : Site → Finset Site} {R : Site → Site → ℝ} {p : EdgeScalarField Site}
    {m m' : Site} (h : boxes m = ∅ ∨ boxes m' = ∅) : meansTerm J boxes R p m m' = 0 := by
  rcases h with h | h <;> simp [meansTerm, h]

/-- The bilinear form of `diag(c, 1)` on the internal bonds and the sites of `Λ`. -/
noncomputable def cubeDiagBilin (c : Cond) (Λ : Finset Site) : LinearMap.BilinForm ℝ (EdgeScalarField Site) :=
  ∑ x ∈ Λ, ((∑ i : Fin 3, (if x + coordVec i ∈ Λ then c x i else 0) •
    prodForm (evalLin x (some i)) (evalLin x (some i))) + prodForm (evalLin x none) (evalLin x none))

/-- **The quadratic form of `B^Λ` is a bilinear form at the diagonal.** -/
theorem cube_exists_bilin (c : Cond) (a : Site) (n : ℕ) (J : ℝ) (R : Site → Site → ℝ) :
    ∃ B : LinearMap.BilinForm ℝ (EdgeScalarField Site), ∀ p, cubeQuadB c a n J R p = B p p := by
  classical
  let I : Site → Finset Site := fun t =>
    Finset.Icc (fun i => sideLo (a i) (t i) n ⌈J⌉₊) fun i => sideHi (a i) (t i) n ⌈J⌉₊
  refine ⟨cubeDiagBilin c (cube a n) + (J ^ (-2 : ℝ) * ((⌈J⌉₊ : ℝ) ^ 3)⁻¹) • ∑ t ∈ partitionTranslates ⌈J⌉₊,
    ∑ mm' ∈ I t ×ˢ I t, termForm J (cubeBox a n t ⌈J⌉₊) R mm'.1 mm'.2, fun p => ?_⟩
  unfold cubeQuadB
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  congr 1
  · simp only [cubeDiagForm, cubeDiagBilin, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
      prodForm_apply, evalLin_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    · ring
  · congr 1
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [finsum_eq_sum_of_support_subset _ (s := I t ×ˢ I t) ?_, LinearMap.sum_apply, LinearMap.sum_apply]
    · exact Finset.sum_congr rfl fun mm' _ => term_eq _ _ _ _ _ _
    · intro mm' hmm'
      by_contra hc
      apply hmm'
      rw [Finset.coe_product, Set.mem_prod, not_and_or] at hc
      rcases hc with h | h
      · exact meansTerm_eq_zero_of_empty (Or.inl (cubeBox_eq_empty h))
      · exact meansTerm_eq_zero_of_empty (Or.inr (cubeBox_eq_empty h))

/-- The field vanishing off `S` with the values `v` on `S`. -/
noncomputable def extField (S : Finset Site) (v : S → Option (Fin 3) → ℝ) : EdgeScalarField Site :=
  fun x a => if h : x ∈ S then v ⟨x, h⟩ a else 0

lemma supp_extField (S : Finset Site) (v : S → Option (Fin 3) → ℝ) : Supp S (extField S v) := fun x hx a => by
  simp only [extField, hx, ↓reduceDIte]

lemma continuous_extField (S : Finset Site) (y : Site) (a : Option (Fin 3)) :
    Continuous fun v : S → Option (Fin 3) → ℝ => extField S v y a := by
  unfold extField
  by_cases hy : y ∈ S
  · simp only [hy, ↓reduceDIte]
    exact (continuous_apply a).comp (continuous_apply _)
  · simp only [hy, ↓reduceDIte]
    exact continuous_const

/-- **The polarization of a bilinear form at the diagonal is continuous** in fields vanishing off a finite set. -/
lemma continuous_polarize_of_bilin {Q : EdgeScalarField Site → ℝ} {S : Finset Site}
    (hQ : ∃ B : LinearMap.BilinForm ℝ (EdgeScalarField Site), ∀ q, Supp S q → Q q = B q q)
    {X : Type*} [TopologicalSpace X] {u v : X → EdgeScalarField Site} (hu : ∀ x, Supp S (u x)) (hv : ∀ x, Supp S (v x))
    (huc : ∀ y a, Continuous fun x => u x y a) (hvc : ∀ y a, Continuous fun x => v x y a) :
    Continuous fun x => polarize Q (u x) (v x) := by
  obtain ⟨B, hB⟩ := hQ
  have hq : ∀ {w : X → EdgeScalarField Site}, (∀ x, Supp S (w x)) → (∀ y a, Continuous fun x => w x y a) →
      Continuous fun x => Q (w x) := by
    intro w hw hwc
    have e : (fun x => Q (w x)) = fun x => ∑ i ∈ idx S, ∑ j ∈ idx S,
        w x i.1 i.2 * polarize Q (unitField i.1 i.2) (unitField j.1 j.2) * w x j.1 j.2 :=
      funext fun x => quad_expand B hB (hw x)
    rw [e]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hwc _ _).mul continuous_const).mul (hwc _ _)
  unfold polarize
  exact ((hq (fun x => (hu x).add (hv x)) fun y a => (huc y a).add (hvc y a)).sub
    (hq (fun x => (hu x).sub (hv x)) fun y a => (huc y a).sub (hvc y a))).div_const _

/-- **`B^Λ` is continuous** in fields vanishing off a finite set. -/
lemma continuous_cubeB {M : ℕ} (c : Cond) (a₀ : Site) (n : ℕ) (J E : ℝ)
    (H : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ) (g : cube a₀ n → ℂ) {S : Finset Site}
    {X : Type*} [TopologicalSpace X] {u v : X → EdgeScalarField Site} (hu : ∀ x, Supp S (u x)) (hv : ∀ x, Supp S (v x))
    (huc : ∀ y a, Continuous fun x => u x y a) (hvc : ∀ y a, Continuous fun x => v x y a) :
    Continuous fun x => cubeB c a₀ n J E H g (u x) (v x) := by
  unfold cubeB cubeFormB
  refine continuous_polarize_of_bilin ?_ hu hv huc hvc
  obtain ⟨B, hB⟩ := cube_exists_bilin c a₀ n J
    (realOnSites (cubeRemainder (walkMatrix c (cube a₀ n)) (slidingAverage (cube a₀ n) (ellOf J)) (tauOf J) (vStarReal E) g
      (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)))
  exact ⟨B, fun q _ => hB q⟩

/-- **`B_J` is continuous** in fields vanishing off a finite set. -/
lemma continuous_statFormB {M : ℕ} (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) {S : Finset Site}
    {X : Type*} [TopologicalSpace X] {u v : X → EdgeScalarField Site} (hu : ∀ x, Supp S (u x)) (hv : ∀ x, Supp S (v x))
    (huc : ∀ y a, Continuous fun x => u x y a) (hvc : ∀ y a, Continuous fun x => v x y a) :
    Continuous fun x => statFormB sol E J ω (u x) (v x) := by
  unfold statFormB
  exact continuous_polarize_of_bilin (exists_bilin sol E J ω S) hu hv huc hvc

end QD.Lib.M11FailMeasurable
