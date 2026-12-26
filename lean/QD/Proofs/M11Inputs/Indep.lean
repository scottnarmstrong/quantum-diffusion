module

public import QD.Statements.M11.M11Inputs
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Mutual independence of the restrictions of the inputs

proof of Lemma 16.4: "By (C2) the conductances in the first set are independent of those in the union of the others.
Induction gives mutual independence. For events in each set specifying the conductances and the motions separately, the joint
probability therefore factors, since the families of motions are disjoint."
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace QD.M11Inputs

variable {M : ℕ}

/-- Induction: a finite family is mutually independent if each member is independent of the family of any others. -/
lemma iIndepFun_of_indepFun_rest {Ω ι β : Type*} {mΩ : MeasurableSpace Ω} {mβ : MeasurableSpace β} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → β}
    (h : ∀ (k : ι) (s : Finset ι), k ∉ s → IndepFun (X k) (fun ω (i : s) => X i ω) μ) : iIndepFun X μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hs : ∀ i ∈ s, MeasurableSet (sets i) := fun i hi => hsets i (Finset.mem_insert_of_mem hi)
    have e : (⋂ i ∈ s, X i ⁻¹' sets i) =
        (fun ω (i : s) => X i ω) ⁻¹' Set.univ.pi fun i : s => sets i := by
      ext ω
      simp
    rw [Finset.prod_insert hk, Finset.set_biInter_insert, ← ih hs, e]
    exact (h k s hk).measure_inter_preimage_eq_mul _ _ (hsets k (Finset.mem_insert_self k s))
      (MeasurableSet.univ_pi fun i => hs i i.2)

/-- Coordinates of an infinite product measure on disjoint sets of indices are independent. -/
lemma indepFun_restrict_infinitePi {I : Type*} {ν : Measure ℝ} [IsProbabilityMeasure ν] {T T' : Set I}
    (h : Disjoint T T') :
    IndepFun (fun (w : I → ℝ) (i : T) => w i) (fun (w : I → ℝ) (i : T') => w i)
      (Measure.infinitePi fun _ : I => ν) := by
  have hind : iIndep (fun i : I => MeasurableSpace.comap (fun w : I → ℝ => w i) inferInstance)
      (Measure.infinitePi fun _ : I => ν) :=
    (iIndepFun_iff_iIndep _ _ _).1
      (iIndepFun_infinitePi (P := fun _ : I => ν) (X := fun _ x => x) fun _ => measurable_id)
  have hcomap : ∀ U : Set I, MeasurableSpace.comap (fun (w : I → ℝ) (i : U) => w i) inferInstance ≤
      ⨆ i ∈ U, MeasurableSpace.comap (fun w : I → ℝ => w i) inferInstance := by
    intro U
    rw [show (inferInstance : MeasurableSpace (U → ℝ)) = ⨆ i : U, MeasurableSpace.comap (fun v => v i) inferInstance
      from rfl, MeasurableSpace.comap_iSup]
    refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂ (f := fun (j : I) (_ : j ∈ U) => MeasurableSpace.comap (fun w : I → ℝ => w j) inferInstance)
      (i : I) i.2
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le (indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hind h)
    (hcomap T) (hcomap T')

/-- Two independent families, one on each factor of a product space, are independent as a family of pairs. -/
lemma iIndepFun_prod_pair {Ω Ω' ι β γ : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ} {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {X : ι → Ω → β} {Y : ι → Ω' → γ} (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (iX : iIndepFun X μ) (iY : iIndepFun Y ν) :
    iIndepFun (fun i (p : Ω × Ω') => (X i p.1, Y i p.2)) (μ.prod ν) := by
  have hXv : Measurable fun ω i => X i ω := Measurable.of_eval hX
  have hYv : Measurable fun ω i => Y i ω := Measurable.of_eval hY
  have hP : ∀ i, IsProbabilityMeasure (μ.map (X i)) := fun i => (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).2 inferInstance
  have hQ : ∀ i, IsProbabilityMeasure (ν.map (Y i)) := fun i => (Measure.isProbabilityMeasure_map_iff (hY i).aemeasurable).2 inferInstance
  have hpair : ∀ i, Measurable fun p : Ω × Ω' => (X i p.1, Y i p.2) := fun i =>
    ((hX i).comp measurable_fst).prodMk ((hY i).comp measurable_snd)
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hpair i).aemeasurable]
  have hmarg : ∀ i, (μ.prod ν).map (fun p => (X i p.1, Y i p.2)) = (μ.map (X i)).prod (ν.map (Y i)) :=
    fun i => (Measure.map_prod_map μ ν (hX i) (hY i)).symm
  have hsplit := (measurePreserving_arrowProdEquivProdArrow β γ ι (fun i => μ.map (X i)) fun i => ν.map (Y i)).symm
  have e : (fun (p : Ω × Ω') i => (X i p.1, Y i p.2)) =
      (MeasurableEquiv.arrowProdEquivProdArrow β γ ι).symm ∘ Prod.map (fun ω i => X i ω) (fun ω i => Y i ω) := rfl
  rw [e, ← Measure.map_map (MeasurableEquiv.measurable _) (hXv.prodMap hYv), ← Measure.map_prod_map μ ν hXv hYv,
    (iIndepFun_iff_map_fun_eq_pi_map fun i => (hX i).aemeasurable).1 iX,
    (iIndepFun_iff_map_fun_eq_pi_map fun i => (hY i).aemeasurable).1 iY, hsplit.map_eq]
  exact congrArg Measure.pi (funext fun i => (hmarg i).symm)

/-- The bonds with both endpoints in `S`. -/
def bondsIn (S : Set Site) : Set Bond :=
  {b | b.1 ∈ S ∧ b.1 + coordVec b.2 ∈ S}

open Classical in
/-- The conductances of the bonds of `S`, the others set to `0`. -/
noncomputable def condRestr (S : Set Site) (c : Cond) : Cond :=
  fun x j => if x ∈ S ∧ x + coordVec j ∈ S then c x j else 0

/-- The directions carried by the sites of `S` and the bonds with both endpoints in `S`. -/
def dirsIn (S : Set Site) : Set (LatticeDirection M) :=
  {ι | match ι with
    | .inl (x, _) => x ∈ S
    | .inr (.inl (p, _)) => p.1.1 ∈ S
    | .inr (.inr ((x, j), _)) => x ∈ S ∧ x + coordVec j ∈ S}

open Classical in
/-- The Gaussian values of the directions of `S`, the others set to `0`. -/
noncomputable def noiseRestr (S : Set Site) (w : LatticeDirection M → ℝ) : LatticeDirection M → ℝ :=
  fun ι => if ι ∈ dirsIn S then w ι else 0

lemma measurable_condRestr (S : Set Site) : Measurable (condRestr S) := by
  refine Measurable.of_eval fun x => Measurable.of_eval fun j => ?_
  unfold condRestr
  split_ifs
  · exact (measurable_pi_apply j).comp (measurable_pi_apply x)
  · exact measurable_const

lemma measurable_noiseRestr (S : Set Site) : Measurable (noiseRestr (M := M) S) := by
  refine Measurable.of_eval fun ι => ?_
  unfold noiseRestr
  split_ifs
  · exact measurable_pi_apply ι
  · exact measurable_const

lemma site_mem_of_mem_dirsIn {S : Set Site} {ι : LatticeDirection M} (h : ι ∈ dirsIn S) : ι.site ∈ S := by
  rcases ι with ⟨x, a⟩ | ⟨p, r⟩ | ⟨⟨x, j⟩, r⟩
  · exact h
  · exact h
  · exact h.1

variable {K : ℕ} {Rdep : ℕ} {A : Fin K → Set Site}

/-- Restrictions of the conductances to sets at distance greater than `R_dep` are mutually independent ((C2) and induction). -/
lemma iIndepFun_condRestr {μ : Measure Cond} [IsProbabilityMeasure μ] (hR : HasFiniteRange Rdep μ)
    (hA : ∀ k k', k ≠ k' → ∀ x ∈ A k, ∀ y ∈ A k', (Rdep : ℝ) < Site.norm (x - y)) :
    iIndepFun (fun k => condRestr (A k)) μ := by
  classical
  refine iIndepFun_of_indepFun_rest fun k s hk => ?_
  let B₁ : Set Bond := bondsIn (A k)
  let B₂ : Set Bond := {b | ∃ k' ∈ s, b ∈ bondsIn (A k')}
  have hend : ∀ (k₀ : Fin K) (b : Bond), b ∈ bondsIn (A k₀) → ∀ p ∈ Bond.endpoints b, p ∈ A k₀ := by
    rintro k₀ b hb p (rfl | rfl)
    · exact hb.1
    · exact hb.2
  have hind := hR B₁ B₂ fun b₁ hb₁ b₂ ⟨k', hk', hb₂⟩ p hp q hq =>
    hA k k' (fun h => hk (h ▸ hk')) p (hend k b₁ hb₁ p hp) q (hend k' b₂ hb₂ q hq)
  let ext : (B : Set Bond) → (B → ℝ) → Cond := fun B v x j => if h : (x, j) ∈ B then v ⟨(x, j), h⟩ else 0
  have hext : ∀ B, Measurable (ext B) := fun B => by
    refine Measurable.of_eval fun x => Measurable.of_eval fun j => ?_
    by_cases h : (x, j) ∈ B
    · simp only [ext, dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [ext, dite_eq_right h]
      exact measurable_const
  have hres : ∀ (B : Set Bond) (k₀ : Fin K), bondsIn (A k₀) ⊆ B → ∀ c : Cond,
      condRestr (A k₀) (ext B fun b => c b.1.1 b.1.2) = condRestr (A k₀) c := by
    intro B k₀ hsub c
    funext x j
    unfold condRestr
    split_ifs with h
    · exact dite_eq_left (hsub (a := (x, j)) h)
    · rfl
  have h := hind.comp (φ := fun v => condRestr (A k) (ext B₁ v))
    (ψ := fun v (i : s) => condRestr (A i) (ext B₂ v)) ((measurable_condRestr _).comp (hext _))
    (Measurable.of_eval fun i => (measurable_condRestr _).comp (hext _))
  have e1 : (fun c : Cond => condRestr (A k) (ext B₁ fun b => c b.1.1 b.1.2)) = condRestr (A k) :=
    funext (hres B₁ k Set.Subset.rfl)
  have e2 : (fun (c : Cond) (i : s) => condRestr (A i) (ext B₂ fun b => c b.1.1 b.1.2)) =
      fun c (i : s) => condRestr (A i) c :=
    funext fun c => funext fun i => hres B₂ i (fun b hb => ⟨i, i.2, hb⟩) c
  rw [← e1, ← e2]
  exact h

/-- The motions of sets with disjoint vertex sets are independent: the families are disjoint. -/
lemma iIndepFun_noiseRestr {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hA : ∀ k k', k ≠ k' → ∀ x ∈ A k, ∀ y ∈ A k', (Rdep : ℝ) < Site.norm (x - y)) :
    iIndepFun (fun k => noiseRestr (M := M) (A k)) (Measure.infinitePi fun _ : LatticeDirection M => ν) := by
  classical
  refine iIndepFun_of_indepFun_rest fun k s hk => ?_
  let T : Set (LatticeDirection M) := dirsIn (A k)
  let T' : Set (LatticeDirection M) := {ι | ∃ k' ∈ s, ι ∈ dirsIn (A k')}
  have hdisj : Disjoint T T' := by
    refine Set.disjoint_left.2 fun ι h ⟨k', hk', h'⟩ => ?_
    have := hA k k' (fun e => hk (e ▸ hk')) _ (site_mem_of_mem_dirsIn h) _ (site_mem_of_mem_dirsIn h')
    have h0 : Site.norm 0 = 0 := by
      have : Site.toE 0 = 0 := by
        ext i
        simp [Site.toE]
      rw [Site.norm, this, norm_zero]
    rw [sub_self, h0] at this
    exact absurd this (not_lt.2 (Nat.cast_nonneg _))
  let ext : (U : Set (LatticeDirection M)) → (U → ℝ) → LatticeDirection M → ℝ :=
    fun U v ι => if h : ι ∈ U then v ⟨ι, h⟩ else 0
  have hext : ∀ U, Measurable (ext U) := fun U => by
    refine Measurable.of_eval fun ι => ?_
    by_cases h : ι ∈ U
    · simp only [ext, dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [ext, dite_eq_right h]
      exact measurable_const
  have hres : ∀ (U : Set (LatticeDirection M)) (k₀ : Fin K), dirsIn (A k₀) ⊆ U → ∀ w : LatticeDirection M → ℝ,
      noiseRestr (A k₀) (ext U fun i => w i) = noiseRestr (A k₀) w := by
    intro U k₀ hsub w
    funext ι
    unfold noiseRestr
    split_ifs with h
    · exact dite_eq_left (hsub h)
    · rfl
  have h := (indepFun_restrict_infinitePi (ν := ν) hdisj).comp (φ := fun v => noiseRestr (A k) (ext T v))
    (ψ := fun v (i : s) => noiseRestr (A i) (ext T' v)) ((measurable_noiseRestr _).comp (hext _))
    (Measurable.of_eval fun i => (measurable_noiseRestr _).comp (hext _))
  have e1 : (fun w => noiseRestr (A k) (ext T fun i => w i)) = noiseRestr (M := M) (A k) :=
    funext (hres T k Set.Subset.rfl)
  have e2 : (fun w (i : s) => noiseRestr (A i) (ext T' fun j => w j)) =
      fun w (i : s) => noiseRestr (M := M) (A i) w :=
    funext fun w => funext fun i => hres T' i (fun ι hι => ⟨i, i.2, hι⟩) w
  rw [← e1, ← e2]
  exact h

end QD.M11Inputs
