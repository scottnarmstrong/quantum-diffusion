module

public import QD.Lib.GoodHamSet
public import QD.Lib.BoundaryPositive
public import QD.Lib.MeasurableFrame

/-!
# Proposition 3.4: a Borel set of matrices with boundary values and positive `[Im G](E+i0)`

proof of Proposition 3.4. The conclusions of Proposition 3.4 are asserted for an arbitrary probability space
carrying `H`, so they are read on a Borel set of matrices. `cset t` is the set of good matrices
(`QD.Lib.ResolventLimit.Good`) whose entries are uniformly Cauchy on `[a, b]` as the height decreases
(`QD.Lib.GoodHamSet.cauchySet`, every pair of orbitals); on it the boundary values `bv` exist uniformly, are continuous, and are the
boundary blocks of every calculus. The matrix `[Im G](E+i0)` on a finite set `S` of sites is positive semidefinite
(`QD.Lib.BoundaryPositive`), so it is positive definite at every `E ∈ [a, b]` iff its determinant is bounded below on a countable
dense subset of `[a, b]` (compactness and continuity): the Borel set `posSet`.
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped ComplexOrder

namespace QD.Boundaryvalues

open QD.Lib.ResolventLimit QD.Lib.GoodHamSet

variable {M : ℕ}

/-- A family of maps into a product converges uniformly when each coordinate does. -/
theorem tendstoUniformlyOn_pi_of {ι β κ : Type*} {α : κ → Type*} [∀ k, UniformSpace (α k)] {p : Filter ι} {s : Set β}
    {F : ι → β → ∀ k, α k} {f : β → ∀ k, α k}
    (h : ∀ k, TendstoUniformlyOn (fun n x => F n x k) (fun x => f x k) p s) : TendstoUniformlyOn F f p s := by
  rw [tendstoUniformlyOn_iff_tendsto]
  rw [Pi.uniformity, tendsto_iInf]
  exact fun k => tendsto_comap_iff.2 ((tendstoUniformlyOn_iff_tendsto).1 (h k))

/-- The good matrices whose entries are uniformly Cauchy on every pair of orbitals. -/
def cset (t : ℕ → Set (ℝ × ℝ × ℝ)) : Set (Mat M) :=
  {h | QD.Lib.ResolventLimit.Good h} ∩ ⋂ p : (Site × Fin M) × (Site × Fin M), cauchySet {p.1, p.2} t

variable {a b : ℝ} {t : ℕ → Set (ℝ × ℝ × ℝ)}

lemma measurableSet_cset (ht : IsCauchyGrid a b t) : MeasurableSet (cset (M := M) t) :=
  measurableSet_good.inter (MeasurableSet.iInter fun _ => measurableSet_cauchySet ht _)

/-- The block `G_xy(E+i0)` of the boundary values of the entries. -/
noncomputable def bvBlock (h : Mat M) (x y : Site) (E : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun o o' => bv (x, o) (y, o') h E

variable (hSA : SelfAdjointResolvent.Stmt) (ht : IsCauchyGrid a b t) {h : Mat M}
include hSA ht

lemma tendsto_bv_entry (hh : h ∈ cset t) (p q : Site × Fin M) :
    TendstoUniformlyOn (fun η E => ent p q h (E, η)) (bv p q h) (𝓝[>] 0) (Set.Icc a b) ∧
      ContinuousOn (bv p q h) (Set.Icc a b) :=
  tendstoUniformlyOn_bv hSA ht hh.1 (Set.mem_iInter.1 hh.2 (p, q)) (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

lemma tendsto_block_entry (hh : h ∈ cset t) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) (x y : Site) (o o' : Fin M) :
    TendstoUniformlyOn (fun (η : ℝ) (E : ℝ) => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y o o')
      (fun E => bvBlock h x y E o o') (𝓝[>] 0) (Set.Icc a b) := by
  refine (tendsto_bv_entry hSA ht hh (x, o) (y, o')).1.congr ?_
  filter_upwards [self_mem_nhdsWithin] with η hη E _
  exact (block_apply_eq hh.1 hΦ x y o o' (ne_of_gt (Set.mem_Ioi.1 hη))).symm

lemma tendsto_block (hh : h ∈ cset t) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) (x y : Site) :
    TendstoUniformlyOn (fun (η : ℝ) (E : ℝ) => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y)
      (bvBlock h x y) (𝓝[>] 0) (Set.Icc a b) ∧ ContinuousOn (bvBlock h x y) (Set.Icc a b) :=
  ⟨tendstoUniformlyOn_pi_of fun o => tendstoUniformlyOn_pi_of fun o' => tendsto_block_entry hSA ht hh hΦ x y o o',
    continuousOn_pi.2 fun o => continuousOn_pi.2 fun o' => (tendsto_bv_entry hSA ht hh (x, o) (y, o')).2⟩

lemma isBoundaryBlock_bvBlock (hh : h ∈ cset t) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) (x y : Site) {E : ℝ} (hE : E ∈ Set.Icc a b) :
    IsBoundaryBlock Φ E x y (bvBlock h x y E) :=
  isBoundaryBlock_of_tendsto hh.1 hΦ fun o o' => (tendsto_bv_entry hSA ht hh (x, o) (y, o')).1.tendsto_at hE

omit hSA ht in
/-- `[Im G](E+i0)` on the sites of `S`, from the boundary values. -/
noncomputable def imBlock (h : Mat M) (S : Finset Site) (E : ℝ) : Matrix (S × Fin M) (S × Fin M) ℂ :=
  imBoundaryMatrix fun x y : S => bvBlock h x.1 y.1 E

lemma posSemidef_imBlock (hh : h ∈ cset t) (S : Finset Site) {E : ℝ} (hE : E ∈ Set.Icc a b) :
    (imBlock h S E).PosSemidef := by
  obtain ⟨Φ, hΦ⟩ := hh.1.exists_calculus
  exact QD.Lib.BoundaryPositive.posSemidef_of_isImBoundaryMatrix (E := E) (S := S) (P := imBlock h S E) hΦ
    ⟨fun x y => bvBlock h x.1 y.1 E, fun x y => isBoundaryBlock_bvBlock hSA ht hh hΦ x.1 y.1 hE, rfl⟩

lemma continuousOn_det (hh : h ∈ cset t) (S : Finset Site) :
    ContinuousOn (fun E => ‖(imBlock h S E).det‖) (Set.Icc a b) := by
  have hc : ContinuousOn (fun E => imBlock h S E) (Set.Icc a b) := by
    refine continuousOn_pi.2 fun p => continuousOn_pi.2 fun q => ?_
    have h1 := (tendsto_bv_entry hSA ht hh (p.1.1, p.2) (q.1.1, q.2)).2
    have h2 := (tendsto_bv_entry hSA ht hh (q.1.1, q.2) (p.1.1, p.2)).2
    exact continuousOn_const.mul (h1.sub h2.star)
  exact ((Continuous.matrix_det continuous_id).comp_continuousOn hc).norm

omit hSA ht in
open Classical in
/-- The boundary value of an entry on `cset t`, and `0` off it. -/
noncomputable def bvz (t : ℕ → Set (ℝ × ℝ × ℝ)) (E : ℝ) (p : (Site × Fin M) × (Site × Fin M)) (h : Mat M) : ℂ :=
  if h ∈ cset t then bv p.1 p.2 h E else 0

omit hSA ht in
lemma tendsto_inv_succ : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
    Eventually.of_forall fun k => Set.mem_Ioi.2 (by positivity)⟩

lemma measurable_bvz {E : ℝ} (hE : E ∈ Set.Icc a b) (p : (Site × Fin M) × (Site × Fin M)) :
    Measurable (bvz t E p) := by
  classical
  refine measurable_of_tendsto_metrizable
    (f := fun (k : ℕ) (h : Mat M) => if h ∈ cset t then ent p.1 p.2 h (E, ((k : ℝ) + 1)⁻¹) else 0)
    (fun k => Measurable.ite (measurableSet_cset ht) (measurable_ent p.1 p.2 (inv_pos.2 k.cast_add_one_pos).ne')
      measurable_const) (tendsto_pi_nhds.2 fun h => ?_)
  by_cases hh : h ∈ cset t
  · simp only [bvz, hh, ↓reduceIte]
    exact ((tendsto_bv_entry hSA ht hh p.1 p.2).1.tendsto_at hE).comp tendsto_inv_succ
  · simp only [bvz, hh, ↓reduceIte]
    exact tendsto_const_nhds

omit hSA ht in
/-- `[Im G](E+i0)` on `S` read from `bvz`. -/
noncomputable def imZ (t : ℕ → Set (ℝ × ℝ × ℝ)) (S : Finset Site) (E : ℝ) (h : Mat M) :
    Matrix (S × Fin M) (S × Fin M) ℂ :=
  imBoundaryMatrix fun x y : S => Matrix.of fun o o' => bvz t E ((x.1, o), (y.1, o')) h

omit hSA ht in
lemma imZ_eq (hh : h ∈ cset t) (S : Finset Site) (E : ℝ) : imZ t S E h = imBlock h S E := by
  classical
  ext p q
  simp only [imZ, imBlock, bvBlock, imBoundaryMatrix, bvz, hh, ↓reduceIte, Matrix.of_apply]

lemma measurable_det_imZ (S : Finset Site) {E : ℝ} (hE : E ∈ Set.Icc a b) :
    Measurable fun h : Mat M => ‖(imZ t S E h).det‖ := by
  have hm : Measurable (imZ (M := M) t S E) := QD.Lib.MeasurableFrame.measurable_matrix fun p q =>
    measurable_const.mul ((measurable_bvz hSA ht hE _).sub (continuous_star.measurable.comp (measurable_bvz hSA ht hE _)))
  exact ((Continuous.matrix_det continuous_id).measurable.comp hm).norm

omit hSA ht in
/-- The matrices whose `|det [Im G](E+i0)|` on `S` is bounded below on `D`. -/
def posSet (t : ℕ → Set (ℝ × ℝ × ℝ)) (D : Set ℝ) (S : Finset Site) : Set (Mat M) :=
  ⋃ n : ℕ, ⋂ E ∈ D, {h | ((n : ℝ) + 1)⁻¹ ≤ ‖(imZ t S E h).det‖}

lemma measurableSet_posSet {D : Set ℝ} (hD : D.Countable) (hDs : D ⊆ Set.Icc a b) (S : Finset Site) :
    MeasurableSet (posSet (M := M) t D S) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.biInter hD fun _ hE =>
    measurableSet_le measurable_const (measurable_det_imZ hSA ht S (hDs hE))

/-- **On `cset t`, membership in `posSet` gives positive definiteness** at every `E ∈ [a, b]`. -/
lemma posDef_of_mem_posSet (hh : h ∈ cset t) {D : Set ℝ} (hDs : D ⊆ Set.Icc a b) (hDd : Set.Icc a b ⊆ closure D)
    {S : Finset Site} (hp : h ∈ posSet t D S) : ∀ E ∈ Set.Icc a b, (imBlock h S E).PosDef := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hp
  have hle : ∀ E ∈ D, -‖(imBlock h S E).det‖ ≤ -((n : ℝ) + 1)⁻¹ := fun E hE => by
    have k : ((n : ℝ) + 1)⁻¹ ≤ ‖(imZ t S E h).det‖ := Set.mem_iInter₂.1 hn E hE
    rw [imZ_eq hh] at k
    exact neg_le_neg k
  intro E hE
  have h1 : -‖(imBlock h S E).det‖ ≤ -((n : ℝ) + 1)⁻¹ :=
    le_of_dense (continuousOn_det hSA ht hh S).neg hDs hDd hle E hE
  refine (posSemidef_imBlock hSA ht hh S hE).posDef_iff_det_ne_zero.2 fun h0 => ?_
  rw [h0, norm_zero, neg_zero] at h1
  have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  linarith

/-- **On `cset t`, positive definiteness at every `E ∈ [a, b]` gives membership in `posSet`.** -/
lemma mem_posSet_of_posDef (hh : h ∈ cset t) (hab : a ≤ b) {D : Set ℝ} (hDs : D ⊆ Set.Icc a b)
    {S : Finset Site} (hpd : ∀ E ∈ Set.Icc a b, (imBlock h S E).PosDef) : h ∈ posSet t D S := by
  obtain ⟨E₀, hE₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hab) (continuousOn_det hSA ht hh S)
  have hpos : 0 < ‖(imBlock h S E₀).det‖ :=
    norm_pos_iff.2 ((hpd E₀ hE₀).posSemidef.posDef_iff_det_ne_zero.1 (hpd E₀ hE₀))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  refine Set.mem_iUnion.2 ⟨n, Set.mem_iInter₂.2 fun E hE => ?_⟩
  change ((n : ℝ) + 1)⁻¹ ≤ ‖(imZ t S E h).det‖
  rw [imZ_eq hh, ← one_div]
  exact hn.le.trans (isMinOn_iff.1 hmin E (hDs hE))

end QD.Boundaryvalues
