module

public import QD.Proofs.LagEventClaim.TwoSite
public import QD.Lib.ResolventLimit
public import QD.Lib.BranchRegularity.ClosedBounds
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-!
# Claim `LagEventClaim`: a measurable set of matrices on which (18.21) holds (§18.5)

The matrices are good (`QD.Lib.ResolventLimit.Good`), the blocks between the sources move little below the heights `η_i`
((15.2) at all the later levels), and the diagonal boundary blocks at a countable dense set of energies satisfy the two Loewner
bounds (15.3). This set is Borel, so that it can be integrated against the conditional law (H).
-/

@[expose] public section

open MeasureTheory UnboundedSpectral Filter Topology
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate ComplexOrder

namespace QD.LagEventClaim

open QD.Lib.ResolventLimit

variable {M : ℕ}

/-- The block `(x, y)` of the resolvent `(h - z)⁻¹`, as a function of the matrix alone. -/
noncomputable def blk (x y : Site) (h : Mat M) (z : ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun o o' => res z (x, o) (y, o') h

/-- The block at the energy and height `p`. -/
noncomputable def blkAt (x y : Site) (h : Mat M) (p : ℝ × ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  blk x y h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)

/-- The boundary block at the energy `E` as the limit along the heights `η n`, as a function of the matrix alone. -/
noncomputable def limBlk (η : ℕ → ℝ) (x y : Site) (h : Mat M) (E : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun o o' => limUnder atTop fun n => res ((E : ℂ) + (η n : ℂ) * Complex.I) (x, o) (y, o') h

/-- The two Loewner bounds `lo ⪯ Im B ⪯ hi`. -/
def Bounded2 (lo hi : ℝ) (B : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  (matImPart B - ((lo : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
    (((hi : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart B).PosSemidef

lemma isClosed_bounded2 (lo hi : ℝ) : IsClosed {B : Matrix (Fin M) (Fin M) ℂ | Bounded2 lo hi B} := by
  have h : Continuous fun B : Matrix (Fin M) (Fin M) ℂ => matImPart B := by
    unfold matImPart
    fun_prop
  exact (QD.Lib.BranchRegularity.isClosed_posSemidef.preimage (h.sub continuous_const)).inter
    (QD.Lib.BranchRegularity.isClosed_posSemidef.preimage (continuous_const.sub h))

lemma blk_eq {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus (hamOp h).closure Φ)
    {z : ℂ} (hz : z.im ≠ 0) (x y : Site) : blk x y h z = latticeResolventBlock Φ z x y := by
  ext o o'
  exact res_eq g hΦ hz (x, o) (y, o')

lemma continuousOn_blkAt {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) (x y : Site) :
    ContinuousOn (blkAt x y h) {p : ℝ × ℝ | 0 < p.2} := by
  obtain ⟨Φ, hΦ⟩ := g.exists_calculus
  have hz : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by fun_prop
  have hm : Set.MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) {p : ℝ × ℝ | 0 < p.2} {z : ℂ | 0 < z.im} :=
    fun p hp => by simpa using hp
  refine continuousOn_pi.2 fun o => continuousOn_pi.2 fun o' => ?_
  refine ((continuousOn_resolvent_form hΦ (basisVec x o) (basisVec y o')).comp hz.continuousOn hm).congr fun p hp => ?_
  exact res_eq g hΦ (ne_of_gt (hm hp)) (x, o) (y, o')

/-- The data of the set: heights `η i`, errors `e i`, countable dense sets of energies and heights, the sources, the bounds. -/
structure Data where
  /-- The lower end of the bulk interval. -/
  a : ℝ
  /-- The upper end of the bulk interval. -/
  b : ℝ
  /-- The heights. -/
  η : ℕ → ℝ
  /-- The errors at the heights. -/
  e : ℕ → ℝ
  /-- Dense sets of pairs (energy, height). -/
  t : ℕ → Set (ℝ × ℝ)
  /-- A dense set of energies. -/
  D : Set ℝ
  /-- The sources. -/
  S : Finset Site
  /-- The lower bound. -/
  lo : ℝ
  /-- The upper bound. -/
  hi : ℝ

/-- The conditions on the data. -/
structure Data.IsValid (d : Data) : Prop where
  η_pos : ∀ i, 0 < d.η i
  η_lim : Tendsto d.η atTop (𝓝 0)
  e_lim : Tendsto d.e atTop (𝓝 0)
  t_count : ∀ i, (d.t i).Countable
  t_sub : ∀ i, d.t i ⊆ Set.Icc d.a d.b ×ˢ Set.Ioc 0 (d.η i)
  t_dense : ∀ i, Set.Icc d.a d.b ×ˢ Set.Ioc 0 (d.η i) ⊆ closure (d.t i)
  D_count : d.D.Countable
  D_sub : d.D ⊆ Set.Icc d.a d.b
  D_dense : Set.Icc d.a d.b ⊆ closure d.D

/-- The set of matrices. -/
def Data.set (d : Data) (M : ℕ) : Set (Mat M) :=
  {h | QD.Lib.ResolventLimit.Good h ∧
    (∀ x ∈ d.S, ∀ y ∈ d.S, ∀ i, ∀ p ∈ d.t i, ‖blkAt x y h p - blkAt x y h (p.1, d.η i)‖ ≤ d.e i) ∧
    ∀ x ∈ d.S, ∀ E ∈ d.D, Bounded2 d.lo d.hi (limBlk d.η x x h E)}

lemma measurableSet_data {d : Data} (hd : d.IsValid) : MeasurableSet (d.set M) := by
  have hent : ∀ (x y : Site) (p : ℝ × ℝ), 0 < p.2 →
      Measurable fun h : Mat M => fun o o' : Fin M => blkAt x y h p o o' := by
    intro x y p hp
    refine measurable_pi_iff.2 fun o => measurable_pi_iff.2 fun o' => measurable_res ?_ (x, o) (y, o')
    simpa using hp.ne'
  have hlim : ∀ (x y : Site) (E : ℝ), Measurable fun h : Mat M => fun o o' : Fin M => limBlk d.η x y h E o o' := by
    intro x y E
    refine measurable_pi_iff.2 fun o => measurable_pi_iff.2 fun o' => ?_
    refine (StronglyMeasurable.limUnder fun n => (measurable_res ?_ (x, o) (y, o')).stronglyMeasurable).measurable
    simpa using (hd.η_pos n).ne'
  have h1 : MeasurableSet {h : Mat M |
      ∀ x ∈ d.S, ∀ y ∈ d.S, ∀ i, ∀ p ∈ d.t i, ‖blkAt x y h p - blkAt x y h (p.1, d.η i)‖ ≤ d.e i} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.biInter d.S.countable_toSet fun x _ => MeasurableSet.biInter d.S.countable_toSet fun y _ =>
      MeasurableSet.iInter fun i => MeasurableSet.biInter (hd.t_count i) fun p hp => ?_
    have hc : IsClosed {A : (Fin M → Fin M → ℂ) × (Fin M → Fin M → ℂ) |
        ‖(Matrix.of A.1 : Matrix (Fin M) (Fin M) ℂ) - Matrix.of A.2‖ ≤ d.e i} :=
      isClosed_le ((continuous_fst.sub continuous_snd : Continuous fun A : Matrix (Fin M) (Fin M) ℂ ×
        Matrix (Fin M) (Fin M) ℂ => A.1 - A.2).norm) continuous_const
    exact ((hent x y p (hd.t_sub i hp).2.1).prodMk (hent x y (p.1, d.η i) (hd.η_pos i))) hc.measurableSet
  have h2 : MeasurableSet {h : Mat M | ∀ x ∈ d.S, ∀ E ∈ d.D, Bounded2 d.lo d.hi (limBlk d.η x x h E)} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.biInter d.S.countable_toSet fun x _ => MeasurableSet.biInter hd.D_count fun E _ => ?_
    have hc : IsClosed {A : Fin M → Fin M → ℂ | Bounded2 d.lo d.hi (Matrix.of A)} := isClosed_bounded2 d.lo d.hi
    exact hlim x x E hc.measurableSet
  exact measurableSet_good.inter (h1.inter h2)

/-- The inequality at the dense set of pairs holds at all pairs. -/
lemma Data.extend {d : Data} (hd : d.IsValid) {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {x y : Site} {i : ℕ}
    (H : ∀ p ∈ d.t i, ‖blkAt x y h p - blkAt x y h (p.1, d.η i)‖ ≤ d.e i) {E q : ℝ} (hE : E ∈ Set.Icc d.a d.b)
    (hq : q ∈ Set.Ioc 0 (d.η i)) : ‖blkAt x y h (E, q) - blkAt x y h (E, d.η i)‖ ≤ d.e i := by
  set s : Set (ℝ × ℝ) := Set.Icc d.a d.b ×ˢ Set.Ioc 0 (d.η i) with hs
  have hF : ContinuousOn (fun p : ℝ × ℝ => ‖blkAt x y h p - blkAt x y h (p.1, d.η i)‖) s := by
    have h1 : ContinuousOn (blkAt x y h) s := (continuousOn_blkAt g x y).mono fun p hp => hp.2.1
    have h2 : ContinuousOn (fun p : ℝ × ℝ => blkAt x y h (p.1, d.η i)) s :=
      (continuousOn_blkAt g x y).comp (continuous_fst.prodMk continuous_const).continuousOn fun p _ => hd.η_pos i
    exact (h1.sub h2).norm
  have hp : ((E, q) : ℝ × ℝ) ∈ s := ⟨hE, hq⟩
  have : (𝓝[d.t i] ((E, q) : ℝ × ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd.t_dense i hp)
  refine le_of_tendsto (x := 𝓝[d.t i] ((E, q) : ℝ × ℝ)) ((hF _ hp).mono (hd.t_sub i)) ?_
  exact eventually_nhdsWithin_of_forall H

/-- **The boundary blocks on the set**: they exist as limits `η ↓ 0`, are the limits along the heights, and are continuous in
the energy. -/
lemma Data.boundary {d : Data} (hd : d.IsValid) {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {x y : Site}
    (H : ∀ i, ∀ p ∈ d.t i, ‖blkAt x y h p - blkAt x y h (p.1, d.η i)‖ ≤ d.e i) :
    (∀ E ∈ Set.Icc d.a d.b, Tendsto (fun q : ℝ => blkAt x y h (E, q)) (𝓝[>] 0) (𝓝 (limBlk d.η x y h E))) ∧
      ContinuousOn (limBlk d.η x y h) (Set.Icc d.a d.b) := by
  have he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, d.e i < ε := fun ε hε => hd.e_lim.eventually_lt_const hε
  have hη : Tendsto d.η atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hd.η_lim, Eventually.of_forall hd.η_pos⟩
  have key : ∀ E ∈ Set.Icc d.a d.b, Tendsto (fun q : ℝ => blkAt x y h (E, q)) (𝓝[>] 0) (𝓝 (limBlk d.η x y h E)) ∧
      ∀ i, ‖limBlk d.η x y h E - blkAt x y h (E, d.η i)‖ ≤ d.e i := by
    intro E hE
    have hc : Cauchy (map (fun q : ℝ => blkAt x y h (E, q)) (𝓝[>] 0)) := by
      refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
      obtain ⟨i, hi⟩ := (he (ε / 2) (half_pos hε)).exists
      refine ⟨(fun q : ℝ => blkAt x y h (E, q)) '' Set.Ioc 0 (d.η i), image_mem_map (Ioc_mem_nhdsGT (hd.η_pos i)), ?_⟩
      rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
      rw [dist_eq_norm]
      have h1 := Data.extend hd g (H i) hE hq
      have h2 := Data.extend hd g (H i) hE hq'
      have h3 := norm_sub_le_norm_sub_add_norm_sub (blkAt x y h (E, q)) (blkAt x y h (E, d.η i)) (blkAt x y h (E, q'))
      rw [norm_sub_rev (blkAt x y h (E, d.η i))] at h3
      linarith only [h1, h2, h3, hi]
    obtain ⟨B, hB⟩ := CompleteSpace.complete hc
    have hB' : Tendsto (fun q : ℝ => blkAt x y h (E, q)) (𝓝[>] 0) (𝓝 B) := hB
    have hBlim : limBlk d.η x y h E = B := by
      ext o o'
      have h1 : Tendsto (fun n => blkAt x y h (E, d.η n) o o') atTop (𝓝 (B o o')) :=
        tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hB'.comp hη) o) o'
      exact h1.limUnder_eq
    rw [hBlim]
    refine ⟨hB', fun i => le_of_tendsto ((hB'.sub_const _).norm) ?_⟩
    filter_upwards [Ioc_mem_nhdsGT (hd.η_pos i)] with q hq
    exact Data.extend hd g (H i) hE hq
  refine ⟨fun E hE => (key E hE).1, ?_⟩
  have hu : TendstoUniformlyOn (fun i E => blkAt x y h (E, d.η i)) (limBlk d.η x y h) atTop (Set.Icc d.a d.b) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [he ε hε] with i hi E hE
    rw [dist_eq_norm]
    exact lt_of_le_of_lt ((key E hE).2 i) hi
  refine hu.continuousOn (Eventually.of_forall fun i => ?_).frequently
  exact (continuousOn_blkAt g x y).comp (continuous_id.prodMk continuous_const).continuousOn fun E _ => hd.η_pos i

/-- **(18.21) on the set**, for every calculus: the boundary blocks exist and satisfy the bounds. -/
lemma Data.conclusion {d : Data} (hd : d.IsValid) {h : Mat M} (hh : h ∈ d.set M) (hhi : 0 < d.hi)
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus (hamOp h).closure Φ) {E : ℝ} (hE : E ∈ Set.Icc d.a d.b)
    {x y : Site} (hx : x ∈ d.S) (hy : y ∈ d.S) :
    ∃ Bxx Bxy Byx : Matrix (Fin M) (Fin M) ℂ,
      IsBoundaryBlock Φ E x x Bxx ∧ IsBoundaryBlock Φ E x y Bxy ∧ IsBoundaryBlock Φ E y x Byx ∧
        Bounded2 d.lo d.hi Bxx ∧ matOpNorm ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ)) ≤ d.hi := by
  obtain ⟨g, hc, hD⟩ := hh
  have hb : ∀ s ∈ d.S, ∀ s' ∈ d.S, IsBoundaryBlock Φ E s s' (limBlk d.η s s' h E) := by
    intro s hs s' hs'
    refine ((Data.boundary hd g (hc s hs s' hs')).1 E hE).congr' ?_
    refine eventually_nhdsWithin_of_forall fun q hq => blk_eq g hΦ ?_ s s'
    simpa using ne_of_gt hq
  have hdiag : ∀ s ∈ d.S, Bounded2 d.lo d.hi (limBlk d.η s s h E) := by
    intro s hs
    have : (𝓝[d.D] E).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd.D_dense hE)
    have ht : Tendsto (limBlk d.η s s h) (𝓝[d.D] E) (𝓝 (limBlk d.η s s h E)) :=
      ((Data.boundary hd g (hc s hs s hs)).2 E hE).mono hd.D_sub
    exact (isClosed_bounded2 d.lo d.hi).mem_of_tendsto ht (eventually_nhdsWithin_of_forall (hD s hs))
  refine ⟨_, _, _, hb x hx x hx, hb x hx y hy, hb y hy x hx, hdiag x hx, ?_⟩
  exact offdiag_norm_le hhi (hdiag x hx).2 (hdiag y hy).2
    (two_site_boundary hΦ (hb x hx x hx) (hb x hx y hy) (hb y hy x hx) (hb y hy y hy))

/-- What (15.2) at the level `i` about the source `x` and, at the first level, the diagonal estimate of (15.3) say. -/
def Data.Ev (d : Data) (x : Site) (i : ℕ) (h : Mat M) : Prop :=
  ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp h).closure Φ →
    (∀ E ∈ Set.Icc d.a d.b, ∀ y ∈ d.S, ∀ q ∈ Set.Ioc 0 (d.η i),
      ‖latticeResolventBlock Φ ((E : ℂ) + (q : ℂ) * Complex.I) x y -
        latticeResolventBlock Φ ((E : ℂ) + (d.η i : ℂ) * Complex.I) x y‖ ≤ d.e i) ∧
    (i = 0 → ∀ E ∈ Set.Icc d.a d.b, (∃ B, IsBoundaryBlock Φ E x x B) ∧
      ∀ B, IsBoundaryBlock Φ E x x B → Bounded2 d.lo d.hi B)

/-- **Entering the set**: a good matrix satisfying (15.2) at all the levels and the diagonal bounds at the first. -/
lemma Data.mem {d : Data} (hd : d.IsValid) {h : Mat M} (g : QD.Lib.ResolventLimit.Good h)
    (H : ∀ x ∈ d.S, ∀ i, d.Ev x i h) :
    h ∈ d.set M := by
  obtain ⟨Φ, hΦ⟩ := g.exists_calculus
  have hbl : ∀ (s s' : Site) (E q : ℝ), 0 < q →
      blkAt s s' h (E, q) = latticeResolventBlock Φ ((E : ℂ) + (q : ℂ) * Complex.I) s s' :=
    fun s s' E q hq => blk_eq g hΦ (by simpa using hq.ne') s s'
  have hc : ∀ x ∈ d.S, ∀ y ∈ d.S, ∀ i, ∀ p ∈ d.t i, ‖blkAt x y h p - blkAt x y h (p.1, d.η i)‖ ≤ d.e i := by
    intro x hx y hy i p hp
    obtain ⟨hE, hq⟩ := hd.t_sub i hp
    have e := hbl x y p.1 p.2 hq.1
    rw [show ((p.1, p.2) : ℝ × ℝ) = p from rfl] at e
    rw [e, hbl x y p.1 _ (hd.η_pos i)]
    exact (H x hx i Φ hΦ).1 _ hE y hy _ hq
  refine ⟨g, hc, fun x hx E hE => ?_⟩
  obtain ⟨⟨B, hB⟩, hbd⟩ := (H x hx 0 Φ hΦ).2 rfl E (hd.D_sub hE)
  have h1 := (Data.boundary hd g (hc x hx x hx)).1 E (hd.D_sub hE)
  have h2 : Tendsto (fun q : ℝ => blkAt x x h (E, q)) (𝓝[>] 0) (𝓝 B) := by
    refine hB.congr' (eventually_nhdsWithin_of_forall fun q hq => ?_)
    exact (hbl x x E q hq).symm
  rw [tendsto_nhds_unique h1 h2]
  exact hbd B hB

end QD.LagEventClaim
