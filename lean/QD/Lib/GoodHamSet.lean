module

public import QD.Lib.ResolventLimit
public import QD.Lib.DiagonalResolvent

/-!
# Library: Borel sets of matrices on which finitely many resolvent entries have uniform boundary values

proof of Proposition 3.4 and the proof of Proposition 19.4: a statement about an arbitrary probability space carrying `H` with
the
conditional law (H) needs the events it uses to be Borel sets of matrices. On the good matrices
(`QD.Lib.ResolventLimit.Good`) the entry `G_ab(E + iq)` of the resolvent is a measurable function of the matrix
(`QD.Lib.ResolventLimit.res`), continuous in `(E, q)` for `q > 0`. Two Borel sets, for a finite set `T` of orbitals and an
interval `[a, b]`, each defined by countably many conditions at countable dense sets of points:
* `cauchySet T t`: the entries are uniformly Cauchy as `q ↓ 0`; on it they converge uniformly on `[a, b]` to continuous boundary
  values `bv a b h`;
* `heightSet T s η e`: `|G_ab(E + iq) - G_ab(E + iη)| ≤ e` for `0 < q ≤ η`; on it the boundary values are within `e` of
  `G_ab(E + iη)`.
Every argument needing the resolvent takes `UnboundedSpectral.SelfAdjointResolvent.Stmt` as a hypothesis.
-/

@[expose] public section

open MeasureTheory UnboundedSpectral Filter Topology
open scoped InnerProductSpace

namespace QD.Lib.GoodHamSet

open QD.Lib.ResolventLimit

variable {M : ℕ}

/-- The point `E + iq` of the upper half-plane. -/
noncomputable def upper (E q : ℝ) : ℂ :=
  (E : ℂ) + (q : ℂ) * Complex.I

lemma upper_im (E q : ℝ) : (upper E q).im = q := by
  simp [upper]

lemma continuous_upper : Continuous fun p : ℝ × ℝ => upper p.1 p.2 := by
  unfold upper
  fun_prop

/-- The entry `G_ab(E + iq)` of the resolvent at `p = (E, q)`, as a function of the matrix. -/
noncomputable def ent (a b : Site × Fin M) (h : Mat M) (p : ℝ × ℝ) : ℂ :=
  res (upper p.1 p.2) a b h

lemma measurable_ent (a b : Site × Fin M) {p : ℝ × ℝ} (hp : p.2 ≠ 0) : Measurable fun h : Mat M => ent a b h p :=
  measurable_res (by rwa [upper_im]) a b

/-- A form of the calculus at `s ↦ (s - z)⁻¹` is continuous on the upper half-plane. -/
lemma continuousOn_form (hSA : SelfAdjointResolvent.Stmt) {A : Hil M →ₗ.[ℂ] Hil M}
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus A Φ) (u v : Hil M) :
    ContinuousOn (fun z : ℂ => ⟪u, Φ (fun s => ((s : ℂ) - z)⁻¹) v⟫_ℂ) {z : ℂ | 0 < z.im} := by
  intro z hz
  change 0 < z.im at hz
  set R : ℂ → Hil M →L[ℂ] Hil M := fun w => Φ fun s => ((s : ℂ) - w)⁻¹ with hR
  set c : ℝ := ‖u‖ * ‖v‖ + 1 with hc
  have hc0 : 0 < c := by positivity
  refine (Metric.continuousAt_iff.2 fun ε hε => ?_).continuousWithinAt
  refine ⟨min (z.im / 2) (ε * z.im ^ 2 / (4 * c)), lt_min (half_pos hz) (by positivity), fun {w} hw => ?_⟩
  have hw1 : dist w z < z.im / 2 := hw.trans_le (min_le_left _ _)
  have hw2 : dist w z < ε * z.im ^ 2 / (4 * c) := hw.trans_le (min_le_right _ _)
  have him : z.im / 2 < w.im := by
    have h := Complex.abs_im_le_norm (w - z)
    rw [← dist_eq_norm, Complex.sub_im] at h
    linarith only [h, hw1, abs_le.1 (le_refl |w.im - z.im|), neg_abs_le (w.im - z.im)]
  have hwpos : 0 < w.im := (half_pos hz).trans him
  obtain ⟨-, hnw, hid, -⟩ := QD.Lib.DiagonalResolvent.calculus_resolvent hSA hΦ hwpos.ne'
  obtain ⟨-, hnz, -, -⟩ := QD.Lib.DiagonalResolvent.calculus_resolvent hSA hΦ hz.ne'
  rw [abs_of_pos hwpos] at hnw
  rw [abs_of_pos hz] at hnz
  have hdiff : ‖R w - R z‖ ≤ dist w z * (2 / z.im ^ 2) := by
    rw [hid z hz.ne', norm_smul, ← dist_eq_norm]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) dist_nonneg
    have h1 : w.im⁻¹ ≤ 2 / z.im := by
      rw [inv_le_comm₀ hwpos (by positivity), inv_div]
      exact him.le
    calc ‖R w‖ * ‖R z‖ ≤ (2 / z.im) * z.im⁻¹ := mul_le_mul (hnw.trans h1) hnz (norm_nonneg _) (by positivity)
      _ = 2 / z.im ^ 2 := by field_simp
  rw [dist_eq_norm, ← inner_sub_right]
  change ‖⟪u, R w v - R z v⟫_ℂ‖ < ε
  rw [show R w v - R z v = (R w - R z) v from rfl]
  calc ‖⟪u, (R w - R z) v⟫_ℂ‖ ≤ ‖u‖ * (‖R w - R z‖ * ‖v‖) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    _ ≤ c * (dist w z * (2 / z.im ^ 2)) := by
        have h1 : ‖u‖ * (‖R w - R z‖ * ‖v‖) = (‖u‖ * ‖v‖) * ‖R w - R z‖ := by ring
        rw [h1]
        exact mul_le_mul (by linarith only) hdiff (norm_nonneg _) hc0.le
    _ < c * ((ε * z.im ^ 2 / (4 * c)) * (2 / z.im ^ 2)) := by
        refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hw2 (by positivity)) hc0
    _ = ε / 2 := by field_simp; ring
    _ < ε := half_lt_self hε

/-- On a good matrix, the entry of the resolvent is the form of every calculus. -/
lemma ent_eq {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus (hamOp h).closure Φ)
    (a b : Site × Fin M) {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    ent a b h p = ⟪basisVec a.1 a.2, Φ (fun s => ((s : ℂ) - upper p.1 p.2)⁻¹) (basisVec b.1 b.2)⟫_ℂ :=
  res_eq g hΦ (by rwa [upper_im]) a b

/-- On a good matrix, the entry of the resolvent is continuous in `(E, q)` for `q > 0`. -/
lemma continuousOn_ent (hSA : SelfAdjointResolvent.Stmt) {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) (a b : Site × Fin M) :
    ContinuousOn (ent a b h) {p : ℝ × ℝ | 0 < p.2} := by
  obtain ⟨Φ, hΦ⟩ := g.exists_calculus
  have hmaps : Set.MapsTo (fun p : ℝ × ℝ => upper p.1 p.2) {p : ℝ × ℝ | 0 < p.2} {z : ℂ | 0 < z.im} := by
    intro p hp
    change 0 < (upper p.1 p.2).im
    rwa [upper_im]
  refine ((continuousOn_form hSA hΦ (basisVec a.1 a.2) (basisVec b.1 b.2)).comp continuous_upper.continuousOn
    hmaps).congr fun p hp => ent_eq g hΦ a b (ne_of_gt hp)

/-- An inequality at a dense subset extends, by continuity, to the whole set. -/
lemma le_of_dense {X : Type*} [TopologicalSpace X] {f : X → ℝ} {U t : Set X} {c : ℝ} (hf : ContinuousOn f U)
    (htU : t ⊆ U) (hdense : U ⊆ closure t) (h : ∀ p ∈ t, f p ≤ c) : ∀ p ∈ U, f p ≤ c := by
  intro p hp
  have : (𝓝[t] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hdense hp)
  exact le_of_tendsto ((hf p hp).mono htU) (eventually_nhdsWithin_of_forall h)

/-! ### Uniform Cauchy property -/

/-- The region `[a, b] × (0, (m+1)⁻¹)²` of energies and two heights. -/
def region (a b : ℝ) (m : ℕ) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc a b ×ˢ (Set.Ioo 0 ((m : ℝ) + 1)⁻¹ ×ˢ Set.Ioo 0 ((m : ℝ) + 1)⁻¹)

/-- Countable dense subsets `t m` of the regions. -/
structure IsCauchyGrid (a b : ℝ) (t : ℕ → Set (ℝ × ℝ × ℝ)) : Prop where
  countable : ∀ m, (t m).Countable
  sub : ∀ m, t m ⊆ region a b m
  dense : ∀ m, region a b m ⊆ closure (t m)

lemma exists_cauchyGrid (a b : ℝ) : ∃ t, IsCauchyGrid a b t := by
  have h : ∀ m, ∃ s, s ⊆ region a b m ∧ s.Countable ∧ region a b m ⊆ closure s := fun m =>
    (TopologicalSpace.IsSeparable.of_separableSpace _).exists_countable_dense_subset
  choose t h1 h2 h3 using h
  exact ⟨t, h2, h1, h3⟩

/-- The matrices whose entries on `T` are uniformly Cauchy as the height decreases, read at the grid `t`. -/
def cauchySet (T : Finset (Site × Fin M)) (t : ℕ → Set (ℝ × ℝ × ℝ)) : Set (Mat M) :=
  {h | ∀ a ∈ T, ∀ b ∈ T, ∀ k : ℕ, ∃ m : ℕ, ∀ p ∈ t m,
    ‖ent a b h (p.1, p.2.1) - ent a b h (p.1, p.2.2)‖ ≤ ((k : ℝ) + 1)⁻¹}

lemma measurableSet_cauchySet {a b : ℝ} {t : ℕ → Set (ℝ × ℝ × ℝ)} (ht : IsCauchyGrid a b t) (T : Finset (Site × Fin M)) :
    MeasurableSet (cauchySet T t) := by
  have e : cauchySet T t = ⋂ x ∈ T, ⋂ y ∈ T, ⋂ k : ℕ, ⋃ m : ℕ, ⋂ p ∈ t m,
      {h : Mat M | ‖ent x y h (p.1, p.2.1) - ent x y h (p.1, p.2.2)‖ ≤ ((k : ℝ) + 1)⁻¹} := by
    ext h
    simp only [cauchySet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
  rw [e]
  refine MeasurableSet.biInter T.countable_toSet fun x _ => MeasurableSet.biInter T.countable_toSet fun y _ =>
    MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m => MeasurableSet.biInter (ht.countable m) fun p hp => ?_
  have h1 := measurable_ent (M := M) x y (p := (p.1, p.2.1)) (ht.sub m hp).2.1.1.ne'
  have h2 := measurable_ent (M := M) x y (p := (p.1, p.2.2)) (ht.sub m hp).2.2.1.ne'
  exact measurableSet_le (h1.sub h2).norm measurable_const

/-- **Entering the Cauchy set**: uniform convergence on `[a, b]` of the entries on `T`. -/
lemma mem_cauchySet {a b : ℝ} {t : ℕ → Set (ℝ × ℝ × ℝ)} (ht : IsCauchyGrid a b t) {T : Finset (Site × Fin M)}
    {h : Mat M} (H : ∀ x ∈ T, ∀ y ∈ T, ∃ F : ℝ → ℂ,
      TendstoUniformlyOn (fun q E => ent x y h (E, q)) F (𝓝[>] 0) (Set.Icc a b)) :
    h ∈ cauchySet T t := by
  intro x hx y hy k
  obtain ⟨F, hF⟩ := H x hx y hy
  have hε : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ / 2 := by positivity
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (Metric.tendstoUniformlyOn_iff.1 hF _ hε)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m, fun p hp => ?_⟩
  obtain ⟨hE, ⟨hq1, hq1'⟩, ⟨hq2, hq2'⟩⟩ := ht.sub m hp
  have hr : ((m : ℝ) + 1)⁻¹ < δ := by rwa [one_div] at hm
  have h1 := hsub ⟨hq1, hq1'.trans hr⟩ p.1 hE
  have h2 := hsub ⟨hq2, hq2'.trans hr⟩ p.1 hE
  rw [dist_eq_norm] at h1 h2
  have h3 := norm_sub_le_norm_sub_add_norm_sub (ent x y h (p.1, p.2.1)) (F p.1) (ent x y h (p.1, p.2.2))
  rw [norm_sub_rev (ent x y h (p.1, p.2.1)) (F p.1)] at h3
  linarith only [h1, h2, h3]

/-- The boundary value `G_ab(E + i0)`, as the limit along `q ↓ 0`. -/
noncomputable def bv (a b : Site × Fin M) (h : Mat M) (E : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun q => ent a b h (E, q)

/-- **The boundary values on the Cauchy set**: uniform convergence on `[a, b]`, and continuity of the limit. -/
theorem tendstoUniformlyOn_bv (hSA : SelfAdjointResolvent.Stmt) {a b : ℝ} {t : ℕ → Set (ℝ × ℝ × ℝ)}
    (ht : IsCauchyGrid a b t) {T : Finset (Site × Fin M)} {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) (hh : h ∈ cauchySet T t)
    {x y : Site × Fin M} (hx : x ∈ T) (hy : y ∈ T) :
    TendstoUniformlyOn (fun q E => ent x y h (E, q)) (bv x y h) (𝓝[>] 0) (Set.Icc a b) ∧
      ContinuousOn (bv x y h) (Set.Icc a b) := by
  set f : ℝ → ℝ → ℂ := fun q E => ent x y h (E, q) with hf
  -- the Cauchy bound at all energies and heights
  have hext : ∀ k : ℕ, ∃ m : ℕ, ∀ E ∈ Set.Icc a b, ∀ q ∈ Set.Ioo 0 ((m : ℝ) + 1)⁻¹, ∀ q' ∈ Set.Ioo 0 ((m : ℝ) + 1)⁻¹,
      ‖f q E - f q' E‖ ≤ ((k : ℝ) + 1)⁻¹ := by
    intro k
    obtain ⟨m, hm⟩ := hh x hx y hy k
    refine ⟨m, fun E hE q hq q' hq' => ?_⟩
    have hc : ContinuousOn (fun p : ℝ × ℝ × ℝ => ‖ent x y h (p.1, p.2.1) - ent x y h (p.1, p.2.2)‖) (region a b m) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => ent x y h (p.1, p.2.1)) (region a b m) :=
        (continuousOn_ent hSA g x y).comp (by fun_prop) fun p hp => hp.2.1.1
      have h2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => ent x y h (p.1, p.2.2)) (region a b m) :=
        (continuousOn_ent hSA g x y).comp (by fun_prop) fun p hp => hp.2.2.1
      exact (h1.sub h2).norm
    exact le_of_dense hc (ht.sub m) (ht.dense m) hm (E, q, q') ⟨hE, hq, hq'⟩
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ((k : ℝ) + 1)⁻¹ < ε := fun ε hε => by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact ⟨k, by rwa [one_div] at hk⟩
  -- the pointwise limit
  have hlim : ∀ E ∈ Set.Icc a b, Tendsto (fun q => f q E) (𝓝[>] 0) (𝓝 (bv x y h E)) := by
    intro E hE
    have hc : Cauchy (map (fun q => f q E) (𝓝[>] 0)) := by
      refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
      obtain ⟨k, hk⟩ := hsmall ε hε
      obtain ⟨m, hm⟩ := hext k
      refine ⟨(fun q => f q E) '' Set.Ioo 0 ((m : ℝ) + 1)⁻¹, image_mem_map (Ioo_mem_nhdsGT (by positivity)), ?_⟩
      rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
      rw [dist_eq_norm]
      exact (hm E hE q hq q' hq').trans_lt hk
    obtain ⟨B, hB⟩ := CompleteSpace.complete hc
    exact tendsto_nhds_limUnder ⟨B, hB⟩
  have hunif : TendstoUniformlyOn f (bv x y h) (𝓝[>] 0) (Set.Icc a b) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := hsmall ε hε
    obtain ⟨m, hm⟩ := hext k
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity)] with q hq E hE
    rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt ?_ hk
    refine le_of_tendsto (((hlim E hE).const_sub (f q E)).norm) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity)] with q' hq'
    exact hm E hE q hq q' hq'
  refine ⟨hunif, hunif.continuousOn (eventually_nhdsWithin_of_forall fun q hq => ?_).frequently⟩
  exact (continuousOn_ent hSA g x y).comp (Continuous.continuousOn (by fun_prop)) fun _ _ => Set.mem_Ioi.1 hq

/-! ### Closeness to a fixed height -/

/-- Countable dense subsets of `[a, b] × (0, η]`. -/
structure IsHeightGrid (a b η : ℝ) (s : Set (ℝ × ℝ)) : Prop where
  countable : s.Countable
  sub : s ⊆ Set.Icc a b ×ˢ Set.Ioc 0 η
  dense : Set.Icc a b ×ˢ Set.Ioc 0 η ⊆ closure s

lemma exists_heightGrid (a b η : ℝ) : ∃ s, IsHeightGrid a b η s := by
  obtain ⟨s, h1, h2, h3⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (Set.Icc a b ×ˢ Set.Ioc 0 η)).exists_countable_dense_subset
  exact ⟨s, h2, h1, h3⟩

/-- The matrices whose entries on `T` move by at most `e` between the heights `q ≤ η` and `η`, read at the grid `s`. -/
def heightSet (T : Finset (Site × Fin M)) (s : Set (ℝ × ℝ)) (η e : ℝ) : Set (Mat M) :=
  {h | ∀ a ∈ T, ∀ b ∈ T, ∀ p ∈ s, ‖ent a b h p - ent a b h (p.1, η)‖ ≤ e}

lemma measurableSet_heightSet {a b η : ℝ} (hη : 0 < η) {s : Set (ℝ × ℝ)} (hs : IsHeightGrid a b η s)
    (T : Finset (Site × Fin M)) (e : ℝ) : MeasurableSet (heightSet T s η e) := by
  have eq : heightSet T s η e = ⋂ x ∈ T, ⋂ y ∈ T, ⋂ p ∈ s,
      {h : Mat M | ‖ent x y h p - ent x y h (p.1, η)‖ ≤ e} := by
    ext h
    simp only [heightSet, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [eq]
  refine MeasurableSet.biInter T.countable_toSet fun x _ => MeasurableSet.biInter T.countable_toSet fun y _ =>
    MeasurableSet.biInter hs.countable fun p hp => ?_
  have h1 := measurable_ent (M := M) x y (hs.sub hp).2.1.ne'
  have h2 := measurable_ent (M := M) x y (p := (p.1, η)) hη.ne'
  exact measurableSet_le (h1.sub h2).norm measurable_const

/-- **Entering the height set**: the bound at all energies of `[a, b]` and heights in `(0, η]`. -/
lemma mem_heightSet {a b η e : ℝ} {s : Set (ℝ × ℝ)} (hs : IsHeightGrid a b η s) {T : Finset (Site × Fin M)} {h : Mat M}
    (H : ∀ x ∈ T, ∀ y ∈ T, ∀ E ∈ Set.Icc a b, ∀ q ∈ Set.Ioc 0 η, ‖ent x y h (E, q) - ent x y h (E, η)‖ ≤ e) :
    h ∈ heightSet T s η e :=
  fun x hx y hy p hp => H x hx y hy p.1 (hs.sub hp).1 p.2 (hs.sub hp).2

/-- **The bound on the height set**, at all energies of `[a, b]` and heights in `(0, η]`. -/
lemma le_of_mem_heightSet (hSA : SelfAdjointResolvent.Stmt) {a b η e : ℝ} (hη : 0 < η) {s : Set (ℝ × ℝ)}
    (hs : IsHeightGrid a b η s) {T : Finset (Site × Fin M)} {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) (hh : h ∈ heightSet T s η e)
    {x y : Site × Fin M} (hx : x ∈ T) (hy : y ∈ T) {E q : ℝ} (hE : E ∈ Set.Icc a b) (hq : q ∈ Set.Ioc 0 η) :
    ‖ent x y h (E, q) - ent x y h (E, η)‖ ≤ e := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => ‖ent x y h p - ent x y h (p.1, η)‖) (Set.Icc a b ×ˢ Set.Ioc 0 η) := by
    have h1 : ContinuousOn (ent x y h) (Set.Icc a b ×ˢ Set.Ioc 0 η) :=
      (continuousOn_ent hSA g x y).mono fun p hp => hp.2.1
    have h2 : ContinuousOn (fun p : ℝ × ℝ => ent x y h (p.1, η)) (Set.Icc a b ×ˢ Set.Ioc 0 η) :=
      (continuousOn_ent hSA g x y).comp (by fun_prop) fun _ _ => hη
    exact (h1.sub h2).norm
  exact le_of_dense hc hs.sub hs.dense (hh x hx y hy) (E, q) ⟨hE, hq⟩

/-- The boundary value is within `e` of the entry at the height `η` when all lower heights are. -/
lemma norm_bv_sub_le {x y : Site × Fin M} {h : Mat M} {E η e : ℝ} (hη : 0 < η)
    (hlim : Tendsto (fun q => ent x y h (E, q)) (𝓝[>] 0) (𝓝 (bv x y h E)))
    (H : ∀ q ∈ Set.Ioc 0 η, ‖ent x y h (E, q) - ent x y h (E, η)‖ ≤ e) :
    ‖bv x y h E - ent x y h (E, η)‖ ≤ e := by
  refine le_of_tendsto ((hlim.sub_const _).norm) ?_
  filter_upwards [Ioc_mem_nhdsGT hη] with q hq using H q hq

/-! ### Boundary blocks -/

/-- The entry of a resolvent block of a calculus is the entry of the resolvent of the matrix. -/
lemma block_apply_eq {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) (x y : Site) (o o' : Fin M) {E q : ℝ} (hq : q ≠ 0) :
    latticeResolventBlock Φ ((E : ℂ) + (q : ℂ) * Complex.I) x y o o' = ent (x, o) (y, o') h (E, q) := by
  rw [ent_eq g hΦ _ _ (p := (E, q)) hq]
  rfl

/-- Limits of the entries on a good matrix are the boundary blocks of every calculus. -/
lemma isBoundaryBlock_of_tendsto {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) {E : ℝ} {x y : Site} {B : Matrix (Fin M) (Fin M) ℂ}
    (hB : ∀ o o' : Fin M, Tendsto (fun q => ent (x, o) (y, o') h (E, q)) (𝓝[>] 0) (𝓝 (B o o'))) :
    IsBoundaryBlock Φ E x y B := by
  refine tendsto_pi_nhds.2 fun o => tendsto_pi_nhds.2 fun o' => ?_
  refine (hB o o').congr' (eventually_nhdsWithin_of_forall fun q hq => ?_)
  exact (block_apply_eq g hΦ x y o o' (ne_of_gt (Set.mem_Ioi.1 hq))).symm

end QD.Lib.GoodHamSet
