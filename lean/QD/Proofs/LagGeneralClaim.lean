module

public import QD.Statements.M13.LagGeneralClaim
public import QD.Statements.M10.PBoundary
public import QD.Statements.Exist.ExistLag
public import QD.Statements.Exist.ExistLevel
public import QD.Statements.M10.ManycentersClaim
public import QD.Lib.HeightLimits
public import QD.Lib.BrownianExists
public import QD.Lib.BoundaryLevels
public import QD.Lib.ResponseWeight
public import QD.Lib.M9CellsShared
public import QD.Lib.Walk
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proof of claim `LagGeneralClaim` (the boundary matrix `Y₀` exists), §18, §18.5, proof of Corollary 19.5

The claim asserts, with high probability, the existence of the boundary blocks `G_{xy}(E+i0)` on the balls of radius `l + 1`
about the centres `|x₀| ≤ C_supp r`. Only `ManycentersClaim` is used: Proposition 15.2 at the finitely many sources of a box
of side
`O(r)`, with exponent `3`, at a level `k` with `J_k ≥ r` and at all the later ones. The height bounds of (15.2) at all
these levels give a Borel set of matrices (`QD.Lib.GoodHamSet.heightSet`) on which the boundary blocks exist
(`QD.Lib.HeightLimits`), and this set is integrated against the conditional law (H). The block bounds of the same event about
the source `0` give the logarithmic growth of the entries, hence essential self-adjointness. The inputs Proposition 15.2,
`ExistLag` and `ExistLevel` are not needed: no particular level has to be taken.
-/

@[expose] public section

open MeasureTheory UnboundedSpectral Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal

namespace QD.LagGeneralClaim

open QD.Lib.ResolventLimit QD.Lib.GoodHamSet

variable {M : ℕ}

/-- The cube of side `n` about the origin contains the sites with `2|u|_∞ + 3 ≤ n`. -/
lemma mem_cube_zero {u : Site} {n : ℕ} (h : 2 * supDist u 0 + 3 ≤ n) :
    u ∈ cubeCenteredAt (fun i => (((0 : Site) i : ℤ) : ℝ)) n := by
  have hi : ∀ i, |u i| ≤ (supDist u 0 : ℤ) := by
    intro i
    have h1 : (u i - (0 : Site) i).natAbs ≤ supDist u 0 := Finset.le_sup (f := fun j => (u j - (0 : Site) j).natAbs)
      (Finset.mem_univ i)
    rw [Pi.zero_apply, sub_zero] at h1
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1
  have hn : 2 * (supDist u 0 : ℤ) + 3 ≤ n := by exact_mod_cast h
  have hnR : 2 * (supDist u 0 : ℝ) + 3 ≤ n := by exact_mod_cast h
  have hfl : ∀ i : Fin 3, ⌊(((0 : Site) i : ℤ) : ℝ) - ((n : ℝ) - 1) / 2⌋ ≤ -(supDist u 0 : ℤ) - 1 ∧
      (supDist u 0 : ℤ) - n + 1 ≤ ⌊(((0 : Site) i : ℤ) : ℝ) - ((n : ℝ) - 1) / 2⌋ := by
    intro i
    rw [Pi.zero_apply, Int.cast_zero, zero_sub]
    constructor
    · refine Int.floor_le_iff.2 ?_
      push_cast
      linarith only [hnR]
    · refine Int.le_floor.2 ?_
      push_cast
      linarith only [hnR]
  unfold cubeCenteredAt cube box
  rw [Finset.mem_Icc]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h1 := (abs_le.1 (hi i)).1
    have h2 := (hfl i).1
    change ⌊(((0 : Site) i : ℤ) : ℝ) - ((n : ℝ) - 1) / 2⌋ - 1 + 1 ≤ u i
    omega
  · have h1 := (abs_le.1 (hi i)).2
    have h2 := (hfl i).2
    change u i ≤ ⌊(((0 : Site) i : ℤ) : ℝ) - ((n : ℝ) - 1) / 2⌋ - 1 + n
    omega

/-- The logarithm of the side `⌈J^{40}⌉` of the first cube containing a site is at most a multiple of the logarithm of its
distance to the origin. -/
lemma exists_level_log_le {J : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hJ1 : ∀ i, 1 ≤ J i) (hJ : ∀ i, J (i + 1) = J i ^ B)
    (hJt : Tendsto J atTop atTop) (k : ℕ) :
    ∃ K : ℝ, ∀ m : ℕ, ∃ i, k ≤ i ∧ 2 * m + 3 ≤ ⌈J i ^ (40 : ℝ)⌉₊ ∧
      Real.log ⌈J i ^ (40 : ℝ)⌉₊ ≤ K * Real.log (2 + max 1 (m : ℝ)) := by
  set c : ℝ := Real.log ⌈J k ^ (40 : ℝ)⌉₊ with hc
  have hc0 : 0 ≤ c := Real.log_natCast_nonneg _
  refine ⟨c + 1 + 2 * B, fun m => ?_⟩
  have hex : ∃ i, k ≤ i ∧ 2 * m + 3 ≤ ⌈J i ^ (40 : ℝ)⌉₊ := by
    have ht : Tendsto (fun i => ⌈J i ^ (40 : ℝ)⌉₊) atTop atTop :=
      tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 40)).comp hJt)
    exact ((eventually_ge_atTop k).and (ht.eventually_ge_atTop _)).exists
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  set L : ℝ := Real.log (2 + max 1 (m : ℝ)) with hL
  have hm1 : (1 : ℝ) ≤ max 1 (m : ℝ) := le_max_left _ _
  have h3 : Real.log 3 ≤ L := Real.log_le_log (by norm_num) (by linarith only [hm1])
  have h31 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_three.le
  have hL1 : 1 ≤ L := h31.trans h3
  have hcL : c ≤ c * L := le_mul_of_one_le_right hc0 hL1
  have hBL : 0 ≤ B * L := mul_nonneg hB (zero_le_one.trans hL1)
  rcases (Nat.find_spec hex).1.eq_or_lt with h | h
  · rw [← h, ← hc]
    linarith only [hcL, hBL, hL1]
  · obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hki : k ≤ i := by omega
    have hlt : ⌈J i ^ (40 : ℝ)⌉₊ < 2 * m + 3 := by
      have := Nat.find_min hex (m := i) (by omega)
      exact not_le.1 fun hle => this ⟨hki, hle⟩
    have hJ0 : 0 < J i := zero_lt_one.trans_le (hJ1 i)
    have h40 : J i ^ (40 : ℝ) ≤ 2 * m + 3 := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast hlt.le
    have hlog : 40 * Real.log (J i) ≤ Real.log (2 * m + 3) := by
      rw [← Real.log_rpow hJ0]
      exact Real.log_le_log (Real.rpow_pos_of_pos hJ0 _) h40
    have h2m : Real.log (2 * m + 3) ≤ 2 * L := by
      have h1 : (2 * m + 3 : ℝ) ≤ 3 * (2 + max 1 (m : ℝ)) := by
        have := le_max_right (1 : ℝ) (m : ℝ)
        linarith only [this, hm1]
      refine (Real.log_le_log (by positivity) h1).trans ?_
      rw [Real.log_mul (by norm_num) (by positivity), ← hL]
      linarith only [h3]
    have hn : Real.log ⌈J (i + 1) ^ (40 : ℝ)⌉₊ ≤ Real.log 2 + B * (40 * Real.log (J i)) := by
      have h1 : 1 ≤ J (i + 1) ^ (40 : ℝ) := Real.one_le_rpow (hJ1 _) (by norm_num)
      have h2 : (⌈J (i + 1) ^ (40 : ℝ)⌉₊ : ℝ) ≤ 2 * J (i + 1) ^ (40 : ℝ) := by
        have := Nat.ceil_lt_add_one (zero_le_one.trans h1)
        linarith only [this, h1]
      have h0 : (0 : ℝ) < ⌈J (i + 1) ^ (40 : ℝ)⌉₊ := by
        exact_mod_cast Nat.ceil_pos.2 (zero_lt_one.trans_le h1)
      refine (Real.log_le_log h0 h2).trans_eq ?_
      rw [Real.log_mul two_ne_zero (zero_lt_one.trans_le h1).ne', Real.log_rpow (zero_lt_one.trans_le (hJ1 _)), hJ,
        Real.log_rpow hJ0]
      ring
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
      linarith only [this]
    rw [hi]
    have h4 : B * (40 * Real.log (J i)) ≤ B * (2 * L) := mul_le_mul_of_nonneg_left (hlog.trans h2m) hB
    linarith only [hn, h4, hl2, hcL, hc0, hL1]

/-- **Logarithmic growth from the block bounds of Proposition 15.1** on the cubes about the origin, at all the later
levels. -/
lemma growth_of_cube_bounds (hM : 1 ≤ M) {J : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hJ1 : ∀ i, 1 ≤ J i)
    (hJ : ∀ i, J (i + 1) = J i ^ B) (hJt : Tendsto J atTop atTop) (k : ℕ) (Cb : ℝ) {h : Mat M}
    (H : ∀ i, k ≤ i → ∀ u v : Site, u ∈ cubeCenteredAt (fun j => (((0 : Site) j : ℤ) : ℝ)) ⌈J i ^ (40 : ℝ)⌉₊ →
      matOpNorm (Matrix.of fun o o' => h (u, o) (v, o')) ≤ cutBound Cb ⌈J i ^ (40 : ℝ)⌉₊ M) :
    ∃ N : ℕ, ∀ a b : Site × Fin M, ‖h a b‖ ≤ N * √(Real.log (2 + max 1 (supDist a.1 0 : ℝ))) := by
  obtain ⟨K, hK⟩ := exists_level_log_le hB hJ1 hJ hJt k
  refine ⟨⌈|Cb| * (1 + √(max K 0))⌉₊, fun a b => ?_⟩
  obtain ⟨i, hki, hm, hlog⟩ := hK (supDist a.1 0)
  set L : ℝ := Real.log (2 + max 1 (supDist a.1 0 : ℝ)) with hL
  have hL1 : 1 ≤ L := by
    have h1 : 1 ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact Real.exp_one_lt_three.le
    refine h1.trans (Real.log_le_log (by norm_num) ?_)
    have := le_max_left (1 : ℝ) (supDist a.1 0 : ℝ)
    linarith only [this]
  have hsL : 1 ≤ √L := Real.one_le_sqrt.2 hL1
  have hentry : ‖h a b‖ ≤ cutBound Cb ⌈J i ^ (40 : ℝ)⌉₊ M :=
    (QD.Lib.Walk.norm_entry_le_norm (Matrix.of fun o o' => h (a.1, o) (b.1, o')) a.2 b.2).trans
      (H i hki a.1 b.1 (mem_cube_zero hm))
  have hsqrt : √(Real.log ⌈J i ^ (40 : ℝ)⌉₊ / M) ≤ √(max K 0) * √L := by
    rw [← Real.sqrt_mul (le_max_right _ _)]
    refine Real.sqrt_le_sqrt ((div_le_self (Real.log_natCast_nonneg _) (by exact_mod_cast hM)).trans (hlog.trans ?_))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hL1)
  refine hentry.trans ?_
  unfold cutBound
  calc Cb * (1 + √(Real.log ⌈J i ^ (40 : ℝ)⌉₊ / M))
      ≤ |Cb| * (√L + √(max K 0) * √L) :=
        mul_le_mul (le_abs_self _) (add_le_add hsL hsqrt) (add_nonneg zero_le_one (Real.sqrt_nonneg _)) (abs_nonneg _)
    _ = |Cb| * (1 + √(max K 0)) * √L := by ring
    _ ≤ (⌈|Cb| * (1 + √(max K 0))⌉₊ : ℝ) * √L := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.sqrt_nonneg _)

/-- The part of the event of Proposition 15.2 about the source `x` at the level of length `J` which is used here: the block
bounds
on the cube about `x`, and (15.2) for the row of `x`. -/
def SourceEvent (M : ℕ) (C Cb J a b : ℝ) (x : Site) (h : Mat M) : Prop :=
  (∀ u v : Site, u ∈ cubeCenteredAt (fun i => (x i : ℝ)) ⌈J ^ (40 : ℝ)⌉₊ →
    matOpNorm (Matrix.of fun o o' => h (u, o) (v, o')) ≤ cutBound Cb ⌈J ^ (40 : ℝ)⌉₊ M) ∧
  ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp h).closure Φ →
    ∀ E ∈ Set.Icc a b, ∀ y : Site, ∀ η : ℝ, 0 < η → η ≤ etaOf J →
      matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y -
        latticeResolventBlock Φ ((E : ℂ) + (etaOf J : ℂ) * Complex.I) x y) ≤ C * J ^ (-(1 / 4 : ℝ))

/-- **The Borel set**: a matrix satisfying the events of all the sources at all the later levels is good and lies in the height
sets. -/
lemma mem_set_of_events (hM : 1 ≤ M) {J : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hJ1 : ∀ i, 1 ≤ J i)
    (hJ : ∀ i, J (i + 1) = J i ^ B) (hJt : Tendsto J atTop atTop) (k : ℕ) {C Cb a₁ b₁ a b : ℝ}
    (hab : Set.Icc a b ⊆ Set.Icc a₁ b₁) {s : ℕ → Set (ℝ × ℝ)} (hs : ∀ i, IsHeightGrid a b (etaOf (J (k + i))) (s i))
    {S : Finset Site} (h0 : (0 : Site) ∈ S) {h : Mat M} (herm : ∀ p q, h q p = starRingEnd ℂ (h p q))
    (hstar : ∀ p q : Site × Fin M, p.1 ∉ QD.Lib.LatticeSupport.starSites q.1 → h p q = 0)
    (hev : ∀ i, ∀ x ∈ S, SourceEvent M C Cb (J (k + i)) a₁ b₁ x h) :
    QD.Lib.ResolventLimit.Good h ∧ ∀ i, h ∈ heightSet (S ×ˢ (Finset.univ : Finset (Fin M))) (s i) (etaOf (J (k + i)))
      (C * J (k + i) ^ (-(1 / 4 : ℝ))) := by
  have g : QD.Lib.ResolventLimit.Good h := by
    refine ⟨herm, hstar, growth_of_cube_bounds hM hB hJ1 hJ hJt k Cb fun i hi u v hu => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact (hev n 0 h0).1 u v hu
  refine ⟨g, fun i => mem_heightSet (hs i) fun p hp q hq E hE t ht => ?_⟩
  obtain ⟨Φ, hΦ⟩ := g.exists_calculus
  have hη : 0 < etaOf (J (k + i)) := Real.rpow_pos_of_pos (zero_lt_one.trans_le (hJ1 _)) _
  have hb := (hev i p.1 (Finset.mem_product.1 hp).1).2 Φ hΦ E (hab hE) q.1 t ht.1 ht.2
  rw [← block_apply_eq g hΦ p.1 q.1 p.2 q.2 ht.1.ne', ← block_apply_eq g hΦ p.1 q.1 p.2 q.2 hη.ne']
  exact (QD.Lib.Walk.norm_entry_le_norm (latticeResolventBlock Φ ((E : ℂ) + (t : ℂ) * Complex.I) p.1 q.1 -
    latticeResolventBlock Φ ((E : ℂ) + (etaOf (J (k + i)) : ℂ) * Complex.I) p.1 q.1) p.2 q.2).trans hb

/-- **The boundary matrix on the Borel set**, on every finite set of sites among the sources. -/
lemma exists_imBoundaryMatrix {a b : ℝ} {η e : ℕ → ℝ} (hη : ∀ i, 0 < η i) (he : Tendsto e atTop (𝓝 0))
    {s : ℕ → Set (ℝ × ℝ)} (hs : ∀ i, IsHeightGrid a b (η i) (s i)) {S : Finset Site} {h : Mat M}
    (g : QD.Lib.ResolventLimit.Good h)
    (hh : ∀ i, h ∈ heightSet (S ×ˢ (Finset.univ : Finset (Fin M))) (s i) (η i) (e i))
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus (hamOp h).closure Φ) {E : ℝ} (hE : E ∈ Set.Icc a b)
    {T : Finset Site} (hT : T ⊆ S) :
    ∃ Y : Matrix (T × Fin M) (T × Fin M) ℂ, IsImBoundaryMatrix Φ E T Y := by
  have hlim : ∀ (x y : T) (o o' : Fin M), ∃ L : ℂ,
      Tendsto (fun q => ent (x.1, o) (y.1, o') h (E, q)) (𝓝[>] 0) (𝓝 L) := fun x y o o' =>
    QD.Lib.HeightLimits.exists_tendsto_of_mem_heightSets hη he hs g hh
      (Finset.mem_product.2 ⟨hT x.2, Finset.mem_univ _⟩) (Finset.mem_product.2 ⟨hT y.2, Finset.mem_univ _⟩) hE
  choose L hL using hlim
  exact ⟨_, fun x y => Matrix.of (L x y),
    fun x y => isBoundaryBlock_of_tendsto g hΦ fun o o' => hL x y o o', rfl⟩

/-- **The failure probability under the conditional law** (H): the sum over the levels. -/
lemma hamLaw_compl_le (c : Cond) {G : Set (Mat M)} (hG : MeasurableSet G) {q : ℕ → ℝ} (hq0 : ∀ i, 0 ≤ q i)
    (hq : Summable q)
    (H : ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
        ∃ F : ℕ → Set Ω, (∀ i, P (F i) ≤ ENNReal.ofReal (q i)) ∧
          (fun ω => latticeBM c W 1 ω) ⁻¹' Gᶜ ⊆ ⋃ i, F i) :
    hamLaw M c Gᶜ ≤ ENNReal.ofReal (∑' i, q i) := by
  obtain ⟨Ω, mΩ, P, ℱ, W, hW⟩ := QD.Lib.BrownianExists.exists_isBrownianFamily (LatticeDirection M)
  have hWm : Measurable fun ω => fun ι => W ι 1 ω :=
    Measurable.of_eval fun ι => (hW.2.2.2.1 ι 1).mono (ℱ.le 1) le_rfl
  have hm : Measurable fun ω => latticeBM c W 1 ω := by
    have e : (fun ω => latticeBM c W 1 ω) = QD.Lib.LatticeNoise.noiseMatrix c ∘ fun ω => fun ι => W ι 1 ω := by
      funext ω
      rfl
    rw [e]
    exact (QD.Lib.LatticeNoise.measurable_noiseMatrix_right c).comp hWm
  obtain ⟨F, hF, hsub⟩ := H Ω mΩ P ℱ W hW
  rw [QD.Lib.ResolventLimit.hamLaw_eq_map_latticeBM hW c, Measure.map_apply (s := Gᶜ) hm hG.compl,
    ENNReal.ofReal_tsum_of_nonneg hq0 hq]
  exact (measure_mono hsub).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hF))

/-- The box of sources of radius `N = ⌈C_supp r⌉ + l + 1`: it contains the balls about the centres, the origin, and at most
`(2C_supp + 2l + 5)³ r³` sites. -/
lemma exists_sources {Csupp r : ℝ} (hC : 0 ≤ Csupp) (hr : 1 ≤ r) (l : ℕ) :
    ∃ S : Finset Site, (0 : Site) ∈ S ∧ (∀ x₀ : Site, Site.norm x₀ ≤ Csupp * r → shellBall x₀ (l + 1) ⊆ S) ∧
      (S.card : ℝ) ≤ (2 * Csupp + 2 * l + 5) ^ 3 * r ^ 3 := by
  set N : ℕ := ⌈Csupp * r⌉₊ + (l + 1) with hN
  refine ⟨Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) N, ?_, fun x₀ hx₀ x hx => ?_, ?_⟩
  · refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    simp
  · refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_)
    have h1 : Site.norm1 (x - x₀) ≤ ((l + 1 : ℕ) : ℤ) := (Finset.mem_filter.1 hx).2
    have h2 : |x i - x₀ i| ≤ Site.norm1 (x - x₀) :=
      Finset.single_le_sum (f := fun j => |(x - x₀) j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 : |x₀ i| ≤ (⌈Csupp * r⌉₊ : ℤ) := by
      have h : |(x₀ i : ℝ)| ≤ (⌈Csupp * r⌉₊ : ℝ) :=
        (QD.Lib.ResponseWeight.abs_coord_le_norm x₀ i).trans (hx₀.trans (Nat.le_ceil _))
      exact_mod_cast h
    have h4 := abs_sub_abs_le_abs_sub (x i) (x₀ i)
    omega
  · have hcard : (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) N).card = (2 * N + 1) ^ 3 := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
      congr 1
      omega
    rw [hcard, ← mul_pow]
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have h1 := (Nat.ceil_lt_add_one (mul_nonneg hC (zero_le_one.trans hr))).le
    have h2 : (l : ℝ) ≤ l * r := le_mul_of_one_le_right (Nat.cast_nonneg l) hr
    have h3 : (N : ℝ) = (⌈Csupp * r⌉₊ : ℝ) + ((l : ℝ) + 1) := by
      rw [hN]
      push_cast
      ring
    linarith only [h1, h2, h3, hr]

/-- A level with length above any given bound, and the lengths tend to infinity. -/
lemma tendsto_length (hM : 1 ≤ M) {B : ℝ} (hB : 1 < B) : Tendsto (lengthJ M B) atTop atTop := by
  refine tendsto_atTop_mono (fun j => ?_) (tendsto_pow_atTop_atTop_of_one_lt hB)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ Numbers.lengthExp :=
    Real.one_le_rpow (by exact_mod_cast hM) (by unfold Numbers.lengthExp; norm_num)
  rw [QD.Lib.BulkInterval.lengthJ_eq_exp]
  refine (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hB.le) _) hM1).trans ?_
  have := Real.add_one_le_exp ((M : ℝ) ^ Numbers.lengthExp * B ^ j)
  linarith only [this]

/-- **Claim `LagGeneralClaim`** (§18, §18.5, proof of Corollary 19.5). -/
theorem proof : QD.PBoundary.Stmt → QD.ExistLag.Stmt → QD.ExistLevel.Stmt → QD.ManycentersClaim.Stmt →
    QD.LagGeneralClaim.Stmt := by
  intro _ _ _ hMany μc cstar Rdep hlaw a₀ b₀ h1 h2 h3
  obtain ⟨hμ, hc0, hc1, -, -, -, hell⟩ := hlaw
  obtain ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, H⟩ := hMany cstar hc0 hc1 ((a₀ - 2) / 2) a₀ b₀ ((b₀ + 2) / 2)
    (by linarith only [h1]) (by linarith only [h1]) h2 (by linarith only [h3]) (by linarith only [h3])
  refine ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, fun p hp k1 k2 k3 k4 hν0 hγ2 Cemp hC hq hqm hm => ?_⟩
  obtain ⟨C, Ccut, ccut, -, -, H'⟩ := H p hp k1 k2 k3 k4 hν0 hγ2 Cemp hC hq hqm hm
  refine ⟨1, 1, one_pos, one_pos, fun _ _ _ _ _ _ _ a b ha _ hb Csupp l hCs => ?_⟩
  have hB : 2 ≤ p.B := (QD.Lib.M9CellsShared.parameter_bounds hp k1).2.2.2.1
  have hB1 : 1 < p.B := one_lt_two.trans_le hB
  obtain ⟨M₀, CD, Cb, H''⟩ := H' 4 3 (by norm_num)
  refine ⟨max M₀ 1, fun M hM => ?_⟩
  have hM0 : M₀ ≤ M := (le_max_left _ _).trans hM
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  set CD' : ℝ := max CD 0 with hCD'
  have hCD0 : 0 ≤ CD' := le_max_right _ _
  refine ⟨max 2 (2 * CD'), fun Ω _ P c' Hm ⟨_, hmap, hH⟩ r hr => ?_⟩
  have hr2 : (2 : ℝ) ≤ r := (le_max_left _ _).trans hr
  have hr1 : (1 : ℝ) ≤ r := one_le_two.trans hr2
  have hr0 : (0 : ℝ) < r := zero_lt_one.trans_le hr1
  have hmono := QD.Lib.BoundaryLevels.lengthJ_mono (M := M) hB1.le
  have htend := tendsto_length hM1 hB1
  set A : ℝ := 2 * Csupp + 2 * l + 5 with hA
  obtain ⟨k, hk⟩ := (htend.eventually_ge_atTop (max (r : ℝ) (A ^ 3))).exists
  obtain ⟨S, hS0, hSball, hScard⟩ := exists_sources hCs.le hr1 l
  have hJr : (r : ℝ) ≤ lengthJ M p.B k := (le_max_left _ _).trans hk
  have hJA : A ^ 3 ≤ lengthJ M p.B k := (le_max_right _ _).trans hk
  have hJ0 : 0 < lengthJ M p.B k := hr0.trans_le hJr
  have hcard : ∀ i, (S.card : ℝ) ≤ lengthJ M p.B (k + i) ^ (4 : ℝ) := by
    intro i
    refine le_trans ?_ (Real.rpow_le_rpow hJ0.le (hmono.1 (Nat.le_add_right k i)) (by norm_num))
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ']
    exact hScard.trans (mul_le_mul hJA (pow_le_pow_left₀ hr0.le hJr 3) (pow_nonneg hr0.le _) hJ0.le)
  have hη : ∀ i, 0 < etaOf (lengthJ M p.B (k + i)) := fun i =>
    Real.rpow_pos_of_pos (zero_lt_one.trans_le (hmono.2 _)) _
  have hki : Tendsto (fun i => lengthJ M p.B (k + i)) atTop atTop :=
    htend.comp (tendsto_atTop_mono (fun i => Nat.le_add_left i k) tendsto_id)
  have he : Tendsto (fun i => C * lengthJ M p.B (k + i) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hki).const_mul C
  choose s hs using fun i => exists_heightGrid a b (etaOf (lengthJ M p.B (k + i)))
  set G : Set (Mat M) := {h | QD.Lib.ResolventLimit.Good h} ∩ ⋂ i, heightSet (S ×ˢ (Finset.univ : Finset (Fin M)))
    (s i) (etaOf (lengthJ M p.B (k + i))) (C * lengthJ M p.B (k + i) ^ (-(1 / 4 : ℝ))) with hGdef
  have hG : MeasurableSet G :=
    measurableSet_good.inter (MeasurableSet.iInter fun i => measurableSet_heightSet (hη i) (hs i) _ _)
  -- the set of failure lies outside the Borel set
  have hbad : {ω | ¬ ((∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (Hm ω)).closure Φ) ∧
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (Hm ω)).closure Φ →
      ∀ E ∈ Set.Icc a b, ∀ x₀ : Site, Site.norm x₀ ≤ Csupp * r →
        ∃ Y₀ : Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ,
          IsImBoundaryMatrix Φ E (shellBall x₀ (l + 1)) Y₀)} ⊆ Hm ⁻¹' Gᶜ := by
    intro ω hω hmem
    obtain ⟨g, hh⟩ := hmem
    exact hω ⟨g.exists_calculus, fun Φ hΦ E hE x₀ hx₀ =>
      exists_imBoundaryMatrix hη he hs g (Set.mem_iInter.1 hh) hΦ hE (hSball x₀ hx₀)⟩
  -- the probability under the conditional law
  have hsmall : lengthJ M p.B k ^ (-(3 : ℝ)) ≤ 1 / 2 := by
    calc lengthJ M p.B k ^ (-(3 : ℝ)) ≤ lengthJ M p.B k ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (hmono.2 _) (by norm_num)
      _ = (lengthJ M p.B k)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := by
        rw [one_div]
        exact inv_anti₀ two_pos (hr2.trans hJr)
  obtain ⟨hsum, htail⟩ := QD.Lib.BoundaryLevels.tail_levels (M := M) hB (by norm_num : (0 : ℝ) ≤ 3) k hsmall
  have hq : ∑' i, CD' * lengthJ M p.B (k + i) ^ (-(3 : ℝ)) ≤ max 2 (2 * CD') * (r : ℝ) ^ (-3 : ℝ) := by
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left htail hCD0).trans ?_
    have hJ3 : lengthJ M p.B k ^ (-(3 : ℝ)) ≤ (r : ℝ) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hr0 hJr (by norm_num)
    rw [← mul_assoc, mul_comm CD']
    exact mul_le_mul (le_max_right _ _) hJ3 (Real.rpow_nonneg hJ0.le _) (le_trans zero_le_two (le_max_left _ _))
  have hlawc : ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      hamLaw M c Gᶜ ≤ ENNReal.ofReal (max 2 (2 * CD') * (r : ℝ) ^ (-3 : ℝ)) := by
    intro c hc hdeg
    have hq0 : ∀ i, 0 ≤ CD' * lengthJ M p.B (k + i) ^ (-(3 : ℝ)) := fun i =>
      mul_nonneg hCD0 (Real.rpow_nonneg (zero_le_one.trans (hmono.2 _)) _)
    refine (hamLaw_compl_le c hG hq0 (hsum.mul_left CD') ?_).trans (ENNReal.ofReal_le_ofReal hq)
    intro Ω' mΩ' P' ℱ W hW
    refine ⟨fun i => {ω | ¬ ∀ x ∈ S, SourceEvent M C Cb (lengthJ M p.B (k + i)) ((a₀ - 2) / 2) ((b₀ + 2) / 2) x
      (latticeBM c W 1 ω)}, fun i => ?_, fun ω hω => ?_⟩
    · refine (measure_mono ?_).trans ((H'' M hM0 c hc hdeg Ω' mΩ' P' ℱ W hW (k + i) S (hcard i)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (zero_le_one.trans (hmono.2 _)) _))))
      intro ω hω hev
      refine hω fun x hx => ?_
      obtain ⟨⟨hblk, -⟩, hΦev⟩ := hev x hx
      refine ⟨fun u v hu => hblk u v (Or.inl hu), fun Φ hΦ E hE y η hη0 hη1 => ?_⟩
      exact (((hΦev Φ hΦ).2.1 E hE y).2.2.1 η hη0 hη1).2
    · by_contra hcon
      refine hω ?_
      have hev : ∀ i, ∀ x ∈ S, SourceEvent M C Cb (lengthJ M p.B (k + i)) ((a₀ - 2) / 2) ((b₀ + 2) / 2) x
          (latticeBM c W 1 ω) := by
        intro i
        by_contra h
        exact hcon (Set.mem_iUnion.2 ⟨i, h⟩)
      have hab : Set.Icc a b ⊆ Set.Icc ((a₀ - 2) / 2) ((b₀ + 2) / 2) := fun E hE =>
        ⟨by linarith only [hE.1, ha, h1], by linarith only [hE.2, hb, h3]⟩
      obtain ⟨g, hh⟩ := mem_set_of_events hM1 (zero_le_one.trans hB1.le) (fun i => hmono.2 i) (fun _ => rfl) htend k
        hab hs hS0 (QD.Lib.LatticeSelfAdjoint.latticeBM_herm c W 1 ω)
        (fun p q hpq => QD.Lib.LatticeSupport.latticeBM_eq_zero_of_notMem_starSites c W 1 ω hpq) hev
      exact ⟨g, Set.mem_iInter.2 hh⟩
  refine (measure_mono hbad).trans ?_
  have h := hH.2.2 Set.univ _ MeasurableSet.univ hG.compl
  rw [Set.preimage_univ, Set.univ_inter, Measure.restrict_univ, hmap] at h
  rw [h]
  have : IsProbabilityMeasure μc := hμ
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (max 2 (2 * CD') * (r : ℝ) ^ (-3 : ℝ))) ?_).trans_eq ?_
  · filter_upwards [hell] with c hc using hlawc c hc.1 hc.2
  · rw [lintegral_const, measure_univ, mul_one]

end QD.LagGeneralClaim
