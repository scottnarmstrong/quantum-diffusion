module

public import QD.Proofs.PCut.Prob
public import QD.Proofs.PCut.Clause
public import QD.Statements.M10.PCut
public import QD.Statements.Exist.ExistHamLaw
public import UnboundedSpectral.Statements.SymmetricClosure
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Proof of Proposition 15.1: self-adjointness and cutting a cube

* `PCut/Basic`, `PCut/Entries`: `H` restricted to finitely many sites is the Gaussian matrix of the values of the paths.
* `PCut/Gauss`, `PCut/Prob` (Step 1): the Gaussian tail of a block through a `1/4`-net.
* `PCut/SelfAdjoint` (Step 2): the deficiency spaces vanish.
* `PCut/Cut`, `PCut/Clause` (Step 3): the resolvent identity and the decay of the finite resolvent.
* Here: Borel–Cantelli over dyadic radii, the union bound over the blocks meeting a cube, and the assembly.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory UnboundedSpectral Filter
open scoped NNReal Matrix Matrix.Norms.L2Operator

namespace QD.PCut

open QD.Lib.LatticeSelfAdjoint

variable {M : ℕ} {cf : Cond} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}

/-- The pairs of sites within distance one with the first site in the box of radius `N`. -/
def pairs (N : ℕ) : Finset (Site × Site) :=
  (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) N).biUnion fun x => (near x).image fun y => (x, y)

lemma mem_pairs {N : ℕ} {x y : Site} (hx : supDist x 0 ≤ N) (hy : y ∈ near x) : (x, y) ∈ pairs N := by
  refine Finset.mem_biUnion.2 ⟨x, Fintype.mem_piFinset.2 fun i => ?_, Finset.mem_image.2 ⟨y, hy, rfl⟩⟩
  have h := (Finset.le_sup (f := fun i => (x i - (0 : Site) i).natAbs) (Finset.mem_univ i)).trans hx
  simp only [Pi.zero_apply, sub_zero] at h
  exact Finset.mem_Icc.2 (by omega)

lemma card_pairs_le (N : ℕ) : (pairs N).card ≤ (2 * N + 1) ^ 3 * 27 := by
  have h : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  refine (Finset.card_biUnion_le_card_mul _ _ 27 fun x _ => Finset.card_image_le.trans (card_near x).le).trans
    (le_of_eq ?_)
  simp only [Fintype.card_piFinset, Int.card_Icc, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Borel–Cantelli over dyadic radii. -/
lemma ae_dyadic (hW : IsBrownianFamily P ℱ W) (hc : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2)
    (hM : 1 ≤ M) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, ∀ p ∈ pairs (2 ^ k),
      matOpNorm (blk (latticeBM cf W 1 ω) p.1 p.2) ≤ 32 * √(Real.log (2 + 2 ^ k)) := by
  set E : ℕ → Set Ω := fun k => ⋃ p ∈ pairs (2 ^ k),
    {ω | 32 * √(Real.log (2 + 2 ^ k)) < matOpNorm (blk (latticeBM cf W 1 ω) p.1 p.2)} with hE
  have hlog : ∀ k : ℕ, 1 ≤ Real.log (2 + 2 ^ k) := fun k => by
    have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_three]
  have hPE : ∀ k, P (E k) ≤ ENNReal.ofReal (5832 * (1 / 2) ^ k) := by
    intro k
    have hu : (24 : ℝ) ≤ 32 * √(Real.log (2 + 2 ^ k)) := by
      have := Real.one_le_sqrt.2 (hlog k)
      linarith
    refine (tail_union hW hc hdeg hM (pairs (2 ^ k)) hu).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : ((pairs (2 ^ k)).card : ℝ) ≤ 729 * 8 ^ k := by
      have h2 : (pairs (2 ^ k)).card ≤ 729 * 8 ^ k := by
        refine (card_pairs_le _).trans ?_
        have h3 : 2 * 2 ^ k + 1 ≤ 3 * 2 ^ k := by
          have := Nat.one_le_two_pow (n := k)
          omega
        refine (Nat.mul_le_mul_right 27 (Nat.pow_le_pow_left h3 3)).trans (le_of_eq ?_)
        rw [mul_pow, ← pow_mul, mul_comm k 3, pow_mul]
        ring
      exact_mod_cast h2
    have h4 : Real.exp (-(M * (32 * √(Real.log (2 + 2 ^ k))) ^ 2 / 64)) ≤ (1 / 16) ^ k := by
      have hsq : (32 * √(Real.log (2 + 2 ^ k))) ^ 2 = 1024 * Real.log (2 + 2 ^ k) := by
        rw [mul_pow, Real.sq_sqrt (zero_le_one.trans (hlog k))]
        norm_num
      have h5 : Real.log (2 ^ k) ≤ Real.log (2 + 2 ^ k) := Real.log_le_log (by positivity) (by linarith)
      have h6 : Real.exp (-(4 * Real.log (2 ^ k))) = (1 / 16) ^ k := by
        rw [Real.log_pow, show -(4 * ((k : ℝ) * Real.log 2)) = (k : ℝ) * -(4 * Real.log 2) by ring,
          Real.exp_nat_mul, Real.exp_neg, show (4 : ℝ) * Real.log 2 = ((4 : ℕ) : ℝ) * Real.log 2 by norm_num,
          Real.exp_nat_mul, Real.exp_log two_pos]
        norm_num
      rw [← h6, hsq]
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have h7 := mul_le_mul_of_nonneg_right hM' (zero_le_one.trans (hlog k))
      linarith [hlog k]
    refine (mul_le_mul h1 (mul_le_mul_of_nonneg_left h4 (by norm_num)) (by positivity) (by positivity)).trans
      (le_of_eq ?_)
    have h8 : (8 : ℝ) ^ k * (1 / 16) ^ k = (1 / 2) ^ k := by
      rw [← mul_pow]
      norm_num
    rw [← h8]
    ring
  have hsum : ∑' k, P (E k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hPE)
    exact (summable_geometric_two.mul_left 5832).tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with k hk p hp
  by_contra h
  exact hk (Set.mem_iUnion₂.2 ⟨p, hp, not_le.1 h⟩)

/-- The logarithmic growth of the blocks, from the bound on the dyadic boxes. -/
lemma growth_of_dyadic (H : Mat M) (h0 : ∀ a b : Site × Fin M, b.1 ∉ near a.1 → H a b = 0)
    (h : ∀ᶠ k : ℕ in atTop, ∀ p ∈ pairs (2 ^ k), matOpNorm (blk H p.1 p.2) ≤ 32 * √(Real.log (2 + 2 ^ k))) :
    ∃ CH : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ x y : Site, ((supDist x 0 : ℝ) ≤ R ∨ (supDist y 0 : ℝ) ≤ R) →
      matOpNorm (blk H x y) ≤ CH * √(Real.log (2 + R)) := by
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 h
  have hn : ∀ x y : Site, 0 ≤ matOpNorm (blk H x y) := fun x y => norm_nonneg _
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ pairs (2 ^ k0), matOpNorm (blk H p.1 p.2) ≤ B :=
    ⟨∑ p ∈ pairs (2 ^ k0), matOpNorm (blk H p.1 p.2), Finset.sum_nonneg fun p _ => hn _ _, fun p hp =>
      Finset.single_le_sum (f := fun p : Site × Site => matOpNorm (blk H p.1 p.2)) (fun p _ => hn _ _) hp⟩
  refine ⟨B + 64, fun R hR x y hxy => ?_⟩
  have hlog : 1 ≤ Real.log (2 + R) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  have hsq : 1 ≤ √(Real.log (2 + R)) := Real.one_le_sqrt.2 hlog
  by_cases hy : y ∈ near x
  swap
  · have h1 : blk H x y = 0 := by
      ext o o'
      exact h0 (x, o) (y, o') hy
    have h2 : matOpNorm (blk H x y) = 0 := by
      unfold matOpNorm
      rw [h1, map_zero, norm_zero]
    rw [h2]
    exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hx : (supDist x 0 : ℝ) ≤ R + 1 := by
    rcases hxy with h | h
    · linarith
    have h1 : supDist x 0 ≤ supDist y 0 + 1 := by
      refine (QD.Lib.Walk.supDist_triangle x y 0).trans ?_
      rw [add_comm]
      refine Nat.add_le_add_left (Finset.sup_le fun i _ => ?_) _
      have := mem_near.1 hy i
      omega
    have h2 : (supDist x 0 : ℝ) ≤ supDist y 0 + 1 := by exact_mod_cast h1
    linarith
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.log 2 (supDist x 0) + 1 := ⟨_, rfl⟩
  have hxk : supDist x 0 ≤ 2 ^ k := by
    rw [hk]
    exact (Nat.lt_pow_succ_log_self one_lt_two _).le
  rcases le_or_gt k0 k with hkk | hkk
  · have h1 := hk0 k hkk (x, y) (mem_pairs hxk hy)
    have h2 : (2 : ℝ) ^ k ≤ 2 * (R + 1) := by
      rcases eq_or_ne (supDist x 0) 0 with h | h
      · rw [hk, h, Nat.log_zero_right]
        norm_num
        linarith
      have h3 : 2 ^ k ≤ 2 * supDist x 0 := by
        rw [hk, pow_succ']
        exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 h)
      have h4 : (2 : ℝ) ^ k ≤ 2 * (supDist x 0 : ℝ) := by exact_mod_cast h3
      linarith
    have h5 : Real.log (2 + 2 ^ k) ≤ 2 * Real.log (2 + R) := by
      have h6 : Real.log ((2 + R) ^ 2) = 2 * Real.log (2 + R) := by
        rw [Real.log_pow]
        norm_num
      rw [← h6]
      refine Real.log_le_log (by positivity) ?_
      nlinarith
    have h7 : √(Real.log (2 + 2 ^ k)) ≤ 2 * √(Real.log (2 + R)) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, h5.trans ?_⟩
      rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hlog)]
      linarith
    refine h1.trans ?_
    have h8 := mul_nonneg hB0 (Real.sqrt_nonneg (Real.log (2 + R)))
    linarith
  · have h1 : (x, y) ∈ pairs (2 ^ k0) := mem_pairs (hxk.trans (Nat.pow_le_pow_right two_pos hkk.le)) hy
    have h2 : matOpNorm (blk H x y) ≤ B := hB (x, y) h1
    have h3 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ B + 64 by linarith)
    linarith

/-- The almost-sure clause: essential self-adjointness and the growth of the blocks. -/
lemma ae_clause (hcrit : UnboundedSpectral.EssSelfAdjointCriterion.Stmt) (hW : IsBrownianFamily P ℱ W)
    (hc : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (hM : 1 ≤ M) :
    ∀ᵐ ω ∂P, IsEssentiallySelfAdjoint (hamOp (latticeBM cf W 1 ω)) ∧
      ∃ CH : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ x y : Site, ((supDist x 0 : ℝ) ≤ R ∨ (supDist y 0 : ℝ) ≤ R) →
        matOpNorm (blk (latticeBM cf W 1 ω) x y) ≤ CH * √(Real.log (2 + R)) := by
  filter_upwards [ae_dyadic hW hc hdeg hM] with ω hω
  set H := latticeBM cf W 1 ω with hH
  have h0 : ∀ a b : Site × Fin M, b.1 ∉ near a.1 → H a b = 0 := fun a b h => latticeBM_eq_zero_of_far cf W 1 ω h
  obtain ⟨CH, hCH⟩ := growth_of_dyadic H h0 hω
  refine ⟨?_, CH, hCH⟩
  refine isEssentiallySelfAdjoint_hamOp (fun a b => latticeBM_herm cf W 1 ω a b) h0 hcrit CH fun R hR a b ha => ?_
  refine le_trans ?_ (hCH R hR a.1 b.1 (Or.inl ha))
  unfold matOpNorm
  rw [← Matrix.cstar_norm_def]
  exact QD.Lib.Walk.norm_entry_le_norm (blk H a.1 b.1) a.2 b.2

/-- The ordered pairs of sites within distance one which meet `Λ`. -/
def cubePairs (Λ : Finset Site) : Finset (Site × Site) :=
  (Λ.biUnion fun x => (near x).image fun y => (x, y)) ∪ Λ.biUnion fun x => (near x).image fun y => (y, x)

lemma card_cubePairs_le (Λ : Finset Site) : (cubePairs Λ).card ≤ 54 * Λ.card := by
  have h : ∀ f : Site → Site → Site × Site, (Λ.biUnion fun x => (near x).image (f x)).card ≤ Λ.card * 27 :=
    fun f => Finset.card_biUnion_le_card_mul _ _ 27 fun x _ => Finset.card_image_le.trans (card_near x).le
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := h fun x y => (x, y)
  have h2 := h fun x y => (y, x)
  omega

/-- A bound on the blocks of the listed pairs bounds every block meeting `Λ`. -/
lemma blk_le_of_cubePairs (H : Mat M) (h0 : ∀ a b : Site × Fin M, b.1 ∉ near a.1 → H a b = 0) (Λ : Finset Site)
    {u : ℝ} (hu : 0 ≤ u) (h : ∀ p ∈ cubePairs Λ, matOpNorm (blk H p.1 p.2) ≤ u) (x y : Site) (hxy : x ∈ Λ ∨ y ∈ Λ) :
    matOpNorm (blk H x y) ≤ u := by
  by_cases hy : y ∈ near x
  · refine h (x, y) (Finset.mem_union.2 ?_)
    rcases hxy with hx | hx
    · exact Or.inl (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image.2 ⟨y, hy, rfl⟩⟩)
    · exact Or.inr (Finset.mem_biUnion.2 ⟨y, hx, Finset.mem_image.2 ⟨x, near_comm.1 hy, rfl⟩⟩)
  have h1 : blk H x y = 0 := by
    ext o o'
    exact h0 (x, o) (y, o') hy
  unfold matOpNorm
  rw [h1, map_zero, norm_zero]
  exact hu

/-- The union bound over the blocks meeting a cube is at most `n^{-D}`. -/
lemma cube_prob (hW : IsBrownianFamily P ℱ W) (hc : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2)
    (hM : 1 ≤ M) {D : ℝ} (hD : 0 < D) {n : ℕ} {Λ : Finset Site} (hn : 1 ≤ n) (hΛ : IsCubeOfSide Λ n) {CD : ℝ}
    (hCD : CD = 48 + 128 * (|D| + 10)) :
    P (⋃ p ∈ cubePairs Λ, {ω | cutBound CD n M / √2 < matOpNorm (blk (latticeBM cf W 1 ω) p.1 p.2)}) ≤
      ENNReal.ofReal ((n : ℝ) ^ (-D)) := by
  set b := cutBound CD n M with hb
  set L := Real.log n with hL
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL0 : 0 ≤ L := Real.log_nonneg hn1
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hCD0 : 128 * (D + 10) ≤ CD := by
    rw [hCD, abs_of_pos hD]
    linarith
  have hCD48 : 48 ≤ CD := by linarith
  have hbCD : CD ≤ b := by
    rw [hb, cutBound]
    exact le_mul_of_one_le_right (by linarith) (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hu : (24 : ℝ) ≤ b / √2 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩
    linarith
  refine (tail_union hW hc hdeg hM (cubePairs Λ) hu).trans (ENNReal.ofReal_le_ofReal ?_)
  have hcard : ((cubePairs Λ).card : ℝ) ≤ 54 * (n : ℝ) ^ 3 := by
    have h1 := card_cubePairs_le Λ
    rw [QD.Lib.PersistShared.card_cube hΛ] at h1
    exact_mod_cast h1
  have hMb : CD ^ 2 * (1 + L) ≤ M * b ^ 2 := by
    have h1 : (1 + L / M) ≤ (1 + √(L / M)) ^ 2 := by
      have h2 := Real.sq_sqrt (div_nonneg hL0 hM0.le)
      nlinarith [Real.sqrt_nonneg (L / M)]
    have h3 : M * (1 + L / M) = M + L := by
      field_simp
    have h4 := mul_le_mul_of_nonneg_left h1 hM0.le
    have h5 : M * b ^ 2 = CD ^ 2 * (M * (1 + √(L / M)) ^ 2) := by
      rw [hb, cutBound, ← hL]
      ring
    rw [h5]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hexp : Real.exp (-(M * (b / √2) ^ 2 / 64)) ≤ Real.exp (-((D + 10) * (1 + L))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h1 : (b / √2) ^ 2 = b ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]
    have h2 : 128 * (D + 10) ≤ CD ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1 + L by linarith)
    rw [h1]
    linarith
  refine (mul_le_mul hcard (mul_le_mul_of_nonneg_left hexp (by norm_num)) (by positivity) (by positivity)).trans ?_
  have h3 : (n : ℝ) ^ 3 = Real.exp (3 * L) := by
    rw [show (3 : ℝ) * L = ((3 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul, hL, Real.exp_log hn0]
  have h4 : (n : ℝ) ^ (-D) = Real.exp (L * -D) := by
    rw [Real.rpow_def_of_pos hn0]
  have h5 : (432 : ℝ) ≤ Real.exp 10 := by
    have h6 : (2 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 :=
      pow_le_pow_left₀ zero_le_two (by linarith [Real.exp_one_gt_d9]) 10
    rw [← Real.exp_nat_mul] at h6
    norm_num at h6
    linarith
  have h7 : 54 * Real.exp (3 * L) * (8 * Real.exp (-((D + 10) * (1 + L)))) =
      432 * Real.exp (3 * L + -((D + 10) * (1 + L))) := by
    rw [Real.exp_add]
    ring
  rw [h3, h4, h7]
  refine (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith

/-- **Proposition 15.1.** -/
theorem proof : QD.M2Inverses.Stmt → QD.ExistHamLaw.Stmt → UnboundedSpectral.EssSelfAdjointCriterion.Stmt →
    UnboundedSpectral.SelfAdjointResolvent.Stmt → UnboundedSpectral.SymmetricClosure.Stmt → QD.PCut.Stmt := by
  intro hinv _ hcrit hres _
  obtain ⟨c0, hc0, hclause⟩ := cut_clause hinv hres
  refine ⟨max 24 (108 * Real.exp c0), min (1 / 64) (c0 / 2), lt_max_of_lt_left (by norm_num),
    lt_min (by norm_num) (half_pos hc0), fun D => 48 + 128 * (|D| + 10), ?_⟩
  intro cstar hcs _ cf hcf hdeg M hM Ω mΩ P ℱ W hW H blk'
  have hc : ∀ x j, 0 ≤ cf x j := fun x j => hcs.le.trans (hcf x j)
  set C := max 24 (108 * Real.exp c0) with hC
  set c := min (1 / 64) (c0 / 2) with hcdef
  have hC24 : 24 ≤ C := le_max_left _ _
  have hc64 : c ≤ 1 / 64 := min_le_left _ _
  refine ⟨fun x y u hu => ?_, ae_clause hcrit hW hc hdeg hM, fun D hD n Λ hn hΛ => ?_⟩
  · refine (tail_blk hW hc hdeg hM x y (hC24.trans hu)).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul (by linarith) (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le (by linarith)
    have h1 := mul_le_mul_of_nonneg_right hc64 (show (0 : ℝ) ≤ M * u ^ 2 by positivity)
    linarith
  intro bn H1
  refine (measure_mono ?_).trans (cube_prob hW hc hdeg hM hD hn hΛ rfl)
  intro ω hω
  by_contra hcon
  have hpairs : ∀ p ∈ cubePairs Λ, matOpNorm (PCut.blk (latticeBM cf W 1 ω) p.1 p.2) ≤ bn / √2 := by
    intro p hp
    by_contra h
    exact hcon (Set.mem_iUnion₂.2 ⟨p, hp, not_le.1 h⟩)
  have hbn : 1 ≤ bn := by
    have h1 : (1 : ℝ) ≤ 48 + 128 * (|D| + 10) := by linarith [abs_nonneg D]
    exact one_le_mul_of_one_le_of_one_le h1 (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hs2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 one_le_two
  have hbn0 : 0 ≤ bn / √2 := div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hall := blk_le_of_cubePairs (latticeBM cf W 1 ω)
    (fun a b h => latticeBM_eq_zero_of_far cf W 1 ω h) Λ hbn0 hpairs
  have hle : bn / √2 ≤ bn := div_le_self (by linarith) hs2
  have hA : ∀ x y : Site, (x ∈ Λ ∨ y ∈ Λ) → matOpNorm (PCut.blk (latticeBM cf W 1 ω) x y) ≤ bn :=
    fun x y h => (hall x y h).trans hle
  have hB : ∀ x y : Λ, matOpNorm (block (H1 ω) x y) ≤ bn := by
    intro x y
    refine (norm_cube_block_le W ω hc hdeg x y).trans ?_
    refine (mul_le_mul_of_nonneg_left (hall x.1 y.1 (Or.inl x.2)) (Real.sqrt_nonneg _)).trans_eq ?_
    exact mul_div_cancel₀ bn (by positivity)
  refine hω ⟨hA, hB, fun Φ hΦ E η R hη hη1 hR ψ hψ => ?_⟩
  have h := hclause M Ω cf hc hdeg W ω n Λ hΛ bn hbn (fun x y hy => hA x y (Or.inr hy)) hB Φ hΦ E η R hη hη1 hR ψ hψ
  intro z G1 bound
  have hbound : 108 * Real.exp c0 * (n : ℝ) ^ 3 * bn * η ^ (-2 : ℤ) * Real.exp (-(c0 / 2 * R * η / bn)) * ‖ψ‖ ≤
      bound := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
    have h2 : Real.exp (-(c0 / 2 * R * η / bn)) ≤ Real.exp (-(c * R * η / bn)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h3 : c ≤ c0 / 2 := min_le_right _ _
      have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hR) hη.le
      exact div_le_div_of_nonneg_right h4 (by linarith)
    have h5 : 108 * Real.exp c0 ≤ C := le_max_right _ _
    have hC0 : 0 ≤ C := by linarith
    have hbn0' : 0 ≤ bn := by linarith
    have hη2 : 0 ≤ η ^ (-2 : ℤ) := zpow_nonneg hη.le _
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul h5 h1 (by positivity) hC0) hbn0') hη2) h2 (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg (mul_nonneg hC0 (by positivity)) hbn0') hη2)
  exact ⟨h.1.trans hbound, h.2.trans hbound⟩

end QD.PCut
