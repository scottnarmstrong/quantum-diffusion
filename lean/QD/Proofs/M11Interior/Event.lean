module

public import QD.Proofs.M11Interior.Good
public import QD.Proofs.M11Interior.Compare

/-!
# Lemma 16.7: the conclusion on a good event and the union bound
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix Matrix.Norms.L2Operator NNReal

namespace QD.M11Interior

open QD.Lib.MeansSeen

variable {M : ℕ} {J E CF : ℝ}

/-- The thresholds on `M` (proof of Lemma 16.7): all lengths `J_j` are large and at least `M`. -/
lemma thresholds {B : ℝ} (hB : 1 ≤ B) (J₀ CF : ℝ) (M₁ : ℕ) : ∀ᶠ M : ℕ in atTop,
    (∀ j, 10000 ≤ lengthJ M B j ∧ J₀ ≤ lengthJ M B j) ∧ (∀ j, (M : ℝ) ≤ lengthJ M B j) ∧ M₁ ≤ M ∧ 1 ≤ M ∧
      CF ≤ Real.log (Real.exp 1 * M) ∧ CF * (M : ℝ) ^ (-(0.40 : ℝ)) ≤ 1 := by
  have h1 := QD.Lib.LengthLarge.eventually_forall_lengthJ hB (P := fun J => 10000 ≤ J ∧ J₀ ≤ J)
    (by
      filter_upwards [eventually_ge_atTop (10000 : ℝ), eventually_ge_atTop J₀] with J h1 h2
      exact ⟨h1, h2⟩)
  have h2 := QD.Lib.LengthLarge.eventually_natCast_le_lengthJ_rpow hB (ν := 1) one_pos
  have h3 : Tendsto (fun M : ℕ => Real.log (Real.exp 1 * M)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (Real.exp_pos 1))
  have h4 : Tendsto (fun M : ℕ => CF * (M : ℝ) ^ (-(0.40 : ℝ))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (y := 0.40) (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul CF
    rwa [mul_zero] at h
  filter_upwards [h1, h2, eventually_ge_atTop M₁, eventually_ge_atTop 1, h3.eventually_ge_atTop CF,
    h4.eventually (eventually_le_nhds one_pos)] with M a1 a2 a3 a4 a5 a6
  refine ⟨a1, fun j => ?_, a3, a4, a5, a6⟩
  have h := a2 j
  rwa [Real.rpow_one] at h

/-- The union bound over the cube and its subcubes (proof of Lemma 16.7). -/
lemma union_bound {J r B D D0 : ℝ} (hJ : 10000 ≤ J) (hB : 1000 ≤ B) (hD : 0 < D) (hD0 : 2 * B * D + 24 * B + 1 + D ≤ D0)
    (hr1 : J ^ (200 : ℝ) ≤ r) (hr2 : r ≤ J ^ (200 * B)) {n N k : ℕ} (hn : n = ⌈r ^ 4⌉₊) (hN : J ^ (100 : ℝ) ≤ N)
    (hk : k ≤ (n + 1) ^ 3) : (n : ℝ) ^ (-D0) + k * (N : ℝ) ^ (-D0) ≤ 2 * r ^ (-D) := by
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hr : 1 ≤ r := (Real.one_le_rpow hJ1 (by norm_num)).trans hr1
  have hr0 : 0 < r := by linarith
  have hBD : 0 ≤ B * D := mul_nonneg (by linarith) hD.le
  have hD0D : D ≤ D0 := by linarith
  have hD00 : 0 ≤ D0 := by linarith
  have hr4 : r ≤ r ^ 4 := le_self_pow₀ hr (by norm_num)
  have hnr : r ^ 4 ≤ (n : ℝ) := by
    rw [hn]
    exact Nat.le_ceil _
  have h1 : (n : ℝ) ^ (-D0) ≤ r ^ (-D) :=
    (Real.rpow_le_rpow_of_nonpos hr0 (hr4.trans hnr) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hr (neg_le_neg hD0D))
  have h2 : (n : ℝ) + 1 ≤ J ^ (800 * B + 1) := by
    have h3 : (n : ℝ) ≤ r ^ 4 + 1 := by
      rw [hn]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have h4 : r ^ 4 ≤ J ^ (800 * B) := by
      refine (pow_le_pow_left₀ hr0.le hr2 4).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
      norm_num
      ring_nf
    have h5 : 1 ≤ J ^ (800 * B) := Real.one_le_rpow hJ1 (by linarith)
    rw [Real.rpow_add_one hJ0.ne']
    have h6 : J ^ (800 * B) * 3 ≤ J ^ (800 * B) * J := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have h7 : (k : ℝ) ≤ J ^ ((800 * B + 1) * 3) := by
    have h8 : (k : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by exact_mod_cast hk
    refine h8.trans ((pow_le_pow_left₀ (by positivity) h2 3).trans_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
    norm_num
  have h9 : (N : ℝ) ^ (-D0) ≤ J ^ (100 * -D0) := by
    rw [Real.rpow_mul hJ0.le]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hJ0 _) hN (by linarith)
  have h10 : (k : ℝ) * (N : ℝ) ^ (-D0) ≤ r ^ (-D) := by
    refine (mul_le_mul h7 h9 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hJ0.le _)).trans ?_
    rw [← Real.rpow_add hJ0]
    have h11 : J ^ (200 * B * -D) ≤ r ^ (-D) := by
      rw [Real.rpow_mul hJ0.le]
      exact Real.rpow_le_rpow_of_nonpos hr0 hr2 (by linarith)
    refine (Real.rpow_le_rpow_of_exponent_le hJ1 ?_).trans h11
    have e1 : 200 * B * -D = -(200 * (B * D)) := by ring
    have e2 : 2 * B * D = 2 * (B * D) := by ring
    linarith
  linarith

/-- The side `⌈r^4⌉` of the cube of the run is between `J^{100}` and `J^{B^3}`. -/
lemma run_side {J r B : ℝ} (hJ : 10000 ≤ J) (hB : 1000 ≤ B) (hr1 : J ^ (200 : ℝ) ≤ r) (hr2 : r ≤ J ^ (200 * B)) :
    J ^ 100 ≤ (⌈r ^ 4⌉₊ : ℝ) ∧ (⌈r ^ 4⌉₊ : ℝ) ≤ J ^ (B ^ 3) := by
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hr : (1 : ℝ) ≤ r := (Real.one_le_rpow hJ1 (by norm_num)).trans hr1
  have hnr : r ^ 4 ≤ (⌈r ^ 4⌉₊ : ℝ) := Nat.le_ceil _
  have hn800 : J ^ 800 ≤ (⌈r ^ 4⌉₊ : ℝ) := by
    have h1 : J ^ (200 : ℝ) = J ^ 200 := by exact_mod_cast Real.rpow_natCast J 200
    have h2 : (J ^ 200) ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (pow_nonneg hJ0.le _) (h1 ▸ hr1) 4
    rw [← pow_mul] at h2
    exact h2.trans hnr
  refine ⟨(pow_le_pow_right₀ hJ1 (by norm_num)).trans hn800, ?_⟩
  have h3 : (⌈r ^ 4⌉₊ : ℝ) ≤ r ^ 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h4 : r ^ 4 ≤ J ^ (800 * B) := by
    refine (pow_le_pow_left₀ (by linarith) hr2 4).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
    norm_num
    ring_nf
  have h5 : 1 ≤ J ^ (800 * B) := Real.one_le_rpow hJ1 (by linarith)
  have h6 : J ^ (800 * B) * 2 ≤ J ^ (800 * B + 1) := by
    rw [Real.rpow_add_one hJ0.ne']
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h7 : J ^ (800 * B + 1) ≤ J ^ (B ^ 3) := by
    refine Real.rpow_le_rpow_of_exponent_le hJ1 ?_
    have h9 : (1000000 : ℝ) ≤ B ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num) hB 2
      exact le_trans (by norm_num) h
    have h8 : 1000000 * B ≤ B ^ 3 := by
      rw [pow_succ B 2]
      exact mul_le_mul_of_nonneg_right h9 (by linarith)
    linarith
  linarith

/-- The side `⌈J^{100}⌉` of the auxiliary subcubes. -/
lemma small_side (hJ : 1 ≤ J) : J ^ 100 ≤ (⌈J ^ (100 : ℝ)⌉₊ : ℝ) ∧ 1 ≤ ⌈J ^ (100 : ℝ)⌉₊ := by
  have e100 : J ^ (100 : ℝ) = J ^ 100 := by exact_mod_cast Real.rpow_natCast J 100
  have h : J ^ 100 ≤ (⌈J ^ (100 : ℝ)⌉₊ : ℝ) := e100 ▸ Nat.le_ceil _
  refine ⟨h, ?_⟩
  have h1 : (1 : ℝ) ≤ (⌈J ^ (100 : ℝ)⌉₊ : ℝ) := (one_le_pow₀ hJ).trans h
  exact_mod_cast h1

/-- There are at most `(n+1)^3` subcubes of side `N` of a cube of side `n`. -/
lemma card_subcubes (a₀ : Site) (n N : ℕ) (hN : 1 ≤ N) (Sb : Finset Site)
    (hSb : Sb ⊆ Fintype.piFinset fun i => Finset.Icc (a₀ i) (a₀ i + n)) : Sb.card ≤ (n + 1) ^ 3 ∧
      ∀ b : Site, cube b N ⊆ cube a₀ n → b ∈ Fintype.piFinset fun i => Finset.Icc (a₀ i) (a₀ i + n) := by
  constructor
  · refine (Finset.card_le_card hSb).trans (le_of_eq ?_)
    rw [Fintype.card_piFinset]
    have e : ∀ i : Fin 3, (Finset.Icc (a₀ i) (a₀ i + n)).card = n + 1 := fun i => by
      rw [Int.card_Icc]
      omega
    rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro b h
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h1 : (fun i => b i + 1) ∈ cube b N := by
      unfold cube box
      rw [Finset.mem_Icc]
      exact ⟨fun i => le_rfl, fun i => by
        change b i + 1 ≤ b i + N
        omega⟩
    have h2 := h h1
    unfold cube box at h2
    rw [Finset.mem_Icc] at h2
    have h3 := h2.1 i
    have h4 := h2.2 i
    change a₀ i + 1 ≤ b i + 1 at h3
    change b i + 1 ≤ a₀ i + n at h4
    omega

/-- The union bound for a set covered by one bad set and a finite family of bad sets. -/
lemma measure_cover {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T bad₀ : Set Ω) (bad : Site → Set Ω) (Sb : Finset Site)
    (h : T ⊆ bad₀ ∪ ⋃ b ∈ Sb, bad b) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h0 : P bad₀ ≤ ENNReal.ofReal x)
    (h1 : ∀ b ∈ Sb, P (bad b) ≤ ENNReal.ofReal y) (hsum : x + Sb.card * y ≤ z) : P T ≤ ENNReal.ofReal z := by
  have h2 : P (⋃ b ∈ Sb, bad b) ≤ ENNReal.ofReal ((Sb.card : ℝ) * y) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h1).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine (measure_mono h).trans ((measure_union_le _ _).trans ((add_le_add h0 h2).trans ?_))
  rw [← ENNReal.ofReal_add hx (mul_nonneg (Nat.cast_nonneg _) hy)]
  exact ENNReal.ofReal_le_ofReal hsum

/-- A good cube of the run: the positive branch exists, is unique and satisfies `QD.M11Interior.CubeFacts`. -/
def GoodFacts (cf : Cond) (J E CF : ℝ) (sol : UpperSolMap M) (Q : Finset Site)
    (H' : Matrix (Q × Fin M) (Q × Fin M) ℂ) : Prop :=
  ∃ gE : Q → ℂ, IsPositiveBranch H' (walkMatrix cf Q) (timeOf J) E gE ∧
    (∀ g, IsPositiveBranch H' (walkMatrix cf Q) (timeOf J) E g → g = gE) ∧ CubeFacts cf J E CF H' gE (sol cf Q H')

/-- **The comparison on a good event** (proof of Lemma 16.7). -/
lemma good_event (hRec : QD.M11Reconstruction.Stmt) : ∃ Cf : ℝ, 0 ≤ Cf ∧
    ∀ (M : ℕ) (J E CF v₀ CN B cstar : ℝ) (sol : UpperSolMap M) (cf : Cond) (a₀ : Site) (n : ℕ),
    0 < cstar → cstar ≤ 1 / 12 → (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) → 10000 ≤ J → |E| ≤ 2 → 0 < v₀ →
    v₀ ≤ vStarReal E → 8 / v₀ ≤ J → 0 < CN → CN ≤ J → 0 ≤ CF → CF ≤ Real.log (Real.exp 1 * M) → 1 ≤ M → (M : ℝ) ≤ J →
    J ^ 100 ≤ (n : ℝ) → (n : ℝ) ≤ J ^ (B ^ 3) → AgreeAt B 10 CN J →
    ∀ (Ω : Type) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (ω : Ω),
    GoodFacts cf J E CF sol (cube a₀ n) (hermitianBM (walkMatrix cf (cube a₀ n)) W (timeOf J).toNNReal ω) →
    (∀ b : Site, cube b ⌈J ^ (100 : ℝ)⌉₊ ⊆ cube a₀ n → GoodFacts cf J E CF sol (cube b ⌈J ^ (100 : ℝ)⌉₊)
      (hermitianBM (walkMatrix cf (cube b ⌈J ^ (100 : ℝ)⌉₊)) W (timeOf J).toNNReal ω)) →
    ∀ g : cube a₀ n → ℂ, IsPositiveBranch (hermitianBM (walkMatrix cf (cube a₀ n)) W (timeOf J).toNNReal ω)
        (walkMatrix cf (cube a₀ n)) (timeOf J) E g →
      (∀ p p' : EdgeScalarField Site, (∀ x c, p x c ≠ 0 → FarIn (cube a₀ n) J x) →
        (∀ x c, p' x c ≠ 0 → x ∈ cube a₀ n) →
        |cubeB cf a₀ n J E (hermitianBM (walkMatrix cf (cube a₀ n)) W (timeOf J).toNNReal ω) g p' p -
          statFormB sol E J (cf, fun ι => W ι (timeOf J).toNNReal ω / √(((timeOf J).toNNReal : ℝ≥0) : ℝ)) p' p| ≤
          (Cf * (1 + CF) + 1) * J ^ (-3 : ℝ) * cN (cube a₀ n) p' * √(∑ᶠ x : Site, ∑ c, p x c ^ 2)) ∧
      ∀ x : cube a₀ n, FarIn (cube a₀ n) J x.1 →
        |(transposeSum (slidingTransform (slidingAverage (cube a₀ n) (ellOf J)) (massRatio g (vStarReal E))) x).re -
          auxMass sol E J (cf, fun ι => W ι (timeOf J).toNNReal ω / √(((timeOf J).toNNReal : ℝ≥0) : ℝ)) x.1| ≤
          (Cf * (1 + CF) + 1) * J ^ (-3 : ℝ) := by
  obtain ⟨Cf, hCf, hdet⟩ := interior_det hRec
  refine ⟨Cf, hCf, fun M J E CF v₀ CN B cstar sol cf a₀ n hc0 hc1 hcf hdeg hJ hE hv0 hv hJv hCN hCNJ hCF hCFM h1M hMJ
    hn100 hnB hag Ω W ω hΛ hsubf g hg => ?_⟩
  have hJ3 : (1000 : ℝ) ≤ J := le_trans (by norm_num) hJ
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hc : ∀ x j, 0 ≤ cf x j := fun x i => hc0.le.trans (hcf x i)
  obtain ⟨hN100, hN1⟩ := small_side hJ1
  have hNn : ⌈J ^ (100 : ℝ)⌉₊ ≤ n := by
    have e100 : J ^ (100 : ℝ) = J ^ 100 := by exact_mod_cast Real.rpow_natCast J 100
    exact Nat.ceil_le.2 (e100 ▸ hn100)
  obtain ⟨gE, -, huniq, hfΛ⟩ := hΛ
  obtain rfl := huniq g hg
  have hin : ∀ Q : Finset Site, cubeInputOf cf (fun ι => W ι (timeOf J).toNNReal ω /
        √(((timeOf J).toNNReal : ℝ≥0) : ℝ)) Q (timeOf J) =
      hermitianBM (walkMatrix cf Q) W (timeOf J).toNNReal ω := fun Q => cubeInputOf_eq W ω Q hJ3
  have h1 := hdet M J E CF v₀ CN sol cf (fun ι => W ι (timeOf J).toNNReal ω / √(((timeOf J).toNNReal : ℝ≥0) : ℝ))
    a₀ n hc hdeg hJ hv0 hv hJv hCN.le hCNJ hCF hCFM h1M hMJ hn100 g
  rw [hin] at h1
  obtain ⟨hforms, hmass⟩ := h1 hfΛ fun b h => by
    obtain ⟨gE', -, -, hf'⟩ := hsubf b h
    rw [hin]
    refine ⟨gE', hf', ?_⟩
    have hn1 : 1 ≤ n := hN1.trans hNn
    exact hag n hn1 hnB (cube a₀ n) (cube b ⌈J ^ (100 : ℝ)⌉₊) h _ ⟨a₀, rfl⟩ ⟨b, rfl⟩ hNn cstar hc0 hc1 cf hcf
      hdeg M h1M W (timeOf J).toNNReal ω E hE _ _ hfΛ.hermitian hf'.hermitian hfΛ.range hf'.range hfΛ.norm hf'.norm
      hfΛ.upper hf'.upper
  have hC0 : 0 ≤ Cf * (1 + CF) := mul_nonneg hCf (by linarith)
  have hJm : 0 ≤ J ^ (-3 : ℝ) := Real.rpow_nonneg hJ0.le _
  constructor
  · intro p p' hp hp'
    have e : cubeB cf a₀ n J E (hermitianBM (walkMatrix cf (cube a₀ n)) W (timeOf J).toNNReal ω) g p' p =
        polarize (cubeQuadB cf a₀ n J (realOnSites (remE cf J E
          (hermitianBM (walkMatrix cf (cube a₀ n)) W (timeOf J).toNNReal ω) g))) p' p := by
      unfold cubeB cubeFormB
      rw [cubeRemainder_eq _ g hJ0.le]
    rw [e]
    exact (hforms p p' hp hp').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hJm) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))
  · intro x hx
    exact (hmass x hx).trans (le_mul_of_one_le_left hJm (le_add_of_nonneg_left hC0))

end QD.M11Interior
