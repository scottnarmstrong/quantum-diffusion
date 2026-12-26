module

public import QD.Proofs.IncrementsColumns.Cube
public import QD.Proofs.IncrementsColumns.Multiplier
public import QD.Statements.M10.PCut
public import QD.Statements.M9.Induction
public import QD.Statements.Background.BrownianFamilyExists
public import QD.Lib.ParamsExist
public import QD.Lib.LengthLarge
public import QD.Lib.LevelGrid
public import QD.Lib.GridDiameter
public import QD.Lib.GoodInitial

/-!
# Lemma 20.3: the whole column under the law of `H`

The sample space carrying `H` with the cube matrices, the inner ball (where a bound of the
blocks of the cube resolvent is transferred by Proposition 15.1), the sum of the ball and the annuli, and the choice of the
level
`J = J_j` with `J^{50} ≤ h < J_{j+1}^{50}`.
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate ENNReal NNReal

namespace QD.IncrementsColumns

variable {M : ℕ}

/-! ### The sample space -/

lemma measurable_latticeBM_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (c : Cond) :
    Measurable fun ω => latticeBM c W 1 ω := by
  have hWm : Measurable fun ω => fun ι => W ι 1 ω :=
    Measurable.of_eval fun ι => (hW.2.2.2.1 ι 1).mono (ℱ.le 1) le_rfl
  have e : (fun ω => latticeBM c W 1 ω) = QD.Lib.LatticeNoise.noiseMatrix c ∘ fun ω => fun ι => W ι 1 ω := by
    funext ω
    rfl
  rw [e]
  exact (QD.Lib.LatticeNoise.measurable_noiseMatrix_right c).comp hWm

/-- Almost surely `H` is good: this is the growth clause of Proposition 15.1. -/
lemma ae_good_of_pcut (hPC : QD.PCut.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {c : Cond}
    (h1 : ∀ x j, cstar ≤ c x j) (h2 : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) :
    ∀ᵐ ω ∂P, QD.Lib.ResolventLimit.Good (latticeBM c W 1 ω) := by
  obtain ⟨C, cc, -, -, CD, h⟩ := hPC
  refine (h cstar hc0 hc1 c h1 h2 M hM Ω mΩ P ℱ W hW).2.1.mono fun ω hω => ?_
  exact QD.Lib.ResolventLimit.good_of_growth (QD.Lib.LatticeSelfAdjoint.latticeBM_herm c W 1 ω)
    (fun a b hab => QD.Lib.LatticeSupport.latticeBM_eq_zero_of_notMem_starSites c W 1 ω hab) hω.2

/-! ### The inner ball -/

/-- **The inner ball** (proof of Lemma 20.3): if the blocks of the resolvent of the cube of side `n` centred at `x₀` obey the
bound
`pf` outside an event of probability `q`, the weighted mass of the column on the ball of radius `n/4` is controlled by `pf`. -/
lemma inner_bound {C c CD : ℝ} (hC : 0 < C) (hc : 0 < c) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (M : ℕ), 1 ≤ M → ∀ (S : Sample M) (x₀ : Site) (n : ℕ), 8 ≤ n →
    ∀ Λ : Finset Site, Λ = cube (fun i => x₀ i - ((n / 2 : ℕ) : ℤ)) n →
    S.P {ω | ¬ CutEvent C c (cutBound CD n M) n Λ (S.H ω) (S.H1 Λ ω)} ≤
      ENNReal.ofReal ((n : ℝ) ^ (-((2 * k + 2 : ℕ) : ℝ))) →
    ∀ (E η : ℝ), 0 < η → η ≤ 1 → (η ^ 3)⁻¹ ≤ (n : ℝ) → ∀ w : ℂ,
      (w = (E : ℂ) + (η : ℂ) * Complex.I ∨ w = conj ((E : ℂ) + (η : ℂ) * Complex.I)) →
    ∀ pf : Site → Site → ℝ, (∀ x y, pf x y = pf y x) → ∀ q : ℝ≥0∞,
    S.P {ω | ¬ ∀ x y : Λ, matOpNorm (block (S.H1 Λ ω -
      ((E : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ x y) ≤ pf x.1 y.1} ≤ q →
    ∫⁻ ω, ∑ x ∈ ballS x₀ (n / 4), ENNReal.ofReal ((1 + Site.norm (x - x₀)) ^ (2 * k) *
        mass w x₀ x (S.H ω)) ∂S.P ≤
      ENNReal.ofReal (2 * ∑ x ∈ ballS x₀ (n / 4), (1 + Site.norm (x - x₀)) ^ (2 * k) * pf x x₀ ^ 2 + B) +
        ENNReal.ofReal ((5 * (n : ℝ)) ^ (2 * k) * η⁻¹ ^ 2) * q := by
  obtain ⟨B, hB, hcut⟩ := cut_error_sq_le (CD := CD) hC hc (2 * k + 4)
  refine ⟨54 * 25 ^ k * B + 25 ^ k, by positivity,
    fun M hM S x₀ n hn Λ hΛ hP E η hη hη1 hηn w hw pf hpf q hq => ?_⟩
  obtain ⟨K, hK⟩ : ∃ t : ℕ, t = n / 4 := ⟨_, rfl⟩
  rw [← hK]
  have hK1 : 1 ≤ K := by omega
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hK0 : (0 : ℝ) < K := one_pos.trans_le hKr
  have hnr : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hnr]
  set wt : Site → ℝ := fun x => (1 + Site.norm (x - x₀)) ^ (2 * k) with hwt
  have hwt0 : ∀ x, 0 ≤ wt x := fun x => pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _
  have hwim : |w.im| = η := by
    rcases hw with h | h <;> rw [h] <;> simp [abs_of_pos hη]
  have hw0 : w.im ≠ 0 := abs_pos.1 (hwim ▸ hη)
  have hmemΛ : ∀ x : Site, supDist x x₀ ≤ K → x ∈ Λ := by
    intro x hx
    rw [hΛ]
    unfold cube QD.box
    rw [Finset.mem_Icc]
    have h : ∀ i, (x i - x₀ i).natAbs ≤ K := fun i =>
      (Finset.le_sup (f := fun i => (x i - x₀ i).natAbs) (Finset.mem_univ i)).trans hx
    constructor <;> intro i <;> dsimp only <;> have := h i <;> omega
  have hfar : ∀ y : Site, y ∉ Λ → (K : ℝ) ≤ (supDist x₀ y : ℝ) := by
    intro y hy
    refine Nat.cast_le.2 (le_of_not_gt fun h => hy (hmemΛ y ?_))
    have e : supDist y x₀ = supDist x₀ y := by
      unfold supDist
      exact Finset.sup_congr rfl fun i _ => by omega
    omega
  have hx₀ : x₀ ∈ Λ := hmemΛ x₀ (by simp [supDist])
  have hwtb : ∀ x ∈ ballS x₀ K, wt x ≤ (5 * (K : ℝ)) ^ (2 * k) := fun x hx =>
    weight_le_of_mem_ballS k hx (by omega)
  have hsum : ∀ ω, ∑ x ∈ ballS x₀ K, ENNReal.ofReal (wt x * mass w x₀ x (S.H ω)) =
      ENNReal.ofReal (∑ x ∈ ballS x₀ K, wt x * mass w x₀ x (S.H ω)) := fun ω =>
    (ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hwt0 x) (mass_nonneg _ _ _ _)).symm
  set G : ℝ := 2 * ∑ x ∈ ballS x₀ K, wt x * pf x x₀ ^ 2 + 54 * 25 ^ k * B with hG
  have hG0 : 0 ≤ G := add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun x _ =>
    mul_nonneg (hwt0 x) (sq_nonneg _))) (by positivity)
  set U : ℝ := (5 * (n : ℝ)) ^ (2 * k) * η⁻¹ ^ 2 with hU
  have hU0 : 0 ≤ U := by positivity
  have hKn : (K : ℝ) ≤ n := by
    have h : K ≤ n := by omega
    exact_mod_cast h
  have hmass : ∀ ω, QD.Lib.ResolventLimit.Good (S.H ω) →
      ∑ x ∈ ballS x₀ K, wt x * mass w x₀ x (S.H ω) ≤ U := by
    intro ω g
    have h1 : ∀ x ∈ ballS x₀ K, wt x * mass w x₀ x (S.H ω) ≤ (5 * (n : ℝ)) ^ (2 * k) * mass w x₀ x (S.H ω) :=
      fun x hx => mul_le_mul_of_nonneg_right ((hwtb x hx).trans
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hKn (by norm_num)) _)) (mass_nonneg _ _ _ _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, hU, ← hwim]
    exact mul_le_mul_of_nonneg_left (sum_mass_le g hw0 _ _) (by positivity)
  set B1 : Set S.Ω := {ω | ¬ CutEvent C c (cutBound CD n M) n Λ (S.H ω) (S.H1 Λ ω)} with hB1
  set B2 : Set S.Ω := {ω | ¬ ∀ x y : Λ, matOpNorm (block (S.H1 Λ ω -
      ((E : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ x y) ≤ pf x.1 y.1} with hB2
  have hgood : ∀ ω, QD.Lib.ResolventLimit.Good (S.H ω) → ω ∉ B1 ∪ B2 →
      ∑ x ∈ ballS x₀ K, wt x * mass w x₀ x (S.H ω) ≤ G := by
    intro ω g hω
    have hev : CutEvent C c (cutBound CD n M) n Λ (S.H ω) (S.H1 Λ ω) :=
      not_not.1 fun h => hω (Or.inl h)
    have hbd : ∀ x y : Λ, matOpNorm (block (S.H1 Λ ω -
        ((E : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ x y) ≤ pf x.1 y.1 :=
      not_not.1 fun h => hω (Or.inr h)
    obtain ⟨hbn, hcol⟩ := cut_column hC.le hev g hx₀ hη hη1 (Nat.cast_nonneg K) hfar hw
    have hn1 : (1 : ℝ) ≤ n := by linarith only [hnr]
    have hnK : (n : ℝ) ≤ 8 * K := by
      have h : n ≤ 8 * K := by omega
      exact_mod_cast h
    have hble : cutBound CD n M ≤ |CD| * (1 + √(Real.log (n : ℝ))) := by
      unfold cutBound
      refine mul_le_mul (le_abs_self _) (add_le_add le_rfl (Real.sqrt_le_sqrt ?_)) (by positivity) (abs_nonneg _)
      exact div_le_self (Real.log_nonneg hn1) (by exact_mod_cast hM)
    have hβ := hcut K _ η _ hKr hn1 hnK hη (hηn.trans hnK) hbn hble
    have hx : ∀ x ∈ ballS x₀ K, wt x * mass w x₀ x (S.H ω) ≤ 2 * (wt x * pf x x₀ ^ 2) +
        (5 * (K : ℝ)) ^ (2 * k) * (2 * (B / (K : ℝ) ^ (2 * k + 4))) := by
      intro x hx
      have hxΛ : x ∈ Λ := hmemΛ x (mem_ballS.1 hx)
      have h1 := (hcol x).2 hxΛ (pf x x₀) (hbd ⟨x, hxΛ⟩ ⟨x₀, hx₀⟩) ((hbd ⟨x₀, hx₀⟩ ⟨x, hxΛ⟩).trans_eq (hpf x₀ x))
      refine (mul_le_mul_of_nonneg_left h1 (hwt0 x)).trans ?_
      rw [mul_add, mul_left_comm (wt x) 2]
      refine add_le_add le_rfl ?_
      exact mul_le_mul (hwtb x hx) (mul_le_mul_of_nonneg_left hβ zero_le_two) (by positivity) (by positivity)
    refine (Finset.sum_le_sum hx).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hG]
    refine add_le_add le_rfl ?_
    have hcard : ((ballS x₀ K).card : ℝ) ≤ 27 * (K : ℝ) ^ 3 := by
      have h1 : (ballS x₀ K).card ≤ (3 * K) ^ 3 := by
        rw [card_ballS]
        exact Nat.pow_le_pow_left (by omega) 3
      refine (Nat.cast_le.2 h1).trans_eq ?_
      push_cast
      ring
    refine (mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity)
      (mul_nonneg zero_le_two (div_nonneg hB (by positivity))))).trans ?_
    have e : (5 * (K : ℝ)) ^ (2 * k) = 25 ^ k * (K : ℝ) ^ (2 * k) := by
      rw [mul_pow, pow_mul]
      norm_num
    have hK' : (K : ℝ) ≠ 0 := hK0.ne'
    have e2 : 27 * (K : ℝ) ^ 3 * ((5 * (K : ℝ)) ^ (2 * k) * (2 * (B / (K : ℝ) ^ (2 * k + 4)))) =
        54 * 25 ^ k * B / K := by
      rw [e, pow_add]
      field_simp
      ring
    rw [e2]
    exact div_le_self (by positivity) hKr
  have hae : ∀ᵐ ω ∂S.P,
      (ω ∉ B1 ∪ B2 → ∑ x ∈ ballS x₀ K, ENNReal.ofReal (wt x * mass w x₀ x (S.H ω)) ≤ ENNReal.ofReal G) ∧
      ∑ x ∈ ballS x₀ K, ENNReal.ofReal (wt x * mass w x₀ x (S.H ω)) ≤ ENNReal.ofReal U := by
    refine S.good.mono fun ω g => ⟨fun hω => ?_, ?_⟩
    · rw [hsum]
      exact ENNReal.ofReal_le_ofReal (hgood ω g hω)
    · rw [hsum]
      exact ENNReal.ofReal_le_ofReal (hmass ω g)
  refine (lintegral_le_of_event S.P _ _ _ _ hae).trans ?_
  have hPB : S.P (B1 ∪ B2) ≤ ENNReal.ofReal ((n : ℝ) ^ (-((2 * k + 2 : ℕ) : ℝ))) + q :=
    (measure_union_le _ _).trans (add_le_add hP hq)
  refine (add_le_add le_rfl (mul_le_mul_right hPB _)).trans ?_
  rw [mul_add, ← add_assoc, ← ENNReal.ofReal_mul hU0, ← ENNReal.ofReal_add hG0 (by positivity)]
  refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rw [hG, add_assoc]
  refine add_le_add le_rfl (add_le_add le_rfl ?_)
  have hη2 : η⁻¹ ^ 2 ≤ n := by
    refine le_trans ?_ hηn
    rw [← inv_pow]
    exact pow_le_pow_right₀ ((one_le_inv₀ hη).2 hη1) (by norm_num)
  rw [Real.rpow_neg hn0.le, Real.rpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hn0 _), hU]
  have e : (5 * (n : ℝ)) ^ (2 * k) = 25 ^ k * (n : ℝ) ^ (2 * k) := by
    rw [mul_pow, pow_mul]
    norm_num
  rw [e, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left hη2 (by positivity)).trans ?_
  rw [← pow_succ]
  exact pow_le_pow_right₀ (by linarith only [hnr]) (by omega)
/-! ### All of the lattice -/

/-- **The whole column** (proof of Lemma 20.3): the inner ball and the annuli, under the law of `H`.
-/
lemma total_bound {C c CD : ℝ} (hC : 0 < C) (hc : 0 < c) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (M : ℕ), 1 ≤ M → ∀ (S : Sample M) (x₀ : Site),
    (∀ (n : ℕ) (Λ : Finset Site), 1 ≤ n → IsCubeOfSide Λ n →
      S.P {ω | ¬ CutEvent C c (cutBound CD n M) n Λ (S.H ω) (S.H1 Λ ω)} ≤
        ENNReal.ofReal ((n : ℝ) ^ (-((2 * k + 2 : ℕ) : ℝ)))) →
    ∀ (K₀ : ℕ), 1 ≤ K₀ → ∀ (E η : ℝ), 0 < η → η ≤ 1 → (η ^ 3)⁻¹ ≤ 8 * (K₀ : ℝ) → ∀ w : ℂ,
      (w = (E : ℂ) + (η : ℂ) * Complex.I ∨ w = conj ((E : ℂ) + (η : ℂ) * Complex.I)) →
    ∀ I : ℝ≥0∞, ∫⁻ ω, ∑ x ∈ ballS x₀ K₀, ENNReal.ofReal ((1 + Site.norm (x - x₀)) ^ (2 * k) *
        mass w x₀ x (S.H ω)) ∂S.P ≤ I →
    ∫⁻ A, ∑' x, ENNReal.ofReal ((1 + Site.norm (x - x₀)) ^ (2 * k) * mass w x₀ x A) ∂(S.P.map S.H) ≤
      I + ENNReal.ofReal A := by
  obtain ⟨A, hA, han⟩ := annulus_bound (CD := CD) hC hc k
  refine ⟨2 * A, mul_nonneg zero_le_two hA,
    fun M hM S x₀ hcut K₀ hK₀ E η hη hη1 hηK w hw I hI => ?_⟩
  have hwim : |w.im| = η := by
    rcases hw with h | h <;> rw [h] <;> simp [abs_of_pos hη]
  have hw0 : w.im ≠ 0 := abs_pos.1 (hwim ▸ hη)
  set f : Site → Mat M → ℝ≥0∞ := fun x A =>
    ENNReal.ofReal ((1 + Site.norm (x - x₀)) ^ (2 * k) * mass w x₀ x A) with hf
  have hfm : ∀ x, Measurable (f x) := fun x => ((measurable_mass hw0 x₀ x).const_mul _).ennreal_ofReal
  have hfH : ∀ x, Measurable fun ω => f x (S.H ω) := fun x => (hfm x).comp S.measurable_H
  have hsum : ∀ F : Finset Site, Measurable fun ω => ∑ x ∈ F, f x (S.H ω) := fun F =>
    Finset.measurable_fun_sum F fun x _ => hfH x
  rw [lintegral_map (Measurable.tsum hfm) S.measurable_H]
  refine (lintegral_mono fun ω => tsum_le_ball_add_annuli (fun x => f x (S.H ω)) x₀ hK₀).trans ?_
  rw [lintegral_add_left (hsum _), lintegral_tsum fun j => (hsum _).aemeasurable]
  refine add_le_add hI ((ENNReal.tsum_le_tsum fun j => ?_).trans (tsum_annuli_le hA hK₀))
  have hK : 1 ≤ 2 ^ j * K₀ := Nat.mul_pos (pow_pos two_pos j) hK₀
  have e : 2 ^ (j + 1) * K₀ = 2 * (2 ^ j * K₀) := by ring
  rw [e]
  refine han M hM S x₀ _ hK (hcut _ _ (Nat.le_add_left 1 _) (isCubeOfSide_ballS x₀ _)) E η hη hη1 ?_ w hw
  refine hηK.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) (by norm_num))
  exact Nat.le_mul_of_pos_left _ (pow_pos two_pos j)

/-! ### The level of a height -/

/-- The level `J = J_j` with `J^{50} ≤ h < J_{j+1}^{50}` (proof of Lemma 20.3). -/
lemma exists_level_fifty {B h : ℝ} (hB : 2 ≤ B) (h2 : ∀ j, 2 ≤ lengthJ M B j) (h0 : lengthJ M B 0 ^ 50 ≤ h) :
    ∃ j, lengthJ M B j ^ 50 ≤ h ∧ h < (lengthJ M B j ^ B) ^ 50 := by
  classical
  have hstep : ∀ j, lengthJ M B (j + 1) = lengthJ M B j ^ B := fun _ => rfl
  have hgrow : ∀ j, (2 : ℝ) ^ j ≤ lengthJ M B j := by
    intro j
    induction j with
    | zero => exact (pow_zero (2 : ℝ)).le.trans (one_le_two.trans (h2 0))
    | succ j ih =>
      rw [hstep, pow_succ]
      have h1 : (1 : ℝ) ≤ lengthJ M B j := one_le_two.trans (h2 j)
      have h3 := Real.rpow_le_rpow_of_exponent_le h1 hB
      rw [Real.rpow_two] at h3
      refine le_trans ?_ h3
      rw [sq]
      exact mul_le_mul ih (h2 j) zero_le_two (zero_le_one.trans h1)
  have hex : ∃ j, h < lengthJ M B j ^ 50 := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt h (one_lt_two (α := ℝ))
    exact ⟨N, hN.trans_le ((hgrow N).trans (le_self_pow₀ (one_le_two.trans (h2 N)) (by norm_num)))⟩
  have hne : Nat.find hex ≠ 0 := by
    intro he
    have h1 := Nat.find_spec hex
    rw [he] at h1
    exact absurd h0 (not_le.2 h1)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
  refine ⟨j, not_lt.1 (Nat.find_min hex (hj ▸ Nat.lt_succ_self j)), ?_⟩
  have h1 := Nat.find_spec hex
  rw [hj] at h1
  exact h1

end QD.IncrementsColumns
