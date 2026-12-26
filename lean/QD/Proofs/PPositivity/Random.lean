module

public import QD.Statements.M10.PCut
public import QD.Lib.DiagonalResolvent
public import QD.Lib.M8Stretch.Stop
public import QD.Lib.MeasurableFrame
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Proposition 15.3: moments of the blocks and measurability of the diagonal block of the resolvent

proof of Proposition 15.3 ("The denominator has bounded moments of every fixed order by Proposition 15.1"). The
measurability of `ω ↦ G_xx(E+iη)` is implicit in the paper: the cube resolvents of Proposition 15.1, which are measurable,
converge to it
almost surely ((15.1) on the cubes `{x-k, …, x+k}³`, Borel–Cantelli).
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal

namespace QD.PPositivity

open QD.Lib.DiagonalResolvent

variable {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}

lemma measurable_latticeBM_entry (hW : IsBrownianFamily P ℱ W) (cf : Cond) (a b : Site × Fin M) :
    Measurable fun ω => latticeBM cf W 1 ω a b := by
  have h : ∀ i, Measurable (W i 1) := fun i => (hW.2.2.2.1 i 1).mono (ℱ.le 1) le_rfl
  unfold latticeBM
  split_ifs <;> try fun_prop
  refine Finset.measurable_sum _ fun j _ => Measurable.add ?_ ?_ <;> split_ifs <;> fun_prop

lemma measurable_norm_blockOf (hW : IsBrownianFamily P ℱ W) (cf : Cond) (y x : Site) :
    Measurable fun ω => ‖blockOf (latticeBM cf W 1 ω) y x‖ := by
  have hc : Continuous fun f : Fin M → Fin M → ℂ => ‖(Matrix.of f : Matrix (Fin M) (Fin M) ℂ)‖ :=
    continuous_norm.comp continuous_id
  exact hc.measurable.comp (measurable_pi_iff.2 fun o => measurable_pi_iff.2 fun o' =>
    measurable_latticeBM_entry hW cf (y, o) (x, o'))

/-- `Y^k` is bounded by the values of the integer levels below `Y`. -/
lemma pow_le_levels (N₀ k : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    ENNReal.ofReal (Y ^ k) ≤ ENNReal.ofReal ((N₀ : ℝ) ^ k) +
      ∑' i : ℕ, if ((N₀ + i : ℕ) : ℝ) < Y then ENNReal.ofReal (((N₀ + i + 1 : ℕ) : ℝ) ^ k) else 0 := by
  by_cases h : Y ≤ N₀
  · exact le_add_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hY h k))
  have hlt : N₀ < ⌈Y⌉₊ := Nat.lt_ceil.2 (not_le.1 h)
  obtain ⟨i, hi⟩ : ∃ i, ⌈Y⌉₊ = N₀ + i + 1 := ⟨⌈Y⌉₊ - N₀ - 1, by omega⟩
  have h1 : ((N₀ + i : ℕ) : ℝ) < Y := Nat.lt_ceil.1 (by omega)
  have h2 : Y ≤ ((N₀ + i + 1 : ℕ) : ℝ) := hi ▸ Nat.le_ceil Y
  refine le_add_left (le_trans ?_ (ENNReal.le_tsum i))
  rw [ite_eq_left h1]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hY h2 k)

/-- **Moments of the blocks** (proof of Proposition 15.3), uniform in `M ≥ 1`, from the Gaussian tail
of Proposition 15.1. -/
lemma block_moments {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℕ), 1 ≤ M →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ), Measurable Y →
      (∀ ω, 0 ≤ Y ω) → (∀ u : ℝ, C ≤ u → P {ω | u < Y ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * M * u ^ 2)))) →
      ∫⁻ ω, ENNReal.ofReal (Y ω ^ k) ∂P ≤ ENNReal.ofReal K := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge C
  set f : ℕ → ℝ := fun i => ((N₀ + i + 1 : ℕ) : ℝ) ^ k * (C * Real.exp (-(c * i))) with hf
  have hf0 : ∀ i, 0 ≤ f i := fun i => by positivity
  have hsum : Summable f := by
    have h := (summable_nat_add_iff (N₀ + 1)).2 (Real.summable_pow_mul_exp_neg_nat_mul k hc)
    refine (h.mul_left (C * Real.exp (c * ((N₀ + 1 : ℕ) : ℝ)))).congr fun i => ?_
    have e : ((i + (N₀ + 1) : ℕ) : ℝ) = ((N₀ + i + 1 : ℕ) : ℝ) := by
      congr 1
      omega
    have e' : Real.exp (c * ((N₀ + 1 : ℕ) : ℝ)) * Real.exp (-c * ((N₀ + i + 1 : ℕ) : ℝ)) =
        Real.exp (-(c * i)) := by
      rw [← Real.exp_add]
      push_cast
      ring_nf
    simp only [hf, e]
    rw [← e']
    ring
  refine ⟨(N₀ : ℝ) ^ k + ∑' i, f i, add_nonneg (by positivity) (tsum_nonneg hf0),
    fun M hM Ω _ P _ Y hYm hY0 htail => ?_⟩
  have hm : ∀ i : ℕ, Measurable fun ω =>
      if ((N₀ + i : ℕ) : ℝ) < Y ω then ENNReal.ofReal (((N₀ + i + 1 : ℕ) : ℝ) ^ k) else 0 := fun i =>
    Measurable.ite (measurableSet_lt measurable_const hYm) measurable_const measurable_const
  rw [ENNReal.ofReal_add (by positivity) (tsum_nonneg hf0), ENNReal.ofReal_tsum_of_nonneg hf0 hsum]
  refine (lintegral_mono fun ω => pow_le_levels N₀ k (hY0 ω)).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun i => (hm i).aemeasurable]
  refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun i => ?_)
  have hi : ∫⁻ ω, (if ((N₀ + i : ℕ) : ℝ) < Y ω then ENNReal.ofReal (((N₀ + i + 1 : ℕ) : ℝ) ^ k) else 0) ∂P =
      ENNReal.ofReal (((N₀ + i + 1 : ℕ) : ℝ) ^ k) * P {ω | ((N₀ + i : ℕ) : ℝ) < Y ω} := by
    rw [← lintegral_indicator_const (measurableSet_lt measurable_const hYm)]
    rfl
  rw [hi]
  have hu : C ≤ ((N₀ + i : ℕ) : ℝ) := hN₀.trans (by exact_mod_cast Nat.le_add_right _ _)
  have he : Real.exp (-(c * M * ((N₀ + i : ℕ) : ℝ) ^ 2)) ≤ Real.exp (-(c * i)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have h1 : (i : ℝ) ≤ ((N₀ + i : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (Nat.le_add_left i N₀).trans (Nat.le_self_pow two_ne_zero _)
    exact h1.trans (le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hM))
  rw [hf]
  dsimp only
  rw [ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl ((htail _ hu).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he hC.le)))

/-- The error of (15.1) on the cube of side `2k+1` tends to zero. -/
lemma tendsto_cut_error (C K : ℝ) {a : ℝ} (ha : 0 < a) : Tendsto
    (fun k : ℕ => C * K * (√((2 * k + 1 : ℕ) : ℝ) ^ (9 : ℝ) * Real.exp (-a * √((2 * k + 1 : ℕ) : ℝ))))
    atTop (𝓝 0) := by
  have hn : Tendsto (fun k : ℕ => √((2 * k + 1 : ℕ) : ℝ)) atTop atTop := by
    refine Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp ?_)
    exact tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 by omega) tendsto_id
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 9 a ha).comp hn).const_mul (C * K)
  rwa [mul_zero] at h

/-- The bound of (15.1) on the cube of side `n = 2k+1` at distance `k` from its complement. -/
lemma cut_bound_le {C c η bn CD : ℝ} {n k M : ℕ} (hC : 0 ≤ C) (hc : 0 < c) (hη : 0 < η) (hb : 0 ≤ bn)
    (hbn : bn = cutBound CD n M) (hM : 1 ≤ M) (hn : n = 2 * k + 1) (hk : 1 ≤ k) :
    C * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(c * (k : ℝ) * η / bn)) ≤
      C * ((2 * |CD| + 1) * η ^ (-2 : ℤ)) *
        (√(n : ℝ) ^ (9 : ℝ) * Real.exp (-(c * η / (3 * (2 * |CD| + 1))) * √(n : ℝ))) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := one_pos.trans_le hn1
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hs1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn1
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  set K : ℝ := 2 * |CD| + 1 with hK
  have hK0 : 0 < K := by positivity
  have hbK : bn ≤ K * √(n : ℝ) := by
    have h1 : √(Real.log n / M) ≤ √(n : ℝ) := by
      refine Real.sqrt_le_sqrt ((div_le_self (Real.log_nonneg hn1) (by exact_mod_cast hM)).trans ?_)
      exact Real.log_le_self hn0.le
    have h2 : bn ≤ |CD| * (1 + √(Real.log n / M)) := by
      rw [hbn, cutBound]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg zero_le_one (Real.sqrt_nonneg _))
    have h3 := mul_le_mul_of_nonneg_left (add_le_add hs1 h1) (abs_nonneg CD)
    refine h2.trans (h3.trans ?_)
    rw [hK]
    nlinarith only [hs0]
  have h9 : √(n : ℝ) ^ (9 : ℝ) = (n : ℝ) ^ 4 * √(n : ℝ) := by
    rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ, show (8 : ℕ) = 2 * 4 from rfl,
      pow_mul, hsq]
  have hz : 0 ≤ η ^ (-2 : ℤ) := zpow_nonneg hη.le _
  rcases hb.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, zero_mul, zero_mul]
    exact mul_nonneg (mul_nonneg hC (mul_nonneg hK0.le hz))
      (mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.exp_pos _).le)
  have hexp : Real.exp (-(c * (k : ℝ) * η / bn)) ≤ Real.exp (-(c * η / (3 * K)) * √(n : ℝ)) := by
    rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff, le_div_iff₀ h0]
    have h3k : (n : ℝ) ≤ 3 * k := by exact_mod_cast (show n ≤ 3 * k by omega)
    have h1 : c * η / (3 * K) * √(n : ℝ) * bn ≤ c * η / (3 * K) * √(n : ℝ) * (K * √(n : ℝ)) :=
      mul_le_mul_of_nonneg_left hbK (by positivity)
    have h2 : c * η / (3 * K) * √(n : ℝ) * (K * √(n : ℝ)) = c * η * (n : ℝ) / 3 := by
      conv_rhs => rw [← hsq]
      field_simp
    refine h1.trans (h2.trans_le ?_)
    have h4 := mul_le_mul_of_nonneg_left h3k (mul_pos hc hη).le
    linarith only [h4]
  have h := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbK
    (show 0 ≤ C * (n : ℝ) ^ 4 by positivity)) hz) hexp (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hK0.le hs0.le)) hz)
  refine h.trans_eq ?_
  rw [h9]
  ring

/-- The sites of the cube `{x-k, …, x+k}³`. -/
def cubeAt (x : Site) (k : ℕ) : Finset Site :=
  cube (fun i => x i - k - 1) (2 * k + 1)

lemma mem_cubeAt {x y : Site} {k : ℕ} : y ∈ cubeAt x k ↔ ∀ i, x i - k ≤ y i ∧ y i ≤ x i + k := by
  simp only [cubeAt, cube, box, Finset.mem_Icc, Pi.le_def, ← forall_and]
  refine forall_congr' fun i => ?_
  omega

lemma self_mem_cubeAt (x : Site) (k : ℕ) : x ∈ cubeAt x k :=
  mem_cubeAt.2 fun i => by omega

lemma le_supDist_of_notMem_cubeAt {x y : Site} {k : ℕ} (h : y ∉ cubeAt x k) : (k : ℝ) ≤ supDist x y := by
  have : k ≤ supDist x y := by
    by_contra hk
    refine h (mem_cubeAt.2 fun i => ?_)
    have h1 : (x i - y i).natAbs ≤ supDist x y :=
      Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)
    omega
  exact_mod_cast this

/-- **The diagonal block of the resolvent at positive height is measurable** (almost everywhere): it is the limit of the cube
resolvents of Proposition 15.1. -/
lemma aemeasurable_block (hPC : QD.PCut.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {cf : Cond}
    (hcf : ∀ x j, cstar ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (hM : 1 ≤ M) (hW : IsBrownianFamily P ℱ W)
    (Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M)
    (hΦ : ∀ᵐ ω ∂P, IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure (Φ ω)) (x : Site) {E η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) :
    AEMeasurable (fun ω (o o' : Fin M) => latticeResolventBlock (Φ ω) ((E : ℂ) + (η : ℂ) * Complex.I) x x o o') P := by
  obtain ⟨C, c, hC, hc, CD, hPC⟩ := hPC
  have hcut := (hPC cstar hc0 hc1 cf hcf hdeg M hM Ω mΩ P ℱ W hW).2.2 2 two_pos
  set z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I with hz
  set H1 : ∀ k, Ω → Matrix (cubeAt x k × Fin M) (cubeAt x k × Fin M) ℂ :=
    fun k => hermitianBM (walkMatrix cf (cubeAt x k)) W 1 with hH1
  set G1 : ∀ k, Ω → Matrix (cubeAt x k × Fin M) (cubeAt x k × Fin M) ℂ :=
    fun k ω => (H1 k ω - z • (1 : Matrix (cubeAt x k × Fin M) (cubeAt x k × Fin M) ℂ))⁻¹ with hG1
  set F : ℕ → Ω → Fin M → Fin M → ℂ :=
    fun k ω o o' => G1 k ω (⟨x, self_mem_cubeAt x k⟩, o) (⟨x, self_mem_cubeAt x k⟩, o') with hF
  have hFm : ∀ k, Measurable (F k) := by
    intro k
    have h1 : Measurable (H1 k) := QD.Lib.M8Stretch.measurable_hermitianBM _ fun i =>
      (hW.2.2.2.1 i 1).mono (ℱ.le 1) le_rfl
    have h2 : Measurable fun ω => H1 k ω - z • (1 : Matrix (cubeAt x k × Fin M) (cubeAt x k × Fin M) ℂ) := by
      refine Measurable.of_eval_matrix _ fun a b => ?_
      simp only [Matrix.sub_apply]
      exact Measurable.sub_const (Measurable.eval_matrix (i := a) (j := b) h1) _
    have h3 : Measurable (G1 k) := QD.Lib.MeasurableFrame.measurable_inv h2
    exact measurable_pi_iff.2 fun o => measurable_pi_iff.2 fun o' => h3.eval_matrix
  -- the good events of the cubes
  set n : ℕ → ℕ := fun k => 2 * k + 1 with hn
  have hBC : ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      (∀ u v : Site, (u ∈ cubeAt x k ∨ v ∈ cubeAt x k) →
          matOpNorm (blockOf (latticeBM cf W 1 ω) u v) ≤ cutBound (CD 2) (n k) M) ∧
      ∀ Ψ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure Ψ →
        ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 ∈ cubeAt x k ∧
            ∀ y : Site, y ∉ cubeAt x k → (k : ℝ) ≤ (supDist p.1 y : ℝ)) →
          ‖Ψ (fun s => ((s : ℂ) - z)⁻¹) ψ - extendCubeVec (G1 k ω *ᵥ restrictToCube (cubeAt x k) ψ)‖ ≤
            C * (n k : ℝ) ^ 4 * cutBound (CD 2) (n k) M * η ^ (-2 : ℤ) *
              Real.exp (-(c * (k : ℝ) * η / cutBound (CD 2) (n k) M)) * ‖ψ‖ := by
    have hsum : Summable fun k : ℕ => ((n k : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
      have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (show -(2 : ℝ) < -1 by norm_num))
      refine Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun k => ?_) h
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
      exact_mod_cast (show k + 1 ≤ 2 * k + 1 by omega)
    have hP := fun k => hcut (n k) (cubeAt x k) (by simp [hn]) ⟨_, rfl⟩
    filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hP))]
      with ω hω
    filter_upwards [hω] with k hk
    have h := not_not.1 hk
    exact ⟨h.1, fun Ψ hΨ ψ hψ => (h.2.2 Ψ hΨ E η k hη hη1 (Nat.cast_nonneg k) ψ hψ).1⟩
  have hlim : ∀ o o' : Fin M, ∀ᵐ ω ∂P,
      Tendsto (fun k => F k ω o o') atTop (𝓝 (latticeResolventBlock (Φ ω) z x x o o')) := by
    intro o o'
    filter_upwards [hBC, hΦ] with ω hω hΦω
    set a : ℝ := c * η / (3 * (2 * |CD 2| + 1)) with ha
    have ha0 : 0 < a := by positivity
    have herr : ∀ᶠ k in atTop, ‖latticeResolventBlock (Φ ω) z x x o o' - F k ω o o'‖ ≤
        C * ((2 * |CD 2| + 1) * η ^ (-2 : ℤ)) * (√((n k : ℕ) : ℝ) ^ (9 : ℝ) * Real.exp (-a * √((n k : ℕ) : ℝ))) := by
      filter_upwards [hω, eventually_ge_atTop 1] with k hk hk1
      have hx := self_mem_cubeAt x k
      have hb0 : 0 ≤ cutBound (CD 2) (n k) M := (norm_nonneg _).trans (hk.1 x x (Or.inl hx))
      have hβ0 : 0 ≤ C * (n k : ℝ) ^ 4 * cutBound (CD 2) (n k) M * η ^ (-2 : ℤ) *
          Real.exp (-(c * (k : ℝ) * η / cutBound (CD 2) (n k) M)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC.le (pow_nonneg (Nat.cast_nonneg _) _)) hb0)
          (zpow_nonneg hη.le _)) (Real.exp_pos _).le
      have h := QD.Lib.CutBlock.cut_block (Φ ω fun s => ((s : ℂ) - z)⁻¹) (G1 k ω) hx hβ0 (fun ψ hψ => by
        refine hk.2 (Φ ω) hΦω ψ fun p hp => ?_
        rw [hψ p hp]
        exact ⟨hx, fun y hy => le_supDist_of_notMem_cubeAt hy⟩) x
      rw [dite_eq_left hx] at h
      refine le_trans ?_ (h.trans (cut_bound_le hC.le hc hη hb0 rfl hM rfl hk1))
      exact QD.Lib.Walk.norm_entry_le_norm (latticeResolventBlock (Φ ω) z x x -
        block (G1 k ω) ⟨x, hx⟩ ⟨x, hx⟩) o o'
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_cut_error C ((2 * |CD 2| + 1) * η ^ (-2 : ℤ)) ha0))
    filter_upwards [herr] with k hk
    rwa [norm_sub_rev]
  refine AEMeasurable.of_eval fun o => AEMeasurable.of_eval fun o' => ?_
  refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun k ω => F k ω o o') (fun k => ?_) (hlim o o')
  exact ((measurable_pi_iff.1 (measurable_pi_iff.1 (hFm k) o)) o').aemeasurable

end QD.PPositivity
