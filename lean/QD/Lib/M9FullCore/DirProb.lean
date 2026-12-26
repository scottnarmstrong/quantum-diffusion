module

public import QD.Lib.M9FullCore.Prefix
public import QD.Statements.M9.M9Directions
public import QD.Lib.LengthLarge
public import QD.Lib.AdmissibleLength

/-!
# Lemma 14.20: the events of Lemma 14.9 (the only use of the directions input)

proof of Lemma 14.20 ("Take the events of Lemma 14.9 and Lemma 14.16 for the at most `n³`
subcubes … The total failure is `o(n^{-D_raw})` by the choices of `D₁, C_sel`"). `dir_prob`: on a cube of side `⌈J^{80}⌉`, the
event `DirEv` of Lemma 14.17 fails with probability at most `J^{-K}`, for any prescribed `K`, once `M` is large; the count
parameters are chosen here (`k_* = 3`, `ν_* = γ/500`, `D₁ = |K| + 250`, `c_rad = cRad₀(N_*)`, `c_box = c_rad/(6C_cnt)`).

This is the one place where the directions statement is read: `QD.M9Directions.Stmt`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix ENNReal NNReal ComplexOrder

namespace QD.Lib.M9FullCore

/-- `B ≥ 1` for admissible parameters. -/
lemma one_le_B {p : M9.Params} (hp : p.Admissible) : 1 ≤ p.B := by
  obtain ⟨-, -, -, hb3, -, -, -, -, -, -, -, -, hBmax, -⟩ := hp
  have h1 : 1000 * p.b₃ < p.B := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hBmax
  linarith

/-- `8J^{240-D₁} + 72J^{480-cM} ≤ J^{-K}` when `J ≥ 2`, `D₁ ≥ K + 250` and `cM ≥ K + 490`. -/
lemma dir_bound_le {J K D₁ cM : ℝ} (hJ : 2 ≤ J) (hD : K + 250 ≤ D₁) (hc : K + 490 ≤ cM) :
    8 * J ^ (240 - D₁) + 72 * J ^ (480 - cM) ≤ J ^ (-K) := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have h1 : J ^ (240 - D₁) ≤ J ^ (-K - 10) := Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
  have h2 : J ^ (480 - cM) ≤ J ^ (-K - 10) := Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
  have h3 : J ^ (-K - 10) = J ^ (-K) * (J ^ (10 : ℝ))⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hJ0, Real.rpow_neg hJ0.le 10]
  have h4 : (2 : ℝ) ^ (10 : ℝ) ≤ J ^ (10 : ℝ) := Real.rpow_le_rpow (by norm_num) hJ (by norm_num)
  have h5 : (2 : ℝ) ^ (10 : ℝ) = 1024 := by norm_num
  have h6 : (J ^ (10 : ℝ))⁻¹ ≤ 1 / 80 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have h7 : 0 ≤ J ^ (-K) := Real.rpow_nonneg hJ0.le _
  calc 8 * J ^ (240 - D₁) + 72 * J ^ (480 - cM) ≤ 80 * J ^ (-K - 10) := by linarith
    _ = J ^ (-K) * (80 * (J ^ (10 : ℝ))⁻¹) := by rw [h3]; ring
    _ ≤ J ^ (-K) * 1 := by gcongr; linarith
    _ = J ^ (-K) := mul_one _

/-- The events of Lemma 14.9 on a cube of side `⌈J^{80}⌉`: the event `DirEv` of Lemma 14.17 fails with probability at
most `J^{-K}`, for every `K`, once `M` is large. -/
theorem dir_prob (hDir : QD.M9Directions.Stmt) :
    M9Prefix fun a b cstar Cpr Cbulk p Cemp =>
      ∀ CG : ℝ, ∃ D₀min : ℝ, ∀ D₀ : ℝ, D₀min ≤ D₀ → ∀ Ca Ce K : ℝ,
      ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ j : ℕ, 1 ≤ j →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
      InductionHypothesis (Set.Icc a b) Cpr p.ν₀ Cemp p.q₀ p.B p.γ₃ CG Cbulk Ca Ce D₀ M c P W j →
      ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ ⌈lengthJ M p.B j ^ (80 : ℝ)⌉₊ →
      ∀ E : ℝ, E ∈ intervalJ (Set.Icc a b) M p.B Cbulk j →
      P {ω | ¬ ∀ x : Λ,
          (∀ y : Λ, matOpNorm (block (scalarResolvent (lengthJ M p.B j) E
              (hermitianBM (walkMatrix c Λ) W (timeOf (lengthJ M p.B j)).toNNReal ω)) x y) ≤ lengthJ M p.B j ^ p.γ) ∧
          Matrix.PosSemidef (block (matImPart (scalarResolvent (lengthJ M p.B j) E
              (hermitianBM (walkMatrix c Λ) W (timeOf (lengthJ M p.B j)).toNNReal ω))) x x -
            ((lengthJ M p.B j ^ (-p.γ) : ℝ) : ℂ) • 1)} ≤
        ENNReal.ofReal (lengthJ M p.B j ^ (-K)) := by
  have h : M9Prefix _ := hDir
  refine h.mono fun a b cstar Cpr Cbulk p Cemp hf hT => ?_
  obtain ⟨NStar, cRad₀, hpos, hT⟩ := hT
  intro CG
  obtain ⟨D₀min, hT⟩ := hT CG
  refine ⟨D₀min, fun D₀ hD₀ Ca Ce K => ?_⟩
  have hp := hf.2.2.2.2.2.2.2.1
  have hγ : 0 < p.γ := div_pos hp.2.2.2.2.2.2.2.2.2.1 (by norm_num)
  have hB := one_le_B hp
  have hc := hpos (NStar 3)
  set D₁ : ℝ := |K| + 250 with hD₁
  have hD₁0 : 0 < D₁ := by positivity
  set Ccnt : ℝ := 10 * (1 + D₁) + 1 with hCcnt
  have hCcnt0 : 0 < Ccnt := by positivity
  let cp : M9.CountParams := ⟨3, p.γ / 500, cRad₀ (NStar 3), D₁, Ccnt, cRad₀ (NStar 3) / (6 * Ccnt), NStar 3⟩
  have hadm : cp.Admissible := by
    refine ⟨(by norm_num : 1 ≤ 3), div_pos hγ (by norm_num), hc, hD₁0, by simp only [cp]; linarith, div_pos hc (by positivity), ?_⟩
    change 3 * (cRad₀ (NStar 3) / (6 * Ccnt)) * Ccnt < cRad₀ (NStar 3)
    have h2 : 3 * (cRad₀ (NStar 3) / (6 * Ccnt)) * Ccnt = cRad₀ (NStar 3) / 2 := by
      field_simp
      ring
    linarith
  obtain ⟨cdir, hcdir, M₀, hT⟩ := hT D₀ hD₀ Ca Ce cp hadm rfl le_rfl le_rfl le_rfl
  have hev : ∀ᶠ M : ℕ in atTop, M₀ ≤ M ∧ (∀ j, 2 ≤ lengthJ M p.B j) ∧ |K| + 490 ≤ cdir * M :=
    (eventually_ge_atTop M₀).and ((QD.Lib.LengthLarge.eventually_forall_lengthJ hB (eventually_ge_atTop 2)).and
      ((tendsto_natCast_atTop_atTop.const_mul_atTop hcdir).eventually_ge_atTop _))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 hev
  refine ⟨M₁, fun M hM j hj c hc0 hc1 Ω mΩ P ℱ W hW hIH Λ hΛ E hE => ?_⟩
  obtain ⟨hM₀, hJ, hcM⟩ := hM₁ M hM
  refine (hT M hM₀ j hj c hc0 hc1 Ω mΩ P ℱ W hW hIH Λ hΛ E hE).trans (ENNReal.ofReal_le_ofReal ?_)
  exact dir_bound_le (hJ j) (by change K + 250 ≤ |K| + 250; linarith [le_abs_self K])
    (by linarith [le_abs_self K])

end QD.Lib.M9FullCore
