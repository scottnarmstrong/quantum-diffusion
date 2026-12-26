module

public import QD.Proofs.Rowslattice.Support
public import QD.Defs.M13.Level
public import QD.Defs.M9.Parameters
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Proposition 18.2: tools of the assembly

* `Pre Q`: the parameter prefix of Theorem 3.3 followed by a conclusion `Q p C_emp` that may depend on `C_emp`;
  the prefixes of the inputs combine (`Pre.and`, minima of the caps and maxima of the thresholds).
* `exists_isLagIndex`: the lag `j₀` of §18.5 exists for `B > 1`, `β > 0` (the least `j ≥ 1` with `lagCond`).
* `measure_not_le_of_ae`: an almost-sure clause and an event of small failure together give an event of small failure.
* `boundary_sum_le`: the failure of Proposition 15.2 at the `O(r³)` sources (`D = 1400B`) is at most `C r^{-3}` at a level.
-/

@[expose] public section

open MeasureTheory

namespace QD.Rowslattice

/-- A conclusion `Q p C_emp` under the parameter prefix of Theorem 3.3. -/
def Pre (Q : M9.Params → ℝ → Prop) : Prop :=
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m → Q p Cemp

/-- Two prefixes combine. -/
lemma Pre.and {Q Q' : M9.Params → ℝ → Prop} (h : Pre Q) (h' : Pre Q') : Pre fun p C => Q p C ∧ Q' p C := by
  obtain ⟨ν, γ, hν, hγ, C, q, m, k⟩ := h
  obtain ⟨ν', γ', hν', hγ', C', q', m', k'⟩ := h'
  refine ⟨min ν ν', min γ γ', lt_min hν hν', lt_min hγ hγ', fun x y z => max (C x y z) (C' x y z),
    fun t => max (q t) (q' t), fun t => max (m t) (m' t),
    fun p hp h1 h2 h3 h4 hpν hpγ Cemp hC hq hqm hm => ⟨?_, ?_⟩⟩
  · exact k p hp h1 h2 h3 h4 (hpν.trans (min_le_left _ _)) (hpγ.trans (min_le_left _ _)) Cemp
      ((le_max_left _ _).trans hC) ((le_max_left _ _).trans hq) hqm ((le_max_left _ _).trans hm)
  · exact k' p hp h1 h2 h3 h4 (hpν.trans (min_le_right _ _)) (hpγ.trans (min_le_right _ _)) Cemp
      ((le_max_right _ _).trans hC) ((le_max_right _ _).trans hq) hqm ((le_max_right _ _).trans hm)

/-- **The lag exists** (§18.5): the least `j₀ ≥ 1` with `B^{-j₀}(1 + 3(l+2)³) < β/10⁵`. -/
lemma exists_isLagIndex {B β : ℝ} (hB : 1 < B) (hβ : 0 < β) (l : ℕ) : ∃ j₀ : ℕ, IsLagIndex B β l j₀ := by
  classical
  have hB0 : 0 < B := by linarith
  have hex : ∃ j : ℕ, 1 ≤ j ∧ lagCond B β l j := by
    have ht : Filter.Tendsto (fun j : ℕ => (B⁻¹) ^ j * (1 + 3 * ((l : ℝ) + 2) ^ 3)) Filter.atTop
        (nhds (0 * (1 + 3 * ((l : ℝ) + 2) ^ 3))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hB0.le) (inv_lt_one_of_one_lt₀ hB)).mul_const _
    rw [zero_mul] at ht
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < β / 10 ^ 5)))
    refine ⟨max N 1, le_max_right _ _, ?_⟩
    have k := hN (max N 1) (le_max_left _ _)
    unfold lagCond
    rwa [Real.rpow_neg hB0.le, Real.rpow_natCast, ← inv_pow]
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj hlt hc => ?_⟩
  exact Nat.find_min hex hlt ⟨hj, hc⟩

/-- An almost-sure clause and an event of small failure. -/
lemma measure_not_le_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y Z : Ω → Prop} {b : ℝ}
    (hX : ∀ᵐ ω ∂P, X ω) (hY : P {ω | ¬ Y ω} ≤ ENNReal.ofReal b) (hZ : ∀ ω, X ω → Y ω → Z ω) :
    P {ω | ¬ Z ω} ≤ ENNReal.ofReal b := by
  have h0 : P {ω | ¬ X ω} = 0 := ae_iff.1 hX
  have hsub : {ω | ¬ Z ω} ⊆ {ω | ¬ X ω} ∪ {ω | ¬ Y ω} := by
    intro ω hω
    by_contra k
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at k
    exact hω (hZ ω k.1 k.2)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [h0, zero_add]
  exact hY

/-- **The failure of Proposition 15.2 at the sources** `|x| ≤ C_supp r`, `D = 1400B`, at a level
`J^{200B} > r`. -/
lemma boundary_sum_le {Csupp r J B CD : ℝ} (hCs : 0 < Csupp) (hr : 1 ≤ r) (hJ : 1 ≤ J)
    (hrJ : r < J ^ (200 * B)) :
    ((siteBall (Csupp * r)).card : ℝ) * (|CD| * J ^ (-(1400 * B))) ≤
      (2 * Csupp + 3) ^ 3 * |CD| * r ^ (-3 : ℝ) := by
  have hr0 : 0 < r := by linarith
  have hJ0 : 0 < J := by linarith
  have hcard := card_siteBall_le (Csupp * r)
  have hc0 : (0 : ℝ) ≤ (⌈Csupp * r⌉ : ℝ) := by exact_mod_cast Int.ceil_nonneg (by positivity)
  have hc1 : (⌈Csupp * r⌉ : ℝ) ≤ Csupp * r + 1 := (Int.ceil_lt_add_one _).le
  have hcard' : ((siteBall (Csupp * r)).card : ℝ) ≤ ((2 * Csupp + 3) * r) ^ 3 := by
    refine hcard.trans (pow_le_pow_left₀ (by positivity) ?_ 3)
    rw [abs_of_nonneg hc0]
    nlinarith
  have hJD : J ^ (-(1400 * B)) ≤ r ^ (-7 : ℝ) := by
    rw [show -(1400 * B) = (200 * B) * (-7) by ring, Real.rpow_mul hJ0.le]
    exact Real.rpow_le_rpow_of_nonpos hr0 hrJ.le (by norm_num)
  have e7 : r ^ (-7 : ℝ) = r ^ (-3 : ℝ) * (r ^ 4)⁻¹ := by
    rw [show (-7 : ℝ) = -3 + -4 by norm_num, Real.rpow_add hr0, Real.rpow_neg hr0.le (4 : ℝ),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hr3 : 0 ≤ r ^ (-3 : ℝ) := Real.rpow_nonneg hr0.le _
  have hr4 : (r ^ 4)⁻¹ ≤ (r ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hr (by norm_num))
  calc ((siteBall (Csupp * r)).card : ℝ) * (|CD| * J ^ (-(1400 * B)))
      ≤ ((2 * Csupp + 3) * r) ^ 3 * (|CD| * (r ^ (-3 : ℝ) * (r ^ 4)⁻¹)) := by
        rw [← e7]; gcongr
    _ ≤ ((2 * Csupp + 3) * r) ^ 3 * (|CD| * (r ^ (-3 : ℝ) * (r ^ 3)⁻¹)) := by gcongr
    _ = (2 * Csupp + 3) ^ 3 * |CD| * r ^ (-3 : ℝ) := by field_simp

end QD.Rowslattice
