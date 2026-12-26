module

public import QD.Defs.M11.Response
public import QD.Defs.Model.Lattice
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Proposition 18.2: the multiplier `f_r` of a listed test

Source: ("tests supported in the ball of radius `J^{ν₁}` about the origin with `C^{12}` norms at most `J^{ν₁}`").
The multiplier `f_r(x) = f(x/r)` is bounded by the sup bound of `f` and vanishes off the finite set `siteBall (r ρ)` of sites of norm
at most `r ρ` when `f` is supported in the ball of radius `ρ`; that set has at most `(2⌈rρ⌉ + 1)³` sites. This is the finite support
`W` of `prodBlk` (`Blocks.prodBlk_eq`).
-/

@[expose] public section

namespace QD.Rowslattice

/-- The sites of norm at most `R`, as a finite set. -/
noncomputable def siteBall (R : ℝ) : Finset Site :=
  (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(⌈R⌉ : ℤ)) ⌈R⌉).filter fun x => Site.norm x ≤ R

lemma abs_coord_le_norm (x : Site) (i : Fin 3) : |(x i : ℝ)| ≤ Site.norm x := by
  have h := PiLp.norm_apply_le (Site.toE x) i
  simpa [Site.toE, Site.norm] using h

lemma mem_siteBall {R : ℝ} {x : Site} : x ∈ siteBall R ↔ Site.norm x ≤ R := by
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have k : |(x i : ℝ)| ≤ (⌈R⌉ : ℝ) := ((abs_coord_le_norm x i).trans h).trans (Int.le_ceil R)
  rw [abs_le] at k
  constructor
  · have k1 : ((-(⌈R⌉ : ℤ) : ℤ) : ℝ) ≤ (x i : ℝ) := by push_cast; linarith [k.1]
    exact_mod_cast k1
  · exact_mod_cast k.2

lemma card_siteBall_le (R : ℝ) : ((siteBall R).card : ℝ) ≤ (2 * |(⌈R⌉ : ℝ)| + 1) ^ 3 := by
  have h1 : (siteBall R).card ≤ (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(⌈R⌉ : ℤ)) ⌈R⌉).card :=
    Finset.card_filter_le _ _
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc] at h1
  have h2 : ((⌈R⌉ + 1 - -⌈R⌉).toNat : ℝ) ≤ 2 * |(⌈R⌉ : ℝ)| + 1 := by
    rcases le_or_gt 0 (⌈R⌉ + 1 - -⌈R⌉) with h | h
    · rw [show (((⌈R⌉ + 1 - -⌈R⌉).toNat : ℕ) : ℝ) = ((⌈R⌉ + 1 - -⌈R⌉ : ℤ) : ℝ) by exact_mod_cast Int.toNat_of_nonneg h]
      push_cast
      linarith [le_abs_self (⌈R⌉ : ℝ)]
    · rw [Int.toNat_of_nonpos h.le]
      push_cast
      linarith [abs_nonneg (⌈R⌉ : ℝ)]
  calc ((siteBall R).card : ℝ) ≤ (((⌈R⌉ + 1 - -⌈R⌉).toNat ^ 3 : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ (2 * |(⌈R⌉ : ℝ)| + 1) ^ 3 := by
      push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2 3

/-- The multiplier of a test is bounded by the sup bound of the test. -/
lemma norm_sampleScaled_le {r K : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ∀ u, ‖f u‖ ≤ K) (x : Site) :
    ‖(((sampleScaled r f x : ℝ)) : ℂ)‖ ≤ K := by
  rw [Complex.norm_real]
  exact hf _

/-- The multiplier of a test supported in the ball of radius `ρ` vanishes off `siteBall (r ρ)`. -/
lemma sampleScaled_eq_zero {r ρ : ℝ} (hr : 0 < r) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : tsupport f ⊆ Metric.closedBall 0 ρ) {x : Site} (hx : x ∉ siteBall (r * ρ)) :
    (((sampleScaled r f x : ℝ)) : ℂ) = 0 := by
  rw [mem_siteBall, not_le] at hx
  have hout : r⁻¹ • Site.toE x ∉ tsupport f := fun h => by
    have k := hf h
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)] at k
    have k' : Site.norm x ≤ r * ρ := by
      have := mul_le_mul_of_nonneg_left k hr.le
      rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at this
    linarith
  rw [sampleScaled, image_eq_zero_of_notMem_tsupport hout, Complex.ofReal_zero]

end QD.Rowslattice
