module

public import QD.Defs.Setting.Diffusion
public import QD.Defs.M10.Coupling
public import QD.Lib.ResolventLimit
public import QD.Lib.ColumnParseval

/-!
# `DMIdentifyClaim`: the cube of side `n` centred near `0`, and the infinite-volume pairing as a function of the matrix

proof of Proposition 17.2 ("for large `r` all sites in the supports of the two tests are at distance at least `n/3` from the
complement of the cube"). The cube `{-m, …, n-m-1}³`, `m = ⌊n/2⌋`, is centred within one site of `0`; a site with
coordinates `|xᵢ| ≤ s` has `ℓ^∞` distance at least `m - s` from its complement. On a good matrix (`QD.Lib.ResolventLimit.Good`) the
pairing `QD.hsKernelPairing` of tests supported in the cube is the finite sum `pairingOf` of the entries `res`, a measurable
function of the matrix.
-/

@[expose] public section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace QD.DMIdentifyClaim

open QD.Lib.ResolventLimit

variable {M : ℕ}

/-- The corner `a` of the cube `a + {1, …, n}³ = {-m, …, n-m-1}³`, `m = ⌊n/2⌋`. -/
def corner (n : ℕ) : Site :=
  fun _ => -((n / 2 : ℕ) : ℤ) - 1

lemma isCubeCenteredNear_corner (n : ℕ) : IsCubeCenteredNear 0 n (cube (corner n) n) := by
  refine ⟨corner n, rfl, fun i => ?_⟩
  have h1 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have h2 : n ≤ 2 * (n / 2) + 1 := by omega
  have h1' : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
  simp only [corner, Pi.zero_apply, Int.cast_zero, sub_zero, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
  rw [abs_le]
  constructor <;> linarith

lemma mem_cube_corner {n : ℕ} {x : Site} (hx : ∀ i, |x i| < ((n / 2 : ℕ) : ℤ)) : x ∈ cube (corner n) n := by
  have h1 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  simp only [cube, box, Finset.mem_Icc, corner]
  constructor
  · intro i
    have := abs_lt.1 (hx i)
    simp only
    omega
  · intro i
    have := abs_lt.1 (hx i)
    simp only
    omega

lemma exists_abs_ge_of_notMem {n : ℕ} {y : Site} (hy : y ∉ cube (corner n) n) :
    ∃ i, ((n / 2 : ℕ) : ℤ) ≤ |y i| := by
  by_contra h
  push Not at h
  exact hy (mem_cube_corner h)

/-- A site with coordinates at most `s` is at `ℓ^∞` distance at least `m - s` from every site off the cube. -/
lemma le_supDist_of_notMem {n : ℕ} {x y : Site} {s : ℝ} (hx : ∀ i, |(x i : ℝ)| ≤ s) (hy : y ∉ cube (corner n) n) :
    ((n / 2 : ℕ) : ℝ) - s ≤ (supDist x y : ℝ) := by
  obtain ⟨i, hi⟩ := exists_abs_ge_of_notMem hy
  have hi' : ((n / 2 : ℕ) : ℝ) ≤ |(y i : ℝ)| := by
    have h3 : (((n / 2 : ℕ) : ℤ) : ℝ) ≤ ((|y i| : ℤ) : ℝ) := Int.cast_le.2 hi
    rwa [Int.cast_natCast, Int.cast_abs] at h3
  have hle : (x i - y i).natAbs ≤ supDist x y :=
    Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)
  have hle' : |((x i : ℝ) - (y i : ℝ))| ≤ (supDist x y : ℝ) := by
    have : ((x i - y i).natAbs : ℝ) ≤ (supDist x y : ℝ) := by exact_mod_cast hle
    rwa [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub] at this
  have := abs_sub_abs_le_abs_sub (y i : ℝ) (x i : ℝ)
  rw [abs_sub_comm] at this
  linarith [hx i]

/-- A site where the rescaled test does not vanish has coordinates at most `Kr`. -/
lemma abs_coord_le_of_sample_ne_zero {r K : ℝ} (hr : 0 < r) {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : tsupport f ⊆ Metric.closedBall 0 K) {x : Site} (h : sampleScaled r f x ≠ 0) (i : Fin 3) :
    |(x i : ℝ)| ≤ K * r := by
  have hmem : r⁻¹ • Site.toE x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) K :=
    hf (subset_tsupport f h)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)] at hmem
  have hn : ‖Site.toE x‖ ≤ K * r := by
    rw [inv_mul_le_iff₀ hr] at hmem
    linarith
  have hc : |(x i : ℝ)| ≤ ‖Site.toE x‖ := by
    have := PiLp.norm_apply_le (Site.toE x) i
    simpa [Site.toE, Real.norm_eq_abs] using this
  exact hc.trans hn

/-- The pairing `r^{-5} ∑_{x,y∈Λ} f₂(x/r) (∑_{o,o'} |G_{(x,o),(y,o')}(z)|²/M) f₁(y/r)` with the resolvent entries `res` of the
matrix `h`. -/
noncomputable def pairingOf (Λ : Finset Site) (z : ℂ) (r : ℝ) (f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ) (h : Mat M) : ℂ :=
  ((r ^ 5 : ℝ) : ℂ)⁻¹ * ∑ x : Λ, ∑ y : Λ, sampleScaled r f₂ x.1 *
    (((∑ o : Fin M, ∑ o' : Fin M, ‖res z (x.1, o) (y.1, o') h‖ ^ 2) / M : ℝ) : ℂ) * sampleScaled r f₁ y.1

lemma measurable_pairingOf (Λ : Finset Site) {z : ℂ} (hz : z.im ≠ 0) (r : ℝ) (f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ) :
    Measurable (pairingOf (M := M) Λ z r f₁ f₂) := by
  unfold pairingOf
  refine Measurable.const_mul (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ => ?_) _
  refine Measurable.mul_const (Measurable.const_mul ?_ _) _
  refine Complex.measurable_ofReal.comp (Measurable.div_const ?_ _)
  exact Finset.measurable_sum _ fun o _ => Finset.measurable_sum _ fun o' _ =>
    ((measurable_res hz _ _).norm).pow_const 2

/-- **The infinite-volume pairing is `pairingOf`** on a good matrix, for tests whose rescalings vanish off `Λ`. -/
lemma hsKernelPairing_eq {Λ : Finset Site} {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ) {z : ℂ} (hz : z.im ≠ 0) {r : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ} (h₁ : ∀ y, y ∉ Λ → sampleScaled r f₁ y = 0)
    (h₂ : ∀ x, x ∉ Λ → sampleScaled r f₂ x = 0) :
    hsKernelPairing Φ z r f₁ f₂ = pairingOf Λ z r f₁ f₂ h := by
  unfold hsKernelPairing pairingOf
  congr 1
  have hz0 : ∀ p : Site × Site, p ∉ Λ ×ˢ Λ → sampleScaled r f₂ p.1 *
      ((hsNorm (latticeResolventBlock Φ z p.1 p.2) ^ 2 / M : ℝ) : ℂ) * sampleScaled r f₁ p.2 = 0 := by
    intro p hp
    rw [Finset.mem_product, not_and_or] at hp
    rcases hp with hp | hp
    · rw [h₂ p.1 hp, zero_mul, zero_mul]
    · rw [h₁ p.2 hp, mul_zero]
  rw [tsum_eq_sum hz0, Finset.sum_product]
  refine (Finset.sum_coe_sort Λ _).symm.trans (Finset.sum_congr rfl fun x _ => ?_)
  refine (Finset.sum_coe_sort Λ _).symm.trans (Finset.sum_congr rfl fun y _ => ?_)
  congr 3
  rw [latticeResolventBlock, QD.Lib.ColumnParseval.hsNorm_siteBlock_sq]
  congr 1
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun o' _ => ?_
  rw [res_eq g hΦ hz (x.1, o) (y.1, o')]

end QD.DMIdentifyClaim
