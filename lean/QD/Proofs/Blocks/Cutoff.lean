module

public import QD.Lib.DiagonalResolvent
public import QD.Lib.DistanceMultiplier
public import QD.Lib.ColumnParseval

/-!
# Proposition 21.1: removing the cutoff from the multiplier by the tails

Source: ("By (20.2) at the two sites and Cauchy–Schwarz, removing the cutoff changes the block on the
left by at most `δ' r^{-10}`"). For an operator `A`, unit amplitude vectors `u, v` at the sites `x₀, y₀`, and a site function
`g`, `|g| ≤ 1`, vanishing within distance `R` of both sites,
`|⟪A ψ₁, g A ψ₂⟫| ≤ (∑_{|z - x₀| > R} ‖A_{z x₀}‖²_HS)^{1/2} (∑_{|z - y₀| > R} ‖A_{z y₀}‖²_HS)^{1/2}`.
Also `u* T_{xy} v = ⟪ψ₁, T ψ₂⟫` for the block `T_{xy}`.
-/

@[expose] public section

open QD.Lib.DiagonalResolvent QD.Lib.DistanceMultiplier QD.Lib.ColumnParseval
open scoped InnerProductSpace ComplexConjugate Matrix

namespace QD.Blocks

variable {M : ℕ}

/-- `u* T_{xy} v = ⟪ψ₁, T ψ₂⟫` with `ψ₁ = vecAt x u`, `ψ₂ = vecAt y v`. -/
lemma bilin_siteBlock (T : Hil M →L[ℂ] Hil M) (x y : Site) (u v : Fin M → ℂ) :
    star u ⬝ᵥ (siteBlock M T x y *ᵥ v) = ⟪vecAt x u, T (vecAt y v)⟫_ℂ := by
  rw [inner_vecAt_left]
  unfold dotProduct
  refine Finset.sum_congr rfl fun o _ => ?_
  congr 1
  rw [vecAt, map_sum, inner_sum]
  unfold Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun o' _ => ?_
  rw [map_smul, inner_smul_right, mul_comm]
  rfl

/-- The amplitudes of `A ψ` at a site, through the block. -/
lemma apply_vecAt_entry (A : Hil M →L[ℂ] Hil M) (x₀ : Site) (u : Fin M → ℂ) (z : Site) (o : Fin M) :
    (A (vecAt x₀ u) : Site × Fin M → ℂ) (z, o) = ∑ o', siteBlock M A z x₀ o o' * u o' := by
  rw [← inner_basisVec_left, vecAt, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun o' _ => ?_
  rw [map_smul, inner_smul_right, mul_comm]
  rfl

lemma sum_sq_entry_le (A : Hil M →L[ℂ] Hil M) (x₀ : Site) (u : Fin M → ℂ) (z : Site) :
    ∑ o, ‖(A (vecAt x₀ u) : Site × Fin M → ℂ) (z, o)‖ ^ 2 ≤
      hsNorm (siteBlock M A z x₀) ^ 2 * ∑ o, ‖u o‖ ^ 2 := by
  have hhs : hsNorm (siteBlock M A z x₀) ^ 2 = ∑ o, ∑ o', ‖siteBlock M A z x₀ o o'‖ ^ 2 := by
    rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [hhs, Finset.sum_mul]
  refine Finset.sum_le_sum fun o _ => ?_
  rw [apply_vecAt_entry]
  have h1 : ‖∑ o', siteBlock M A z x₀ o o' * u o'‖ ≤ ∑ o', ‖siteBlock M A z x₀ o o'‖ * ‖u o'‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun o' _ => norm_mul _ _)
  calc ‖∑ o', siteBlock M A z x₀ o o' * u o'‖ ^ 2 ≤ (∑ o', ‖siteBlock M A z x₀ o o'‖ * ‖u o'‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The vector `v` restricted to the sites of `S`. -/
noncomputable def mask (S : Set Site) (v : Hil M) : Hil M :=
  siteMultiplier M (S.indicator 1) v

lemma indicator_norm_le (S : Set Site) (z : Site) : ‖(S.indicator (1 : Site → ℂ)) z‖ ≤ 1 := by
  by_cases h : z ∈ S
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

lemma mask_apply (S : Set Site) (v : Hil M) (a : Site × Fin M) :
    (mask S v : Site × Fin M → ℂ) a = S.indicator 1 a.1 * (v : Site × Fin M → ℂ) a :=
  siteMultiplier_apply (indicator_norm_le S) v a

/-- `‖v|_S‖² ≤ ∑_{z ∈ S} ‖A_{z x₀}‖²_HS ‖u‖²` for `v = A ψ`. -/
lemma norm_sq_mask_le (A : Hil M →L[ℂ] Hil M) (x₀ : Site) (u : Fin M → ℂ) (S : Set Site) [DecidablePred (· ∈ S)]
    (hs : Summable fun z => if z ∈ S then hsNorm (siteBlock M A z x₀) ^ 2 else 0) :
    ‖mask S (A (vecAt x₀ u))‖ ^ 2 ≤
      (∑' z, if z ∈ S then hsNorm (siteBlock M A z x₀) ^ 2 else 0) * ∑ o, ‖u o‖ ^ 2 := by
  set w := mask S (A (vecAt x₀ u))
  have h := lp.hasSum_norm (p := 2) (by norm_num) w
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  have h2 := h.prod_fiberwise fun z => hasSum_fintype fun o : Fin M => ‖(w : Site × Fin M → ℂ) (z, o)‖ ^ 2
  rw [← h2.tsum_eq, ← tsum_mul_right]
  refine h2.summable.tsum_le_tsum (fun z => ?_) (hs.mul_right _)
  by_cases hz : z ∈ S
  · simp only [hz, ite_true]
    refine (le_of_eq (Finset.sum_congr rfl fun o _ => ?_)).trans (sum_sq_entry_le A x₀ u z)
    rw [mask_apply, Set.indicator_of_mem hz, Pi.one_apply, one_mul]
  · simp only [hz, ite_false, zero_mul]
    refine le_of_eq (Finset.sum_eq_zero fun o _ => ?_)
    rw [mask_apply, Set.indicator_of_notMem hz, zero_mul, norm_zero]
    norm_num

/-- **Cutoff removal**: the form of a multiplier vanishing near both sites is bounded by the two tails. -/
lemma norm_inner_mult_le (A : Hil M →L[ℂ] Hil M) (x₀ y₀ : Site) (u v : Fin M → ℂ) (hu : ∑ o, ‖u o‖ ^ 2 = 1)
    (hv : ∑ o, ‖v o‖ ^ 2 = 1) (g : Site → ℂ) (hg1 : ∀ z, ‖g z‖ ≤ 1) (R : ℝ)
    (hg0 : ∀ z, g z ≠ 0 → R < Site.norm (z - x₀) ∧ R < Site.norm (z - y₀)) {Sx Sy : ℝ}
    (hsx : Summable fun z => if R < Site.norm (z - x₀) then hsNorm (siteBlock M A z x₀) ^ 2 else 0)
    (hSx : ∑' z, (if R < Site.norm (z - x₀) then hsNorm (siteBlock M A z x₀) ^ 2 else 0) ≤ Sx)
    (hsy : Summable fun z => if R < Site.norm (z - y₀) then hsNorm (siteBlock M A z y₀) ^ 2 else 0)
    (hSy : ∑' z, (if R < Site.norm (z - y₀) then hsNorm (siteBlock M A z y₀) ^ 2 else 0) ≤ Sy) :
    ‖⟪A (vecAt x₀ u), siteMultiplier M g (A (vecAt y₀ v))⟫_ℂ‖ ≤ √Sx * √Sy := by
  classical
  set S₁ : Set Site := {z | R < Site.norm (z - x₀)}
  set S₂ : Set Site := {z | R < Site.norm (z - y₀)}
  have heq : ⟪A (vecAt x₀ u), siteMultiplier M g (A (vecAt y₀ v))⟫_ℂ =
      ⟪mask S₁ (A (vecAt x₀ u)), siteMultiplier M g (mask S₂ (A (vecAt y₀ v)))⟫_ℂ := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1
    ext a
    rw [siteMultiplier_apply hg1, siteMultiplier_apply hg1, mask_apply, mask_apply]
    by_cases hz : g a.1 = 0
    · simp [hz]
    · obtain ⟨h1, h2⟩ := hg0 a.1 hz
      rw [Set.indicator_of_mem (show a.1 ∈ S₁ from h1), Set.indicator_of_mem (show a.1 ∈ S₂ from h2)]
      simp
  have hm1 := norm_sq_mask_le A x₀ u S₁ hsx
  have hm2 := norm_sq_mask_le A y₀ v S₂ hsy
  rw [hu, mul_one] at hm1
  rw [hv, mul_one] at hm2
  have hn1 : ‖mask S₁ (A (vecAt x₀ u))‖ ≤ √Sx := Real.le_sqrt_of_sq_le (hm1.trans hSx)
  have hn2 : ‖mask S₂ (A (vecAt y₀ v))‖ ≤ √Sy := Real.le_sqrt_of_sq_le (hm2.trans hSy)
  rw [heq]
  refine (norm_inner_le_norm _ _).trans ?_
  exact mul_le_mul hn1 ((norm_siteMultiplier_le hg1 _).trans hn2) (norm_nonneg _) (Real.sqrt_nonneg _)

end QD.Blocks
