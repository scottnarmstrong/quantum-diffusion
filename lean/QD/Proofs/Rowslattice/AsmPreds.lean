module

public import QD.Proofs.Rowslattice.Sample
public import QD.Proofs.Rowslattice.CutDecay

/-!
# Proposition 18.2: the events of the assembly at one sample, and the remaining numerics

* `CutVecOk`: the vector clause of Proposition 15.1 on a cube for every calculus (hypothesis `hcutv` of `mem_T_at`);
* `CompOk`: the comparison clause of Proposition 15.2 at one source (hypothesis `hbd` of `mem_T_at`);
* `eventually_cut_le'`: the cut bound at the scale is at most `r^{-10}` for every constant `C_D` (for `C_D ≤ 0` it is `≤ 0`);
* `exists_nat_rpow_neg_le`, `eventually_cube_room`.
-/

@[expose] public section

open Filter
open scoped Matrix NNReal

namespace QD.Rowslattice

variable {M : ℕ}

/-- The vector clause of Proposition 15.1 on the cube `Λ` for every calculus. -/
def CutVecOk {Λ : Finset Site} (h : Mat M) (H1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Cc cc : ℝ) (n : ℕ) (bn : ℝ) :
    Prop :=
  ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ →
    ∀ (E η R : ℝ), 0 < η → η ≤ 1 → 0 ≤ R →
    ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 ∈ Λ ∧ ∀ y : Site, y ∉ Λ → R ≤ (supDist p.1 y : ℝ)) →
      ‖Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹) ψ -
          extendCubeVec ((H1 - ((E : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ *ᵥ
            restrictToCube Λ ψ)‖ ≤ Cc * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(cc * R * η / bn)) * ‖ψ‖ ∧
      ‖ContinuousLinearMap.adjoint (Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹)) ψ -
          extendCubeVec (((H1 - ((E : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)ᴴ *ᵥ
            restrictToCube Λ ψ)‖ ≤ Cc * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(cc * R * η / bn)) * ‖ψ‖

/-- The comparison clause of Proposition 15.2 at the source `x`, on `[lo, hi]`, with bound `δ`. -/
def CompOk (h : Mat M) (lo hi η₀ δ : ℝ) (x : Site) : Prop :=
  ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ →
    ∀ E ∈ Set.Icc lo hi, ∀ y : Site, ∀ η : ℝ, 0 < η → η ≤ η₀ →
      matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y -
        latticeResolventBlock Φ ((E : ℂ) + (η₀ : ℂ) * Complex.I) x y) ≤ δ

/-- The cut bound at the scale, for every constant `C_D`. -/
lemma eventually_cut_le' (C c CD : ℝ) (hC : 0 ≤ C) (hc : 0 < c) :
    ∀ᶠ r : ℝ in atTop, ∀ M : ℕ, 1 ≤ M → ∀ η R : ℝ, r ^ (-3 : ℝ) ≤ η → η ≤ 1 → (⌈r ^ 4⌉₊ : ℝ) / 3 ≤ R →
      C * (⌈r ^ 4⌉₊ : ℝ) ^ 4 * cutBound CD ⌈r ^ 4⌉₊ M * η ^ (-2 : ℤ) *
        Real.exp (-(c * R * η / cutBound CD ⌈r ^ 4⌉₊ M)) ≤ r ^ (-10 : ℝ) := by
  rcases lt_or_ge 0 CD with hCD | hCD
  · exact eventually_cut_le C c CD 10 hC hc hCD
  · filter_upwards [eventually_ge_atTop 0] with r hr M _ η R _ _ _
    have hb : cutBound CD ⌈r ^ 4⌉₊ M ≤ 0 := by
      unfold cutBound
      exact mul_nonpos_of_nonpos_of_nonneg hCD (by positivity)
    have h1 : 0 ≤ C * (⌈r ^ 4⌉₊ : ℝ) ^ 4 := by positivity
    have h2 : 0 ≤ η ^ (-2 : ℤ) := by rw [zpow_neg, zpow_ofNat]; positivity
    have h3 : C * (⌈r ^ 4⌉₊ : ℝ) ^ 4 * cutBound CD ⌈r ^ 4⌉₊ M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 hb
    have h4 : C * (⌈r ^ 4⌉₊ : ℝ) ^ 4 * cutBound CD ⌈r ^ 4⌉₊ M * η ^ (-2 : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h3 h2
    exact (mul_nonpos_of_nonpos_of_nonneg h4 (Real.exp_pos _).le).trans (Real.rpow_nonneg hr _)

/-- `C M^{-s} ≤ 1/2` for large `M`. -/
lemma exists_nat_rpow_neg_le (C : ℝ) {s : ℝ} (hs : 0 < s) : ∃ N : ℕ, ∀ M : ℕ, N ≤ M → C * (M : ℝ) ^ (-s) ≤ 1 / 2 := by
  have ht : Tendsto (fun M : ℕ => C * (M : ℝ) ^ (-s)) atTop (nhds (C * 0)) :=
    ((tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at ht
  exact eventually_atTop.1 (ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))

/-- Room in the cube: `C_supp r + n/3 + 2 ≤ n/2` for `n = ⌈r⁴⌉` and `r ≥ 6C_supp + 13`. -/
lemma cube_room {Csupp r : ℝ} (hCs : 0 < Csupp) (hr : 6 * Csupp + 13 ≤ r) :
    Csupp * r + (⌈r ^ 4⌉₊ : ℝ) / 3 + 2 ≤ (⌈r ^ 4⌉₊ : ℝ) / 2 := by
  have hr1 : 1 ≤ r := by linarith
  have hn : r ^ 4 ≤ (⌈r ^ 4⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : r ^ 2 ≤ r ^ 4 := pow_le_pow_right₀ hr1 (by norm_num)
  have h3 : r * (6 * Csupp + 12) ≤ r ^ 2 := by nlinarith
  nlinarith

/-- The structural ratio is large: `1000 ≤ B`. -/
lemma thousand_le_B {p : M9.Params} (hp : p.Admissible) : 1000 ≤ p.B := by
  obtain ⟨-, -, -, hb₃, -, -, -, -, -, -, -, -, hB, -⟩ := hp
  have k : 1000 * p.b₃ < p.B := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hB)
  nlinarith

end QD.Rowslattice
