module

public import QD.Statements.M9.M9Slopes
public import QD.Statements.Exist.ExistAuxPartitions
public import QD.Statements.Exist.ExistMollifier
public import QD.Statements.Exist.ExistSquareCutoff
public import QD.Proofs.M9Slopes.Energy
public import QD.Proofs.M9Slopes.Grad
public import QD.Lib.PathMeans
public import QD.Proofs.M9Slopes.Arith
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Proof of Lemma 14.15 (alternating slopes)

Plan, with `r = q^{1/3}`, `q = (log J)^{12}`:

* `Energy`: `‖w'‖² ≤ 2`, `‖∇w‖² ≤ 1/(c_* J²)` for the minimizer.
* `Lattice`: the Neumann Laplacian and the bands, (14.21).
* `Extend`, `Slopes`: the even extension and (14.22).
* `Wave`: the smoothed triangle wave.
* `Mult`, `Grad`: the multipliers and the gradient estimate. Cutoffs that vanish on the cube are given an empty box `Q'ᵢ`.
* `Boxes`, `Ranks`, `Core`, `Mean`: Poincaré on boxes, residuals, and mean differences along coordinate paths.
* Here: the constants and the choice of large `J`.

The three existence inputs are not used by the proof (the lemma quantifies over every partition, kernel and cutoff family).
-/

public section

open scoped Matrix

open Filter MeasureTheory

namespace QD.M9Slopes

open QD.Lib.AltSlopes

open Finset

lemma eventually_large : ∀ᶠ J : ℝ in atTop,
    7 ≤ J ∧ 1 ≤ Real.log J ∧ Real.log J ^ (12 : ℝ) ≤ J ^ (0.02 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (12 : ℝ) (s := 0.02) (by norm_num)).bound one_pos
  filter_upwards [h, eventually_ge_atTop (7 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1] with J h1 h2 h3
  refine ⟨h2, h3, ?_⟩
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  exact h1

/-- The path to the offset `k` has at most `3(1 + |k|)` steps. -/
lemma plen_le (k : Fin 3 → ℤ) : (plen k : ℝ) ≤ 3 * (1 + ((Finset.univ.sup fun i => (k i).natAbs : ℕ) : ℝ)) := by
  have h1 : ∀ i, (k i).natAbs ≤ Finset.univ.sup fun i => (k i).natAbs := fun i =>
    Finset.le_sup (f := fun i => (k i).natAbs) (mem_univ i)
  have h2 : plen k ≤ 3 * Finset.univ.sup fun i => (k i).natAbs := by
    unfold plen
    have := h1 0
    have := h1 1
    have := h1 2
    omega
  have h3 : (plen k : ℝ) ≤ 3 * ((Finset.univ.sup fun i => (k i).natAbs : ℕ) : ℝ) := by exact_mod_cast h2
  linarith

/-- The constant of the lemma. -/
noncomputable def slopeConst (cstar Ccut : ℝ) (κ : ℝ → ℝ) : ℝ :=
  100000000000 * (|Ccut| + 30 * (∫ s, |deriv κ s|) + 1) ^ 3 / cstar

/-- Both lines of (14.24), for any `w` and `w'` with the energy bounds. -/
lemma bounds {ι : Type*} [Fintype ι] {a₀ : Fin 3 → ℤ} {n : ℕ} [NeZero n] {J A q cstar Ccut : ℝ} {κ : ℝ → ℝ}
    (hκ : IsMollifierKernel κ) (hcs : 0 < cstar) (hcs1 : cstar ≤ 1) (hJ : 1 ≤ J) (hq : 1 ≤ q) (hA : 1 ≤ A)
    (hqA : J * q ≤ A) (hAn : 7 * A ≤ n)
    {P : (i : Fin 3) → Finpartition (Finset.Icc (a₀ i + 1) (a₀ i + n))} (hP : IsAuxSidePartitions J a₀ n P)
    {ψ : ι → (Fin 3 → ℤ) → ℝ} {cen : ι → Fin 3 → ℝ} (hf : IsSquareCutoffFamily (cube a₀ n) A Ccut ψ cen)
    (w w' : cube a₀ n → ℝ) (hG : gradSq w ≤ 1 / (cstar * J ^ 2)) (hW : ∑ x, w' x ^ 2 ≤ 2)
    (xQ : (Fin 3 → Finset ℤ) → Fin 3 → ℤ) (hxQ : ∀ I ∈ auxBoxes P, xQ I ∈ productBox I) (θ : ι → ℝ)
    (t : ι → (Fin 3 → ℤ) → ℝ) (wt : ι → cube a₀ n → ℝ)
    (ht : t = fun i => slopeMultiplier (smoothedTriangle κ A q) (ψ i)
      (evenGradMean a₀ n (bandLow A q w) (realBox (cen i) (5 * A))) (θ i))
    (hwt : wt = fun i => localTrial (slopeBump (smoothedTriangle κ A q) (ψ i)
      (evenGradMean a₀ n (bandLow A q w) (realBox (cen i) (5 * A))) (θ i)) (t i) (bandHigh A q w)) :
    J ^ 2 * (∑ i, ∑ x, ∑ k, (edgeGrad (wt i) x k - t i x.1 * edgeGrad (bandLow A q w + bandHigh A q w) x k) ^ 2) +
        ∑ i, ∑ I ∈ auxBoxes P, ∑ x,
          (cellResidual (productBox I) (fun y => wt i y + t i y.1 * w' y) (smean (productBox I) (wt i)) x -
            t i (xQ I) * cellResidual (productBox I) (bandLow A q w + bandHigh A q w + w')
              (smean (productBox I) (bandLow A q w + bandHigh A q w)) x) ^ 2 ≤
      slopeConst cstar Ccut κ * q ^ (-(2 / 3 : ℝ)) ∧
    ∀ (k : Fin 3 → ℤ) [∀ I I', Decidable (IsBoxOffset P I I' k)],
      ∑ i, ∑ I ∈ auxBoxes P, ∑ I' ∈ (auxBoxes P).filter (fun I' => IsBoxOffset P I I' k),
          J ^ 3 * (smean (productBox I') (wt i) - smean (productBox I) (wt i) -
            t i (xQ I) * (smean (Λ := cube a₀ n) (productBox I') (bandLow A q w + bandHigh A q w) -
              smean (productBox I) (bandLow A q w + bandHigh A q w))) ^ 2 ≤
        slopeConst cstar Ccut κ * (1 + ((Finset.univ.sup fun i => (k i).natAbs : ℕ) : ℝ)) ^ 4 *
          q ^ (-(2 / 3 : ℝ)) := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  obtain ⟨Kκ, hKκ⟩ : ∃ Kκ, Kκ = ∫ s, |deriv κ s| := ⟨_, rfl⟩
  have hKκ0 : 0 ≤ Kκ := by
    rw [hKκ]
    exact integral_nonneg fun _ => abs_nonneg _
  obtain ⟨B, hB⟩ : ∃ B, B = |Ccut| + 30 * Kκ + 1 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by
    have := abs_nonneg Ccut
    linarith
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  -- the cube root of `q`
  obtain ⟨r, hr⟩ : ∃ r, r = q ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by
    rw [hr]
    exact Real.one_le_rpow hq (by norm_num)
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hr3 : r ^ 3 = q := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hr2 : q ^ (2 / 3 : ℝ) = r ^ 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hrneg : q ^ (-(2 / 3 : ℝ)) = (r ^ 2)⁻¹ := by
    rw [Real.rpow_neg hq0.le, hr2]
  have hqA' : q ≤ A := (le_mul_of_one_le_left hq0.le hJ).trans hqA
  -- the profile
  obtain ⟨hφ, hφd, hφ1, hφL⟩ := wave_facts hκ hA0 hq0
  rw [← hr] at hφ
  rw [hr2, ← hKκ] at hφL
  obtain ⟨φ, hφdef⟩ : ∃ φ, φ = smoothedTriangle κ A q := ⟨_, rfl⟩
  rw [← hφdef] at hφ hφd hφ1 hφL ht hwt
  obtain ⟨L, hL⟩ : ∃ L, L = 10 * r ^ 2 / A * Kκ := ⟨_, rfl⟩
  rw [← hL] at hφL
  have hL0 : 0 ≤ L := hL ▸ mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hA0.le) hKκ0
  -- the bands
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = 1 / (cstar * J ^ 2) := ⟨_, rfl⟩
  have hg₀0 : 0 ≤ g₀ := hg₀ ▸ div_nonneg zero_le_one (mul_nonneg hcs.le (sq_nonneg _))
  rw [← hg₀] at hG
  have hbands := band_facts hA0 hq0 w hG
  obtain ⟨w₁, hw₁⟩ : ∃ w₁, w₁ = bandLow A q w := ⟨_, rfl⟩
  obtain ⟨w₂, hw₂⟩ : ∃ w₂, w₂ = bandHigh A q w := ⟨_, rfl⟩
  rw [← hw₁, ← hw₂] at hbands
  obtain ⟨v, hv⟩ : ∃ v, v = w₁ + w₂ := ⟨_, rfl⟩
  rw [← hw₁] at ht hwt
  rw [← hw₂] at hwt
  rw [← hw₁, ← hw₂, ← hv]
  rw [← hv] at hbands
  obtain ⟨hG1, hGv, hLL, hW2⟩ := hbands
  have hGv0 := gradSq_nonneg v
  -- the multipliers
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (⌊Ccut⌋₊ : ℝ) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by
    rw [hm]
    exact Nat.cast_nonneg _
  have hmB : m ≤ B := by
    have h1 : m ≤ |Ccut| := by
      rw [hm]
      exact (Nat.cast_le.2 (Nat.floor_mono (le_abs_self Ccut))).trans (Nat.floor_le (abs_nonneg _))
    linarith
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * m * (|Ccut| / A + 3 * L) ^ 2 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = |Ccut| / A * (A / (2 * r)) + L := ⟨_, rfl⟩
  obtain ⟨hM0, hMle, hδ0, hδle⟩ := mult_le_of hA0 hr1 (hr3.le.trans hqA') hKκ0 hB hL hm0 hmB hM hδ
  -- the gradient estimate
  have hdata := data_slopes (a₀ := a₀) (n := n) (A := A) (C := Ccut) (Φ := A / (2 * r)) (L := L) (ψ := ψ) (cen := cen)
    (φ := φ) hf hφ1 hL0 hφL hA hAn hφd hφ w₁ w₂ θ M _ (by rw [hM, hm]) rfl t wt ht hwt
  rw [← hv, ← hm, ← hδ] at hdata
  have hEle := gradSum_le (A := A) (r := r) (B := B) (g₀ := g₀) (m := m) (δ := δ) (M := M)
    (LL := (neumannLaplacian (cube a₀ n) *ᵥ w₁) ⬝ᵥ (neumannLaplacian (cube a₀ n) *ᵥ w₁)) (G1 := gradSq w₁)
    (W2 := ∑ x, w₂ x ^ 2) hA0 hr1 hB1 hg₀0 hm0 hmB hδ0 hδle hMle (by rwa [hr3]) (gradSq_nonneg _) hG1
    (sum_nonneg fun _ _ => sq_nonneg _) (by rwa [hr3])
  have hEnn := hdata.E_nonneg
  obtain ⟨hJE, hMG, hMW⟩ := common_le (J := J) (cstar := cstar) hA0 hJ hr1 hB1 hcs hcs1 (by rwa [hr3]) hg₀ hMle
    hEle hGv0 hGv
  obtain ⟨X, hX⟩ : ∃ X, X = B ^ 3 / (cstar * r ^ 2) := ⟨_, rfl⟩
  rw [← hX] at hJE hMG hMW
  have hX0 : 0 ≤ X := hX ▸ div_nonneg (pow_nonneg hB0.le _) (mul_nonneg hcs.le (sq_nonneg _))
  have hC : slopeConst cstar Ccut κ * (r ^ 2)⁻¹ = 100000000000 * X := by
    unfold slopeConst
    rw [← hKκ, ← hB, hX]
    field_simp
  rw [hrneg]
  constructor
  · rw [hC]
    exact first_line_le hJ hX0 hM0 hEnn hGv0 hW (sum_nonneg fun _ _ => sq_nonneg _) hJE hMG hMW hdata.grad
      (hdata.residual_le hP hJ0.le w' xQ hxQ)
  · intro k _
    refine (hdata.mean_le hP hJ xQ hxQ k).trans ?_
    have h8 := second_line_le hJ hX0 hM0 hEnn hGv0 hJE hMG
    have h9 := (steps_le (p := (plen k : ℝ)) (K := ((Finset.univ.sup fun i => (k i).natAbs : ℕ) : ℝ))
      (Nat.cast_nonneg _) (plen_le k) (Nat.cast_nonneg _) hX0
      (add_nonneg (mul_nonneg (by positivity) hEnn)
        (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hM0 (by positivity))) hGv0)) h8)
    refine h9.trans_eq ?_
    rw [← hC]
    ring

theorem proof : QD.ExistAuxPartitions.Stmt → QD.ExistMollifier.Stmt → QD.ExistSquareCutoff.Stmt →
    QD.M9Slopes.Stmt := by
  intro _ _ _ cstar hcs hcs12 Crg Ccut κ hκ
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 eventually_large
  refine ⟨slopeConst cstar Ccut κ, J₀, fun J hJ a₀ n hn c hc hdeg => ?_⟩
  intro Λ S τ q Pm _ _ hPlow _ P hP boxes mean f hf A hA1 hA2 w w' w₁ w₂ ι _ ψ cen hfam u φ xQ hxQ θ bb t wt fi
    f' uQ uiQ
  obtain ⟨h7, hlog, hlogJ⟩ := hJ₀ J hJ
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJ0 : (0 : ℝ) < J := by linarith
  have hq : 1 ≤ q := Real.one_le_rpow hlog (by norm_num)
  have hJA : J ≤ A := by
    have := Real.rpow_le_rpow_of_exponent_le hJ1 (show (1 : ℝ) ≤ 1.02 by norm_num)
    rw [Real.rpow_one] at this
    exact this.trans hA1
  have hA : 1 ≤ A := hJ1.trans hJA
  have hqA : J * q ≤ A := by
    have e : J ^ (1.02 : ℝ) = J * J ^ (0.02 : ℝ) := by
      rw [show (1.02 : ℝ) = 1 + 0.02 by norm_num, Real.rpow_add hJ0, Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left hlogJ hJ0.le).trans (e ▸ hA1)
  have hAn : 7 * A ≤ n := by
    have h1 : A ≤ J ^ (2 : ℝ) := hA2.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
    have h2 : J ^ (3 : ℝ) ≤ J ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h3 : J ^ (3 : ℝ) = J * J ^ (2 : ℝ) := by
      rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.rpow_add hJ0, Real.rpow_one]
    have h4 := mul_le_mul h7 h1 (by linarith) hJ0.le
    exact ((h4.trans_eq h3.symm).trans h2).trans hn
  have hn0 : NeZero n := ⟨fun h => by
    rw [h, Nat.cast_zero] at hAn
    exact absurd hAn (not_le.2 (mul_pos (by norm_num) (zero_lt_one.trans_le hA)))⟩
  have hτ : τ = (J ^ 2)⁻¹ := by
    change J ^ (-2 : ℝ) = _
    rw [Real.rpow_neg hJ0.le, Real.rpow_two]
  have hτ0 : 0 < τ := by
    rw [hτ]
    positivity
  obtain ⟨hG, hW⟩ := energy_bounds (Λ := Λ) hcs hc hdeg hτ0 hPlow f hf
  have hG' : gradSq w ≤ 1 / (cstar * J ^ 2) := by
    refine hG.trans_eq ?_
    rw [hτ]
    field_simp
  have hW' : ∑ x, w' x ^ 2 ≤ 2 := by
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => sq _)) hW
  have hmain := bounds (a₀ := a₀) (n := n) hκ hcs (by linarith) hJ1 hq hA hqA hAn hP hfam w w' hG' hW' xQ hxQ θ
    t wt rfl rfl
  have hmean : ∀ I (g : Λ → ℝ), mean I g = smean (productBox I) g := fun I g => by
    change _ / _ = (∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ productBox I), g x) / _
    rw [sum_filter]
    rfl
  have hfi : ∀ i, fi i = fun y => wt i y + t i y.1 * w' y := fun i => by
    funext y
    change bb i y.1 + t i y.1 * (w₂ y + w' y) = bb i y.1 + t i y.1 * w₂ y + t i y.1 * w' y
    ring
  have huQ : ∀ I, uQ I = smean (productBox I) (w₁ + w₂) := fun I => hmean I _
  have huiQ : ∀ i I, uiQ i I = smean (productBox I) (wt i) := fun i I => hmean I _
  simp only [hfi, huQ, huiQ]
  classical
  exact ⟨hmain.1, fun kk => hmain.2 kk⟩

end QD.M9Slopes
