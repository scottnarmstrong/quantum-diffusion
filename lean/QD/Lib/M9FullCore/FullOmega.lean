module

public import QD.Lib.M9FullCore.FullAsm
public import QD.Lib.M9FullCore.FullEv
public import QD.Lib.M9FullCore.FullSite
public import QD.Lib.M9FullCore.FullHyps
public import QD.Lib.M9FullCore.PairNear
public import QD.Lib.M9FullCore.Shift
public import QD.Lib.M9FullCore.Kernel
public import QD.Lib.GridBoxCells
public import QD.Lib.PersistShared
public import QD.Lib.CubeDist
public import QD.Lib.BlockTails

/-!
# Lemma 14.20: Step 2 at one sample point

`asm_omega` is Step 2 of the proof of Lemma 14.20 with the matrices abstracted: from the
conclusions of `sub_pkg` on the inward subcube `Λₓ` of every site `x` (the upper solution `g'ₓ` at `z₀ = E + iJ^{-10}`, its
bounds, tails, pair errors and displacement errors, and the regularity (G2) of the positive branch at `E`), the agreement of
the full cube with every `Λₓ` within distance `L = ⌈J³⌉` of `x` at precision `η = C_N n^{-N'}`, the walk kernels, and the
smallness of the remaining terms, `full_asm` gives the hypotheses of Lemma 14.19 on the full cube at `z₀` with `C₁ = 2C_z`,
`ε = ε_a` and tails `n^{-N₀}` at distance `J^{1+γ₄/5}`. The rms of a cell `Q` of the grid `𝒢` of the full cube is read on the
subcube of one of its sites (`cell_site`), from (G2) of the positive branch at `E` and `‖g' - g‖ ≤ J^{-7}`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder NNReal Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

/-- **Step 2 of Lemma 14.20 at one sample point.** -/
theorem asm_omega {M : ℕ} (hM1 : 1 ≤ M) {a₀ : Fin 3 → ℤ} {n m L : ℕ} (hk : m ≤ n) {c : Cond}
    (hc' : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {J A E γ₁ γ₄ Cpr qMid Cz Ck c' CN N' Nb N₀ εc δs εa e aJ Cemp : ℝ}
    (hJ6 : 6 ≤ J) (hEA : |E| ≤ A) (hA2 : A < 2)
    (hκ : J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64)) ≤ 1 / 2)
    (hnear : J ^ (-7 : ℝ) + J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64)) ≤ εa / 4)
    (haJ : aJ ≤ εa / 4) (hJe : J ^ (-1 : ℝ) ≤ εa / 4)
    (hγ0 : 0 ≤ γ₁) (hγ1 : γ₁ ≤ 1)
    (hCz : 0 < Cz) (hCk : 0 ≤ Ck) (hc'0 : 0 < c') (hCN : 0 < CN) (hCpr : 1 ≤ Cpr) (hq : 1 ≤ qMid)
    (hn1 : J ^ (90 : ℝ) ≤ n)
    (hm6 : 2 * (L : ℝ) + 2 * J ^ (52 : ℝ) + 6 * J + 4 ≤ (((m + 1) / 2 : ℕ) : ℝ))
    (hL3 : J ^ 3 ≤ (L : ℝ)) (hrL : J ^ (1 + γ₄ / 5) ≤ (L : ℝ))
    (hη1n : CN * (n : ℝ) ^ (-N') ≤ (n : ℝ) ^ (-1 : ℝ))
    (hηprof : CN * (n : ℝ) ^ (-N') ≤ Cz * (1 + (n : ℝ)) ^ (-((qMid + 1) / 2)))
    (htl₁ : (n : ℝ) ^ (-Nb) + (n : ℝ) ^ 3 * (CN * (n : ℝ) ^ (-N')) ≤ (n : ℝ) ^ (-N₀))
    (hCz89 : 2 * Cz ≤ J ^ (89 : ℝ))
    (hεc0 : 0 ≤ εc) (hεc : εc ≤ εa / 40) (hδs0 : 0 ≤ δs) (hδs : δs ≤ Cz / 12) (he1 : e ≤ εa / 12)
    (he2 : e ≤ Cz / 6)
    (hsmall : (n : ℝ) ^ (200 : ℕ) * ((J ^ (10 : ℝ) * (n : ℝ) ^ (-Nb) +
        (n : ℝ) ^ 3 * (Ck * Real.exp (-(c' * J ^ (γ₄ / 5))))) +
      (n : ℝ) ^ 3 * (CN * (n : ℝ) ^ (-N') * (2 * J ^ (10 : ℝ) + CN * (n : ℝ) ^ (-N')) +
        2 * ((1 - J ^ (-2 : ℝ)) ^ L / J ^ (-2 : ℝ))) +
      (J ^ (10 : ℝ) * ((n : ℝ) ^ (-Nb) + (n : ℝ) ^ 3 * (CN * (n : ℝ) ^ (-N'))) +
        (n : ℝ) ^ 3 * (Ck * Real.exp (-(c' * J ^ (γ₄ / 5)))))) ≤ e)
    {𝒢 : Finpartition (cube a₀ n)} (h𝒢 : IsGridOfLevel (ellOf J) (cube a₀ n) 𝒢)
    {H : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ} {g₁ : cube a₀ n → ℂ}
    (hup : IsUpperSolution H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)
    (Hs : ∀ x : cube a₀ n, Matrix (inwardSubcube a₀ n x.1 m × Fin M) (inwardSubcube a₀ n x.1 m × Fin M) ℂ)
    (gE g' : ∀ x : cube a₀ n, inwardSubcube a₀ n x.1 m → ℂ)
    (hreg : ∀ x : cube a₀ n, RegularG2 (Λ := inwardSubcube a₀ n x.1 m) (M := M) (walkMatrix c (inwardSubcube a₀ n x.1 m)) Cemp J E aJ (Hs x) (gE x))
    (hb : ∀ x : cube a₀ n, ∀ y w : inwardSubcube a₀ n x.1 m,
      matOpNorm (block (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x)) y w) ≤ Cz * J ^ γ₁ * profile Cpr qMid J y.1 w.1)
    (hi : ∀ x : cube a₀ n, ∀ y : inwardSubcube a₀ n x.1 m,
      Matrix.PosSemidef (matImPart (block (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x)) y y) - (((Cz⁻¹ * J ^ (-γ₁)) : ℝ) : ℂ) • 1))
    (ht : ∀ x : cube a₀ n, BlockTailsAtMost (J ^ (1 + γ₄ / 5)) ((n : ℝ) ^ (-Nb))
      (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x)))
    (hd : ∀ x : cube a₀ n, ∀ k : Fin 3, displacementError (tauOf J) (J ^ (-10 : ℝ)) k
      (twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x))
        (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x))ᴴ)
      (walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        (scStieltjes ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I))
        (conj (scStieltjes ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I)))) ≤ 2 * δs)
    (hnr : ∀ x : cube a₀ n, ∀ y y' w : inwardSubcube a₀ n x.1 m, ‖g' x y - gE x y‖ +
      matOpNorm (block (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x) -
        shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x)) y' w) ≤
          J ^ (-7 : ℝ))
    (hp : ∀ x : cube a₀ n, tauOf J * matOpNorm
      (twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x))
        (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x))ᴴ -
      walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        (scStieltjes ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I))
        (conj (scStieltjes ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I)))) ≤ 3 * εc)
    (hpp : ∀ x : cube a₀ n, tauOf J * matOpNorm
      (twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x))
        (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x)) -
      walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        (scStieltjes ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I))
        (scStieltjes ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I))) ≤ 3 * εc)
    (hwalk : ∀ x : cube a₀ n, ∀ σ : Bool, ∀ y w : inwardSubcube a₀ n x.1 m,
      ‖(if σ then walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
          (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
        else walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
          (conj (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩))) y w‖ ≤
        Ck * (1 + (supDist y.1 w.1 : ℝ))⁻¹ * Real.exp (-c' * supDist y.1 w.1 / J))
    (hwalk₁ : ∀ σ : Bool, ∀ y w : cube a₀ n,
      ‖(if σ then walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
          (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
        else walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
          (conj (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩))) y w‖ ≤
        Ck * (1 + (supDist y.1 w.1 : ℝ))⁻¹ * Real.exp (-c' * supDist y.1 w.1 / J))
    (hag1 : matOpNorm (shiftedResolvent H (walkMatrix c (cube a₀ n)) (1 - J ^ (-2 : ℝ))
      ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) g₁) ≤ J ^ (10 : ℝ))
    (hag2 : ∀ x : cube a₀ n, matOpNorm (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (1 - J ^ (-2 : ℝ))
      ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x)) ≤ J ^ (10 : ℝ))
    (hag3 : ∀ x : cube a₀ n, ∀ y : inwardSubcube a₀ n x.1 m, (supDist y.1 x.1 : ℝ) ≤ L →
      ‖g' x y - g₁ ⟨y.1, inwardSubcube_subset x.1 hk y.2⟩‖ +
        matOpNorm (siteProj M (⟨y.1, inwardSubcube_subset x.1 hk y.2⟩ : cube a₀ n) *
          (shiftedResolvent H (walkMatrix c (cube a₀ n)) (1 - J ^ (-2 : ℝ))
            ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) g₁ -
          extendByZero (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (1 - J ^ (-2 : ℝ))
            ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x)))) +
        matOpNorm ((shiftedResolvent H (walkMatrix c (cube a₀ n)) (1 - J ^ (-2 : ℝ))
            ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) g₁ -
          extendByZero (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (1 - J ^ (-2 : ℝ))
            ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x))) *
          siteProj M (⟨y.1, inwardSubcube_subset x.1 hk y.2⟩ : cube a₀ n)) ≤ CN * (n : ℝ) ^ (-N')) :
    let mOf : ℂ → ℂ := fun z => if z.im = 0 then mscBoundary z.re else scStieltjes z
    let G₀ := shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁
    M4.IsStabilityBranch H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁ ∧
    (∀ x y : cube a₀ n, matOpNorm (block G₀ x y) ≤ (2 * Cz) * J ^ γ₁ * profile Cpr qMid J x.1 y.1) ∧
    (∀ x : cube a₀ n, Matrix.PosSemidef (matImPart (block G₀ x x) - ((((2 * Cz)⁻¹ * J ^ (-γ₁)) : ℝ) : ℂ) • 1)) ∧
    tauOf J * matOpNorm (twoRes G₀ G₀ᴴ - walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (mOf ⟨E, J ^ (-10 : ℝ)⟩)
      (conj (mOf ⟨E, J ^ (-10 : ℝ)⟩))) ≤ εa ∧
    tauOf J * matOpNorm (twoRes G₀ G₀ - walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (mOf ⟨E, J ^ (-10 : ℝ)⟩)
      (mOf ⟨E, J ^ (-10 : ℝ)⟩)) ≤ εa ∧
    (∀ Q ∈ 𝒢.parts, rmsDeviation Q g₁ (mOf ⟨E, J ^ (-10 : ℝ)⟩) ≤ εa) ∧
    (∀ k, displacementError (tauOf J) (J ^ (-10 : ℝ)) k (twoRes G₀ G₀ᴴ)
      (walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (mOf ⟨E, J ^ (-10 : ℝ)⟩)
        (conj (mOf ⟨E, J ^ (-10 : ℝ)⟩))) ≤ 2 * Cz) ∧
    BlockTailsAtMost (J ^ (1 + γ₄ / 5)) ((n : ℝ) ^ (-N₀)) G₀ := by
  intro mOf G₀
  have hJ2 : 2 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hts : (1 : ℝ) - J ^ (-2 : ℝ) = timeOf J := rfl
  rw [upper_eq] at hb hi ht hd hnr hp hpp
  rw [upper_eq, hts] at hag1 hag2 hag3
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hτ1 : tauOf J ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hη0 : 0 < J ^ (-10 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hη1 : J ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hs0 : 0 ≤ timeOf J := by
    have : timeOf J = 1 - tauOf J := rfl
    linarith
  have hs1 : timeOf J < 1 := by
    have : timeOf J = 1 - tauOf J := rfl
    linarith
  have hJ90 : (1 : ℝ) ≤ J ^ (90 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
  have hn1' : (1 : ℝ) ≤ n := hJ90.trans hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hηpos : 0 < CN * (n : ℝ) ^ (-N') := mul_pos hCN (Real.rpow_pos_of_pos hn0 _)
  have hh := height_facts hJ2
  have hcard : ((cube a₀ n).card : ℝ) = (n : ℝ) ^ 3 := by
    rw [QD.Lib.PersistShared.card_cube ⟨a₀, rfl⟩]; push_cast; ring
  have hkf : Real.exp (-c' * J ^ (1 + γ₄ / 5) / J) = Real.exp (-(c' * J ^ (γ₄ / 5))) := by
    congr 1; rw [Real.rpow_add hJ0, Real.rpow_one]; field_simp
  have hsL : timeOf J ^ L / (1 - timeOf J) = (1 - J ^ (-2 : ℝ)) ^ L / J ^ (-2 : ℝ) := by
    rw [← hts, sub_sub_cancel]
  have hq0 : (0 : ℝ) ≤ 1 - J ^ (-2 : ℝ) := by rw [hts]; exact hs0
  -- the remaining terms
  have hX : 0 ≤ J ^ (10 : ℝ) * (n : ℝ) ^ (-Nb) + (n : ℝ) ^ 3 * (Ck * Real.exp (-(c' * J ^ (γ₄ / 5)))) :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg hCk (Real.exp_pos _).le))
  have hY : 0 ≤ CN * (n : ℝ) ^ (-N') * (2 * J ^ (10 : ℝ) + CN * (n : ℝ) ^ (-N')) +
      2 * ((1 - J ^ (-2 : ℝ)) ^ L / J ^ (-2 : ℝ)) :=
    add_nonneg (mul_nonneg hηpos.le (add_nonneg (by positivity) hηpos.le))
      (mul_nonneg zero_le_two (div_nonneg (pow_nonneg hq0 L) (Real.rpow_nonneg hJ0.le _)))
  have hZ : 0 ≤ J ^ (10 : ℝ) * ((n : ℝ) ^ (-Nb) + (n : ℝ) ^ 3 * (CN * (n : ℝ) ^ (-N'))) +
      (n : ℝ) ^ 3 * (Ck * Real.exp (-(c' * J ^ (γ₄ / 5)))) :=
    add_nonneg (mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg (by positivity) hηpos.le)))
      (mul_nonneg (by positivity) (mul_nonneg hCk (Real.exp_pos _).le))
  have hT0 : 0 ≤ (J ^ (10 : ℝ) * (n : ℝ) ^ (-Nb) + (n : ℝ) ^ 3 * (Ck * Real.exp (-(c' * J ^ (γ₄ / 5))))) +
      (n : ℝ) ^ 3 * (CN * (n : ℝ) ^ (-N') * (2 * J ^ (10 : ℝ) + CN * (n : ℝ) ^ (-N')) +
        2 * ((1 - J ^ (-2 : ℝ)) ^ L / J ^ (-2 : ℝ))) +
      (J ^ (10 : ℝ) * ((n : ℝ) ^ (-Nb) + (n : ℝ) ^ 3 * (CN * (n : ℝ) ^ (-N'))) +
        (n : ℝ) ^ 3 * (Ck * Real.exp (-(c' * J ^ (γ₄ / 5))))) :=
    add_nonneg (add_nonneg hX (mul_nonneg (by positivity) hY)) hZ
  have hT := le_trans (le_mul_of_one_le_left hT0 (one_le_pow₀ hn1')) hsmall
  have hW : ((n : ℝ) / heightLength (tauOf J) (J ^ (-10 : ℝ))) ^ Numbers.displacementPower ≤
      (n : ℝ) ^ (200 : ℕ) :=
    pow_le_pow_left₀ (div_nonneg hn0.le (by linarith [hh.1])) (div_le_self hn0.le hh.1) _
  have hW0 : 0 ≤ ((n : ℝ) / heightLength (tauOf J) (J ^ (-10 : ℝ))) ^ Numbers.displacementPower :=
    pow_nonneg (div_nonneg hn0.le (by linarith [hh.1])) _
  have h27 := sqrt27_le
  have h270 : 0 ≤ √27 := Real.sqrt_nonneg _
  -- lengths
  have h6L : 6 * J ≤ (L : ℝ) := by
    have h6 : 6 * J ≤ J ^ 3 := by
      have h4 : 6 ≤ J * J := by nlinarith only [hJ6]
      have : 6 * J ≤ J * J * J := mul_le_mul_of_nonneg_right h4 hJ0.le
      calc 6 * J ≤ J * J * J := this
        _ = J ^ 3 := by ring
    linarith
  have hJ52 : 0 ≤ J ^ (52 : ℝ) := by positivity
  have hρ : (L : ℝ) + L + 2 ≤ (((m + 1) / 2 : ℕ) : ℝ) := by linarith
  have hm61 : 6 * J + 1 ≤ (((m + 1) / 2 : ℕ) : ℝ) := by linarith
  have hLpos : 0 < L := by exact_mod_cast (show (0 : ℝ) < L by linarith)
  -- the precision `η`
  have hninv : (n : ℝ) ^ (-1 : ℝ) ≤ J ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hJ0 ((Real.self_le_rpow_of_one_le hJ1 (by norm_num)).trans hn1) (by norm_num)
  have hηe : CN * (n : ℝ) ^ (-N') ≤ εa / 4 := hη1n.trans (hninv.trans hJe)
  have hK : 1 ≤ Cpr * qMid * J := by
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCpr hq) hJ1
  have hγJ : 1 ≤ J ^ γ₁ := Real.one_le_rpow hJ1 hγ0
  have hηp : ∀ y w : cube a₀ n, CN * (n : ℝ) ^ (-N') ≤ Cz * J ^ γ₁ * profile Cpr qMid J y.1 w.1 := by
    intro y w
    have hpr := profile_ge hK (by linarith) (QD.Lib.CubeDist.supDist_le_of_cube ⟨a₀, rfl⟩ y w)
    have hpr0 : 0 ≤ (1 + (n : ℝ)) ^ (-((qMid + 1) / 2)) := by positivity
    calc CN * (n : ℝ) ^ (-N') ≤ Cz * (1 + (n : ℝ)) ^ (-((qMid + 1) / 2)) := hηprof
      _ ≤ Cz * 1 * profile Cpr qMid J y.1 w.1 := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hpr hCz.le
      _ ≤ Cz * J ^ γ₁ * profile Cpr qMid J y.1 w.1 := by
        gcongr
        exact hpr0.trans hpr
  have hηc : CN * (n : ℝ) ^ (-N') ≤ (2 * Cz)⁻¹ * J ^ (-γ₁) := by
    have h90 : (n : ℝ) ^ (-1 : ℝ) ≤ J ^ (-90 : ℝ) := by
      calc (n : ℝ) ^ (-1 : ℝ) ≤ (J ^ (90 : ℝ)) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hn1 (by norm_num)
        _ = J ^ (-90 : ℝ) := by rw [← Real.rpow_mul hJ0.le]; norm_num
    have hγ' : J ^ γ₁ ≤ J := by
      calc J ^ γ₁ ≤ J ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 hγ1
        _ = J := Real.rpow_one J
    have h1 : 2 * Cz * J ^ γ₁ ≤ J ^ (90 : ℝ) := by
      calc 2 * Cz * J ^ γ₁ ≤ J ^ (89 : ℝ) * J := mul_le_mul hCz89 hγ' (by positivity) (by positivity)
        _ = J ^ (90 : ℝ) := by
          rw [← Real.rpow_add_one hJ0.ne']; norm_num
    have h2 : J ^ (-90 : ℝ) ≤ (2 * Cz)⁻¹ * J ^ (-γ₁) := by
      rw [Real.rpow_neg hJ0.le, Real.rpow_neg hJ0.le, ← mul_inv]
      exact inv_anti₀ (by positivity) h1
    exact hη1n.trans (h90.trans h2)
  -- `full_asm`
  have hasm := full_asm (M := M) (𝒢 := 𝒢) (J := J) (γ₁ := γ₁) (Cpr := Cpr) (qMid := qMid) (Cz := Cz)
    (r := J ^ (1 + γ₄ / 5)) (tl := (n : ℝ) ^ (-Nb))
    (tl₁ := (n : ℝ) ^ (-Nb) + (cube a₀ n).card * (CN * (n : ℝ) ^ (-N')))
    (Ck := Ck) (c' := c') (Gb := J ^ (10 : ℝ)) (η := CN * (n : ℝ) ^ (-N')) (ε₃ := 3 * εc)
    (d₂ := 2 * δs) (ε := εa) hM1 hk c hc' hdeg hs0 hs1 hEA hA2 hη0 hη1 hκ hτ0 (by linarith [hh.1]) hup hJ0
    hCz (by linarith) hLpos hrL L hρ (by positivity) (by positivity) (by positivity) hCk hc'0.le (by positivity)
    hηpos le_rfl
    (fun x => shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ (g' x))
    g' hb hi ht hp hpp hd hwalk hwalk₁ hag2 hag1
    (fun x y hy => by
      have h := hag3 x y hy
      have h1 := norm_nonneg (siteProj M (⟨y.1, inwardSubcube_subset x.1 hk y.2⟩ : cube a₀ n) *
          (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁ -
            extendByZero (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
              ⟨E, J ^ (-10 : ℝ)⟩ (g' x))))
      have h2 := norm_nonneg ((shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁ -
            extendByZero (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
              ⟨E, J ^ (-10 : ℝ)⟩ (g' x))) * siteProj M (⟨y.1, inwardSubcube_subset x.1 hk y.2⟩ : cube a₀ n))
      have h3 := norm_nonneg (g' x y - g₁ ⟨y.1, inwardSubcube_subset x.1 hk y.2⟩)
      simp only [QD.Lib.Moment.matOpNorm_eq_norm] at h
      refine ⟨?_, ?_, ?_⟩
      · rw [norm_sub_rev]; linarith
      · linarith
      · linarith)
    (fun Q hQ => by
      obtain ⟨x, hQx, hdist⟩ := cell_site hJ1 h𝒢 hm61 h6L hQ
      refine ⟨x, hQx, hdist, ?_⟩
      have hℓ : 0 < ellOf J := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hJ0 _)
      have hr := (hreg x Q hQx (QD.Lib.GridBoxCells.isBoxWithSidesAtLeast_of_mem_parts hℓ h𝒢 hQ)).1
      have hn := rmsDeviation_le_of_near Q (m := mscBoundary E) (m' := scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
        (g := gE x) (g' := g' x) (by positivity : (0 : ℝ) ≤ J ^ (-7 : ℝ)) (fun y => by
          have := hnr x y y y
          have h0 := norm_nonneg (block (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
            ⟨E, J ^ (-10 : ℝ)⟩ (g' x) - shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
              (E : ℂ) (gE x)) y y)
          simp only [QD.Lib.Moment.matOpNorm_eq_norm] at this
          linarith)
      have hm := norm_scStieltjes_sub_msc_le hEA hA2 hη0 hη1
      rw [norm_sub_rev] at hm
      linarith)
    hηp hηc
    (by
      simp only [one_mul]
      refine (tau_e_le hτ0 hτ1 ?_ ?_ ?_).trans ?_
      · rw [hcard, hkf]; exact hX
      · rw [hcard, hsL]; exact mul_nonneg (by positivity) hY
      · rw [hcard, hkf]; exact hZ
      · rw [hcard, hkf, hsL]
        have h3 : √27 * (3 * εc) ≤ 6 * (3 * εc) := mul_le_mul_of_nonneg_right h27 (by positivity)
        linarith)
    (by
      refine (h_d_le hh.1 hW0 ?_ ?_ ?_ (Nat.cast_nonneg _)).trans ?_
      · rw [hcard, hkf]; exact hX
      · rw [hsL]; exact hY
      · rw [hcard, hkf]; exact hZ
      · rw [hcard, hkf, hsL]
        have hWT : ((n : ℝ) / heightLength (tauOf J) (J ^ (-10 : ℝ))) ^ Numbers.displacementPower *
            ((J ^ (10 : ℝ) * (n : ℝ) ^ (-Nb) + (n : ℝ) ^ 3 * (Ck * Real.exp (-(c' * J ^ (γ₄ / 5))))) +
            (n : ℝ) ^ 3 * (CN * (n : ℝ) ^ (-N') * (2 * J ^ (10 : ℝ) + CN * (n : ℝ) ^ (-N')) +
              2 * ((1 - J ^ (-2 : ℝ)) ^ L / J ^ (-2 : ℝ))) +
            (J ^ (10 : ℝ) * ((n : ℝ) ^ (-Nb) + (n : ℝ) ^ 3 * (CN * (n : ℝ) ^ (-N'))) +
              (n : ℝ) ^ 3 * (Ck * Real.exp (-(c' * J ^ (γ₄ / 5)))))) ≤ e :=
          (mul_le_mul_of_nonneg_right hW hT0).trans hsmall
        have h3 : √27 * (2 * δs) ≤ 6 * (2 * δs) := mul_le_mul_of_nonneg_right h27 (by positivity)
        linarith)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hasm
  refine ⟨h1, h2, h3, h4, h5, h6, h7, QD.Lib.BlockTails.blockTails_mono h8 le_rfl ?_⟩
  rw [hcard]; exact htl₁

end QD.Lib.M9FullCore
