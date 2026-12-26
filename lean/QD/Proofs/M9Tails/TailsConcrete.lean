module

public import QD.Proofs.M9Tails.TailsAbstract
public import QD.Lib.BlockTails
public import QD.Proofs.M9Tails.Numbers
public import QD.Lib.OrbSiteFacts
public import QD.Lib.Walk
public import QD.Lib.PersistShared
public import QD.Defs.M9.Replacement
public import QD.Defs.Setting.Lengths

/-!
# Lemma 14.18, first conclusion: the block tails of `G`

The abstract bound `QD.M9Tails.tails_abstract` with the sizes of `QD.M9Tails.tails_numbers`: `KG = J^{γ₁}` from the removal
bound, `ω = J^{1/2+γ₁}` from its diagonal change, `b = J_-^{25}` and the far and near values of the corrected profile, `ρ = ⌈J^{1/2}⌉`,
`|𝒜| ≤ J_-^{B_s}`, `‖V‖ ≤ 2J_-` and `|Λ| ≤ J^{241}`. The target `n^{-N}` is at least `J^{-B³ max(N, 0)}` since `n ≤ J^{B³}`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M9Tails

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `J^{-B³ max(N,0)} ≤ n^{-N}` for `1 ≤ n ≤ J^{B³}`. -/
lemma rpow_target_le {J B N n : ℝ} (hJ0 : 0 < J) (hn1 : 1 ≤ n) (hn : n ≤ J ^ (B ^ 3)) :
    J ^ (-(B ^ 3 * max N 0)) ≤ n ^ (-N) := by
  rcases le_or_gt 0 N with hN | hN
  · rw [max_eq_left hN, show -(B ^ 3 * N) = B ^ 3 * (-N) by ring, Real.rpow_mul hJ0.le]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hn (by linarith)
  · rw [max_eq_right hN.le, mul_zero, neg_zero, Real.rpow_zero]
    exact Real.one_le_rpow hn1 (by linarith)

/-- The card of the cube of side `⌈J^{80}⌉` is at most `J^{241}` for `J ≥ 8`. -/
lemma card_le_rpow {J : ℝ} (hJ : 8 ≤ J) (hΛ : IsCubeOfSide Λ ⌈J ^ (80 : ℝ)⌉₊) : (Λ.card : ℝ) ≤ J ^ (241 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  rw [QD.Lib.PersistShared.card_cube hΛ]
  have h1 : (1 : ℝ) ≤ J ^ (80 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h2 : ((⌈J ^ (80 : ℝ)⌉₊ : ℕ) : ℝ) ≤ 2 * J ^ (80 : ℝ) := by
    have := (Nat.ceil_lt_add_one (Real.rpow_nonneg hJ0.le (80 : ℝ))).le
    linarith
  have e : J ^ (241 : ℝ) = J * (J ^ (80 : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le, ← Real.rpow_one_add' hJ0.le (by norm_num)]
    norm_num
  push_cast
  rw [e]
  calc ((⌈J ^ (80 : ℝ)⌉₊ : ℕ) : ℝ) ^ 3 ≤ (2 * J ^ (80 : ℝ)) ^ 3 := by gcongr
    _ = 8 * (J ^ (80 : ℝ)) ^ 3 := by ring
    _ ≤ J * (J ^ (80 : ℝ)) ^ 3 := by gcongr

/-- The squared diagonal change of the branches from the change of the diagonal blocks. -/
lemma sum_sq_sub_le {G Gt : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gt : Λ → ℂ} {ω : ℝ}
    (hg : ∀ x, g x = siteTrace G x) (hgt : ∀ x, gt x = siteTrace Gt x)
    (h : √(∑ x : Λ, ‖block G x x - block Gt x x‖ ^ 2) ≤ ω) : ∑ u, ‖(g - gt) u‖ ^ 2 ≤ ω ^ 2 := by
  have h0 : 0 ≤ ∑ x : Λ, ‖block G x x - block Gt x x‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have h2 : ∑ x : Λ, ‖block G x x - block Gt x x‖ ^ 2 ≤ ω ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rwa [Real.sq_sqrt h0] at this
  refine le_trans (Finset.sum_le_sum fun u _ => ?_) h2
  · rw [Pi.sub_apply, hg, hgt, ← QD.Lib.OrbSiteFacts.siteTrace_sub, ← QD.Lib.M9RemovalBlocks.block_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (QD.Lib.M9RemovalBlocks.norm_siteTrace_le _ u) 2

/-- A component of `S w` is at most `‖S‖ ‖w‖₂`. -/
lemma norm_mulVec_apply_le {S : Matrix Λ Λ ℂ} {w : Λ → ℂ} {ω : ℝ} (hS : ‖S‖ ≤ 1) (hω : 0 ≤ ω)
    (hw : ∑ u, ‖w u‖ ^ 2 ≤ ω ^ 2) (u : Λ) : ‖(S *ᵥ w) u‖ ≤ ω := by
  have h1 := QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le S w
  have h2 : ‖(S *ᵥ w) u‖ ^ 2 ≤ ∑ i, ‖(S *ᵥ w) i‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ‖(S *ᵥ w) i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ u)
  have h3 : ‖S‖ ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (norm_nonneg S) hS 2
    rwa [one_pow] at this
  have h4 : ‖S‖ ^ 2 * ∑ j, ‖w j‖ ^ 2 ≤ ω ^ 2 := by
    have h5 : 0 ≤ ∑ j, ‖w j‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hω two_ne_zero).mp (h2.trans (h1.trans h4))

/-- **The block tails of `G`** in the setting of Lemma 14.18, from the conclusions of Lemma 14.16 and Lemma 14.17. -/
theorem tails_bound {B Bs γ1 γ4 qm Cpr N : ℝ} (hB : 0 < B) (hBs : 0 ≤ Bs) (hσ : (3 * Bs + 100) / B ≤ 1 / 1000)
    (hγ1 : 0 < γ1) (hγ1' : γ1 ≤ 1 / 1000) (hγ4 : 0 < γ4) (hqm : 40 ≤ qm) (hC : 1 ≤ Cpr) :
    ∃ q₁₀ : ℝ, ∀ q₁ : ℝ, q₁₀ ≤ q₁ → ∃ J₀ : ℝ, ∀ J : ℝ, J₀ ≤ J → ∀ Jm : ℝ, J = Jm ^ B → 1 ≤ Jm →
    ∀ {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}, IsCubeOfSide Λ ⌈J ^ (80 : ℝ)⌉₊ →
    ∀ nfull : ℕ, ⌈J ^ (80 : ℝ)⌉₊ ≤ nfull → (nfull : ℝ) ≤ J ^ (B ^ 3) →
    ∀ (H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (z : ℂ) (g gt : Λ → ℂ), ‖cplx S‖ ≤ 1 →
    IsSmallCorrection Bs Jm V → IsUnit (shiftedArg H S (timeOf J) z g) →
    IsUnit (shiftedArg (H - V) S (timeOf J) z gt) →
    (∀ x y : Λ, matOpNorm (block (shiftedResolvent (H - V) S (timeOf J) z gt) x y) ≤
      Jm ^ (25 : ℝ) * profile Cpr q₁ J x.1 y.1) →
    (∀ x y : Λ, matOpNorm (block (shiftedResolvent H S (timeOf J) z g) x y) ≤ J ^ γ1 * profile Cpr qm J x.1 y.1) →
    (∀ x, g x = siteTrace (shiftedResolvent H S (timeOf J) z g) x) →
    (∀ x, gt x = siteTrace (shiftedResolvent (H - V) S (timeOf J) z gt) x) →
    √(∑ x : Λ, matOpNorm (block (shiftedResolvent H S (timeOf J) z g) x x -
      block (shiftedResolvent (H - V) S (timeOf J) z gt) x x) ^ 2) ≤ J ^ (1 / 2 + γ1) →
    BlockTailsAtMost (J ^ (1 + γ4 / 10)) ((nfull : ℝ) ^ (-N)) (shiftedResolvent H S (timeOf J) z g) := by
  obtain ⟨n, K, q₁₀, hq₁₀, hnum⟩ := tails_numbers (E := B ^ 3 * max N 0) hB hBs hσ hγ1 hγ1' hγ4 hqm hC
    (by positivity)
  refine ⟨q₁₀, fun q₁ hq₁ => ?_⟩
  obtain ⟨J₀, hJ₀⟩ := hnum q₁ hq₁
  refine ⟨max J₀ 8, fun J hJ Jm hJJ hJm1 Λ M hΛ nfull hn1 hn2 H V S z g gt hS hV hA hAt hGt hG hg hgt hdiag => ?_⟩
  have hJ8 : 8 ≤ J := (le_max_right _ _).trans hJ
  have hJ0 : 0 < J := by linarith
  have hq₁1 : 1 ≤ q₁ := hq₁₀.trans hq₁
  obtain ⟨hVh, hVr, -, hVa, hVn⟩ := hV
  set a := (blockSupport V).card with ha
  set ρ : ℕ := ⌈J ^ (1 / 2 : ℝ)⌉₊ with hρ
  have hJh : 0 ≤ J ^ (1 / 2 : ℝ) := Real.rpow_nonneg hJ0.le _
  have hρ1 : J ^ (1 / 2 : ℝ) ≤ ρ := Nat.le_ceil _
  have hρ2 : (ρ : ℝ) ≤ J ^ (1 / 2 : ℝ) + 1 := (Nat.ceil_lt_add_one hJh).le
  have hΛc := card_le_rpow hJ8 hΛ
  obtain ⟨hJ1, hL, hρ₀, hψυ, hWa, hWb, hRU, hrad, hbound⟩ := hJ₀ J ((le_max_left _ _).trans hJ) Jm a Λ.card hJJ
    hJm1 (Nat.cast_nonneg _) hVa (Nat.cast_nonneg _) hΛc ρ hρ1 hρ2
  have hs : 1 - timeOf J = J ^ (-2 : ℝ) := by unfold timeOf; ring
  have hs1 : timeOf J ≤ 1 := by unfold timeOf; linarith [Real.rpow_nonneg hJ0.le (-2 : ℝ)]
  have hω : (0 : ℝ) ≤ J ^ (1 / 2 + γ1) := Real.rpow_nonneg hJ0.le _
  have hw := sum_sq_sub_le hg hgt hdiag
  have hJm0 : 0 ≤ Jm := by linarith
  have hb0 : 0 ≤ Jm ^ (25 : ℝ) := Real.rpow_nonneg hJm0 _
  have hCq : 0 ≤ Cpr := by linarith
  have hd : ∀ u, ‖(((1 - timeOf J : ℝ) : ℂ) • (cplx S *ᵥ (g - gt))) u‖ ≤ J ^ (-2 : ℝ) * J ^ (1 / 2 + γ1) := by
    intro u
    rw [hs, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hJ0.le _)]
    exact mul_le_mul_of_nonneg_left (norm_mulVec_apply_le hS hω hw u) (Real.rpow_nonneg hJ0.le _)
  have hρ' : 2 * (2 : ℝ) ^ ((qm + 1) / 2) * (√54 * (Cpr * qm * J) * (1 - timeOf J) * J ^ (1 / 2 + γ1)) * J ^ γ1 ≤
      1 / 4 := by rw [hs]; exact hρ₀
  have hρn : 1 ≤ ρ := by
    have : (1 : ℝ) ≤ J ^ (1 / 2 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
    exact_mod_cast this.trans hρ1
  have hW : (1 : ℝ) ≤ J ^ (300 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
  have key := tails_abstract hA hAt hVr (Cpr := Cpr) (q := qm) (J := J) (KG := J ^ γ1) (ω := J ^ (1 / 2 + γ1))
    (by linarith) hqm hJ0 hL (Real.rpow_nonneg hJ0.le _) hG hS hs1 hω hw hρ' hρn
    (b := Jm ^ (25 : ℝ)) (ε := Jm ^ (25 : ℝ) * (1 + J ^ (1 + γ4 / 20) / (Cpr * q₁ * J)) ^ (-(q₁ / 2)))
    (c := Jm ^ (25 : ℝ) * (1 + (ρ : ℝ)) ^ (-(1 / 2 : ℝ))) (r₁ := J ^ (1 + γ4 / 20)) (v := 2 * Jm)
    (W := J ^ (300 : ℝ)) (bd := J ^ (-2 : ℝ) * J ^ (1 / 2 + γ1)) (U := J ^ (300 : ℝ))
    (fun x y => (hGt x y).trans (mul_le_of_le_one_right hb0
      (QD.Lib.ProfileBounds.profile_le_one hCq (by linarith) hJ0.le _ _)))
    (fun x y hxy => (hGt x y).trans (mul_le_mul_of_nonneg_left
      (profile_le_far hCq (by linarith) hJ0.le hxy (Real.rpow_nonneg hJ0.le _)) hb0))
    (fun x y hxy => (hGt x y).trans (mul_le_mul_of_nonneg_left
      (profile_le_near hCq (by linarith) hJ0.le hxy (Nat.cast_nonneg _)) hb0))
    hb0 (mul_nonneg hb0 (Real.rpow_nonneg (by positivity) _)) (mul_nonneg hb0 (Real.rpow_nonneg (by positivity) _))
    (Real.rpow_nonneg hJ0.le _) hVn hψυ hW hWa hWb hd (by positivity) hW hRU n K
  rw [hs] at key
  have hc1 : 1 ≤ ⌈J ^ (80 : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hJ0 _)).ne'
  have hn1' : (1 : ℝ) ≤ nfull := by exact_mod_cast hc1.trans hn1
  exact QD.Lib.BlockTails.blockTails_mono key hrad (hbound.trans (rpow_target_le hJ0 hn1' hn2))

end QD.M9Tails
