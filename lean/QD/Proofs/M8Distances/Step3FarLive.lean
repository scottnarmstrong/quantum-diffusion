module

public import QD.Proofs.M8Distances.Step3FarCoeff
public import QD.Proofs.M8Distances.Step3NormInv
public import QD.Proofs.M8Distances.Step3Stop
public import QD.Proofs.M8Distances.CircBound
public import QD.Proofs.M8Distances.LeftGood
public import QD.Lib.PairBounds
public import QD.Lib.BulkHalf
public import QD.Lib.BlockSchur
public import QD.Lib.SiteBounds
public import QD.Lib.M8DistBand

/-!
# Lemma 13.8, Step 3: the factor hypotheses of Lemma 7.10 on the live set (proof of Lemma 13.8)

`farCoeff_of_stop` supplies every hypothesis of `farCoeff_of_live` at a live time `t` of Step 3 (`LiveAt`, the band clause of the
stop, `t ≥ s₀`, a horizon `s' ∈ [t, 1)` with `1 - t + η ≤ 4(1 - s' + η)`, i.e. `h(s') ≤ 2h(t)`), given the numerical inputs
`|Λ|R² ≤ 𝖶^K`, `2 + |Λ|R²/v₀ ≤ 𝖶^K` (`v₀ = √((4 - A'²)/64)`), `2B ≤ 𝖶^K` (`B = 32/√(4 - A'²)`), `Bε₂ ≤ 1/2`, `ε₂ ≤ 1/8`, and
`|Λ|ℓ_in^{-10⁻⁸q_*} ≤ 𝖶^{-q}`, `h̃ℓ_in^{3·10⁻⁸} ≤ b'`:
* `‖G‖ ≤ |Λ|R²` (`norm_le_card_mul_sq`, block Schur test with the block bound of `M3.DataBounds`);
* `‖T‖ ≤ 2 + ‖G‖/Im m` (`norm_transformT_pair_le`; `v = (contPoint …).1` has entries `≤ ‖G‖`);
* the two Jacobians (`SegHalf.segment_normInv` with `BulkHalf.tau_walkKernel_le`), the two continuation factors
  (`normInv_cont_of_dist`, `ratio_le`), `Δ + τ'v_* ≠ 0` (`specGap_add_ne`), the band approximation (`bandApprox_of_bandClause`,
  `QD.Lib.M8DistBand.hasBlockSumBandApprox_of_le`). Here `A = max 3 (2B)`, `A' = max (-a) b`.
-/

@[expose] public section

open Set
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Blocks `≤ R²` give `‖G‖ ≤ |Λ|R²` (block Schur test). -/
lemma norm_le_card_mul_sq {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {R : ℝ} (h : ∀ x y, matOpNorm (block G x y) ≤ R ^ 2) :
    ‖G‖ ≤ Fintype.card Λ * R ^ 2 :=
  QD.Lib.BlockSchur.norm_le_of_block_le G (fun _ _ => R ^ 2) _ (by positivity) (fun _ _ => sq_nonneg R)
    (fun _ _ => rfl) (fun _ => by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]) h

/-- **The trace transform of the conjugate pair**: `‖T_τ(v)‖ ≤ 2 + V/Im m` for `‖vₓ‖ ≤ V`. -/
lemma norm_transformT_pair_le (𝒢 : Finpartition Λ) {z : ℂ} (him : 0 < z.im) (hre : |z.re| < 2) {τ : ℝ} (hτ : 0 ≤ τ)
    {v : Λ → ℂ} {V : ℝ} (hV0 : 0 ≤ V) (hv : ∀ x, ‖v x‖ ≤ V) :
    ‖transformT (cellAverage 𝒢) τ (specGap z (conj z)) (vStarPair (scStieltjes z) (conj (scStieltjes z))) v‖ ≤
      2 + V / (scStieltjes z).im := by
  have hm := im_scStieltjes_pos_of_re him hre
  rw [specGap_conj_eq, QD.Lib.VStarConj.vStarPair_conj]
  have hw : ∀ x, ‖v x - (((scStieltjes z).im : ℝ) : ℂ)‖ ≤ V + (scStieltjes z).im := fun x =>
    (norm_sub_le _ _).trans (by rw [Complex.norm_real, Real.norm_of_nonneg hm.le]; linarith [hv x])
  have hV : 0 ≤ V + (scStieltjes z).im := by linarith
  have h := norm_dT_le 𝒢 (norm_coeff_le hτ him.le hm) hV hw
  rw [transformT]
  refine (norm_add_le _ _).trans ?_
  have e : 1 / (scStieltjes z).im * (V + (scStieltjes z).im) = V / (scStieltjes z).im + 1 := by
    field_simp
  linarith [matOpNorm_one_le (Λ := Λ), matOpNorm_eq_norm' (1 : Matrix Λ Λ ℂ)]

/-- **The far coefficients of `C°` at a live time of Step 3**. See the module docstring. -/
theorem farCoeff_of_stop (hLocal : QD.M2Locality.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {K : ℝ} (hK : 1 ≤ K) {p : ℝ} (hp : 0 < p) :
    ∃ q : ℝ, 0 < q ∧ ∃ Cp C : ℝ, 0 < Cp ∧ 0 < C ∧ ∀ Wt : ℝ, 2 ≤ Wt →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ Wt ^ K →
    ∀ E η : ℝ, E ∈ Icc a b → 0 < η → η ≤ 1 →
    ∀ ℓin : ℝ, 1024 / (4 - max (-a) b ^ 2) ≤ ℓin → ∀ t s' : ℝ, M8.startTime ℓin ≤ t → t ≤ s' → s' < 1 →
      1 - t + η ≤ 4 * (1 - s' + η) →
    ∀ (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ), H'.IsHermitian →
    ∀ (𝒢 : Finpartition Λ) (n' : ℕ) (L R ε₂ : ℝ) (qs : ℕ) (b' : ℝ),
      IsUpperSolution H' (walkMatrix c Λ) t ⟨E, η⟩ g →
      LiveAt (walkMatrix c Λ) (cellAverage 𝒢) n' L R ε₂ E η t H' g →
      BandClause ℓin qs t (shiftedResolvent H' (walkMatrix c Λ) t ⟨E, η⟩ g) →
      0 ≤ ε₂ → ε₂ ≤ 1 / 8 → 32 / √(4 - max (-a) b ^ 2) * ε₂ ≤ 1 / 2 →
      2 * (32 / √(4 - max (-a) b ^ 2)) ≤ Wt ^ K →
      Fintype.card Λ * R ^ 2 ≤ Wt ^ K → 2 + Fintype.card Λ * R ^ 2 / √((4 - max (-a) b ^ 2) / 64) ≤ Wt ^ K →
      Fintype.card Λ * ℓin ^ (-(1 / 10 ^ 8 : ℝ) * qs) ≤ Wt ^ (-q) →
      1 ≤ b' → heightLength (1 - t) 0 * ℓin ^ (3 / 10 ^ 8 : ℝ) ≤ b' →
    let S := walkMatrix c Λ
    let ζ : ℂ := ⟨E, η⟩
    let mz : ℂ := scStieltjes ζ
    let G := shiftedResolvent H' S t ζ g
    let Δ := specGap ζ (conj ζ)
    let vs := vStarPair mz (conj mz)
    ∀ {N : ℕ} (assign : Root Λ → Fin N) (U : Fin N → Finset (Fin 3 → ℤ)),
      (∀ (r : Root Λ) (x : Λ),
        (supDist x.1 (Root.site r).1 : ℝ) ≤ Cp * (b' + M3.gridDiameter 𝒢) * (1 + Real.log Wt) ^ C → x.1 ∈ U (assign r)) →
    (∀ (ι : CubeDirection Λ M) (x y : Λ), ¬(x.1 ∈ U (assign ι.root) ∧ y.1 ∈ U (assign ι.root)) →
      ‖M7.centredCircNoise S (cellAverage 𝒢) Δ vs t s' G Gᴴ ι x y‖ ≤ Wt ^ (-p)) ∧
    (∀ (k : Fin N) (x y : Λ), ¬(x.1 ∈ U k ∧ y.1 ∈ U k) →
      ‖(∑ r ∈ Finset.univ.filter (assign · = k), M7.centredCircRootDrift S (cellAverage 𝒢) Δ vs t s' G Gᴴ r) x y‖ ≤
        Fintype.card (Root Λ) * Wt ^ (-p)) := by
  set A' := max (-a) b with hA'def
  have hA'2 : A' < 2 := max_lt (by linarith) hb
  have hA'0 : 0 ≤ A' := by
    rcases le_total 0 a with h | h
    · exact le_max_of_le_right (by linarith)
    · exact le_max_of_le_left (by linarith)
  have hD : 0 < 4 - A' ^ 2 := by nlinarith
  set B := 32 / √(4 - A' ^ 2) with hBdef
  have hB0 : 0 ≤ B := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  obtain ⟨q, hq, Cp, C, hCp, hC, h⟩ := farCoeff_of_live hLocal hc0 hc1 ha hab hb hK
    ((by norm_num : (1 : ℝ) ≤ 3).trans (le_max_left 3 (2 * B))) hp
  refine ⟨q, hq, Cp, C, hCp, hC, fun Wt hW n Λ hΛ c hc hdeg M hM hMK E η hE hη hη1 ℓin hℓ t s' hst hts hs1 hrat H' g hH
    𝒢 n' L R ε₂ qs b' hup hlive hband hε0 hε8 hBε hBW hGW hTW hqW hb1 hb' => ?_⟩
  intro S ζ mz G Δ vs N assign U hU
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hS : ‖cplx S‖ ≤ 1 := QD.Lib.Moment.norm_cplx_walkMatrix_le hc' hdeg
  have hre : |E| ≤ A' := abs_le.2 ⟨by linarith [le_max_left (-a) b, hE.1], hE.2.trans (le_max_right _ _)⟩
  have hℓ1 : 1 ≤ ℓin := le_trans ((le_div_iff₀ hD).2 (by nlinarith)) hℓ
  have ht0 : 0 ≤ t := le_trans (by
    rw [M8.startTime, sub_nonneg]
    exact Real.rpow_le_one_of_one_le_of_nonpos hℓ1 (by norm_num)) hst
  have ht1 : t ≤ 1 := by linarith
  have hA2 : (2 : ℝ) ≤ max 3 (2 * B) := (by norm_num : (2 : ℝ) ≤ 3).trans (le_max_left _ _)
  -- the two Jacobians
  obtain ⟨hN₁, hN₂⟩ := segment_normInv hS ht1 hη.le hlive.2.2.2.2
    (QD.Lib.BulkHalf.tau_walkKernel_le (z := ζ) hA'2 hre hη hη1 hc' hdeg hℓ hst ht1) hε8
    (by rw [sub_self, norm_zero, mul_zero]; norm_num) hW hK hA2
  -- the two continuation factors
  obtain ⟨hlam, hrat'⟩ := ratio_le hA'2 hre hη hη1 hts hs1.le
  have hq4 : (1 - t + η) / (1 - s' + η) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    exact hrat
  have hBr : ((Complex.normSq (scStieltjes ⟨E, η⟩))⁻¹ - t) / ((Complex.normSq (scStieltjes ⟨E, η⟩))⁻¹ - s') ≤ B := by
    refine hrat'.trans ?_
    rw [hBdef, show (32 : ℝ) / √(4 - A' ^ 2) = 8 / √(4 - A' ^ 2) * 4 by ring]
    exact mul_le_mul_of_nonneg_left hq4 (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
  obtain ⟨hR₁, hR₂⟩ := normInv_cont_of_dist hS ht0 hts hs1.le hε0 hlive.2.2.2.1 hlam hBr hBε hBW
    (le_max_left _ _) (le_max_right _ _)
  -- the resolvent and the transform
  have hG : ‖G‖ ≤ Fintype.card Λ * R ^ 2 := norm_le_card_mul_sq hlive.2.2.1.2.2.1
  have hv0 := (QD.Lib.PairBounds.msc_bounds hre hA'2 hη.le hη1 (scStieltjes ⟨E, η⟩) (by simp [hη])).1
  have hc₀ : 0 < √((4 - A' ^ 2) / 64) := Real.sqrt_pos.2 (by positivity)
  have hT := norm_transformT_pair_le 𝒢 (z := ζ) hη (hre.trans_lt hA'2) (τ := 1 - s') (by linarith)
    (v := (M7.contPoint S t s' G Gᴴ).1) (norm_nonneg G)
    (fun x => (norm_pairGap_le G x).trans (QD.Lib.SiteBounds.norm_siteTrace_le G x))
  have hTn : matOpNorm (transformT (cellAverage 𝒢) (1 - s') Δ vs (M7.contPoint S t s' G Gᴴ).1) ≤ Wt ^ K := by
    refine hT.trans (le_trans ?_ hTW)
    have := div_le_div₀ (by positivity) hG hc₀ hv0
    linarith
  -- `Δ + τ'v_* ≠ 0`
  have hΔ := specGap_add_ne (z := ζ) hη (hre.trans_lt hA'2) hs1.le
  rw [QD.Lib.Semicircle.scStieltjes_conj] at hΔ
  -- the band approximation
  have hband' := QD.Lib.M8DistBand.hasBlockSumBandApprox_of_le
    (bandApprox_of_bandClause (zero_le_one.trans hℓ1) hband (hts.trans_lt hs1) hb' G (Set.mem_insert _ _)) hqW
  exact h Wt hW n Λ hΛ c hc hdeg M hM hMK E η hE hη hη1 t s' ht0 hts hs1.le H' g hH hlive.1 𝒢 b' hb1
    (hG.trans hGW) hband' hN₁ hN₂ hR₁ hR₂ hΔ hTn assign U hU

end QD.M8Distances
