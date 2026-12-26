module

public import QD.Statements.M3.M3BoxaltClaim
public import QD.Statements.M2.M2Bracket
public import QD.Statements.M3.M3Noise
public import QD.Statements.M3.M3Products
public import QD.Statements.M3.M3Residual
public import QD.Statements.M3.M3Ward
public import QD.Statements.M2.M2CovarianceClaim
public import QD.Statements.Exist.ExistResidualDrift
public import QD.Lib.NoiseCore
public import QD.Lib.ResidualBox.Inputs
public import QD.Lib.PairBounds
public import QD.Lib.ModDirection
public import QD.Proofs.M3BoxaltClaim.Solve
public import QD.Proofs.M3BoxaltClaim.Trace

/-!
# Proof of `QD.M3BoxaltClaim.Stmt` (claim `M3BoxaltClaim`), §7.3

The two box estimates for any `L ≥ 2` and `ν₀ > 0`. The inverse `𝓘` is bounded by `8/c₀²` through (5.9) and the
perturbation `ε₂ ≤ c₀²/8` (`QD.Proofs.M3BoxaltClaim.Solve`, `c₀² = (4 - A²)/64` with `A = max(|a|, |b|)`), which also gives the
invertibility. The operator and site bounds of `G` are those of Lemma 7.2 at any `R ≥ 1`, the products those of
Lemma 7.6. The residual box estimate is the proof of Lemma 7.8 (`QD.Lib.ResidualBox.box_core_at`) with the supplied
bounds (the trace sums read for `S g'_ι`, `QD.Proofs.M3BoxaltClaim.Trace`); the noise box estimate is the proof of Lemma 7.7
(`QD.Lib.NoiseCore.PairData.box`) with Lemma 6.5 at the bound `‖𝓘‖ + τ‖X⁺⁻‖ ≤ 8/c₀² + 4`.
The statements Lemma 7.7 and Lemma 7.8 themselves need a large length and are not used.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M3BoxaltClaim

open QD.Lib.ResidualBox QD.Lib.NoiseCore

theorem proof : QD.M2Bracket.Stmt → QD.M3Noise.Stmt → QD.M3Products.Stmt → QD.M3Residual.Stmt → QD.M3Ward.Stmt →
    QD.M2CovarianceClaim.Stmt → QD.ExistResidualDrift.Stmt → QD.M3BoxaltClaim.Stmt := by
  intro hBr _ hPr _ hW hCov hEx a b ha hab hb
  set A₀ : ℝ := max |a| |b| with hA₀
  have hA2 : A₀ < 2 := max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)
  set c₀ : ℝ := √((4 - A₀ ^ 2) / 64) with hc₀
  have hc₀0 : 0 < c₀ := by
    have h0 : 0 ≤ A₀ := (abs_nonneg a).trans (le_max_left _ _)
    exact Real.sqrt_pos.2 (by nlinarith only [hA2, h0])
  refine ⟨c₀ ^ 2 / 8, by positivity, fun C₁ hC₁ => ?_⟩
  obtain ⟨Cb, hCb, hbr0⟩ := hBr (8 / c₀ ^ 2 + 4) (by positivity)
  have hbr := fun cstar (h0 : 0 < cstar) (h1 : cstar ≤ 1 / 12) n Λ hn hΛ c hc hdeg M hM s G hs0 hs1 hunit hgap =>
    (hbr0 cstar h0 h1 n Λ hn hΛ c hc hdeg M hM s G hs0 hs1 hunit hgap).2.2
  set KR : ℝ := 2 * C₁ + 16 * C₁ + C₁ ^ 2 with hKR
  set KN : ℝ := 5000 * (2 * (Cb + 1)) with hKN
  refine ⟨max (2 * KR) KN, lt_max_of_lt_right (by positivity), ?_⟩
  intro cstar hcs0 hcs1 ν₀ hν₀ L hL ε₂ hε0 hε1 n Λ hcube c hc hdeg M hM1 H' hH' s hs0 hs1 E η hE hη0 hη1 g hbrg
    υ hυ0 hυ1 𝒮 S z G h m R Dr hF hDB hsup
  -- the walk matrix
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hcs0.le.trans (hc x j)
  have hS : ∀ x y, 0 ≤ S x y := Lib.Walk.walkMatrix_nonneg hc' hdeg
  have hSs : ∀ x y, S x y = S y x := Lib.Walk.walkMatrix_symm
  have hSr : ∀ x, ∑ y, S x y = 1 := Lib.Walk.walkMatrix_row_sum
  obtain ⟨B, hSB, hB, -⟩ := Lib.Walk.walkMatrix_facts (Λ := Λ) hc' hdeg
  have hM : 0 < M := hM1
  have hR : 1 ≤ R := Real.one_le_rpow (by linarith) hν₀.le
  have hτh : (1 - s) * h ^ 2 ≤ 1 := tau_mul_height_sq_le _ _ (by linarith) hη0
  obtain ⟨-, hLh, hblock, hg, hXp, hXK⟩ := hDB
  have hh : 0 ≤ h := le_trans (by linarith) hLh
  -- `𝓘` and the invertibility
  have hEA : |E| ≤ A₀ := abs_le.2 ⟨by linarith [hE.1, neg_abs_le a, le_max_left |a| |b|],
    by linarith [hE.2, le_abs_self b, le_max_right |a| |b|]⟩
  obtain ⟨hmim, hmn⟩ := Lib.PairBounds.msc_bounds hEA hA2 hη0 hη1 m rfl
  rw [matOpNorm_eq] at hXK
  obtain ⟨hunit, hinv⟩ := solve_bound hSB hB hc₀0 hmim hmn hs0 hs1 hXK hτh hε0.le hε1
  refine ⟨hunit, fun 𝒜 => ?_⟩
  intro f Xp bQ Xres
  have hI : matOpNorm (traceSolve S s G) + 4 ≤ 8 / c₀ ^ 2 + 4 := by
    rw [matOpNorm_eq]
    unfold traceSolve
    linarith only [hinv]
  -- Lemma 7.2 at the radius `R`
  obtain ⟨CW, LW, εW, -, hLW, hεW, hW'⟩ := hW cstar hcs0 hcs1 a b ha hab hb
  have hWR := ((hW' (1 / 10 ^ 16) (by positivity) le_rfl LW le_rfl εW hεW le_rfl n Λ hcube c hc hdeg M hM1 H' hH' s
    hs0 hs1 E η hE hη0 hη1 g hbrg).1 R hR hblock hg).2
  have hWG := hWR G (Set.mem_insert _ _)
  have hWH := hWR Gᴴ (Set.mem_insert_of_mem _ rfl)
  -- Lemma 7.6 for the conjugate pair
  have hbr2 : ∀ w ∈ ({z, z} : Set ℂ), M4.IsStabilityBranch H' S s w g := by
    intro w hw
    rcases hw with rfl | rfl <;> exact hbrg
  have hPa := hPr cstar hcs0 hcs1 a b ha hab hb n Λ hcube c hc hdeg M hM1 H' hH' s hs0 hs1 E E η hE hE hη0 hη1
    true false (fun _ => rfl) (fun _ => g) hbr2 R hR (fun w hw => by
      rcases hw with rfl | rfl <;> exact ⟨hblock, hg, hXp⟩)
  obtain ⟨hbf, hΦ1, hΦ1', hΦ2, hΦ2'⟩ := hPa.2 rfl rfl rfl 𝒜
  have hpair := hPa.1 (M3.productPhi G Gᴴ) (Set.mem_insert _ _)
  have hpair' := hPa.1 (M3.productPhi Gᴴ G) (Set.mem_insert_of_mem _ rfl)
  have hbf0 : 0 ≤ M3.boxMass Xp f := le_of_le_of_eq (sq_nonneg _) hbf.symm
  have hQ0 : 0 ≤ M3.boxQ h Xp f := by
    unfold M3.boxQ M3.euclidNormSq
    positivity
  have hbQ : 0 ≤ bQ := add_nonneg hbf0 hQ0
  have hzz : ({z, z} : Finset ℂ) = {z} := by simp
  set Xf : ℂ → Matrix Λ Λ ℂ := fun w => twoRes (shiftedResolvent H' S s w g) (shiftedResolvent H' S s w g)ᴴ with hXf
  refine ⟨?_, fun D' => ?_⟩
  · -- (7.31), both orders
    have hsq : √(M3.boxMass Xp f) ≤ √bQ := Real.sqrt_le_sqrt (le_add_of_nonneg_right hQ0)
    have hU : ∑ y, M3.uWeight {z, z} Xf f y ^ 2 ≤ (√2 * h * √bQ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hbQ]
      have hpos : 0 < h := by linarith
      refine (QD.Lib.ResidualBox.uWeight_sq_le z z rfl Xf 𝒜 hpos).trans ?_
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hbf0) (by positivity)
    obtain ⟨hTG0, hΥG0⟩ := hsup G (Set.mem_insert _ _)
    obtain ⟨hTH0, hΥH0⟩ := hsup Gᴴ (Set.mem_insert_of_mem _ rfl)
    rw [matOpNorm_eq] at hΥG0 hΥH0
    have hTG := trace_sums_cplx hS hSs hSr 𝒮 Dr (fun ι => traceCoeff S s G (direction S ι)) hTG0
    have hTH := trace_sums_cplx hS hSs hSr 𝒮 Dr (fun ι => traceCoeff S s Gᴴ (direction S ι)) hTH0
    have hPG : ∀ x, ‖siteProj M x * G‖ ≤ R ^ 2 * h := fun x => by rw [← matOpNorm_eq]; exact (hWG.2.1 x).1
    have hQG : ∀ x, ‖G * siteProj M x‖ ≤ R ^ 2 * h := fun x => by rw [← matOpNorm_eq]; exact (hWG.2.1 x).2
    have hPH : ∀ x, ‖siteProj M x * Gᴴ‖ ≤ R ^ 2 * h := fun x => by rw [← matOpNorm_eq]; exact (hWH.2.1 x).1
    have hQH : ∀ x, ‖Gᴴ * siteProj M x‖ ≤ R ^ 2 * h := fun x => by rw [← matOpNorm_eq]; exact (hWH.2.1 x).2
    have hnG : ‖G‖ ≤ R ^ 2 * h ^ 2 := by rw [← matOpNorm_eq]; exact hWG.1
    have hnH : ‖Gᴴ‖ ≤ R ^ 2 * h ^ 2 := by rw [← matOpNorm_eq]; exact hWH.1
    have hφ : ∀ Φ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, M3.normSchattenM M 2 Φ ≤ R ^ 2 * h ^ 2 * √(M3.boxMass Xp f) →
        ∑ p, ∑ q, ‖Φ p q‖ ^ 2 ≤ M * (R ^ 2 * h ^ 2 * √bQ) ^ 2 := fun Φ hΦ =>
      hs_le_of_schatten hM Φ (hΦ.trans (mul_le_mul_of_nonneg_left hsq (by positivity)))
    have hΦa := hφ (G * orbDiag (M := M) f * Gᴴ) (hΦ1.le.trans hΦ1')
    have hΦb := hφ (Gᴴ * orbDiag (M := M) f * G) (hΦ2.le.trans hΦ2')
    have hsum := hEx cstar hcs0 hcs1 n Λ hcube c hc hdeg M hM1
    have k1 := box_core_at S hS hSs hSr hM s hs1 G Gᴴ (hsum s G Gᴴ).1 hR hυ0 hυ1 hh hτh hC₁.le hC₁.le hPG hQH hnH
      𝒮 hΥG0 hΥH0 hTG hTH f hΦa _ (block_hs_le hM _ _ (hpair.1 f).2.1) hU
    have k2 := box_core_at S hS hSs hSr hM s hs1 Gᴴ G (hsum s Gᴴ G).1 hR hυ0 hυ1 hh hτh hC₁.le hC₁.le hPH hQG hnG
      𝒮 hΥH0 hΥG0 hTH hTG f hΦb _ (block_hs_le hM _ _ (hpair'.1 f).2.1) hU
    change √(M3.euclidNormSq (M3.residualDrift S s G Gᴴ 𝒮 *ᵥ f)) +
      √(M3.euclidNormSq ((M3.residualDrift S s G Gᴴ 𝒮)ᵀ *ᵥ f)) ≤ _
    rw [residual_transpose S hSs s G Gᴴ 𝒮]
    have hpos : 0 ≤ R ^ 154 * υ * h ^ 3 * √bQ := by positivity
    have hmax : 2 * KR * (R ^ 154 * υ * h ^ 3 * √bQ) ≤ max (2 * KR) KN * (R ^ 154 * υ * h ^ 3 * √bQ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
    linarith only [k1, k2, hmax]
  · -- the noise box estimate
    have hTG := traceBound_resolvent_of_le hCb hbr hCov hcs0 hcs1 hcube hc hdeg hM1 hs0 hs1 hτh G hXp hunit hI
    have hTH := hTG.conjTranspose hSs fun ι =>
      QD.Lib.modDirection_conjTranspose S s G _ (QD.Lib.Direction.isHermitian_direction S ι)
    obtain ⟨hF1, hF2⟩ := fourthSums_of_hyp hM1 hF
    have d : PairData S s (2 * (Cb + 1)) υ h G Gᴴ := ⟨hS, hSs, hSr, hM1, by positivity, hυ0, hTG, hTH, hF1, hF2⟩
    have huu : υ * h ^ 2 * ∑ x, M3.uWeight {z, z} Xf f x ^ 2 ≤ υ * h ^ 4 * (2 * M3.boxQ h Xp f) := by
      rw [hzz]
      exact QD.Lib.NoiseCore.uWeight_sq_le Xf z 𝒜 hυ0 hh
    have k := d.box hR f hbf0 hQ0 (hpair.1 f).2.1 (hpair'.1 f).2.1 (hΦ1.le.trans hΦ1') (hΦ2.le.trans hΦ2') huu D'
    have hpos : 0 ≤ R ^ 8 * υ * h ^ 4 * bQ := mul_nonneg (by positivity) hbQ
    have hmax : KN * (R ^ 8 * υ * h ^ 4 * bQ) ≤ max (2 * KR) KN * (R ^ 8 * υ * h ^ 4 * bQ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hpos
    have e1 : 5000 * (2 * (Cb + 1)) * R ^ 8 * υ * h ^ 4 * (M3.boxMass Xp f + M3.boxQ h Xp f) =
        KN * (R ^ 8 * υ * h ^ 4 * bQ) := by rw [hKN]; ring
    have e2 : max (2 * KR) KN * R ^ 8 * υ * h ^ 4 * bQ = max (2 * KR) KN * (R ^ 8 * υ * h ^ 4 * bQ) := by ring
    rw [e2]
    exact k.trans (e1.le.trans hmax)

end QD.M3BoxaltClaim
