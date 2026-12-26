module

public import QD.Proofs.FContinuation.CDet
public import QD.Proofs.FContinuation.CNum
public import QD.Proofs.FContinuation.AUnion
public import QD.Lib.ResidualAlgebra
public import QD.Statements.M7.ContinuationCoefficients
public import QD.Statements.M7.ContinuationLocal
public import QD.Lib.FContinuationShared
public import QD.Lib.CubeDist

/-!
# Proposition 11.5, part (c): the integrands at one time

At a time `s` of a doubling interval at which the stopping bounds hold, Lemma 11.4 bounds the noise and the drift of
`X⁺ = 𝒳(G, G^*)` by `C R^{1000} υ h⁶` and Lemma 11.3 localizes them (with `N = 300`); `det_bounds` and the numbers
(`c_numbers`, `tails_small`) give: the
variance of the displaced noise of (7.47) is at most `h₀^{1.55}`, the displaced drift at most `h₀^{1.6}`
(`time_bounds`).
-/

@[expose] public section

open Set
open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator

namespace QD.FContinuation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma rpow_le_half {J ν₀ : ℝ} (hJ : 4 ≤ J) (hν : ν₀ ≤ 1 / 2) : J ^ ν₀ ≤ J / 2 := by
  have hJ1 : 1 ≤ J := by linarith
  have h1 : J ^ ν₀ ≤ √J := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hJ1 hν
  have h2 : 2 ≤ √J := Real.le_sqrt_of_sq_le (by linarith)
  have h3 : √J * √J = J := Real.mul_self_sqrt (by linarith)
  nlinarith [Real.sqrt_nonneg J]

/-- **The integrands at one time.** -/
theorem time_bounds (hcoef : QD.ContinuationCoefficients.Stmt) (hloc : QD.ContinuationLocal.Stmt)
    (hF : QD.M7aFourierCutoffClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {Cgrid : ℝ} (hCg : 0 < Cgrid) {qStar : ℕ}
    (hq : (10 : ℝ) ^ (14 : ℕ) < qStar) {Cd : ℝ} (hCd : 100 ≤ Cd) {further : List (ℕ × ℝ)}
    (hfur : ∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2) {ν₀ : ℝ} (hν0 : 0 < ν₀) (hν1 : ν₀ ≤ 10 ^ (-16 : ℝ)) :
    ∃ ε₂₀ : ℝ, 0 < ε₂₀ ∧ ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ → ∃ J₀ : ℝ, ∀ (M : ℕ) (J : ℝ), J₀ ≤ J →
    ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M → 1 ≤ n → (M : ℝ) ≤ J ^ ν₀ → 1 ≤ M →
    ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * J →
    ∀ (η : ℝ) (z : ℂ), 0 ≤ η → z.im = η → z.re ∈ Icc a b → η ≤ J ^ (-10 : ℝ) → (η = 0 ∨ (n : ℝ) ^ (-2 : ℝ) ≤ η) →
    ∀ (k : ℕ) (sa sb s : ℝ), timeOf J ≤ sa → sb ≤ M7.finalTime n η →
      heightLength (1 - sa) η = 2 ^ k * heightLength (1 - timeOf J) η →
      heightLength (1 - sb) η = min (2 * heightLength (1 - sa) η) (heightLength (1 - M7.finalTime n η) η) →
      sa ≤ s → s ≤ sb →
    ∀ (H₀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ g : Λ → ℂ), H₀.IsHermitian → H.IsHermitian →
      IsRangeOne H₀ → IsRangeOne H →
      M4.IsStabilityBranch H₀ (walkMatrix c Λ) (timeOf J) z g₀ →
      M4.IsStabilityBranch H (walkMatrix c Λ) s z g →
      M4.OffDiagonalBound (J ^ ν₀) H →
      M4.BasicBounds n J (J ^ ν₀) (heightLength (1 - s) η) (shiftedResolvent H₀ (walkMatrix c Λ) (timeOf J) z g₀)
        (shiftedResolvent H (walkMatrix c Λ) s z g) →
      M4.EvolutionCore (walkMatrix c Λ) s η (mscF z) n (J ^ ν₀) ε₂ (shiftedResolvent H (walkMatrix c Λ) s z g) g →
      M4.ContinuationTests 1 (walkMatrix c Λ) g₀ (shiftedResolvent H₀ (walkMatrix c Λ) (timeOf J) z g₀)
        (shiftedResolvent H (walkMatrix c Λ) s z g) n J η s (timeOf J) (M7.finalTime n η) qStar Cd further →
      distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) s z (conj z) (mscF z) (mscLowF z) g (fun x => conj (g x))
          (twoRes (shiftedResolvent H (walkMatrix c Λ) s z g) (shiftedResolvent H (walkMatrix c Λ) s z g)ᴴ) ≤
        ENNReal.ofReal ε₂ →
      distSame (1 - s) η (twoRes (shiftedResolvent H (walkMatrix c Λ) s z g) (shiftedResolvent H (walkMatrix c Λ) s z g))
          (walkKernel (walkMatrix c Λ) s (mscF z) (mscF z)) ≤ ε₂ →
      (η = 0 →
        IsUnit (realT (cellAverage 𝒢) s z.re g) ∧
        IsUnit (1 + ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) s z g)
          (shiftedResolvent H (walkMatrix c Λ) s z g)ᴴ * (1 - cplx (walkMatrix c Λ)))) ∧
        relError (walkMatrix c Λ) (1 - s) (realT (cellAverage 𝒢) s z.re g)
            (twoRes (shiftedResolvent H (walkMatrix c Λ) s z g) (shiftedResolvent H (walkMatrix c Λ) s z g)ᴴ) ≤
          ENNReal.ofReal ε₂ ∧
        ∀ Q ∈ 𝒢.parts, √(boxMean Q (fun x => ‖(g x).im - (mscBoundary z.re).im‖ ^ 2)) ≤ ε₂) →
    ∀ i : Fin 3,
      familyVariance (fun ι : CubeDirection Λ M => (((heightLength (1 - s) η ^ 202)⁻¹ : ℝ) : ℂ) •
          siteDisplace (Pi.single i 200) (pairNoise (walkMatrix c Λ) s (shiftedResolvent H (walkMatrix c Λ) s z g)
            (shiftedResolvent H (walkMatrix c Λ) s z g)ᴴ ι)) ≤ heightLength (1 - sa) η ^ (1.55 : ℝ) ∧
      ‖(((heightLength (1 - s) η ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200)
          (M3.residualDrift (walkMatrix c Λ) s (shiftedResolvent H (walkMatrix c Λ) s z g)
            (shiftedResolvent H (walkMatrix c Λ) s z g)ᴴ Finset.univ)‖ ≤ heightLength (1 - sa) η ^ (1.6 : ℝ) ∧
      IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) s z g)
        (shiftedResolvent H (walkMatrix c Λ) s z g) * cplx (walkMatrix c Λ))) ∧
      24 ≤ heightLength (1 - sa) η ∧ 4 ≤ heightLength (1 - sa) η ^ (0.2 : ℝ) ∧
      J ^ (0.00005 : ℝ) ≤ heightLength (1 - sa) η ^ (0.05 : ℝ) / 32 := by
  have hq' : (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar := by
    have : (10 : ℝ) ^ (-6 : ℤ) * (10 : ℝ) ^ (14 : ℕ) = 10 ^ (8 : ℕ) := by norm_num
    rw [← this]
    exact mul_lt_mul_of_pos_left hq (by positivity)
  obtain ⟨Cc, ε₂c, J₀c, hCc, hε₂c, hcoefB⟩ := hcoef cstar hc0 hc1 a b ha hab hb qStar hq' Cd hCd further hfur ν₀ hν0 hν1
  obtain ⟨ε₂l, hε₂l, hlocB⟩ := hloc cstar hc0 hc1 a b ha hab hb Cgrid hCg qStar hq' Cd hCd further hfur ν₀ hν0 hν1
  obtain ⟨C, hC, hdet⟩ := det_bounds hF
  obtain ⟨J₁, hJ₁, hnum⟩ := c_numbers hC.le hCc.le (by linarith : (0 : ℝ) ≤ Cd)
  refine ⟨min ε₂c ε₂l, lt_min hε₂c hε₂l, fun ε₂ hε0 hε => ?_⟩
  obtain ⟨J₀l, hlocN⟩ := hlocB ε₂ hε0 (hε.trans (min_le_right _ _)) 300
  refine ⟨max (max J₀c J₀l) (max J₁ 4), ?_⟩
  intro M J hJ n hset hn1 hMJ hM1 Λ hΛ c hc hdeg 𝒢 h𝒢 η z hη0 hzim hzre hηJ hηn k sa sb s hJa hbF hak hbm hsa hsb
    H₀ H g₀ g hH₀ hH hr₀ hr hbr₀ hbr hoff hbasic hev htests hdist hsame hreal i
  have hJc : J₀c ≤ J := (le_max_left _ _).trans ((le_max_left _ _).trans hJ)
  have hJl : J₀l ≤ J := (le_max_right _ _).trans ((le_max_left _ _).trans hJ)
  have hJ1' : J₁ ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans hJ)
  have hJ4 : 4 ≤ J := (le_max_right _ _).trans ((le_max_right _ _).trans hJ)
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJ0 : (0 : ℝ) < J := by linarith
  have : Nonempty Λ := QD.Lib.FContinuationShared.nonempty_of_cube hΛ hn1
  set S := walkMatrix c Λ with hS
  set G := shiftedResolvent H S s z g with hG
  set h₀ := heightLength (1 - sa) η with hh₀
  set R : ℝ := J ^ ν₀ with hR
  -- heights
  have hpos : 0 < 1 - M7.finalTime n η + η := pos_of_le_finalTime hn1 hηn le_rfl
  have hposb : 0 < 1 - sb + η := by linarith
  have hhalf0 : J / 2 ≤ heightLength (1 - timeOf J) η := half_le_heightLength_sJ hJ1 hη0 hηJ
  have hhJ0 : 0 < heightLength (1 - timeOf J) η := by linarith
  have hhJa : heightLength (1 - timeOf J) η ≤ h₀ := by
    rw [hak]
    exact le_mul_of_one_le_left hhJ0.le (one_le_pow₀ (by norm_num))
  have hh₀J : J / 2 ≤ h₀ := hhalf0.trans hhJa
  obtain ⟨hhs1, hhs2⟩ := heightLength_doubling (sF := M7.finalTime n η) hsa hsb hposb hbm
  have hh₀n : h₀ ≤ n := (QD.Lib.DoublingScales.heightLength_le (hsa.trans hsb |>.trans hbF) hpos).trans (heightLength_finalTime_le hn1 hηn)
  set K : ℝ := Cc * R ^ 1000 * (R ^ 2 * √(max Cd (J ^ M3.baseLengthExp)) * h₀ ^ (-(1 / 2 : ℝ))) with hK
  have hRn : 0 ≤ R := Real.rpow_nonneg hJ0.le _
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hCc.le (pow_nonneg hRn _))
    (mul_nonneg (mul_nonneg (pow_nonneg hRn _) (Real.sqrt_nonneg _)) (Real.rpow_nonneg (by linarith) _))
  obtain ⟨hβ, hρ, h24, h02, hJw⟩ := hnum J hJ1' ν₀ hν0 hν1 h₀ hh₀J K hK0 le_rfl
  have hh₀1 : 1 ≤ h₀ := by linarith
  have hMh : (M : ℝ) ≤ h₀ := hMJ.trans ((rpow_le_half hJ4 (hν1.trans (by norm_num))).trans hh₀J)
  -- the coefficients
  have hm : mscF z = if 0 < η then scStieltjes z else mscBoundary z.re := by rw [mscF, hzim]
  have hs1 : timeOf J ≤ s := hJa.trans hsa
  have hs2 : s ≤ M7.finalTime n η := hsb.trans hbF
  obtain ⟨hcb, hunit, -⟩ := hcoefB ε₂ hε0 (hε.trans (min_le_left _ _)) M J hJc n hset Λ hΛ c hc hdeg η z hη0 hzim
    hzre hηJ s hs1 hs2 H₀ H g₀ g hH₀ hH hbr₀ hbr hoff hbasic (hm ▸ hev) htests
  -- the localization
  have hzz : η = 0 → z = z := fun _ => rfl
  obtain ⟨-, -, -, -, hlN, hlΨ⟩ := hlocN M J hJl n hset Λ hΛ c hc hdeg 𝒢 h𝒢 η z z hη0 hzim hzim hzre hzre hηJ hzz
    k sa sb s s hJa hbF hak hbm hsa le_rfl hsb H₀ H g₀ g₀ g g hH₀ hH hr₀ hr
    ⟨hbr₀, hbr, hoff, hbasic, hev, htests⟩ ⟨hbr₀, hbr, hoff, hbasic, hev, htests⟩ hdist hsame hreal
  -- the upsilon bound
  have hυ : M4.upsilonCont R (M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - s) η)
      (heightLength (1 - timeOf J) η)) (heightLength (1 - s) η) ≤ R ^ 2 * √(max Cd (J ^ M3.baseLengthExp)) *
      h₀ ^ (-(1 / 2 : ℝ)) :=
    upsilonCont_le (by linarith) hJ0 hhJ0 (hhJa.trans hhs1) (by linarith) hhs1
  have hcoef' : matOpNorm (∑ ι : CubeDirection Λ M, (pairNoise S s G Gᴴ ι)ᴴ * pairNoise S s G Gᴴ ι) +
      matOpNorm (∑ ι : CubeDirection Λ M, pairNoise S s G Gᴴ ι * (pairNoise S s G Gᴴ ι)ᴴ) +
      heightLength (1 - s) η ^ 2 * matOpNorm (∑ b : Root Λ, pairRootDrift S s G Gᴴ b) ≤
      K * heightLength (1 - s) η ^ 6 := by
    refine hcb.trans ?_
    have hh6 : 0 ≤ heightLength (1 - s) η ^ 6 := pow_nonneg (by linarith) 6
    rw [hK]
    gcongr
  have hc3 : ((Λ.card : ℕ) : ℝ) = (n : ℝ) ^ 3 := by rw [QD.Lib.PersistShared.card_cube hΛ]; push_cast; ring
  have hrn : 0 < M7.radiusNear h₀ := Real.rpow_pos_of_pos (by linarith) _
  have htails := tails_small (M := M) (c := Λ.card) h24 hMh hh₀n hc3
  obtain ⟨hV, hD⟩ := hdet Λ M i (h := heightLength (1 - s) η) (h₀ := h₀) (r := M7.radiusNear h₀) (K := K)
    (n₁ := M7.radiusNear h₀ / 100) (n₂ := M7.radiusFar h₀ / 100) (ε₁ := h₀ ^ (-(10 : ℝ) ^ (5 : ℕ)))
    (ε₂ := ((n : ℝ) + M) ^ (-((300 : ℕ) : ℝ))) (L := n) hh₀1 hhs1 hhs2
    hrn (by linarith)
    (div_nonneg (Real.rpow_nonneg (by linarith) _) (by norm_num)) (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (by positivity) _) (Nat.cast_nonneg n) (QD.Lib.CubeDist.supDist_le_of_cube hΛ) hK0 hM1 htails
    (fun ι => pairNoise S s G Gᴴ ι) (fun b => pairRootDrift S s G Gᴴ b) hcoef' (fun ι => (hlN ι).2.1)
    (fun b => (hlΨ b).2.1)
  have hres : M3.residualDrift S s G Gᴴ Finset.univ = ∑ b : Root Λ, pairRootDrift S s G Gᴴ b :=
    (QD.Lib.ResidualAlgebra.sum_pairRootDrift S (QD.Lib.Walk.walkMatrix_nonneg (fun x j => hc0.le.trans (hc x j)) hdeg)
      QD.Lib.Walk.walkMatrix_symm s G Gᴴ Finset.univ).symm
  refine ⟨hV.trans hβ, ?_, hunit, h24, h02, hJw⟩
  rw [hres]
  exact hD.trans hρ

end QD.FContinuation
