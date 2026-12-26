module

public import QD.Proofs.M9Earlier.Event
public import QD.Proofs.M9Earlier.Large
public import QD.Proofs.M9Earlier.Path
public import QD.Lib.HeightStart
public import QD.Lib.ProfileAnti

/-!
# Lemma 14.3: the conclusions on one path

On a path on which the datum is good at `s_{J_i}` and the event of Proposition 11.6 holds.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal NNReal ComplexOrder

namespace QD.M9Earlier

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The conclusions of Lemma 14.3 on one path**, from the time `s_J` to the time one. -/
lemma conclusion {S : Matrix Λ Λ ℝ} {Cpr q q' q₀ ν₀ B D₀ C K ε h₀ J E η A Cd μ a : ℝ} {𝒢 : Finpartition Λ}
    {Disp : ℝ → Prop} {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gJ : Λ → ℂ}
    (hL : Large ν₀ B D₀ C K ε h₀ J) (hF : Facts S Cpr q' J E η Cd C μ 𝒢 Disp H) (hM : 0 < M) (hν : 0 ≤ ν₀)
    (hgJ : IsUpperSolution (H (timeOf J).toNNReal) S (timeOf J) ⟨E, η⟩ gJ)
    (hcr : CrudeBoundsCore Cpr q₀ J (J ^ (3 * ν₀ / 4)) (H (timeOf J).toNNReal)
      (shiftedResolvent (H (timeOf J).toNNReal) S (timeOf J) ⟨E, η⟩ gJ))
    (htr : ∀ x, ‖g x - gJ x‖ ≤ J ^ (-7 : ℝ))
    (hrms : ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (ellOf J) Q → rmsDeviation Q g (mscBoundary E) ≤ a) (ha : a ≤ ε / 2)
    (hE : |E| ≤ A) (hA : A < 2) (hK : K = (2 * √((4 - A ^ 2) / 64))⁻¹) (hη : 0 < η) (hηJ : η ≤ J ^ (-10 : ℝ))
    (hCd : 0 ≤ Cd) (hμ : 0 ≤ μ) (hCdμ : Cd * μ ≤ ε / 2) (hDisp : Disp ε) (hCpr : 0 < Cpr) (hq : 0 < q)
    (hqq : q ≤ q') :
    ∀ s : ℝ, timeOf J ≤ s → s ≤ 1 →
      (∃ g' : Λ → ℂ, IsUpperSolution (H s.toNNReal) S s ⟨E, η⟩ g') ∧
      ∀ g' : Λ → ℂ, IsUpperSolution (H s.toNNReal) S s ⟨E, η⟩ g' →
        let z : ℂ := ⟨E, η⟩
        let G := shiftedResolvent (H s.toNNReal) S s z g'
        let h := heightLength (1 - s) η
        distFromWalk S (cellAverage 𝒢) s z (conj z) (scStieltjes z) (scStieltjes (conj z)) g' (fun x => conj (g' x))
            (twoRes G Gᴴ) ≤ ENNReal.ofReal ε ∧
        distSame (1 - s) η (twoRes G G) (walkKernel S s (scStieltjes z) (scStieltjes z)) ≤ ε ∧
        (∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (2 * J + 2) Q → rmsDeviation Q g' (scStieltjes z) ≤ ε) ∧
        (∀ x : Λ, Matrix.PosSemidef (matImPart (block G x x) - ((J⁻¹ : ℝ) : ℂ) • 1) ∧
          Matrix.PosSemidef ((J : ℂ) • 1 - matImPart (block G x x))) ∧
        (J ^ (40 : ℝ) ≤ h → (∀ k : Fin 3,
          displacementError (1 - s) η k (twoRes G Gᴴ) (walkKernel S s (scStieltjes z) (scStieltjes (conj z))) ≤ ε) ∧
        ∀ x y : Λ, matOpNorm (block G x y) ≤ J ^ (25 : ℝ) * profile Cpr q h x.1 y.1) := by
  intro s hs hs1
  have hJ2 := hL.two_le
  have hJ1 : 1 ≤ J := le_trans one_le_two hJ2
  have hJ0 : 0 < J := by linarith
  have htime : 0 ≤ timeOf J := sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  have hu : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal _ (htime.trans hs)
  have husJ : timeOf J ≤ ((s.toNNReal : ℝ≥0) : ℝ) := by rwa [hu]
  have hu1 : s.toNNReal ≤ 1 := Real.toNNReal_le_one.2 hs1
  refine ⟨?_, fun g' hg' => ?_⟩
  · have h := hF.1 s.toNNReal husJ hu1
    rwa [hu] at h
  have key := hF.2 s.toNNReal husJ hu1 gJ g' hgJ (by rwa [hu])
  dsimp only at key ⊢
  rw [hu] at key
  obtain ⟨hblock, hdist, hsame, hdisp, hprof⟩ := key
  have hτ : 0 < 1 - s + η := by linarith
  have hh : 0 < heightLength (1 - s) η := Real.rpow_pos_of_pos hτ _
  have hflow := hL.flow
  refine ⟨hdist.trans (ENNReal.ofReal_le_ofReal (by linarith)), ?_, fun Q hQ hbox => ?_, fun x => ?_,
    fun h40 => ⟨hdisp h40 ε hDisp, fun x y => ?_⟩⟩
  · have h0 : 0 ≤ heightLength (1 - timeOf J) η / heightLength (1 - s) η :=
      div_nonneg (Real.rpow_nonneg (by linarith) _) hh.le
    have h1 : heightLength (1 - timeOf J) η / heightLength (1 - s) η ≤ 1 :=
      (div_le_one hh).2 (Real.rpow_le_rpow_of_nonpos hτ (by linarith) (by norm_num))
    have h2 : Cd * (heightLength (1 - timeOf J) η / heightLength (1 - s) η) ^ 2 * μ ≤ Cd * μ :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCd (pow_le_one₀ h0 h1)) hμ
    linarith
  · have hell : (ellOf J : ℝ) ≤ 2 * J + 2 := by
      have h1 : (ellOf J : ℝ) < J ^ (0.6 : ℝ) + 1 := by
        rw [ellOf, Numbers.cellExp]
        exact Nat.ceil_lt_add_one (Real.rpow_nonneg hJ0.le _)
      have h2 : J ^ (0.6 : ℝ) ≤ J := by
        simpa using Real.rpow_le_rpow_of_exponent_le hJ1 (show (0.6 : ℝ) ≤ 1 by norm_num)
      linarith
    have hbox' : IsBoxWithSidesAtLeast (ellOf J) Q := by
      obtain ⟨lo, hi, hle, he, hside⟩ := hbox
      exact ⟨lo, hi, hle, he, fun i => hell.trans (hside i)⟩
    have hη1 : η ≤ 1 := hηJ.trans (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
    have hmove : ∀ x, ‖g' x - gJ x‖ ≤ J ^ (-(1 / 4 : ℝ)) := fun x =>
      (trace_sub_le hM hg'.2.1.2 hgJ.2.1.2 x).trans (hblock x x)
    have h := rms_le (gs := g') hE hA hη hη1 (hrms Q hQ hbox') htr hmove (Real.rpow_nonneg hJ0.le _)
      (Real.rpow_nonneg hJ0.le _)
    have hK0 : 0 ≤ (2 * √((4 - A ^ 2) / 64))⁻¹ :=
      inv_nonneg.2 (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
    have h1 := mul_le_mul_of_nonneg_left hηJ hK0
    have h2 := hL.trace
    rw [hK] at h2
    linarith
  · have hR : 1 ≤ J ^ (3 * ν₀ / 4) := Real.one_le_rpow hJ1 (by linarith)
    have he1 : J ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
    have hinv : J⁻¹ ≤ J ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    refine im_bounds (hcr.2.1 x).1 (hcr.2.1 x).2 (hblock x x) (Real.rpow_pos_of_pos hJ0 _) ?_ ?_
    · rw [← Real.rpow_neg hJ0.le]
      linarith [hL.small]
    · linarith [hL.upper]
  · refine (hprof h40 x y).trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hJ0.le _))
    exact QD.Lib.ProfileAnti.profile_anti hCpr hh hq hqq _ _

end QD.M9Earlier
