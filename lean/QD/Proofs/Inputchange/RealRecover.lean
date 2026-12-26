module

public import QD.Proofs.Inputchange.RealOld
public import QD.Statements.M1.M1Recover
public import QD.Lib.BranchRegularity.Margin

/-!
# Proposition 12.3: Lemma 5.13 at the initial point (proof of Proposition 12.3)

At an old real solution with relative error `ε` and `‖T - 1‖ ≤ t`, `ε + t ≤ c₀`, Lemma 5.13 gives
`τ‖X⁺ - K⁺‖ ≤ C(ε + t)`, `K⁺ = (1 - sS)⁻¹` at `|m| = 1`, hence (`transfer_le_of_kernel`)
`‖τX⁺(1 - S)‖, ‖τ(1 - S)X⁺‖ ≤ 2τ + 2C(ε + t)` (`old_transfer`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma walkKernel_one (S : Matrix Λ Λ ℝ) (s : ℝ) : walkKernel S s 1 1 = (1 - (s : ℂ) • cplx S)⁻¹ := by
  simp [walkKernel, walkLambda]

/-- **The transfer factors at an old real solution** (Lemma 5.13). -/
theorem old_transfer (hR : QD.M1Recover.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc : cstar ≤ 1 / 12) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → 1 ≤ n →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ 𝒢 : Finpartition Λ,
      ∀ {M : ℕ} {J E : ℝ}, 1 < J → -2 < E → E < 2 → ∀ {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ},
      Old H (walkMatrix c Λ) J (E : ℂ) g →
      IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ * (1 - cplx (walkMatrix c Λ)))) →
      ∀ {ε t : ℝ}, 0 ≤ ε → 0 ≤ t →
      relError (walkMatrix c Λ) (tauOf J) (realT (cellAverage 𝒢) (timeOf J) E g)
          (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ) ≤ ENNReal.ofReal ε →
      ‖realT (cellAverage 𝒢) (timeOf J) E g - 1‖ ≤ t → ε + t ≤ c₀ →
      ‖((tauOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
          (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ * (1 - cplx (walkMatrix c Λ)))‖ ≤
        2 * tauOf J + 2 * (C * (ε + t)) ∧
      ‖((tauOf J : ℝ) : ℂ) • ((1 - cplx (walkMatrix c Λ)) *
          twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ)‖ ≤
        2 * tauOf J + 2 * (C * (ε + t)) := by
  obtain ⟨c₀, C, hc₀, hC, h⟩ := hR cstar hc0 hc
  refine ⟨c₀, C, hc₀, hC, fun n Λ hΛ hn c hcs hdeg 𝒢 M J E hJ hE1 hE2 H g o hU ε t hε ht hrel hT hsm => ?_⟩
  have hJ0 : 0 < J := by linarith
  set S := walkMatrix c Λ with hSdef
  have hS : WalkFacts S := walkFacts_walkMatrix (fun x j => hc0.le.trans (hcs x j)) hdeg
  set G := shiftedResolvent H S (timeOf J) (E : ℂ) g with hG
  obtain ⟨Xr, hXr, hXe⟩ := exists_realX G
  have hτ := tauOf_pos hJ0
  have hs1 : timeOf J < 1 := by have := one_sub_timeOf J; linarith
  have hs0 : 0 ≤ timeOf J := by
    rw [← one_sub_timeOf] at hτ
    have : tauOf J ≤ 1 := tauOf_le_one hJ.le
    rw [← one_sub_timeOf] at this
    linarith
  have hv : ∀ x, 0 < (g x).im := fun x => o.im_pos hJ0 x
  have hw := real_ward o
  rw [← hXe, ← one_sub_timeOf] at hw
  rw [← hXe, ← one_sub_timeOf] at hU
  rw [QD.Lib.RealTEq.realT_eq, ← hXe] at hrel
  rw [QD.Lib.RealTEq.realT_eq] at hT
  rw [← one_sub_timeOf] at hrel
  have hsm' : relError S (1 - timeOf J) (transformT (cellAverage 𝒢) (1 - timeOf J) 0 ((vStarReal E : ℝ) : ℂ)
      fun x => (((g x).im : ℝ) : ℂ)) (cplx Xr) +
      ENNReal.ofReal (matOpNorm (transformT (cellAverage 𝒢) (1 - timeOf J) 0 ((vStarReal E : ℝ) : ℂ)
        (fun x => (((g x).im : ℝ) : ℂ)) - 1)) ≤ ENNReal.ofReal c₀ := by
    refine (add_le_add hrel (ENNReal.ofReal_le_ofReal hT)).trans ?_
    rw [← ENNReal.ofReal_add hε ht]
    exact ENNReal.ofReal_le_ofReal hsm
  obtain ⟨-, -, h3, -⟩ := h Λ (QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn) c hcs hdeg 𝒢 E hE1 hE2 (timeOf J) hs0 hs1
    (fun x => (g x).im) Xr hv hXr hw hU hsm'
  have hK : walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E)) = (1 - ((timeOf J : ℝ) : ℂ) • cplx S)⁻¹ := by
    rw [QD.Lib.ContinuationInverses.walkKernel_conj_pair
      (QD.Lib.BranchRegularity.norm_mscBoundary (by nlinarith)), walkKernel_one]
  rw [hK] at h3
  have h4 := le_trans le_self_add h3
  have h5 : ENNReal.ofReal C * (relError S (1 - timeOf J) (transformT (cellAverage 𝒢) (1 - timeOf J) 0
      ((vStarReal E : ℝ) : ℂ) fun x => (((g x).im : ℝ) : ℂ)) (cplx Xr) +
      ENNReal.ofReal (matOpNorm (transformT (cellAverage 𝒢) (1 - timeOf J) 0 ((vStarReal E : ℝ) : ℂ)
        (fun x => (((g x).im : ℝ) : ℂ)) - 1))) ≤ ENNReal.ofReal (C * (ε + t)) := by
    rw [ENNReal.ofReal_mul hC.le]
    exact mul_le_mul_right ((add_le_add hrel (ENNReal.ofReal_le_ofReal hT)).trans
      (ENNReal.ofReal_add hε ht).symm.le) _
  have h6 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h4.trans h5)
  have k := transfer_le_of_kernel hS.norm hs0 hs1 h6
  rw [one_sub_timeOf, hXe] at k
  exact k

end QD.Inputchange
