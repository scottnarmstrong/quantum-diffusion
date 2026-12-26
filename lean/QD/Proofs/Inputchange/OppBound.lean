module

public import QD.Proofs.Inputchange.CircSum
public import QD.Proofs.Inputchange.PairNumbers
public import QD.Proofs.Inputchange.Pairs
public import QD.Lib.FContinuationShared

/-!
# Proposition 12.3: the distance of opposite pairs

"`dist_τ` for opposite signs changes by at most `C J^{a}‖V‖`": the three terms of `distOpp` are
`‖diag(v' - v)𝒬‖ ≤ J^{42}‖V‖` (`Moved.diag_traceGap_le`), `(τ + |Δ|)‖X' - X‖ ≤ 16J^{53}‖V‖` (`Moved.twoRes_adj_sub_le`), and
the relative norm of `C' - C = (C°' - C°) + ([C - C°]' - [C - C°])`: the first by the telescoping (`chain`, `circ_sum`, zero
sums of every intermediate `C°` by Lemma 5.8), the second by Lemma 5.8 (`‖𝒬[v]‖_∞ ≤ ‖[v]‖_∞ ≤ J^{42}‖V‖`).
`opp_bound` covers an upper pair (`η > 0`) and the real pair (`η = 0`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma conj_msc {E η : ℝ} {m : ℂ} (hm : m = if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) :
    conj m = if 0 < η then scStieltjes ⟨E, -η⟩ else conj (mscBoundary E) := by
  split_ifs with h
  · simp only [hm, h, ite_true, ← QD.Lib.Semicircle.scStieltjes_conj, conj_mk]
  · simp only [hm, h, ite_false]

lemma tauOf_rpow {J : ℝ} (hJ : 0 < J) : J ≤ tauOf J ^ (-(1 / 2 : ℝ)) := by
  rw [tauOf_eq hJ, show (J ^ 2)⁻¹ = J ^ (-2 : ℝ) by rw [Real.rpow_neg hJ.le, Real.rpow_two], ← Real.rpow_mul hJ.le]
  norm_num

/-- **The change of `distOpp`.** -/
theorem opp_bound (hB : QD.M2Boxes.Stmt) (hA : QD.M2AnchorFactsClaim.Stmt) (hSums : QD.M1Sums.Stmt) {cstar : ℝ}
    (hc0 : 0 < cstar) (hc : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ 𝒢 : Finpartition Λ,
      ∀ {M : ℕ}, 0 < M → ∀ {J : ℝ}, 8000 ≤ J → (Fintype.card Λ : ℝ) ≤ Real.exp (3 * J) → J ≤ n →
      Real.exp (2 * ((J ^ 9)⁻¹ / 2) * M3.gridDiameter 𝒢) ≤ 2 → Real.exp ((J ^ 9)⁻¹ / 2) ≤ 2 →
      ∀ {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}, V.IsHermitian → IsRangeOne V → 27 * ‖V‖ * J ^ 100 ≤ 1 →
      ∀ {E₁ E₂ η : ℝ}, E₁ ∈ Set.Icc a b → E₂ ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
      ∀ {m₁ m₂ : ℂ}, m₁ = (if 0 < η then scStieltjes ⟨E₁, η⟩ else mscBoundary E₁) →
        m₂ = (if 0 < η then scStieltjes ⟨E₂, η⟩ else mscBoundary E₂) →
      ∀ {g₁ g₂ g₁' g₂' : Λ → ℂ}, Strict H (walkMatrix c Λ) J ⟨E₁, η⟩ g₁ → Strict H (walkMatrix c Λ) J ⟨E₂, η⟩ g₂ →
        Moved H V (walkMatrix c Λ) J ⟨E₁, η⟩ g₁ g₁' → Moved H V (walkMatrix c Λ) J ⟨E₂, η⟩ g₂ g₂' →
        distOpp (walkMatrix c Λ) (cellAverage 𝒢) (tauOf J) (specGap ⟨E₁, η⟩ ⟨E₂, -η⟩) (vStarPair m₁ (conj m₂))
            (traceGap g₁' fun x => conj (g₂' x))
            (twoRes (shiftedResolvent (H + V) (walkMatrix c Λ) (timeOf J) ⟨E₁, η⟩ g₁')
              (shiftedResolvent (H + V) (walkMatrix c Λ) (timeOf J) ⟨E₂, η⟩ g₂')ᴴ)
            (traceGap g₁ fun x => conj (g₂ x))
            (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) ⟨E₁, η⟩ g₁)
              (shiftedResolvent H (walkMatrix c Λ) (timeOf J) ⟨E₂, η⟩ g₂)ᴴ) ≤
          ENNReal.ofReal (C₂ * J ^ 227 * ‖V‖) := by
  obtain ⟨Cb, hCb, hcirc⟩ := circ_sum hB hA hc0 hc
  obtain ⟨C₁, hC₁, hsf⟩ := sums_facts hSums hc0 hc ha hab hb
  have hP1 : 1 ≤ pairConst a b := (pair_numbers ha hab hb ⟨hab, le_rfl⟩ ⟨hab, le_rfl⟩ le_rfl zero_le_one rfl rfl
    one_pos).2.2.2.2
  set Cc := pairConst a b with hCcdef
  refine ⟨1 + 16 + C₁ + Cb * 10 ^ 7 * 16 * 17 ^ 4 * Cc ^ 5, by positivity, fun n Λ hΛ c hcs hdeg 𝒢 M hM J hJ hcard hnJ
    hgrid hκ2 H V hVh hVr hV E₁ E₂ η hE₁ hE₂ hη hη1 m₁ m₂ hm₁ hm₂ g₁ g₂ g₁' g₂' st₁ st₂ mv₁ mv₂ => ?_⟩
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  set S := walkMatrix c Λ with hSdef
  have hS : WalkFacts S := walkFacts_walkMatrix (fun x j => hc0.le.trans (hcs x j)) hdeg
  have hτ0 := tauOf_pos hJ0
  have hτ1 : tauOf J ≤ 1 := by
    rw [tauOf_eq hJ0]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hJ1)
  obtain ⟨hcC, hα, hvs, hΔ3, -⟩ := pair_numbers ha hab hb hE₁ hE₂ hη hη1 hm₁ hm₂ hτ0
  have hs0 : 0 ≤ timeOf J := by have := one_sub_timeOf J; linarith
  have hs1 : timeOf J < 1 := by have := one_sub_timeOf J; linarith
  obtain ⟨hz, hdiff⟩ := hsf n Λ hΛ hn1 c hcs hdeg 𝒢 (M := M) hs0 hs1 hE₁ hE₂ hη hη1 hm₁ (conj_msc hm₂)
  rw [one_sub_timeOf] at hz hdiff
  -- the chains
  have hne : Nonempty Λ := by
    have h := QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ
    exact Fintype.card_pos_iff.1 (by rw [h]; exact pow_pos hn1 3)
  have hN := bondList_length_ne_zero (Λ := Λ)
  obtain ⟨gs₁, h0₁, hN₁, hgs₁⟩ := chain hM hS (by linarith) hcard hVh hVr hV st₁ mv₁ hN
  obtain ⟨gs₂, h0₂, hN₂, hgs₂⟩ := chain hM hS (by linarith) hcard hVh hVr hV st₂ mv₂ hN
  set Δ := specGap (⟨E₁, η⟩ : ℂ) ⟨E₂, -η⟩ with hΔdef
  set vs := vStarPair m₁ (conj m₂) with hvsdef
  have hzk : ∀ k ≤ (bondList Λ).length, HasZeroSums
      (circAt S (cellAverage 𝒢) (tauOf J) Δ vs J H V ⟨E₁, η⟩ ⟨E₂, η⟩ gs₁ gs₂ k) := fun k hk => by
    rw [circAt_eq]
    exact hz (hgs₁ k hk).1.herm (hgs₁ k hk).1.sol (hgs₂ k hk).1.sol
      (by rw [← one_sub_timeOf]; exact (hgs₂ k hk).1.jac.1)
  have hC := hcirc n Λ hΛ c hcs hdeg hM hJ hcard hnJ hVr hV hgs₁ hgs₂ 𝒢 hgrid hκ2 hτ0 hτ1 (tauOf_rpow hJ0) hP1 hcC hα
    hvs hzk (a := ‖Δ‖) (norm_nonneg _)
  rw [circAt_eq, circAt_eq, hN₁, hN₂, h0₁, h0₂, partSum_length hVr, partSum_zero, add_zero] at hC
  have hd := hdiff st₁.old.herm mv₁.old.herm st₁.old.sol st₂.old.sol
    (by rw [← one_sub_timeOf]; exact st₂.old.jac.1) mv₁.old.sol mv₂.old.sol
    (by rw [← one_sub_timeOf]; exact mv₂.old.jac.1)
  have hw : ‖cellAverage 𝒢 *ᵥ ((traceGap g₁' fun y => conj (g₂' y)) - traceGap g₁ fun y => conj (g₂ y))‖ ≤
      J ^ 42 * ‖V‖ := by
    have h := norm_traceGap_sub_le mv₁.near mv₂.near
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
    exact QD.Lib.FContinuationShared.norm_cellAverage_mulVec_apply_le 𝒢 (fun y => (norm_le_pi_norm _ y).trans h) x
  have hX := Moved.twoRes_adj_sub_le hM hS hJ1 st₁.old mv₁ mv₂
  have hD := Moved.diag_traceGap_le mv₁ mv₂ 𝒢
  rw [distOpp]
  set X' := twoRes (shiftedResolvent (H + V) S (timeOf J) ⟨E₁, η⟩ g₁')
    (shiftedResolvent (H + V) S (timeOf J) ⟨E₂, η⟩ g₂')ᴴ with hX'
  set X := twoRes (shiftedResolvent H S (timeOf J) ⟨E₁, η⟩ g₁) (shiftedResolvent H S (timeOf J) ⟨E₂, η⟩ g₂)ᴴ with hXdef
  set T' := transformT (cellAverage 𝒢) (tauOf J) Δ vs (traceGap g₁' fun y => conj (g₂' y)) with hT'
  set T := transformT (cellAverage 𝒢) (tauOf J) Δ vs (traceGap g₁ fun y => conj (g₂ y)) with hT
  have split : centredC S (tauOf J) X' T' - centredC S (tauOf J) X T =
      (centredCirc S (tauOf J) Δ vs X' T' - centredCirc S (tauOf J) Δ vs X T) +
        ((centredC S (tauOf J) X' T' - centredCirc S (tauOf J) Δ vs X' T') -
          (centredC S (tauOf J) X T - centredCirc S (tauOf J) Δ vs X T)) := by abel
  rw [split]
  refine (add_le_add le_rfl ((QD.Lib.RelNorm.relNorm_add_le _ _ _).trans (add_le_add hC hd))).trans ?_
  set P := Cb * (10 ^ 7 * J ^ 152) * (4 * Cc * (17 * Cc * J ^ 6) ^ 4 * (4 * J ^ 51 * ‖V‖)) with hPdef
  set Q := C₁ * ‖cellAverage 𝒢 *ᵥ ((traceGap g₁' fun y => conj (g₂' y)) - traceGap g₁ fun y => conj (g₂ y))‖
  have hA0 : 0 ≤ matOpNorm (Matrix.diagonal (fun x => (traceGap g₁' fun y => conj (g₂' y)) x -
      (traceGap g₁ fun y => conj (g₂ y)) x) * cellAverage 𝒢) := norm_nonneg _
  have hB0 : 0 ≤ (tauOf J + ‖Δ‖) * matOpNorm (X' - X) := mul_nonneg (by positivity) (norm_nonneg _)
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  rw [← ENNReal.ofReal_add hP0 hQ0, ← ENNReal.ofReal_add hA0 hB0, ← ENNReal.ofReal_add (add_nonneg hA0 hB0)
    (add_nonneg hP0 hQ0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hV0 : 0 ≤ ‖V‖ := norm_nonneg V
  have j42 : J ^ 42 * ‖V‖ ≤ J ^ 227 * ‖V‖ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hJ1 (by norm_num)) hV0
  have j53 : J ^ 53 * ‖V‖ ≤ J ^ 227 * ‖V‖ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hJ1 (by norm_num)) hV0
  have hB : (tauOf J + ‖Δ‖) * matOpNorm (X' - X) ≤ 16 * (J ^ 53 * ‖V‖) := by
    have h1 : tauOf J + ‖Δ‖ ≤ 4 := by linarith
    have h2 : matOpNorm (X' - X) ≤ 4 * J ^ 53 * ‖V‖ := hX
    calc (tauOf J + ‖Δ‖) * matOpNorm (X' - X) ≤ 4 * (4 * J ^ 53 * ‖V‖) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
      _ = 16 * (J ^ 53 * ‖V‖) := by ring
  have hQ : Q ≤ C₁ * (J ^ 42 * ‖V‖) := mul_le_mul_of_nonneg_left hw hC₁.le
  have hPe : P = Cb * 10 ^ 7 * 16 * 17 ^ 4 * Cc ^ 5 * (J ^ 227 * ‖V‖) := by rw [hPdef]; ring
  have hQ' : C₁ * (J ^ 42 * ‖V‖) ≤ C₁ * (J ^ 227 * ‖V‖) := mul_le_mul_of_nonneg_left j42 hC₁.le
  have e : (1 + 16 + C₁ + Cb * 10 ^ 7 * 16 * 17 ^ 4 * Cc ^ 5) * J ^ 227 * ‖V‖ =
      J ^ 227 * ‖V‖ + 16 * (J ^ 227 * ‖V‖) + C₁ * (J ^ 227 * ‖V‖) +
        Cb * 10 ^ 7 * 16 * 17 ^ 4 * Cc ^ 5 * (J ^ 227 * ‖V‖) := by ring
  rw [e]
  linarith

end QD.Inputchange
