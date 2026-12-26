module

public import QD.Proofs.M12Mass.Det
public import QD.Defs.M11.Inputs
public import QD.Defs.M2.Ito
public import QD.Defs.Setting.Inputs
public import QD.Lib.ProfileBounds
public import QD.Lib.CrudeMono
public import QD.Lib.PositiveUnique
public import QD.Lib.UpperUniqueHermitian

/-!
# Lemma 17.5: the estimate at one Brownian sample

On the event of the regular estimates, the parameter change gives the upper solutions at
`E + iJ^{-10}` and at `E + iη_J`, the flow to time one, the cut and the boundary comparison give the boundary block.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate

namespace QD.M12Mass

variable {M : ℕ}

/-- The crude bounds with a constant below `T` give the strict block bounds of the parameter change. -/
lemma small_of_crude {Λ : Finset Site} {Cpr q J R T : ℝ} {H G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : CrudeBoundsCore Cpr q J R H G) (hCpr : 1 ≤ Cpr) (hq : 0 ≤ q) (hJ : 0 ≤ J) (hR : 0 < R) (hT : R < T) :
    (∀ x y, matOpNorm (block G x y) < T) ∧ ∀ x, matOpNorm (matImPart (block G x x))⁻¹ < T := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · refine ((h.2.2 x y).trans ?_).trans_lt hT
    exact mul_le_of_le_one_right hR.le (QD.Lib.ProfileBounds.profile_le_one (zero_le_one.trans hCpr) hq hJ _ _)
  · have k := QD.Lib.CrudeMono.norm_inv_le_of_posSemidef_sub (inv_pos.2 hR) (h.2.1 x).1
    rw [inv_inv] at k
    rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm]
    exact k.trans_lt hT

/-- **The estimate at one Brownian sample**: the mass at the centre of the auxiliary cube against the average of the normalized
boundary traces. -/
lemma sample_estimate (hM : 0 < M) {n : ℕ} {a : Site} [Nonempty (cube a n)] {c : Cond} {cstar : ℝ} (hc0 : 0 < cstar)
    (hdeg : (∀ x j, cstar ≤ c x j) ∧ ∀ x, c.degree x ≤ 1 / 2)
    {E J Cpr ν₀ Cemp q₀ γ₃ CG aerr eerr v0 Cm : ℝ} (hJ : 2 ≤ J) (hCpr : 1 ≤ Cpr) (hν0 : 0 < ν₀) (hν : ν₀ ≤ 0.001)
    (hq₀ : 0 ≤ q₀) (hℓ : ellOf J + 1 ≤ n) (hin : ∀ y : Site, supDist y 0 ≤ 2 * ellOf J → y ∈ cube a n)
    (hv0 : 0 < v0) (hv : v0 ≤ vStarReal E) (haerr : aerr ≤ (M : ℝ) ^ (-(0.45 : ℝ)))
    (h7 : J ^ (-7 : ℝ) ≤ (M : ℝ) ^ (-(0.45 : ℝ))) (hρ : 2 * (M : ℝ) ^ (-(0.45 : ℝ)) / v0 ≤ massClipRadius M)
    {𝒢 : Finpartition (cube a n)} {H G1 : Matrix (cube a n × Fin M) (cube a n × Fin M) ℂ}
    (hG : QD.Good (walkMatrix c (cube a n)) Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 [(E : ℂ) + ((J ^ (-12 : ℝ) : ℝ) : ℂ) * Complex.I]
      aerr eerr H)
    (hend : ∀ (g : cube a n → ℂ) (gZ : ℂ → cube a n → ℂ),
      IsPositiveBranch H (walkMatrix c (cube a n)) (timeOf J) E g →
      RegularClauses (walkMatrix c (cube a n)) Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 aerr eerr H g →
      (∀ z ∈ [(E : ℂ) + ((J ^ (-12 : ℝ) : ℝ) : ℂ) * Complex.I],
        IsUpperSolution H (walkMatrix c (cube a n)) (timeOf J) z (gZ z)) →
      GoodClauses (walkMatrix c (cube a n)) Cpr ν₀ Cemp q₀ CG J E 𝒢
        [(E : ℂ) + ((J ^ (-12 : ℝ) : ℝ) : ℂ) * Complex.I] H g gZ →
      normInfInf (traceSolve (walkMatrix c (cube a n)) (timeOf J)
        (shiftedResolvent H (walkMatrix c (cube a n)) (timeOf J) (E : ℂ) g)) < J ^ (0.001 : ℝ))
    (hpar : ∀ (g : cube a n → ℂ), IsPositiveBranch H (walkMatrix c (cube a n)) (timeOf J) E g →
      (∀ x y, matOpNorm (block (shiftedResolvent H (walkMatrix c (cube a n)) (timeOf J) (E : ℂ) g) x y) < J ^ (0.001 : ℝ)) →
      (∀ x, matOpNorm (matImPart (block (shiftedResolvent H (walkMatrix c (cube a n)) (timeOf J) (E : ℂ) g) x x))⁻¹ <
        J ^ (0.001 : ℝ)) →
      normInfInf (traceSolve (walkMatrix c (cube a n)) (timeOf J)
        (shiftedResolvent H (walkMatrix c (cube a n)) (timeOf J) (E : ℂ) g)) < J ^ (0.001 : ℝ) →
      ∀ Z : List ℂ, (∀ z ∈ Z, 0 < z.im ∧ z.im ≤ 2 * J ^ (-10 : ℝ) ∧ ‖z - E‖ ≤ 2 * J ^ (-10 : ℝ)) →
      ∃ gZ : ℂ → cube a n → ℂ, (∀ z ∈ Z, IsUpperSolution H (walkMatrix c (cube a n)) (timeOf J) z (gZ z)) ∧
        ∀ z ∈ Z, ∀ x, ‖gZ z x - g x‖ ≤ J ^ (-7 : ℝ))
    {sol : UpperSolMap M} (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol)
    (hflow : ∀ g1 : cube a n → ℂ, IsUpperSolution H (walkMatrix c (cube a n)) (timeOf J)
        ((E : ℂ) + ((J ^ (-12 : ℝ) : ℝ) : ℂ) * Complex.I) g1 → ∀ x o,
      ‖shiftedResolvent H (walkMatrix c (cube a n)) (timeOf J) ((E : ℂ) + ((J ^ (-12 : ℝ) : ℝ) : ℂ) * Complex.I) g1
        (x, o) (x, o) - G1 (x, o) (x, o)‖ ≤ J ^ (-(1 / 4 : ℝ)))
    (Gl B : cube a n → Matrix (Fin M) (Fin M) ℂ)
    (hcut : ∀ y ∈ centre (cube a n) (ellOf J), ∀ o, ‖Gl y o o - G1 (y, o) (y, o)‖ ≤ J ^ (-(1 / 4 : ℝ)))
    (hbd : ∀ y ∈ centre (cube a n) (ellOf J), matOpNorm (B y - Gl y) ≤ Cm * J ^ (-(1 / 4 : ℝ))) :
    |clipTo (1 - massClipRadius M) (1 + massClipRadius M)
        (siteValue (transposeSum (slidingTransform (slidingAverage (cube a n) (ellOf J))
          (massRatio (sol c (cube a n) H) (vStarReal E)))) 0).re -
      meanIm (centre (cube a n) (ellOf J)) B (vStarReal E)| ≤ (4 + Cm) / v0 * J ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨hcf', hcdeg⟩ := hdeg
  have hcf : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hcf' x j)
  obtain ⟨hH, -, g, hbr, hReg, gZ, hupZ, hgc⟩ := hG
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  set S := walkMatrix c (cube a n) with hS
  set z12 : ℂ := (E : ℂ) + ((J ^ (-12 : ℝ) : ℝ) : ℂ) * Complex.I with hz12
  set z10 : ℂ := auxParam E J with hz10
  have hτ1 : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hτ0 : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hs0 : 0 ≤ timeOf J := sub_nonneg.2 hτ1
  have hs1 : timeOf J < 1 := sub_lt_self 1 hτ0
  have hR0 : 0 < J ^ (ν₀ / 2) := Real.rpow_pos_of_pos hJ0 _
  have hRlt : J ^ (ν₀ / 2) < J ^ (0.001 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
  obtain ⟨hblock, hinv⟩ := small_of_crude hReg.1.1 hCpr hq₀ hJ0.le hR0 hRlt
  have htrace := hend g gZ hbr hReg hupZ hgc
  have hz : ∀ t : ℝ, 0 < t → t ≤ J ^ (-10 : ℝ) → 0 < ((E : ℂ) + (t : ℂ) * Complex.I).im ∧
      ((E : ℂ) + (t : ℂ) * Complex.I).im ≤ 2 * J ^ (-10 : ℝ) ∧
      ‖(E : ℂ) + (t : ℂ) * Complex.I - E‖ ≤ 2 * J ^ (-10 : ℝ) := by
    intro t ht htJ
    have him : ((E : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    have h2 : t ≤ 2 * J ^ (-10 : ℝ) := by linarith
    refine ⟨him.symm ▸ ht, him.symm ▸ h2, ?_⟩
    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact h2
  have hZ : ∀ z ∈ [z10, z12], 0 < z.im ∧ z.im ≤ 2 * J ^ (-10 : ℝ) ∧ ‖z - E‖ ≤ 2 * J ^ (-10 : ℝ) := by
    intro z hz'
    rcases List.mem_pair.1 hz' with rfl | rfl
    · exact hz _ (Real.rpow_pos_of_pos hJ0 _) le_rfl
    · exact hz _ (Real.rpow_pos_of_pos hJ0 _) (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
  obtain ⟨gZ', hup', hclose⟩ := hpar g hbr hblock hinv htrace [z10, z12] hZ
  have h10mem : z10 ∈ [z10, z12] := List.mem_cons_self
  have h12mem : z12 ∈ [z10, z12] := List.mem_cons_of_mem _ List.mem_cons_self
  have hsol10 : sol c (cube a n) H = gZ' z10 :=
    QD.Lib.UpperUniqueHermitian.upperSolution_unique hM hH hcf hcdeg hs0 hs1.le
      (hsol c (cube a n) H ⟨_, hup' _ h10mem⟩) (hup' _ h10mem)
  have hup12 := hup' _ h12mem
  have hhalf : (mscBoundary E).im = vStarReal E := rfl
  have hvpos : 0 < vStarReal E := hv0.trans_le hv
  have h0 : (0 : Site) ∈ cube a n := hin 0 (by
    rw [QD.Lib.Walk.supDist_self]
    exact Nat.zero_le _)
  have hrms : rmsDeviation (QD.Lib.SlidingAverage.nbhd (cube a n) (ellOf J) 0) g (mscBoundary E) ≤ aerr :=
    (hReg.2.1 _ (Finset.filter_subset _ _) (QD.Lib.SlidingAverage.nbhd_sides hℓ h0)).1
  have h7v : (aerr + J ^ (-7 : ℝ)) / vStarReal E ≤ massClipRadius M := by
    refine le_trans ?_ hρ
    have h45 : (0 : ℝ) ≤ (M : ℝ) ^ (-(0.45 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    refine (div_le_div_of_nonneg_right (by linarith : aerr + J ^ (-7 : ℝ) ≤ 2 * (M : ℝ) ^ (-(0.45 : ℝ))) hvpos.le).trans ?_
    exact div_le_div_of_nonneg_left (by linarith) hv0 hv
  have key := det_estimate (M := M) (ℓ := ellOf J) hM hin g (sol c (cube a n) H) (gZ' z12) (mscBoundary E)
    (err := aerr) (δ := J ^ (-7 : ℝ)) (β := J ^ (-(1 / 4 : ℝ))) (β' := Cm * J ^ (-(1 / 4 : ℝ)))
    (ρ := massClipRadius M) hvpos hhalf hrms (fun y => hsol10 ▸ hclose _ h10mem y) (fun y => hclose _ h12mem y)
    (shiftedResolvent H S (timeOf J) z12 (gZ' z12)) G1 (fun y => hup12.2.1.2 y) (fun y o => hflow _ hup12 y o) Gl B
    hcut hbd h7v
  refine key.trans ?_
  have h14 : (0 : ℝ) < J ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hJ0 _
  have h74 : J ^ (-7 : ℝ) ≤ J ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hnum : (0 : ℝ) ≤ 2 * J ^ (-7 : ℝ) + (2 * J ^ (-(1 / 4 : ℝ)) + Cm * J ^ (-(1 / 4 : ℝ))) := by
    have h70 : (0 : ℝ) ≤ J ^ (-7 : ℝ) := Real.rpow_nonneg hJ0.le _
    obtain ⟨y, hy⟩ : (centre (cube a n) (ellOf J)).Nonempty := ⟨⟨0, h0⟩, mem_centre.2 (by
      change supDist (0 : Site) 0 ≤ ellOf J
      rw [QD.Lib.Walk.supDist_self]
      exact Nat.zero_le _)⟩
    have : 0 ≤ Cm * J ^ (-(1 / 4 : ℝ)) := by
      have k := hbd y hy
      rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm] at k
      exact (norm_nonneg (B y - Gl y)).trans k
    linarith
  refine (div_le_div_of_nonneg_left hnum hv0 hv).trans ?_
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hv0.le
  linarith

end QD.M12Mass
