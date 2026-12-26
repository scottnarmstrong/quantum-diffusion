module

public import QD.Proofs.M9Full.Z0
public import QD.Proofs.M9Full.Glue
public import QD.Lib.M9FullCore.Shift
public import QD.Lib.M9FullCore.FullEv

/-!
# Lemma 14.20: the errors of the positive branch at `E`

From the subcubes to the cube at `z₀ = E + iJ^{-10}` (`z0_quant`; the repeated error of each subcube at `z₀` from its
positive branch, the removal of the correction (Lemma 14.17) and the corrected branch (Lemma 14.16)), then back to `E`
(`step_back`, Lemma 14.19): the repeated error at the scale `M^{-0.43}`, the conjugate errors and the displacement errors.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.M9Full

open QD.Lib.M9FullCore

/-- **The errors at `E`.** -/
theorem errors_at_E {M : ℕ} (hM : 1 ≤ M) {a₀ : Fin 3 → ℤ} {n m L : ℕ} [Nonempty (cube a₀ n)] (hk : m ≤ n) {c : Cond}
    (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {J Jm A E γ₁ γ₄ Ck c' CN N' Nb e δs Ccor εa ε' δc : ℝ} (hJ2 : 2 ≤ J) (hEA : |E| ≤ A) (hA : A < 2)
    (hκ : J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64)) ≤ 1 / 2) (hL : 0 < L) (hrL : J ^ (1 + γ₄ / 5) ≤ (L : ℝ))
    (hρ : (L : ℝ) + L + 2 ≤ (((m + 1) / 2 : ℕ) : ℝ))
    (hCk : 0 ≤ Ck) (hc'0 : 0 < c') (hCN : 0 ≤ CN)
    (hn1 : J ^ (90 : ℝ) ≤ n) (hδs : 0 ≤ δs) (he : 0 ≤ e)
    (hsmall : (n : ℝ) ^ (200 : ℕ) * ((J ^ (10 : ℝ) * (n : ℝ) ^ (-Nb) +
        (n : ℝ) ^ 3 * (Ck * Real.exp (-(c' * J ^ (γ₄ / 5))))) +
      (n : ℝ) ^ 3 * (CN * (n : ℝ) ^ (-N') * (2 * J ^ (10 : ℝ) + CN * (n : ℝ) ^ (-N')) +
        2 * ((1 - J ^ (-2 : ℝ)) ^ L / J ^ (-2 : ℝ))) +
      (J ^ (10 : ℝ) * ((n : ℝ) ^ (-Nb) + (n : ℝ) ^ 3 * (CN * (n : ℝ) ^ (-N'))) +
        (n : ℝ) ^ 3 * (Ck * Real.exp (-(c' * J ^ (γ₄ / 5)))))) ≤ e)
    (H : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ) (g g₁ : cube a₀ n → ℂ)
    (Hs V : ∀ x : cube a₀ n, Matrix (inwardSubcube a₀ n x.1 m × Fin M) (inwardSubcube a₀ n x.1 m × Fin M) ℂ)
    (gE g' gt : ∀ x : cube a₀ n, inwardSubcube a₀ n x.1 m → ℂ)
    (hG₁ : matOpNorm (shiftedResolvent H (walkMatrix c (cube a₀ n)) (1 - J ^ (-2 : ℝ))
      ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) g₁) ≤ J ^ (10 : ℝ))
    (hagr : ∀ x : cube a₀ n, matOpNorm (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m))
        (1 - J ^ (-2 : ℝ)) ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x)) ≤ J ^ (10 : ℝ) ∧
      ∀ y : inwardSubcube a₀ n x.1 m, (supDist y.1 x.1 : ℝ) ≤ L →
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
          siteProj M (⟨y.1, inwardSubcube_subset x.1 hk y.2⟩ : cube a₀ n)) ≤ CN * (n : ℝ) ^ (-N'))
    (htl : ∀ x : cube a₀ n, BlockTailsAtMost (J ^ (1 + γ₄ / 5)) ((n : ℝ) ^ (-Nb))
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
    (hX : ∀ x : cube a₀ n, matOpNorm
      (twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x))
        (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x)) -
      twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x))
        (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x))) ≤
      J ^ (-5 : ℝ))
    (hrem : ∀ x : cube a₀ n, tauOf J * matOpNorm
      (twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x))
        (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x)) -
      twoRes (shiftedResolvent (Hs x - V x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gt x))
        (shiftedResolvent (Hs x - V x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gt x))) ≤
      J ^ (-1 / 2 + γ₁))
    (hcor : ∀ x : cube a₀ n, tauOf J * matOpNorm
      (twoRes (shiftedResolvent (Hs x - V x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gt x))
        (shiftedResolvent (Hs x - V x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gt x)) -
      walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (mscBoundary E) (mscBoundary E)) ≤
      Ccor * ((Jm / J) ^ 2 + Jm ^ (-0.1 : ℝ)))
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
    (hX₃ : matOpNorm (twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)ᴴ -
      twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)ᴴ) ≤ J ^ (-5 : ℝ))
    (hX₄ : matOpNorm (twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g) -
      twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)) ≤ J ^ (-5 : ℝ))
    (h4 : tauOf J * matOpNorm (twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)ᴴ -
      walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
        (conj (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩))) ≤ εa)
    (h5 : tauOf J * matOpNorm (twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁) -
      walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
        (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)) ≤ εa)
    (ha5 : tauOf J * (J ^ (-5 : ℝ) + 32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * (tauOf J)⁻¹ ^ 2) ≤ εa / 4)
    (hgd : ∀ k, |displacementError (tauOf J) 0 k
        (twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)
          (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)ᴴ)
        (walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (mscBoundary E) (conj (mscBoundary E))) -
      displacementError (tauOf J) (J ^ (-10 : ℝ)) k
        (twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)
          (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)ᴴ)
        (walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
          (conj (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)))| ≤ δc)
    (hPP : tauOf J * (J ^ (-5 : ℝ) + √27 * ((J ^ (-5 : ℝ) + (J ^ (-1 / 2 + γ₁) + Ccor * ((Jm / J) ^ 2 +
      Jm ^ (-0.1 : ℝ))) / tauOf J + 32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * (tauOf J)⁻¹ ^ 2) + e) +
      32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * (tauOf J)⁻¹ ^ 2) ≤ (M : ℝ) ^ (-Numbers.sameSignExp))
    (hdε : 6 * (2 * δs + e) + δc ≤ ε') :
    let G := shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g
    J ^ (-2 : ℝ) * matOpNorm (twoRes G G - walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (mscBoundary E)
      (mscBoundary E)) ≤ (M : ℝ) ^ (-Numbers.sameSignExp) ∧
    tauOf J * matOpNorm (twoRes G Gᴴ - walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (mscBoundary E)
      (conj (mscBoundary E))) ≤ 5 * εa / 4 ∧
    tauOf J * matOpNorm (twoRes G G - walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (mscBoundary E)
      (mscBoundary E)) ≤ 5 * εa / 4 ∧
    ∀ k, displacementError (tauOf J) 0 k (twoRes G Gᴴ)
      (walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤ ε' := by
  intro G
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hτ1 : tauOf J ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hτs : 1 - timeOf J = tauOf J := by simp [timeOf, tauOf]
  have hs0 : 0 ≤ timeOf J := by linarith
  have hs1 : timeOf J < 1 := by linarith
  have hη0 : 0 < J ^ (-10 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hη1 : J ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have ht : (1 : ℝ) - J ^ (-2 : ℝ) = timeOf J := rfl
  simp only [upper_eq, ht] at hG₁ hagr htl hd hX
  simp only [QD.Lib.Moment.matOpNorm_eq_norm] at hG₁ hagr hX hrem hcor hX₃ hX₄ h4 h5 ⊢
  have hks := fun Λ' : Finset (Fin 3 → ℤ) => kernel_shift_le (QD.Lib.Moment.norm_cplx_walkMatrix_le (Λ := Λ') hc hdeg)
    hs0 hs1 hEA hA hη0 hη1 hκ
  rw [hτs] at hks
  have hpp₂ : ∀ x : cube a₀ n, ‖twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
      ⟨E, J ^ (-10 : ℝ)⟩ (g' x)) (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
      ⟨E, J ^ (-10 : ℝ)⟩ (g' x)) - walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)‖ ≤
      J ^ (-5 : ℝ) + (J ^ (-1 / 2 + γ₁) + Ccor * ((Jm / J) ^ 2 + Jm ^ (-0.1 : ℝ))) / tauOf J +
        32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * (tauOf J)⁻¹ ^ 2 := fun x =>
    chain4 hτ0 (hX x) (hrem x) (hcor x) (hks (inwardSubcube a₀ n x.1 m)).2
  have hG1n : ‖shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁‖ ≤ J ^ (10 : ℝ) := hG₁
  have hagr0 : ∀ x : cube a₀ n, ∀ y : inwardSubcube a₀ n x.1 m, (supDist y.1 x.1 : ℝ) ≤ L →
      ‖siteProj M (⟨y.1, inwardSubcube_subset x.1 hk y.2⟩ : cube a₀ n) *
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁ - extendByZero
          (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ (g' x)))‖ ≤
        CN * (n : ℝ) ^ (-N') ∧
      ‖(shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁ - extendByZero
          (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ (g' x))) *
          siteProj M (⟨y.1, inwardSubcube_subset x.1 hk y.2⟩ : cube a₀ n)‖ ≤ CN * (n : ℝ) ^ (-N') :=
    fun x y hy => parts_of_sum (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ((hagr x).2 y hy)
  obtain ⟨zq1, zq2⟩ := z0_quant hM hk hc hdeg hJ2 hEA hA hκ hL hrL hρ hCk hc'0 hCN hn1
    ((norm_nonneg _).trans (hpp₂ (Classical.arbitrary _))) (show (0 : ℝ) ≤ 2 * δs by positivity) hsmall
    _ _ hG1n (fun x => (hagr x).1) htl hpp₂ hd hwalk hwalk₁ hagr0
  have hppE := chain3 hτ0.le hX₄ zq1 (hks (cube a₀ n)).2
  have hppE' := chain3 hτ0.le hX₄ (le_refl _) (hks (cube a₀ n)).2
  have hconjE := chain3 hτ0.le hX₃ (le_refl _) (hks (cube a₀ n)).1
  rw [mul_add] at ha5
  refine ⟨hppE.trans hPP, ?_, ?_, fun k => ?_⟩
  · refine hconjE.trans ?_
    rw [mul_add, mul_add]
    linarith
  · refine hppE'.trans ?_
    rw [mul_add, mul_add]
    linarith
  · have h := hgd k
    have h2 := zq2 k
    have h3 : √27 * (2 * δs + e) ≤ 6 * (2 * δs + e) :=
      mul_le_mul_of_nonneg_right sqrt27_le (by positivity)
    linarith [(abs_le.1 h).2]

end QD.M9Full
