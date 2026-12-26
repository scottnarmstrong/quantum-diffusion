module

public import QD.Statements.M9.M9ChangeformsClaim
public import QD.Lib.Semicircle
public import QD.Lib.M9FullCore.Old
public import QD.Proofs.M9Full.Ord

/-!
# Lemma 14.20: the change of the forms between `E` and the common parameter, on one cube

proof of Lemma 14.20 ("By (14.34), the comparison of restrictions and the two returns to `E`, each change
of a quadratic form … is at most `CJ^{-0.35}‖f‖²`"). `forms_change`: `M9ChangeformsClaim` on one cube between the positive
branch `g` at `E` and the upper solution `g₁` at `z₀ = E + iJ^{-10}` (with `z₁ = z₂ = z₀`), its factor hypotheses supplied
with the constant `7 + 40/(4 - A²)`: the transform within `1/2` of the identity, the band data from a conjugate error `≤ 1/24`
(`Ord.band_facts`), the repeated factors from `RealFactors.repeated_bounds` and the invertibility in `IsPositiveBranch`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M9Full

open QD.Lib.M9FullCore

/-- `‖T‖ ≤ 3/2` from `‖T - 1‖ ≤ 1/2`. -/
lemma norm_le_of_sub_one {n : Type*} [Fintype n] [DecidableEq n] {T : Matrix n n ℂ} (hT : ‖T - 1‖ ≤ 1 / 2) :
    ‖T‖ ≤ 3 / 2 := by
  have h := norm_le_norm_add_norm_sub' T 1
  rw [norm_sub_rev] at hT
  have h1 := QD.Lib.Approx.norm_one_le (n := n)
  rw [norm_sub_rev] at h
  linarith

/-- The distance of `⟨E, η⟩` from `E`. -/
lemma norm_upper_sub_real {E η : ℝ} (hη : 0 ≤ η) : ‖(⟨E, η⟩ : ℂ) - E‖ = η := by
  have e : (⟨E, η⟩ : ℂ) - E = ((η : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hη]

/-- **`M9ChangeformsClaim` on one cube** between `E` and `z₀ = E + iJ^{-10}`. -/
theorem forms_change (hCF : QD.M9ChangeformsClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {A : ℝ}
    (hA0 : 0 ≤ A) (hA : A < 2) :
    ∃ c₀ C J₀ : ℝ, 0 < c₀ ∧ ∀ J : ℝ, J₀ ≤ J → 2 ≤ J →
    ∀ (Λ : Finset (Fin 3 → ℤ)) (n' : ℕ), IsCubeOfSide Λ n' →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (M : ℕ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (𝒢 : Finpartition Λ), H.IsHermitian →
    ∀ (E : ℝ) (g g₁ : Λ → ℂ) (μ : ℝ), |E| ≤ A →
      let S := walkMatrix c Λ
      let s := timeOf J
      let τ := tauOf J
      let 𝒬 := cellAverage 𝒢
      let z₀ : ℂ := ⟨E, J ^ (-10 : ℝ)⟩
      let G := shiftedResolvent H S s (E : ℂ) g
      let G₁ := shiftedResolvent H S s z₀ g₁
      let T' := pairT 𝒬 s z₀ (conj z₀) (scStieltjes z₀) (conj (scStieltjes z₀)) g₁ (fun x => conj (g₁ x))
      IsPositiveBranch H S s E g → IsUpperSolution H S s z₀ g₁ →
      (∀ x, ‖g₁ x - g x‖ ≤ J ^ (-7 : ℝ)) → (∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ c₀) →
      matOpNorm (twoRes G₁ G₁ᴴ - twoRes G Gᴴ) ≤ J ^ (-5 : ℝ) → ‖realT 𝒬 s E g - 1‖ ≤ 1 / 2 → ‖T' - 1‖ ≤ 1 / 2 →
      τ * matOpNorm (twoRes G Gᴴ - walkKernel S s (mscBoundary E) (conj (mscBoundary E))) ≤ 1 / 24 →
      τ * J ^ (-5 : ℝ) ≤ 1 / 24 →
      τ * matOpNorm (twoRes G G - walkKernel S s (mscBoundary E) (mscBoundary E)) ≤ μ → μ * (16 / (4 - A ^ 2)) ≤ 1 / 2 →
      matOpNorm (transfer S τ (twoRes G₁ G₁ᴴ) - transfer S τ (twoRes G Gᴴ)) +
        matOpNorm (comparisonC T' (transfer S τ (twoRes G₁ G₁ᴴ)) - realC S 𝒬 s E g G) +
        matOpNorm (formU S τ T' - realU S 𝒬 s E g) ≤ C * J ^ (-6 : ℝ) := by
  have h4A : 0 < 4 - A ^ 2 := by nlinarith
  set Cf := 7 + 40 / (4 - A ^ 2) with hCf
  have hCf0 : 0 ≤ 40 / (4 - A ^ 2) := by positivity
  obtain ⟨c₀, C, J₀, hc₀, hCF⟩ := hCF cstar hc0 hc1 A 1 Cf hA0 hA
  refine ⟨c₀, C, J₀, hc₀, ?_⟩
  intro J hJ₀ hJ2 Λ n' hΛ c hc hdeg M H 𝒢 hH E g g₁ μ hE S s τ 𝒬 z₀ G G₁ T' hg hup hgg hrms hX hT hT' herr hJ5 hpp hμ
  have hJ0 : 0 < J := by linarith
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hτs : 1 - s = τ := one_sub_timeOf J
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hJ0 _
  have hs0 : 0 ≤ s := by
    have : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    linarith
  have hs1 : s < 1 := by linarith
  have hη : 0 < J ^ (-10 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hE2 : E ^ 2 ≤ 4 := by
    have : E ^ 2 = |E| ^ 2 := (sq_abs E).symm
    nlinarith [abs_nonneg E]
  have hS := QD.Lib.Moment.norm_cplx_walkMatrix_le (Λ := Λ) hc' hdeg
  have hnτ : ∀ Y : Matrix Λ Λ ℂ, ‖((τ : ℝ) : ℂ) • Y‖ = τ * ‖Y‖ := fun Y => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
  have hK : ‖((τ : ℝ) : ℂ) • walkKernel S s (mscBoundary E) (conj (mscBoundary E))‖ ≤ 1 := by
    rw [hnτ]
    have h := QD.Lib.RealFactors.norm_kernel_opp (Λ := Λ) hc' hdeg hE2 hs0 hs1
    rw [hτs] at h
    calc τ * _ ≤ τ * τ⁻¹ := mul_le_mul_of_nonneg_left h hτ0.le
      _ = 1 := mul_inv_cancel₀ hτ0.ne'
  have hX0 : ‖((τ : ℝ) : ℂ) • (twoRes G Gᴴ - walkKernel S s (mscBoundary E) (conj (mscBoundary E)))‖ ≤ 1 / 24 := by
    rw [hnτ]; exact herr
  have hX1 : ‖((τ : ℝ) : ℂ) • (twoRes G₁ G₁ᴴ - walkKernel S s (mscBoundary E) (conj (mscBoundary E)))‖ ≤ 1 / 12 := by
    rw [hnτ]
    have e : twoRes G₁ G₁ᴴ - walkKernel S s (mscBoundary E) (conj (mscBoundary E)) =
        (twoRes G₁ G₁ᴴ - twoRes G Gᴴ) + (twoRes G Gᴴ - walkKernel S s (mscBoundary E) (conj (mscBoundary E))) := by abel
    rw [e]
    have h1 := norm_add_le (twoRes G₁ G₁ᴴ - twoRes G Gᴴ)
      (twoRes G Gᴴ - walkKernel S s (mscBoundary E) (conj (mscBoundary E)))
    have h2 : τ * ‖twoRes G₁ G₁ᴴ - twoRes G Gᴴ‖ ≤ τ * J ^ (-5 : ℝ) := mul_le_mul_of_nonneg_left hX hτ0.le
    have h3 : τ * ‖twoRes G₁ G₁ᴴ - twoRes G Gᴴ + (twoRes G Gᴴ - walkKernel S s (mscBoundary E)
        (conj (mscBoundary E)))‖ ≤ τ * (‖twoRes G₁ G₁ᴴ - twoRes G Gᴴ‖ + ‖twoRes G Gᴴ - walkKernel S s (mscBoundary E)
        (conj (mscBoundary E))‖) := mul_le_mul_of_nonneg_left h1 hτ0.le
    have h4 : τ * ‖twoRes G Gᴴ - walkKernel S s (mscBoundary E) (conj (mscBoundary E))‖ ≤ 1 / 24 := herr
    nlinarith
  obtain ⟨b1, b2, b3⟩ := band_facts hS hs0 hs1 hτs hE2 hK hX0 (by norm_num)
  obtain ⟨b1', b2', b3'⟩ := band_facts hS hs0 hs1 hτs hE2 hK hX1 le_rfl
  have hpp' : (1 - s) * ‖twoRes G G - walkKernel S s (mscBoundary E) (mscBoundary E)‖ ≤ μ := by rw [hτs]; exact hpp
  obtain ⟨r1, r2⟩ := QD.Lib.RealFactors.repeated_bounds hc' hdeg hE hA hs0 hs1 hpp' hg.2.2.2 hμ
  rw [hτs] at r1 r2
  have hu := hg.2.2.2
  rw [hτs] at hu
  have hμ0 : μ ≤ 1 / 8 := by
    have h16 : 4 ≤ 16 / (4 - A ^ 2) := by
      rw [le_div_iff₀ h4A]; nlinarith
    have hμ0' : 0 ≤ μ := le_trans (mul_nonneg hτ0.le (norm_nonneg _)) hpp
    nlinarith
  have h832 : 8 / (4 - A ^ 2) ≤ 40 / (4 - A ^ 2) := div_le_div_of_nonneg_right (by norm_num) h4A.le
  have h3240 : 32 / (4 - A ^ 2) ≤ 40 / (4 - A ^ 2) := div_le_div_of_nonneg_right (by norm_num) h4A.le
  have hFB : FactorBounds S τ Cf (realT 𝒬 s E g) (twoRes G Gᴴ) (twoRes G G) :=
    ⟨⟨(norm_le_of_sub_one hT).trans (by linarith), b1.trans (by linarith), b2, b3.trans (by linarith)⟩,
      r1.trans (by linarith), hu, r2.trans (by linarith)⟩
  have hTc : pairT 𝒬 s z₀ (conj z₀) (scStieltjes z₀) (scStieltjes (conj z₀)) g₁ (fun x => conj (g₁ x)) = T' := by
    rw [QD.Lib.Semicircle.scStieltjes_conj]
  have hTFB : TransferFactorBounds S τ Cf
      (pairT 𝒬 s z₀ (conj z₀) (scStieltjes z₀) (scStieltjes (conj z₀)) g₁ (fun x => conj (g₁ x))) (twoRes G₁ G₁ᴴ) := by
    rw [hTc]
    exact ⟨(norm_le_of_sub_one hT').trans (by linarith), b1'.trans (by linarith), b2', b3'.trans (by linarith)⟩
  have hn : ‖z₀ - E‖ ≤ 1 * J ^ (-10 : ℝ) := by
    rw [one_mul]; exact (norm_upper_sub_real hη.le).le
  have key := (hCF J hJ₀ Λ n' hΛ c hc hdeg M H 𝒢 hH E z₀ z₀ g g₁ g₁ hE hη rfl hn hn hg hup hup
    (fun x => ⟨hgg x, hgg x⟩) hrms hX hFB hTFB).1
  rw [hTc] at key
  exact key

end QD.M9Full
