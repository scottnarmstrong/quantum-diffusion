module

public import QD.Proofs.M11Interior.Remainder
public import QD.Statements.M7.Paramchange
public import QD.Defs.Setting.Inputs
public import QD.Defs.M11.Inputs
public import QD.Lib.CrudeMono
public import QD.Lib.RefInverse
public import QD.Lib.Walk

/-!
# Lemma 16.7: what the inputs give on one good cube

On a cube where the good event holds, the trace field at `E + iJ^{-10}` and the two-resolvent matrix are close to those of
the positive branch at `E` (Proposition 12.1), and the matrices of Lemma 16.5 satisfy the bounds used below.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M11Interior

variable {M : ℕ} {Λ : Finset Site}

lemma rpow_neg_nat {J : ℝ} (hJ : 0 ≤ J) (n : ℕ) : J ^ (-(n : ℝ)) = J⁻¹ ^ n := by
  rw [Real.rpow_neg hJ, Real.rpow_natCast, inv_pow]

lemma tauOf_eq {J : ℝ} (hJ : 0 ≤ J) : tauOf J = (J ^ 2)⁻¹ := by
  rw [tauOf, ← inv_pow]
  exact_mod_cast rpow_neg_nat hJ 2

lemma timeOf_eq {J : ℝ} (hJ : 0 ≤ J) : timeOf J = 1 - (J ^ 2)⁻¹ := by
  rw [← tauOf_eq hJ]
  rfl

/-- Proposition 12.1 between the real energy `E` and `E + iJ^{-10}`. -/
lemma param_move (hP : QD.Paramchange.Stmt) :
    ∃ h₀ : ℝ, ∀ J : ℝ, h₀ ≤ J → 1000 ≤ J → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
      ∀ (n : ℕ) (Λ : Finset Site) [Nonempty Λ], IsCubeOfSide Λ n →
      ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      ∀ (M : ℕ), 0 < M → ∀ (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H'.IsHermitian →
      ∀ (E : ℝ) (gE gz : Λ → ℂ),
        let S := walkMatrix cf Λ
        let G := shiftedResolvent H' S (timeOf J) (E : ℂ) gE
        IsPositiveBranch H' S (timeOf J) E gE →
        IsUnit (1 - ((tauOf J : ℝ) : ℂ) • (twoRes G G * cplx S)) →
        (∀ x y, matOpNorm (block G x y) < J ^ (0.001 : ℝ)) →
        (∀ x, matOpNorm (matImPart (block G x x))⁻¹ < J ^ (0.001 : ℝ)) →
        normInfInf (traceSolve S (timeOf J) G) < J ^ (0.001 : ℝ) →
        IsUpperSolution H' S (timeOf J) (auxParam E J) gz →
        let Gz := shiftedResolvent H' S (timeOf J) (auxParam E J) gz
        (∀ x, ‖gz x - gE x‖ ≤ J⁻¹ ^ 7) ∧ ‖twoRes Gz Gzᴴ - twoRes G Gᴴ‖ ≤ J⁻¹ ^ 5 := by
  obtain ⟨h₀, h⟩ := hP 1 one_pos
  refine ⟨h₀, ?_⟩
  intro J hh hJ cstar hcs hcs' n Λ _ hΛ cf hc hdeg M hM H' hH E gE gz S G hpos hu hblk him hinf hup Gz
  have hJ0 : (0 : ℝ) ≤ J := by linarith
  have hzim : (auxParam E J).im = J ^ (-10 : ℝ) := by
    simp only [auxParam, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  have hznorm : ‖auxParam E J - (E : ℂ)‖ ≤ 1 * J ^ (-10 : ℝ) := by
    rw [auxParam, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hJ0 _), one_mul]
  have hp0 : 0 ≤ J ^ (-10 : ℝ) := Real.rpow_nonneg hJ0 _
  have hE0 : (E : ℂ).im ≤ 1 * J ^ (-10 : ℝ) := by
    rw [Complex.ofReal_im, one_mul]
    exact hp0
  have hbr : M4.IsStabilityBranch H' S (timeOf J) (E : ℂ) gE :=
    Or.inr ⟨Complex.ofReal_im E, by rwa [Complex.ofReal_re]⟩
  have hbr' : M4.IsStabilityBranch H' S (timeOf J) (auxParam E J) gz := Or.inl hup
  have hold : IsUnit (1 - ((tauOf J : ℝ) : ℂ) • (twoRes G G * cplx S)) ∧
      ((E : ℂ).im = 0 → (∀ x y, matOpNorm (block G x y) < J ^ (0.001 : ℝ)) ∧
        (∀ x, matOpNorm (matImPart (block G x x))⁻¹ < J ^ (0.001 : ℝ)) ∧
        normInfInf (traceSolve S (timeOf J) G) < J ^ (0.001 : ℝ)) ∧
      (0 < (E : ℂ).im → (∀ x y, matOpNorm (block G x y) ≤ J ^ (0.001 : ℝ)) ∧
        (∀ x, matOpNorm (matImPart (block G x x))⁻¹ ≤ J ^ (0.001 : ℝ)) ∧
        normInfInf (traceSolve S (timeOf J) G) ≤ J ^ (0.001 : ℝ)) :=
    ⟨hu, fun _ => ⟨hblk, him, hinf⟩, fun h0 => absurd h0 (by rw [Complex.ofReal_im]; exact lt_irrefl _)⟩
  have key := h J hh cstar hcs hcs' n Λ hΛ cf hc hdeg M hM H' hH (E : ℂ) (E : ℂ) (auxParam E J) (auxParam E J) gE gE
    (Complex.ofReal_im E).ge hE0 (Complex.ofReal_im E).ge hE0 (hzim ▸ hp0) (by rw [hzim, one_mul])
    (hzim ▸ hp0) (by rw [hzim, one_mul]) hznorm hznorm hbr hbr hold hold
  obtain ⟨h1, -, h3, -, h5⟩ := key.2.2 gz gz hbr' hbr'
  have e7 : J ^ (-7 : ℝ) = J⁻¹ ^ 7 := by exact_mod_cast rpow_neg_nat hJ0 7
  have e5 : J ^ (-5 : ℝ) = J⁻¹ ^ 5 := by exact_mod_cast rpow_neg_nat hJ0 5
  refine ⟨fun x => ?_, ?_⟩
  · have h := h1 x x x
    have h0 : 0 ≤ matOpNorm (block (Gz - G) x x) := norm_nonneg _
    rw [← e7]
    exact (le_add_of_nonneg_right h0).trans h
  · have h := h5 true false
    simp only [ite_true] at h
    have h' : matOpNorm (twoRes Gz Gzᴴ - twoRes G Gᴴ) + normInfInf (twoRes Gz Gzᴴ - twoRes G Gᴴ) +
        normOneOne (twoRes Gz Gzᴴ - twoRes G Gᴴ) ≤ J ^ (-5 : ℝ) := h
    have h1 : 0 ≤ normInfInf (twoRes Gz Gzᴴ - twoRes G Gᴴ) := by
      obtain ⟨x⟩ := ‹Nonempty Λ›
      exact (Finset.sum_nonneg fun y _ => norm_nonneg _).trans
        (Finset.le_sup' (fun i => ∑ j, ‖(twoRes Gz Gzᴴ - twoRes G Gᴴ) i j‖) (Finset.mem_univ x))
    have h2 : 0 ≤ normOneOne (twoRes Gz Gzᴴ - twoRes G Gᴴ) := by
      obtain ⟨x⟩ := ‹Nonempty Λ›
      exact (Finset.sum_nonneg fun y _ => norm_nonneg _).trans
        (Finset.le_sup' (fun j => ∑ i, ‖(twoRes Gz Gzᴴ - twoRes G Gᴴ) i j‖) (Finset.mem_univ x))
    have e : matOpNorm (twoRes Gz Gzᴴ - twoRes G Gᴴ) = ‖twoRes Gz Gzᴴ - twoRes G Gᴴ‖ := by
      rw [matOpNorm, Matrix.cstar_norm_def]
    rw [← e, ← e5]
    linarith

/-- The clauses of Lemma 16.5 used here, for the trace field `g`. -/
def FormAt (cf : Cond) (J E CF : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Prop :=
  let S := walkMatrix cf Λ
  let τ := tauOf J
  let s := timeOf J
  let v := vStarReal E
  let G := shiftedResolvent H' S s (E : ℂ) g
  let 𝒬 := slidingAverage Λ (ellOf J)
  let υ := massRatio g v
  let T := slidingTransform 𝒬 υ
  let ϖ := transposeSum T
  let 𝒞 := slidingComparison S 𝒬 τ v g G
  let 𝓡 := formRemainder S τ (symPart 𝒞)
  let Xp := twoRes G Gᴴ
  let Kp := walkKernel S s (mscBoundary E) (conj (mscBoundary E))
  let F := 1 + (τ : ℂ) • (Xp * (1 - cplx S))
  ENNReal.ofReal (matOpNorm (T - 1) + ⨆ x : Λ, ‖ϖ x - 1‖) + relNorm (energyForm S τ 0) 𝓡 ≤
      ENNReal.ofReal (CF * (M : ℝ) ^ (-(0.40 : ℝ))) ∧
    (∀ π : Fin 3 → ℤ → Finset ℤ,
      (∀ i m₁ m₂, m₁ ≠ m₂ → Disjoint (π i m₁) (π i m₂)) →
      (∀ i m, π i m = ∅ ∨ ∃ l h : ℤ, π i m = Finset.Icc l h ∧ J ≤ ((h - l + 1 : ℤ) : ℝ) ∧ ((h - l + 1 : ℤ) : ℝ) ≤ 3 * J + 3) →
      (∀ i m, (π i m).Nonempty → (π i (m + 1)).Nonempty → ∃ l h l' h' : ℤ,
        π i m = Finset.Icc l h ∧ π i (m + 1) = Finset.Icc l' h' ∧ l' = h + 1) →
      (∀ i m m' m'', m ≤ m' → m' ≤ m'' → (π i m).Nonempty → (π i m'').Nonempty → (π i m').Nonempty) →
      (∀ x : Site, x ∈ Λ ↔ ∀ i, ∃ m, x i ∈ π i m) →
      let Q : Site → Finset Site := fun m => Fintype.piFinset fun i => π i (m i)
      ∀ m k : Site, (Q m).Nonempty → (Q (m + k)).Nonempty →
        matOpNorm (Matrix.of fun x y : Λ => if x.1 ∈ Q m ∧ y.1 ∈ Q (m + k) then 𝓡 x y else 0) ≤
          CF * min ((M : ℝ) ^ (-(0.40 : ℝ))) ((1 + Site.norm k) ^ (-(200 : ℝ)))) ∧
    τ * matOpNorm (Xp - Kp) ≤ CF * (M : ℝ) ^ (-(0.40 : ℝ)) ∧ IsUnit F ∧ matOpNorm F⁻¹ ≤ 2

/-- The facts about a good cube which the comparison uses: `gE` is the positive branch at `E`, `gz` the upper solution at
`E + iJ^{-10}`. -/
structure CubeFacts (cf : Cond) (J E CF : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gE gz : Λ → ℂ) : Prop where
  hermitian : H'.IsHermitian
  range : IsRangeOne H'
  norm : ‖H'‖ ≤ J
  upper : IsUpperSolution H' (walkMatrix cf Λ) (timeOf J) (auxParam E J) gz
  dg : ∀ x, ‖gz x - gE x‖ ≤ J⁻¹ ^ 7
  dX : ‖twoRes (shiftedResolvent H' (walkMatrix cf Λ) (timeOf J) (auxParam E J) gz)
        (shiftedResolvent H' (walkMatrix cf Λ) (timeOf J) (auxParam E J) gz)ᴴ -
      twoRes (shiftedResolvent H' (walkMatrix cf Λ) (timeOf J) (E : ℂ) gE)
        (shiftedResolvent H' (walkMatrix cf Λ) (timeOf J) (E : ℂ) gE)ᴴ‖ ≤ J⁻¹ ^ 5
  tauX : ‖(((J ^ 2)⁻¹ : ℝ) : ℂ) • twoRes (shiftedResolvent H' (walkMatrix cf Λ) (timeOf J) (E : ℂ) gE)
      (shiftedResolvent H' (walkMatrix cf Λ) (timeOf J) (E : ℂ) gE)ᴴ‖ ≤ 2
  unit : IsUnit (wMat (walkMatrix cf Λ) (J ^ 2)⁻¹
    (twoRes (shiftedResolvent H' (walkMatrix cf Λ) (timeOf J) (E : ℂ) gE)
      (shiftedResolvent H' (walkMatrix cf Λ) (timeOf J) (E : ℂ) gE)ᴴ))
  inv : ‖(wMat (walkMatrix cf Λ) (J ^ 2)⁻¹
    (twoRes (shiftedResolvent H' (walkMatrix cf Λ) (timeOf J) (E : ℂ) gE)
      (shiftedResolvent H' (walkMatrix cf Λ) (timeOf J) (E : ℂ) gE)ᴴ))⁻¹‖ ≤ 2
  T : ‖slidingTransform (slidingAverage Λ (ellOf J)) (massRatio gE (vStarReal E)) - 1‖ ≤ 1
  mass : ∀ x, ‖transposeSum (slidingTransform (slidingAverage Λ (ellOf J)) (massRatio gE (vStarReal E))) x - 1‖ ≤
    CF * (M : ℝ) ^ (-(0.40 : ℝ))
  form : FormAt cf J E CF H' gE

/-- The crude bounds of (G1) give the bounds which Proposition 12.1 asks of the old parameter. -/
lemma crude_old {Cpr q J ν : ℝ} {H' G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hJ : 1000 ≤ J) (hCpr : 1 ≤ Cpr)
    (hq : 0 ≤ q) (hν : ν ≤ 1 / 1000) (h : CrudeBoundsCore Cpr q J (J ^ (ν / 2)) H' G) :
    ‖H'‖ ≤ J ∧ (∀ x y, matOpNorm (block G x y) < J ^ (0.001 : ℝ)) ∧
      ∀ x, matOpNorm (matImPart (block G x x))⁻¹ < J ^ (0.001 : ℝ) := by
  obtain ⟨hH, hIm, hblk⟩ := h
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hR0 : 0 < J ^ (ν / 2) := Real.rpow_pos_of_pos hJ0 _
  have hR : J ^ (ν / 2) < J ^ (0.001 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num; linarith)
  refine ⟨?_, fun x y => ?_, fun x => ?_⟩
  · have e : ‖H'‖ = matOpNorm H' := by rw [matOpNorm, Matrix.cstar_norm_def]
    rw [e]
    refine hH.trans ?_
    conv_rhs => rw [← Real.rpow_one J]
    exact Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
  · refine lt_of_le_of_lt ((hblk x y).trans ?_) hR
    refine mul_le_of_le_one_right hR0.le ?_
    have hd : (0 : ℝ) ≤ supDist x.1 y.1 := Nat.cast_nonneg _
    have hden : 0 ≤ Cpr * q * J := mul_nonneg (mul_nonneg (by linarith) hq) hJ0.le
    unfold profile
    refine (mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
      (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (div_nonneg hd hden)) (by linarith))
      (Real.rpow_nonneg (add_nonneg zero_le_one (div_nonneg hd hden)) _) zero_le_one).trans_eq (one_mul 1)
  · have e : matOpNorm (matImPart (block G x x))⁻¹ = ‖(matImPart (block G x x))⁻¹‖ := by
      rw [matOpNorm, Matrix.cstar_norm_def]
    rw [e]
    have h1 := QD.Lib.CrudeMono.norm_inv_le_of_posSemidef_sub (inv_pos.2 hR0) (hIm x).1
    rw [inv_inv] at h1
    exact lt_of_le_of_lt h1 hR

/-- `τ ‖X_s(E+i0, E-i0)‖ ≤ 2` from (16.11) (the reference kernel is `(1 - sS)⁻¹`). -/
lemma tau_X_le {J E δ : ℝ} (hJ : 1000 ≤ J) (hE : |E| < 2) (cf : Cond) (hc : ∀ x j, 0 ≤ cf x j)
    (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (X : Matrix Λ Λ ℂ) (hδ : δ ≤ 1)
    (h : tauOf J * matOpNorm (X - walkKernel (walkMatrix cf Λ) (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤ δ) :
    ‖(((J ^ 2)⁻¹ : ℝ) : ℂ) • X‖ ≤ 2 := by
  have hJ0 : (0 : ℝ) < J := by linarith
  set τ : ℝ := (J ^ 2)⁻¹ with hτ
  have hτ0 : 0 < τ := inv_pos.2 (pow_pos hJ0 2)
  have hτ1 : τ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  set K := walkKernel (walkMatrix cf Λ) (timeOf J) (mscBoundary E) (conj (mscBoundary E)) with hK
  have hE2 : E ^ 2 ≤ 4 := by
    have := abs_le.1 hE.le
    nlinarith
  have hKn : ‖K‖ ≤ τ⁻¹ := by
    have hS := QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic (walkMatrix cf Λ) QD.Lib.Walk.walkMatrix_symm
      (QD.Lib.Walk.walkMatrix_nonneg hc hdeg) QD.Lib.Walk.walkMatrix_row_sum
    have hs0 : 0 ≤ 1 - τ := by linarith
    have hsS : ‖((1 - τ : ℝ) : ℂ) • cplx (walkMatrix cf Λ)‖ ≤ 1 - τ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
      exact (mul_le_mul_of_nonneg_left hS hs0).trans_eq (mul_one _)
    have h1 := (isUnit_smul_one_sub _ zero_le_one hsS (by linarith)).2
    rw [Complex.ofReal_one, one_smul, sub_sub_cancel] at h1
    have e : K = (1 - ((1 - τ : ℝ) : ℂ) • cplx (walkMatrix cf Λ))⁻¹ := by
      rw [hK, walkKernel, QD.Lib.RefInverse.walkLambda_opp hE2, one_smul, timeOf_eq hJ0.le]
    rwa [e]
  have e : ‖X - K‖ = matOpNorm (X - K) := by rw [matOpNorm, Matrix.cstar_norm_def]
  rw [tauOf_eq hJ0.le, ← hτ, ← e] at h
  have h2 : ‖X‖ ≤ ‖X - K‖ + τ⁻¹ := by
    have := norm_le_norm_sub_add X K
    linarith
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
  refine (mul_le_mul_of_nonneg_left h2 hτ0.le).trans ?_
  rw [mul_add, mul_inv_cancel₀ hτ0.ne']
  linarith

/-- The facts of a good cube. -/
lemma cube_facts {cf : Cond} (hc : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2)
    {J E CF Cpr ν₀ Cemp q₀ γ₃ CG a e : ℝ} {𝒢 : Finpartition Λ} [Nonempty Λ]
    {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (sol : UpperSolMap M)
    (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol) (hJ : 1000 ≤ J) (hE : |E| < 2) (hCpr : 1 ≤ Cpr)
    (hq : 0 ≤ q₀) (hν : ν₀ ≤ 1 / 1000) (hCF : CF * (M : ℝ) ^ (-(0.40 : ℝ)) ≤ 1)
    (hGood : Good (walkMatrix cf Λ) Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 [] a e H')
    (hForm : ∀ g, IsPositiveBranch H' (walkMatrix cf Λ) (timeOf J) E g → FormAt cf J E CF H' g)
    (hEnd : ∀ (g : Λ → ℂ) (gZ : ℂ → Λ → ℂ), H'.IsHermitian → IsRangeOne H' →
      IsPositiveBranch H' (walkMatrix cf Λ) (timeOf J) E g →
      RegularClauses (walkMatrix cf Λ) Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 a e H' g →
      GoodClauses (walkMatrix cf Λ) Cpr ν₀ Cemp q₀ CG J E 𝒢 [] H' g gZ →
      let G := shiftedResolvent H' (walkMatrix cf Λ) (timeOf J) (E : ℂ) g
      IsUnit (1 - ((tauOf J : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix cf Λ))) ∧
        normInfInf (1 - ((tauOf J : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix cf Λ)))⁻¹ < J ^ (0.001 : ℝ))
    (hMove : H'.IsHermitian → ∀ (gE gz : Λ → ℂ),
      let S := walkMatrix cf Λ
      let G := shiftedResolvent H' S (timeOf J) (E : ℂ) gE
      IsPositiveBranch H' S (timeOf J) E gE →
      IsUnit (1 - ((tauOf J : ℝ) : ℂ) • (twoRes G G * cplx S)) →
      (∀ x y, matOpNorm (block G x y) < J ^ (0.001 : ℝ)) →
      (∀ x, matOpNorm (matImPart (block G x x))⁻¹ < J ^ (0.001 : ℝ)) →
      normInfInf (traceSolve S (timeOf J) G) < J ^ (0.001 : ℝ) →
      IsUpperSolution H' S (timeOf J) (auxParam E J) gz →
      let Gz := shiftedResolvent H' S (timeOf J) (auxParam E J) gz
      (∀ x, ‖gz x - gE x‖ ≤ J⁻¹ ^ 7) ∧ ‖twoRes Gz Gzᴴ - twoRes G Gᴴ‖ ≤ J⁻¹ ^ 5)
    (hEx : H'.IsHermitian → ∃ g, IsUpperSolution H' (walkMatrix cf Λ) (timeOf J) (auxParam E J) g)
    (hUniq : H'.IsHermitian → ∀ g g', IsPositiveBranch H' (walkMatrix cf Λ) (timeOf J) E g →
      IsPositiveBranch H' (walkMatrix cf Λ) (timeOf J) E g' → g' = g) :
    ∃ gE : Λ → ℂ, IsPositiveBranch H' (walkMatrix cf Λ) (timeOf J) E gE ∧
      (∀ g, IsPositiveBranch H' (walkMatrix cf Λ) (timeOf J) E g → g = gE) ∧
      CubeFacts cf J E CF H' gE (sol cf Λ H') := by
  obtain ⟨hH, hR, gE, hpos, hreg, gZ, -, hgood⟩ := hGood
  refine ⟨gE, hpos, fun g hg => hUniq hH gE g hpos hg, ?_⟩
  have hJ0 : (0 : ℝ) < J := by linarith
  have hup := hsol cf Λ H' (hEx hH)
  obtain ⟨hHn, hblk, him⟩ := crude_old hJ hCpr hq hν hreg.1.1
  obtain ⟨hu, hinf⟩ := hEnd gE gZ hH hR hpos hreg hgood
  have htr : normInfInf (traceSolve (walkMatrix cf Λ) (timeOf J)
      (shiftedResolvent H' (walkMatrix cf Λ) (timeOf J) (E : ℂ) gE)) < J ^ (0.001 : ℝ) := by
    have e : ((1 - timeOf J : ℝ) : ℂ) = ((tauOf J : ℝ) : ℂ) := by
      rw [timeOf, sub_sub_cancel, tauOf]
    rw [traceSolve, e]
    exact hinf
  obtain ⟨hdg, hdX⟩ := hMove hH gE (sol cf Λ H') hpos hu hblk him htr hup
  have hF := hForm gE hpos
  obtain ⟨h1, -, h3, h4, h5⟩ := id hF
  have hsum := (ENNReal.ofReal_le_ofReal_iff' ..).1 ((le_add_right le_rfl).trans h1)
  have hsup0 : 0 ≤ ⨆ x : Λ, ‖transposeSum
      (slidingTransform (slidingAverage Λ (ellOf J)) (massRatio gE (vStarReal E))) x - 1‖ :=
    Real.iSup_nonneg fun _ => norm_nonneg _
  set T := slidingTransform (slidingAverage Λ (ellOf J)) (massRatio gE (vStarReal E)) with hT
  have hTn : matOpNorm (T - 1) = ‖T - 1‖ := by rw [matOpNorm, Matrix.cstar_norm_def]
  set δ : ℝ := CF * (M : ℝ) ^ (-(0.40 : ℝ)) with hδ
  have hle : ∃ δ' : ℝ, δ' ≤ 1 ∧ (δ' ≤ δ ∨ δ' ≤ 0) ∧
      ‖T - 1‖ + (⨆ x : Λ, ‖transposeSum T x - 1‖) ≤ δ' := by
    rcases hsum with h | h
    · exact ⟨δ, hCF, Or.inl le_rfl, hTn ▸ h⟩
    · exact ⟨0, zero_le_one, Or.inr le_rfl, hTn ▸ h⟩
  have hbdd : BddAbove (Set.range fun x : Λ => ‖transposeSum T x - 1‖) := (Set.finite_range _).bddAbove
  have hδ0 : 0 ≤ δ := by
    have h0 : 0 ≤ tauOf J * matOpNorm (twoRes (shiftedResolvent H' (walkMatrix cf Λ) (timeOf J) (E : ℂ) gE)
          (shiftedResolvent H' (walkMatrix cf Λ) (timeOf J) (E : ℂ) gE)ᴴ -
        walkKernel (walkMatrix cf Λ) (timeOf J) (mscBoundary E) (conj (mscBoundary E))) := by
      rw [tauOf_eq hJ0.le]
      exact mul_nonneg (inv_nonneg.2 (pow_nonneg hJ0.le 2)) (norm_nonneg _)
    exact h0.trans h3
  obtain ⟨δ', -, hδ', hb⟩ := hle
  have hb' : ‖T - 1‖ + (⨆ x : Λ, ‖transposeSum T x - 1‖) ≤ δ := by
    rcases hδ' with h | h
    · exact hb.trans h
    · exact hb.trans (h.trans hδ0)
  refine ⟨hH, hR, hHn, hup, hdg, hdX, tau_X_le hJ hE cf hc hdeg _ hCF h3, ?_, ?_, ?_, fun x => ?_, hF⟩
  · rw [wMat, ← tauOf_eq hJ0.le]
    exact h4
  · have e : ∀ A : Matrix Λ Λ ℂ, ‖A‖ = matOpNorm A := fun A => by rw [matOpNorm, Matrix.cstar_norm_def]
    rw [wMat, ← tauOf_eq hJ0.le, e]
    exact h5
  · linarith
  · exact (le_ciSup hbdd x).trans (by linarith [norm_nonneg (T - 1)])

end QD.M11Interior
