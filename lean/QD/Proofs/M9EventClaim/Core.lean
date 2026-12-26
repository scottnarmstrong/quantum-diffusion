module

public import QD.Proofs.M9EventClaim.AtE
public import QD.Proofs.M9EventClaim.Pairs
public import QD.Proofs.M9EventClaim.Extras
public import QD.Statements.M9.M9ChangeformsClaim
public import QD.Lib.InfNorms
public import QD.Lib.CrudeMono
public import QD.Lib.ProfileBounds
public import QD.Lib.M9TransportShared
public import QD.Lib.ParamEvent

/-!
# The further requirements of the event on one input (`QD.M9ExtraClauses`)

§14.15, for one Hermitian input with its positive branch `g` at `E`, (G1), the invertible
transfer factor, a small cell root mean square, and the block of `QD.M9EventClaim.ExtraBlock`:
* at `E`: the conjugate error (from the block), the repeated inverse bound (Lemma 14.2), (14.11) (`AtE.lean`) and
  the middle profile (from the block);
* at the parameters: Proposition 12.1 (`Params.lean`), the middle profiles and tails (from the block), the repeated
  factors
  (`Pairs.lean`);
* at the opposite pairs: the transfer factors (`Pairs.lean`) and (14.39) from `M9ChangeformsClaim`
  (`‖𝒞' - 𝒞⁰‖ ≤ CJ^{-6}`, `‖α_τ diag(T'ᵗ𝟙)‖ ≤ CJ^{-8}`).
-/

@[expose] public section

open Filter
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator ComplexOrder

namespace QD.M9EventClaim

open QD.Lib.ParamEvent

section Mono

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Matrix σ σ ℝ} {τ C C' : ℝ}

lemma transferFactorBounds_mono {T X : Matrix σ σ ℂ} (h : TransferFactorBounds S τ C T X) (hC : C ≤ C') :
    TransferFactorBounds S τ C' T X :=
  ⟨h.1.trans hC, h.2.1.trans hC, h.2.2.1, h.2.2.2.trans hC⟩

lemma repeatedFactorBounds_mono {X : Matrix σ σ ℂ} (h : RepeatedFactorBounds S τ C X) (hC : C ≤ C') :
    RepeatedFactorBounds S τ C' X :=
  ⟨h.1.trans hC, h.2.1, h.2.2.trans hC⟩

end Mono

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A parameter of the datum lies within `2J^{-10}` of `E`, with real part in `[-A₁, A₁]`. -/
lemma param_near {E A J η : ℝ} {z : ℂ} (hE : |E| ≤ A) (hJ : J ^ (-10 : ℝ) ≤ (2 - A) / 2) (hz : z.im = η)
    (hzr : |z.re - E| ≤ J ^ (-10 : ℝ)) (hη0 : 0 < η) (hη : η ≤ J ^ (-10 : ℝ)) :
    ‖z - E‖ ≤ 2 * J ^ (-10 : ℝ) ∧ |z.re| ≤ (A + 2) / 2 := by
  constructor
  · refine (Complex.norm_le_abs_re_add_abs_im (z - E)).trans ?_
    rw [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero, hz, abs_of_pos hη0]
    linarith
  · have := abs_sub_abs_le_abs_sub z.re E
    linarith

/-- **The further requirements of the event at one input.** -/
theorem extra_clauses (hEN : QD.Endnorm.Stmt) (hPC : QD.Paramchange.Stmt) (hCF : QD.M9ChangeformsClaim.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) {A : ℝ} (hA0 : 0 ≤ A) (hA : A < 2) :
    ∃ c₀ Cb J₀ : ℝ, 0 < c₀ ∧ ∀ J : ℝ, J₀ ≤ J →
    ∀ {Λ : Finset (Fin 3 → ℤ)} [Nonempty Λ] {n : ℕ}, IsCubeOfSide Λ n →
    ∀ {c : Cond}, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ {M : ℕ}, 0 < M → ∀ {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}, H.IsHermitian →
    ∀ (p : M9.Params) {Cpr E r η Cblk Cev ε' ε N : ℝ} (𝒢 : Finpartition Λ) (Z : List ℂ) {g : Λ → ℂ},
      0 ≤ Cpr → 0 ≤ p.q₀ → 0 ≤ p.qMid → |E| ≤ A →
      0 < η → η ≤ J ^ (-10 : ℝ) → (∀ z ∈ Z, z.im = η ∧ |z.re - E| ≤ J ^ (-10 : ℝ)) →
      IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g →
      RegularG1 (walkMatrix c Λ) Cpr p.ν₀ p.q₀ J E H g →
      IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ * (1 - cplx (walkMatrix c Λ)))) →
      0 ≤ r → r ≤ c₀ → (∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ r) →
      ExtraBlock (walkMatrix c Λ) p Cpr J n E Cblk ε' N H g → ε' ≤ ε → ε' ≤ 1 / 12 →
      (M : ℝ) ^ (-Numbers.sameSignExp) ≤ c₀ →
      1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * (J ^ (p.ν₀ / 2)) ^ 2 < J ^ (0.001 : ℝ) →
      J ^ (p.ν₀ / 2) < J ^ (0.001 : ℝ) →
      Cb ≤ Cev → Cblk ≤ Cev →
      ∃ gZ : ℂ → Λ → ℂ, (∀ z ∈ Z, IsUpperSolution H (walkMatrix c Λ) (timeOf J) z (gZ z)) ∧
        M9ExtraClauses (walkMatrix c Λ) p Cpr J n E 𝒢 Z Cev ε N H g gZ := by
  obtain ⟨h₀, hpar⟩ := param_facts hPC
  have h4A : 0 < 4 - A ^ 2 := by nlinarith
  set A₁ : ℝ := (A + 2) / 2 with hA₁def
  have hA₁ : A₁ < 2 := by rw [hA₁def]; linarith
  have hAA₁ : A ≤ A₁ := by rw [hA₁def]; linarith
  have h4A₁ : 0 < 4 - A₁ ^ 2 := by nlinarith
  set κ : ℝ := √((4 - A₁ ^ 2) / 64) with hκdef
  have hκ : 0 < κ := Real.sqrt_pos.2 (by positivity)
  set CR : ℝ := 1 + 40 / (4 - A ^ 2) with hCRdef
  have hCR : 1 ≤ CR := by
    have : 0 ≤ 40 / (4 - A ^ 2) := by positivity
    rw [hCRdef]
    linarith
  have hCR6 : 6 ≤ CR := by
    have h1 : 40 / 4 ≤ 40 / (4 - A ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) h4A (by nlinarith)
    rw [hCRdef]
    linarith
  set CF : ℝ := 20 + 4 / κ + 2 * CR with hCFdef
  obtain ⟨c₀cf, Ccf, J₀cf, hc₀cf, hcf⟩ := hCF cstar hc0 hc12 A 2 CF hA0 hA
  -- "for large `J`"
  have hev : ∀ᶠ J : ℝ in atTop, 1 ≤ J ∧ J ^ (-2 : ℝ) ≤ (4 - A ^ 2) / 32 ∧
      J ^ (-7 : ℝ) ≤ min 1 (1 / (2 * CR) / 2) ∧ J ^ (-10 : ℝ) ≤ min (1 / 2) ((2 - A) / 2) := by
    refine (eventually_ge_atTop 1).and ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).eventually
      (Iic_mem_nhds (by positivity)) |>.and ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7)).eventually
      (Iic_mem_nhds (lt_min one_pos (by positivity))) |>.and ((tendsto_rpow_neg_atTop
        (by norm_num : (0 : ℝ) < 10)).eventually (Iic_mem_nhds (lt_min (by norm_num) (by linarith))))))
  obtain ⟨Jn, hJn⟩ := eventually_atTop.1 hev
  refine ⟨min c₀cf (min (1 / 4) (min (√(4 - A ^ 2) / 2) ((4 - A ^ 2) / 32))), max CF (2 * Ccf),
    max h₀ (max J₀cf Jn), lt_min hc₀cf (lt_min (by norm_num) (lt_min (by positivity) (by positivity))), ?_⟩
  intro J hJ Λ _ n hcube c hc hdeg M hM H hH p Cpr E r η Cblk Cev ε' ε N 𝒢 Z g hCpr hq0 hqMid hEA hη0 hηJ hZ hpb hG1
    hfac hr0 hrc hrms hblk hεε hε12 hμc hX3 hν hCb hCblk
  simp only [max_le_iff] at hJ hCb
  obtain ⟨hJh, hJcf, hJJn⟩ := hJ
  obtain ⟨hCFev, hCcf⟩ := hCb
  obtain ⟨hJ1, hJ2, hJ7, hJ10⟩ := hJn J hJJn
  simp only [le_min_iff] at hrc hμc hJ7 hJ10
  obtain ⟨hrcf, hr4, hrv, -⟩ := hrc
  obtain ⟨-, hμ4, -, hμ32⟩ := hμc
  obtain ⟨hJ71, hJ7C⟩ := hJ7
  obtain ⟨hJ10h, hJ10A⟩ := hJ10
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ1
  set S := walkMatrix c Λ with hSdef
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  obtain ⟨-, -, -, hS, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := c) (Λ := Λ) hc' hdeg
  rw [← hSdef] at hS
  have hst : 1 - timeOf J = tauOf J := sub_sub_cancel 1 _
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hτ1 : tauOf J ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hs0 : 0 ≤ timeOf J := by
    have : timeOf J = 1 - tauOf J := rfl
    linarith
  have hs1 : timeOf J < 1 := by
    have : timeOf J = 1 - tauOf J := rfl
    linarith
  have e7 : tauOf J * J ^ (-5 : ℝ) = J ^ (-7 : ℝ) := by
    rw [tauOf, ← Real.rpow_add hJ0]
    norm_num
  have hJ56 : J ^ (-6 : ℝ) ≤ J ^ (-5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hJ58 : J ^ (-8 : ℝ) ≤ J ^ (-5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hJ7pos : 0 < J ^ (-7 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hJ10pos : 0 < J ^ (-10 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  set R : ℝ := J ^ (p.ν₀ / 2) with hRdef
  have hR : 0 < R := Real.rpow_pos_of_pos hJ0 _
  obtain ⟨hcr, hss, -⟩ := hG1
  set G := shiftedResolvent H S (timeOf J) (E : ℂ) g with hGdef
  obtain ⟨-, -, hE4⟩ := QD.Lib.RealFactors.msc_im_lower hEA hA
  -- the repeated inverse bound and the repeated factors at `E`
  have hμ : tauOf J * (8 / (4 - A ^ 2)) + (M : ℝ) ^ (-Numbers.sameSignExp) ≤ 1 / 2 := by
    have h1 : tauOf J * (8 / (4 - A ^ 2)) ≤ (4 - A ^ 2) / 32 * (8 / (4 - A ^ 2)) :=
      mul_le_mul_of_nonneg_right hJ2 (by positivity)
    have h2 : (4 - A ^ 2) / 32 * (8 / (4 - A ^ 2)) = 1 / 4 := by field_simp; norm_num
    linarith
  have hμ16 : (M : ℝ) ^ (-Numbers.sameSignExp) * (16 / (4 - A ^ 2)) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hμ32 (by positivity : (0 : ℝ) ≤ 16 / (4 - A ^ 2))
    have h2 : (4 - A ^ 2) / 32 * (16 / (4 - A ^ 2)) = 1 / 2 := by field_simp; norm_num
    linarith
  obtain ⟨hu, hX3', hRFB⟩ := repeated_at_E hEN hc0 hc12 hcube hc hdeg hM hH hEA hA hJ1 hpb hcr hR hss hμ hμ16 hX3
  -- the transfer factors at `E`
  have hT1 : ‖realT (cellAverage 𝒢) (timeOf J) E g - 1‖ ≤ 1 := by
    have hv0 : 0 < √(4 - A ^ 2) / 2 := by positivity
    refine (QD.Lib.RealFactors.norm_realT_sub_one_le 𝒢 hs1 hEA hA hr0 hrms).trans ?_
    rw [div_le_one hv0]
    exact hrv
  obtain ⟨hX1, hblkz⟩ := hblk
  have hfac' : IsUnit (1 + ((1 - timeOf J : ℝ) : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) := by rw [hst]; exact hfac
  have hK' : (1 - timeOf J) * ‖twoRes G Gᴴ - walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E))‖ ≤ ε' := by
    rw [hst]; exact hX1
  have hTE := transfer_at_E hc' hdeg hE4 hs0 hs1 hT1 hfac' hK' hε12
  rw [hst] at hTE
  -- the strict bounds at `E`
  have hb1 : ∀ x y, matOpNorm (block G x y) < J ^ (0.001 : ℝ) := fun x y =>
    lt_of_le_of_lt ((hcr.2.2 x y).trans (mul_le_of_le_one_right hR.le
      (QD.Lib.ProfileBounds.profile_le_one hCpr hq0 hJ0.le _ _))) hν
  have hb2 : ∀ x, matOpNorm (matImPart (block G x x))⁻¹ < J ^ (0.001 : ℝ) := by
    intro x
    have h := QD.Lib.CrudeMono.norm_inv_le_of_posSemidef_sub (inv_pos.2 hR) (hcr.2.1 x).1
    rw [inv_inv] at h
    exact lt_of_le_of_lt h hν
  have hb3 : normInfInf (traceSolve S (timeOf J) G) < J ^ (0.001 : ℝ) := by
    rw [traceSolve, hst]
    exact hX3'
  have hZ' : ∀ z ∈ Z, 0 < z.im ∧ z.im ≤ 2 * J ^ (-10 : ℝ) ∧ ‖z - E‖ ≤ 2 * J ^ (-10 : ℝ) := by
    intro z hz
    obtain ⟨him, hre⟩ := hZ z hz
    refine ⟨him ▸ hη0, by rw [him]; linarith, (param_near hEA hJ10A him hre hη0 hηJ).1⟩
  obtain ⟨gZ, hup, hZb, hPb⟩ := hpar J hJh hJ0.le hc0 hc12 hcube hc hdeg hM hH hpb hb1 hb2 hb3 hZ'
  have hstabE : M4.IsStabilityBranch H S (timeOf J) (E : ℂ) g :=
    Or.inr ⟨Complex.ofReal_im E, by rw [Complex.ofReal_re]; exact hpb⟩
  have hprof : ∀ (C : ℝ) (G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      (∀ x y : Λ, matOpNorm (block G' x y) ≤ C * J ^ p.γ₁ * profile Cpr p.qMid J x.1 y.1) → C ≤ Cev →
      ∀ x y : Λ, matOpNorm (block G' x y) ≤ Cev * J ^ p.γ₁ * profile Cpr p.qMid J x.1 y.1 := fun C G' h hC x y =>
    (h x y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hJ0.le _))
      (QD.Lib.M9TransportShared.profile_nonneg_of hCpr hqMid hJ0.le _ _))
  have hCFE : 6 ≤ CF := by
    rw [hCFdef]
    have : 0 ≤ 4 / κ := by positivity
    linarith
  have hCRF : CR ≤ CF := by
    rw [hCFdef]
    have : 0 ≤ 4 / κ := by positivity
    linarith
  have hFB : FactorBounds S (tauOf J) CF (realT (cellAverage 𝒢) (timeOf J) E g) (twoRes G Gᴴ) (twoRes G G) :=
    ⟨transferFactorBounds_mono hTE hCFE, repeatedFactorBounds_mono hRFB hCRF⟩
  refine ⟨gZ, fun z hz => (hup z hz).1, ?_⟩
  unfold M9ExtraClauses
  intro s τ G₀ Gz m
  refine ⟨hX1.trans hεε, hu, hX3', ⟨transferFactorBounds_mono hTE (hCFE.trans hCFev),
    repeatedFactorBounds_mono hRFB (hCRF.trans hCFev)⟩,
    hprof Cblk G ((hblkz E g (by rw [Complex.ofReal_im]) (by rw [sub_self, norm_zero]; positivity)
      (fun _ => rfl) hstabE).1) hCblk, fun z hz => ?_, fun z₁ h1 z₂ h2 => hPb z₁ h1 z₂ h2, fun z₁ h1 z₂ h2 => ?_⟩
  · -- at a parameter
    obtain ⟨-, hsup, hop⟩ := hZb z hz
    obtain ⟨him, hre⟩ := hZ z hz
    obtain ⟨hnear, -⟩ := param_near hEA hJ10A him hre hη0 hηJ
    obtain ⟨hpz, htz⟩ := hblkz z (gZ z) (by rw [him]; exact hη0.le) hnear (fun h => absurd (him ▸ h) hη0.ne')
      (hup z hz).2
    have hXz : ‖twoRes (Gz z) (Gz z) - twoRes G G‖ ≤ J ^ (-5 : ℝ) :=
      QD.Lib.InfNorms.norm_le_of_three (hPb z hz z hz).1
    have hsm : CR * (tauOf J * J ^ (-5 : ℝ)) ≤ 1 / 2 := by
      rw [e7]
      have h := mul_le_mul_of_nonneg_left hJ7C (by linarith : (0 : ℝ) ≤ CR)
      have e : CR * (1 / (2 * CR) / 2) = 1 / 4 := by field_simp; norm_num
      linarith
    have hRz := repeated_near hS hτ0.le hRFB hXz hsm
    refine ⟨hsup, hop, hprof Cblk (Gz z) hpz hCblk, htz, repeatedFactorBounds_mono hRz ?_⟩
    rw [e7]
    rw [hCFdef] at hCFev
    have : 0 ≤ 4 / κ := by positivity
    linarith
  · -- at an opposite pair
    obtain ⟨hg1, -, -⟩ := hZb z₁ h1
    obtain ⟨hg2, -, -⟩ := hZb z₂ h2
    obtain ⟨him1, hre1⟩ := hZ z₁ h1
    obtain ⟨him2, hre2⟩ := hZ z₂ h2
    obtain ⟨hn1, hr1⟩ := param_near hEA hJ10A him1 hre1 hη0 hηJ
    obtain ⟨hn2, hr2⟩ := param_near hEA hJ10A him2 hre2 hη0 hηJ
    have hT' := norm_pairT_le 𝒢 hA₁ (hEA.trans hAA₁) hs1 hr1 hr2 (him1 ▸ hη0) (him1.trans him2.symm)
      (by rw [him1]; linarith) (fun x => ⟨(hg1 x).trans hJ71, (hg2 x).trans hJ71⟩) hr0 hrms
    rw [← hκdef] at hT'
    have hX' : ‖twoRes (Gz z₁) (Gz z₂)ᴴ - twoRes G Gᴴ‖ ≤ J ^ (-5 : ℝ) :=
      QD.Lib.InfNorms.norm_le_of_three (hPb z₁ h1 z₂ h2).2
    have hsm : 6 * (2 * (tauOf J * J ^ (-5 : ℝ))) ≤ 1 / 2 := by
      rw [e7]
      have h := mul_le_mul_of_nonneg_left hJ7C (by linarith : (0 : ℝ) ≤ CR)
      have e : CR * (1 / (2 * CR) / 2) = 1 / 4 := by field_simp; norm_num
      have h6 : 6 * J ^ (-7 : ℝ) ≤ CR * J ^ (-7 : ℝ) := mul_le_mul_of_nonneg_right hCR6 hJ7pos.le
      linarith
    have hTP := transfer_near hS hτ0.le hTE hT' hX' hsm
    have hTPF : TransferFactorBounds S (tauOf J) CF
        (pairT (cellAverage 𝒢) (timeOf J) z₁ (conj z₂) (scStieltjes z₁) (scStieltjes (conj z₂)) (gZ z₁)
          (fun x => conj (gZ z₂ x))) (twoRes (Gz z₁) (Gz z₂)ᴴ) := by
      refine transferFactorBounds_mono hTP ?_
      rw [e7, hCFdef]
      have h3 : (r + 3) / κ ≤ 4 / κ := div_le_div_of_nonneg_right (by linarith) hκ.le
      linarith
    refine ⟨transferFactorBounds_mono hTPF hCFev, ?_⟩
    -- `M9ChangeformsClaim`
    have hrms' : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ c₀cf := fun Q hQ => (hrms Q hQ).trans hrcf
    have hcfz := hcf J hJcf Λ n hcube c hc hdeg M H 𝒢 hH E z₁ z₂ g (gZ z₁) (gZ z₂) hEA (him1 ▸ hη0)
      (him1.trans him2.symm) hn1 hn2 hpb (hup z₁ h1).1 (hup z₂ h2).1 (fun x => ⟨hg1 x, hg2 x⟩) hrms' hX' hFB hTPF
    obtain ⟨hc1, hc2⟩ := hcfz
    set T' := pairT (cellAverage 𝒢) (timeOf J) z₁ (conj z₂) (scStieltjes z₁) (scStieltjes (conj z₂)) (gZ z₁)
      (fun x => conj (gZ z₂ x)) with hT'def
    set F' := transfer S (tauOf J) (twoRes (Gz z₁) (Gz z₂)ᴴ) with hF'def
    set D := alphaTau (tauOf J) (specGap z₁ (conj z₂)) (vStarPair (scStieltjes z₁) (scStieltjes (conj z₂))) •
      Matrix.diagonal (T'ᵀ *ᵥ fun _ => (1 : ℂ)) with hDdef
    set C0 := realC S (cellAverage 𝒢) (timeOf J) E g G with hC0def
    change ‖comparisonC T' F' - D - C0‖ ≤ Cev * J ^ (-5 : ℝ)
    change ‖transfer S (tauOf J) (twoRes (Gz z₁) (Gz z₂)ᴴ) - transfer S (tauOf J) (twoRes G Gᴴ)‖ +
        ‖comparisonC T' F' - C0‖ + ‖formU S (tauOf J) T' - realU S (cellAverage 𝒢) (timeOf J) E g‖ ≤
      Ccf * J ^ (-6 : ℝ) at hc1
    change ‖D‖ ≤ Ccf * J ^ (-8 : ℝ) at hc2
    have hCcf0 : 0 ≤ Ccf := by
      by_contra hneg
      push Not at hneg
      have := mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos hJ0 (-8 : ℝ))
      linarith [norm_nonneg D]
    have hCc : ‖comparisonC T' F' - C0‖ ≤ Ccf * J ^ (-6 : ℝ) := by
      have h0 := norm_nonneg (transfer S (tauOf J) (twoRes (Gz z₁) (Gz z₂)ᴴ) - transfer S (tauOf J) (twoRes G Gᴴ))
      have h0' := norm_nonneg (formU S (tauOf J) T' - realU S (cellAverage 𝒢) (timeOf J) E g)
      linarith
    have e : comparisonC T' F' - D - C0 = (comparisonC T' F' - C0) - D := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h6 := mul_le_mul_of_nonneg_left hJ56 hCcf0
    have h8 := mul_le_mul_of_nonneg_left hJ58 hCcf0
    have hC5 := mul_le_mul_of_nonneg_right hCcf (Real.rpow_pos_of_pos hJ0 (-5 : ℝ)).le
    linarith

end QD.M9EventClaim
