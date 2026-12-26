module

public import QD.Defs.M9.Smoothing
public import QD.Statements.M7.Propagation
public import QD.Statements.M7.Longprofile

/-!
# Proposition 11.1 and Proposition 11.6 for the corrected matrix

proof of Lemma 14.16: "Conditionally on the input, use Proposition 11.1 for the corrected matrix on the
same increments up to `s_J`. Its comparison with the deterministic continuation gives the second line of (14.26) for the
antisymmetric part, and the same-sign estimate gives the third line. Proposition 11.6 gives the stated profiles since
`J ≥ J_-^{40}`, and changes each block by at most `J_-^{-1/4}`." Proposition 11.1 is used with no further family, so
that its constant does not depend on the profile order; Proposition 11.6 gives the profile only.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate ENNReal NNReal

namespace QD.M9Corrected

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The conclusions of the two propositions between the corrected input `H₀` at `s_{J_-}` and `H₁` at `s_J`, at the real
energy `E`, for the positive branches `g₀`, `g₁`, on the grid with averaging matrix `𝒬`. -/
def Out (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Cpr q₁ Jm J E Cdist C μ : ℝ) (Disp : ℝ → Prop)
    (H₀ H₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ g₁ : Λ → ℂ) : Prop :=
  let G₀ := shiftedResolvent H₀ S (timeOf Jm) (E : ℂ) g₀
  let G := shiftedResolvent H₁ S (timeOf J) (E : ℂ) g₁
  let m := mscBoundary E
  (∀ y z, matOpNorm (block (G - G₀) y z) ≤ Jm ^ (-(1 / 4 : ℝ)) ∧
    matOpNorm (block G y z) ≤ Jm ^ (25 : ℝ) * profile Cpr q₁ J y.1 z.1) ∧
  tauOf J * matOpNorm (twoRes G Gᴴ - walkKernel S (timeOf J) m (conj m)) ≤ Cdist * μ + C * Jm ^ (-0.1 : ℝ) ∧
  tauOf J * matOpNorm (twoRes G G - walkKernel S (timeOf J) m m) ≤ Cdist * (Jm / J) ^ 2 * μ + C * Jm ^ (-0.1 : ℝ) ∧
  IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) ∧
  relError S (tauOf J) (realT 𝒬 (timeOf J) E g₁) (twoRes G Gᴴ) ≤
    relError S (tauOf Jm) (realT 𝒬 (timeOf Jm) E g₀) (twoRes G₀ G₀ᴴ) + ENNReal.ofReal (C * Jm ^ (-0.1 : ℝ)) ∧
  (∀ ε, Disp ε → ∀ i : Fin 3,
    displacementError (tauOf J) 0 i (twoRes G Gᴴ) (walkKernel S (timeOf J) m (conj m)) ≤ ε) ∧
  matOpNorm (transfer S (tauOf J) (twoRes G Gᴴ) - continuedTransfer S Jm J (twoRes G₀ G₀ᴴ)) ≤ C * Jm ^ (-0.1 : ℝ)

lemma heightLength_timeOf {y : ℝ} (hy : 0 < y) : heightLength (1 - timeOf y) 0 = y := by
  rw [heightLength, timeOf, sub_sub_cancel, add_zero, ← Real.rpow_mul hy.le]
  norm_num

lemma heightLength_tauOf {y : ℝ} (hy : 0 < y) : heightLength (tauOf y) 0 = y := by
  rw [heightLength, tauOf, add_zero, ← Real.rpow_mul hy.le]
  norm_num

lemma timeOf_nonneg {y : ℝ} (hy : 1 ≤ y) : 0 ≤ timeOf y :=
  sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hy (by norm_num))

/-- **The two propositions for a Brownian interval started at `s_{J_-}`.** -/
lemma run (hP : QD.Propagation.Stmt) (hL : QD.Longprofile.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar)
    (hc12 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {Cpr Cgrid Cemp : ℝ} (hCpr : 1 ≤ Cpr)
    (hCgrid : 0 < Cgrid) (hCemp : 0 < Cemp) :
    ∃ qStar₀ : ℕ, ∀ k : ℕ, qStar₀ ≤ k → (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * k →
    ∀ kq : ℕ, (10 : ℝ) ^ (13 : ℕ) * ((k : ℝ) + 1) < kq →
    ∃ Cdist μ₀ : ℝ, 0 < Cdist ∧ 0 < μ₀ ∧ ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
    ∃ C : ℝ, 0 < C ∧ ∃ δf M₁ : ℝ → ℝ, (∀ ε, 0 < ε → 0 < δf ε) ∧ ∀ q₁ : ℕ, 1 ≤ q₁ →
    ∃ M₀ J₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ Jm : ℝ, J₀ ≤ Jm → ∀ J : ℝ, 1 ≤ Jm → Jm ^ (40 : ℝ) ≤ J →
    ∀ n : ℕ, M6.IsInitialSetup ν₀ Jm n M → J ≤ n →
    ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * Jm → ∀ E : ℝ, E ∈ Set.Icc a b →
    ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      IsBrownianInterval ℱ (walkMatrix c Λ) W H' (timeOf Jm).toNNReal (M7.finalTime n 0).toNNReal →
      (∀ ω, IsRangeOne (H' (timeOf Jm).toNNReal ω)) →
      P {ω | M6.InitialEstimateReal (walkMatrix c Λ) Cpr ν₀ Cemp kq Jm μ 𝒢 E (H' (timeOf Jm).toNNReal ω) ∧
          ¬ ((∃ g₁, IsPositiveBranch (H' (timeOf J).toNNReal ω) (walkMatrix c Λ) (timeOf J) E g₁) ∧
            ∀ g₀ g₁, IsPositiveBranch (H' (timeOf Jm).toNNReal ω) (walkMatrix c Λ) (timeOf Jm) E g₀ →
              IsPositiveBranch (H' (timeOf J).toNNReal ω) (walkMatrix c Λ) (timeOf J) E g₁ →
              Out (walkMatrix c Λ) (cellAverage 𝒢) Cpr q₁ Jm J E Cdist C μ
                (fun ε => 0 < ε ∧ μ ≤ δf ε ∧ M₁ ε ≤ M) (H' (timeOf Jm).toNNReal ω) (H' (timeOf J).toNNReal ω) g₀ g₁)} ≤
        ENNReal.ofReal (Real.exp (-(Jm ^ (0.00003 : ℝ)))) + ENNReal.ofReal (Real.exp (-(Jm ^ (0.00003 : ℝ)))) := by
  obtain ⟨Cdist, hCdist, qP, hP⟩ := hP cstar hc0 hc12 a b ha hab hb Cpr hCpr Cgrid hCgrid Cemp hCemp
  obtain ⟨CdistL, -, qL, hL⟩ := hL cstar hc0 hc12 a b ha hab hb Cpr hCpr Cgrid hCgrid Cemp hCemp
  refine ⟨max qP qL, fun k hk hk8 kq hkq => ?_⟩
  obtain ⟨CdP, hP⟩ := hP k ((le_max_left _ _).trans hk) hk8
  obtain ⟨CdL, hL⟩ := hL k ((le_max_right _ _).trans hk) hk8
  obtain ⟨μP, hμP, -, CfamP, hP⟩ := hP (max CdP 100) (le_max_left _ _) (le_max_right _ _) kq hkq
  obtain ⟨μL, hμL, -, CfamL, hL⟩ := hL (max CdL 100) (le_max_left _ _) (le_max_right _ _) kq hkq
  refine ⟨Cdist, min μP μL, hCdist, lt_min hμP hμL, fun ν₀ hν hν' => ?_⟩
  obtain ⟨C, hC, δf, M₁, hδf, hP⟩ := hP [] (fun F hF => by simp at hF) ν₀ hν hν'
  refine ⟨C, hC, δf, M₁, hδf, fun q₁ hq₁ => ?_⟩
  set q := max k (q₁ + 2) with hq
  set Cfam := max (max CdL 100) (CfamL q) with hCfam
  have hfur : ∀ F ∈ [(q, Cfam)], k ≤ F.1 ∧ max CdL 100 ≤ F.2 ∧ CfamL F.1 ≤ F.2 := by
    intro F hF
    rw [List.mem_singleton] at hF
    subst hF
    exact ⟨le_max_left _ _, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨CL, -, δL, M₁L, -, hL⟩ := hL [(q, Cfam)] hfur ν₀ hν hν'
  have hq2 : q₁ + 2 ≤ 2 * q := by
    have := le_max_right k (q₁ + 2)
    omega
  obtain ⟨M₀L, J₀L, hL⟩ := hL q₁ hq₁ q Cfam (List.mem_singleton_self _) hq2
  obtain ⟨M₀P, J₀P, hP⟩ := hP
  refine ⟨max M₀P M₀L, max J₀P J₀L, fun M hM Jm hJm J hJm1 hJm40 n hsetup hJn Λ _ hΛ c hc hdeg 𝒢 h𝒢 E hE μ hμ
    hμ' Ω mΩ P ℱ W hW H' hBI hrange => ?_⟩
  have hJ1 : 1 ≤ J := (Real.one_le_rpow hJm1 (by norm_num)).trans hJm40
  have hJmJ : Jm ≤ J := by
    have := Real.rpow_le_rpow_of_exponent_le hJm1 (show (1 : ℝ) ≤ 40 by norm_num)
    rw [Real.rpow_one] at this
    linarith
  have hJ0 : 0 < J := by linarith
  have hJm0 : 0 < Jm := by linarith
  have hn1 : (1 : ℝ) ≤ n := hJ1.trans hJn
  have hsJr : ((timeOf Jm).toNNReal : ℝ) = timeOf Jm := Real.coe_toNNReal _ (timeOf_nonneg hJm1)
  have hsr : ((timeOf J).toNNReal : ℝ) = timeOf J := Real.coe_toNNReal _ (timeOf_nonneg hJ1)
  have hsJs : (timeOf Jm).toNNReal ≤ (timeOf J).toNNReal := by
    rw [← NNReal.coe_le_coe, hsJr, hsr, timeOf, timeOf]
    have := Real.rpow_le_rpow_of_nonpos hJm0 hJmJ (show (-2 : ℝ) ≤ 0 by norm_num)
    linarith
  have hsFr : ((M7.finalTime n 0).toNNReal : ℝ) = M7.finalTime n 0 := by
    refine Real.coe_toNNReal _ ?_
    rw [M7.finalTime, ite_eq_left rfl]
    exact sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num))
  have hssF : (timeOf J).toNNReal ≤ (M7.finalTime n 0).toNNReal := by
    rw [← NNReal.coe_le_coe, hsr, hsFr, M7.finalTime, ite_eq_left rfl, timeOf]
    have := Real.rpow_le_rpow_of_nonpos hJ0 hJn (show (-2 : ℝ) ≤ 0 by norm_num)
    linarith
  have hU : (0 = (0 : ℝ) ∧ ∃ E' : ℝ, [(E : ℂ)] = [(E' : ℂ)]) ∨
      (0 < (0 : ℝ) ∧ M6.IsInitialParams Jm n [(E : ℂ)] ∧ ∀ z ∈ [(E : ℂ)], z.im = 0) := Or.inl ⟨rfl, E, rfl⟩
  have hUre : ∀ z ∈ [(E : ℂ)], z.re ∈ Set.Icc a b := fun z hz => by
    rw [List.mem_singleton] at hz
    rw [hz, Complex.ofReal_re]
    exact hE
  have hmP := hP M ((le_max_left _ _).trans hM) Jm ((le_max_left _ _).trans hJm) n hsetup Λ hΛ c hc hdeg 𝒢 h𝒢 0
    [(E : ℂ)] hU hUre μ hμ (hμ'.trans (min_le_left _ _)) Ω mΩ P ℱ W hW _ _ hsJr hsFr H' hBI hrange _ le_rfl
    (hsJs.trans hssF)
  have hmL := hL M ((le_max_right _ _).trans hM) Jm ((le_max_right _ _).trans hJm) n hsetup Λ hΛ c hc hdeg 𝒢 h𝒢 0
    [(E : ℂ)] hU hUre μ hμ (hμ'.trans (min_le_right _ _)) Ω mΩ P ℱ W hW _ _ hsJr hsFr H' hBI hrange _ le_rfl
    (hsJs.trans hssF)
  dsimp only at hmP hmL
  have hmP' := hmP Set.univ MeasurableSet.univ
  have hmL' := hmL Set.univ MeasurableSet.univ
  have : IsProbabilityMeasure P := hW.1
  rw [measure_univ, mul_one, Set.univ_inter] at hmP' hmL'
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add hmP' hmL'))
  obtain ⟨hinit, hnot⟩ := hω
  have hInit : (if (0 : ℝ) = 0 then ∃ E' : ℝ, [(E : ℂ)] = [(E' : ℂ)] ∧
      M6.InitialEstimateReal (walkMatrix c Λ) Cpr ν₀ Cemp kq Jm μ 𝒢 E' (H' (timeOf Jm).toNNReal ω)
      else M6.InitialEstimateUpper (walkMatrix c Λ) Cpr ν₀ Cemp kq Jm μ 𝒢 [(E : ℂ)] (H' (timeOf Jm).toNNReal ω)) := by
    rw [ite_eq_left rfl]
    exact ⟨E, rfl, hinit⟩
  by_contra hout
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_or] at hout
  obtain ⟨hgP, hgL⟩ := hout
  have hgoodP := not_not.1 fun h => hgP ⟨hInit, h⟩
  have hgoodL := not_not.1 fun h => hgL ⟨hInit, h⟩
  refine hnot ⟨?_, fun g₀ g₁ hbr₀ hbr₁ => ?_⟩
  · obtain ⟨hex, -⟩ := hgoodP
    obtain ⟨g, hg⟩ := hex _ hsJs hssF E (List.mem_singleton_self _)
    rcases hg with hg | hg
    · exact absurd hg.1 (by rw [Complex.ofReal_im]; exact lt_irrefl 0)
    · have h2 := hg.2
      rw [hsr, Complex.ofReal_re] at h2
      exact ⟨g, h2⟩
  have hBr : ∀ (u : ℝ≥0) (g' : Λ → ℂ), IsPositiveBranch (H' u ω) (walkMatrix c Λ) u E g' →
      ∀ z ∈ [(E : ℂ)], M4.IsStabilityBranch (H' u ω) (walkMatrix c Λ) u z ((fun _ => g') z) := by
    intro u g' hg z hz
    rw [List.mem_singleton] at hz
    subst hz
    exact Or.inr ⟨Complex.ofReal_im E, by rwa [Complex.ofReal_re]⟩
  have hbr₁' : IsPositiveBranch (H' (timeOf J).toNNReal ω) (walkMatrix c Λ) (timeOf J).toNNReal E g₁ := by rwa [hsr]
  have hbr₀' : IsPositiveBranch (H' (timeOf Jm).toNNReal ω) (walkMatrix c Λ) (timeOf Jm).toNNReal E g₀ := by
    rwa [hsJr]
  have hE1 : (E : ℂ) ∈ [(E : ℂ)] := List.mem_singleton_self _
  have hmsc : (if 0 < (E : ℂ).im then scStieltjes E else mscBoundary (E : ℂ).re) = mscBoundary E := by
    rw [Complex.ofReal_im, ite_eq_right (lt_irrefl _), Complex.ofReal_re]
  have hmscl : (if 0 < (E : ℂ).im then scStieltjes (conj (E : ℂ)) else conj (mscBoundary (E : ℂ).re)) =
      conj (mscBoundary E) := by
    rw [Complex.ofReal_im, ite_eq_right (lt_irrefl _), Complex.ofReal_re]
  have hsτ : 1 - timeOf J = tauOf J := sub_sub_cancel 1 _
  have hsτm : 1 - timeOf Jm = tauOf Jm := sub_sub_cancel 1 _
  have hJ40 : Jm ^ (40 : ℝ) ≤ heightLength (1 - ((timeOf J).toNNReal : ℝ)) 0 := by
    rw [hsr, heightLength_timeOf hJ0]
    exact hJm40
  obtain ⟨-, -, hblk, hcl⟩ := hgoodP
  obtain ⟨-, -, hfar⟩ := hgoodL
  have hblk' := hblk _ _ le_rfl hsJs hssF (fun _ => g₀) (fun _ => g₁) (hBr _ g₀ hbr₀') (hBr _ g₁ hbr₁') E hE1
  have hfar' := hfar _ _ le_rfl hsJs hssF (fun _ => g₀) (fun _ => g₁) (hBr _ g₀ hbr₀') (hBr _ g₁ hbr₁') E hE1
  have hcl' := hcl _ hsJs hssF (fun _ => g₀) (fun _ => g₁) (fun _ => g₀) (hBr _ g₀ hbr₀') (hBr _ g₁ hbr₁')
    (hBr _ g₀ hbr₀')
  obtain ⟨hdist, -, hreal, -, hdisp, -, hcont⟩ := hcl'
  obtain ⟨hopp, hsame⟩ := hdist E hE1 E hE1
  obtain ⟨-, hunit, -, hrel⟩ := hreal rfl E rfl
  obtain ⟨-, -, -, -, hcr⟩ := hcont hsJs E hE1 E hE1
  obtain ⟨-, -, herr⟩ := hcr rfl
  have hC0 : 0 ≤ C * Jm ^ (-0.1 : ℝ) := mul_nonneg hC.le (Real.rpow_nonneg hJm0.le _)
  simp only [hmsc, hmscl, hsr, hsJr, hsτ, hsτm] at hopp hsame hunit hrel hdisp herr
  refine ⟨fun y z => ⟨?_, ?_⟩, ?_, ?_, hunit, hrel, fun ε hε i => ?_, ?_⟩
  · have h7 := (hblk' y z).2
    rw [hsr, hsJr] at h7
    exact h7
  · have h6 := (hfar' y z).2.2 hJ40
    rw [hsr, heightLength_timeOf hJ0] at h6
    exact h6
  · rw [distFromWalk, distOpp] at hopp
    have h1 := (le_add_right (le_add_left le_rfl)).trans hopp
    have hsp : specGap (E : ℂ) (conj (E : ℂ)) = 0 := by
      rw [specGap, Complex.conj_ofReal, sub_self, zero_div]
    rw [hsp, norm_zero, add_zero, ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hCdist.le hμ.le) hC0)] at h1
    rw [hsτ] at h1
    exact h1
  · rw [distSame, add_zero, heightLength_tauOf hJm0, heightLength_tauOf hJ0] at hsame
    exact hsame
  · have h5 := hdisp ε hε.1 hε.2.1 hε.2.2 (by rw [heightLength_tauOf hJ0]; exact hJm40) E hE1 i
    simp only [hmsc, hmscl] at h5
    exact h5
  · have h5 := (le_add_self.trans le_add_self).trans herr
    rw [heightLength_tauOf hJm0, ENNReal.ofReal_le_ofReal_iff hC0, hsτ] at h5
    rw [continuedTransfer]
    exact h5

end QD.M9Corrected
