module

public import QD.Defs.M6.Initial
public import QD.Defs.M9.Smoothing
public import QD.Proofs.M9Selection.Relax
public import QD.Lib.Semicircle

/-!
# Lemma 14.6: the tested inequalities at one parameter, and their relaxation

`QD.M9Selection.UpperPasses` and `RealPasses` name the two families of conjuncts of the tested family of the statement (one list `U` of upper
parameters, resp. one real energy `E`), with their thresholds as variables. Here: they imply
the initial estimate of Definition 10.2 with any `μ₀ ≥ μ, σ, ρ`, and they survive, with the relaxed thresholds, the changes bounded by
`e` in Proposition 12.3 (proof of Lemma 14.6).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ENNReal ComplexConjugate ComplexOrder

namespace QD.M9Selection

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The tested inequalities at the upper parameters `U`. -/
def UpperPasses (S : Matrix Λ Λ ℝ) (𝒢 : Finpartition Λ) (Cpr Cemp q₀ J : ℝ) (U : List ℂ) (R μ δ : ℝ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∃ gU : ℂ → Λ → ℂ, (∀ z ∈ U, IsUpperSolution H S (timeOf J) z (gU z)) ∧
    (∀ z ∈ U, CrudeBoundsCore Cpr q₀ J R H (shiftedResolvent H S (timeOf J) z (gU z))) ∧
    (∀ z ∈ U, ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast J Q →
      ExcessesAtMost Cemp μ Q (shiftedResolvent H S (timeOf J) z (gU z)) (gU z)) ∧
    (∀ z₁ ∈ U, ∀ z₂ ∈ U,
      distFromWalk S (cellAverage 𝒢) (timeOf J) z₁ (conj z₂) (scStieltjes z₁) (scStieltjes (conj z₂)) (gU z₁)
          (fun x => conj (gU z₂ x))
          (twoRes (shiftedResolvent H S (timeOf J) z₁ (gU z₁)) (shiftedResolvent H S (timeOf J) z₂ (gU z₂))ᴴ) ≤
        ENNReal.ofReal μ ∧
      distSame (tauOf J) z₁.im
          (twoRes (shiftedResolvent H S (timeOf J) z₁ (gU z₁)) (shiftedResolvent H S (timeOf J) z₂ (gU z₂)))
          (walkKernel S (timeOf J) (scStieltjes z₁) (scStieltjes z₂)) ≤ μ) ∧
    ∀ z ∈ U, ∀ i, displacementError (tauOf J) z.im i
        (twoRes (shiftedResolvent H S (timeOf J) z (gU z)) (shiftedResolvent H S (timeOf J) z (gU z))ᴴ)
        (walkKernel S (timeOf J) (scStieltjes z) (scStieltjes (conj z))) ≤ δ

/-- The tested inequalities at the real energy `E`, with the additional ones when `ext`. -/
def RealPasses (S : Matrix Λ Λ ℝ) (𝒢 : Finpartition Λ) (Cpr Cemp q₀ J : ℝ) (ext : Bool) (Jp E : ℝ)
    (R μ σ ρ δ a κ : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∃ g : Λ → ℂ, IsPositiveBranch H S (timeOf J) E g ∧
    CrudeBoundsCore Cpr q₀ J R H (shiftedResolvent H S (timeOf J) (E : ℂ) g) ∧
    (∀ Q ⊆ Λ, IsBoxWithSidesAtLeast J Q → ExcessesAtMost Cemp μ Q (shiftedResolvent H S (timeOf J) (E : ℂ) g) g) ∧
    distSame (tauOf J) 0
        (twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) g) (shiftedResolvent H S (timeOf J) (E : ℂ) g))
        (walkKernel S (timeOf J) (mscBoundary E) (mscBoundary E)) ≤ σ ∧
    IsUnit (1 + ((tauOf J : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) g) (shiftedResolvent H S (timeOf J) (E : ℂ) g)ᴴ *
        (1 - cplx S))) ∧
    relError S (tauOf J) (realT (cellAverage 𝒢) (timeOf J) E g)
        (twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) g) (shiftedResolvent H S (timeOf J) (E : ℂ) g)ᴴ) ≤
      ENNReal.ofReal ρ ∧
    (∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ μ) ∧
    (∀ i, displacementError (tauOf J) 0 i
        (twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) g) (shiftedResolvent H S (timeOf J) (E : ℂ) g)ᴴ)
        (walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤ δ) ∧
    (ext = true → RegularG2 S Cemp J E a H g ∧
      IsUnit (1 - ((timeOf Jp - timeOf J : ℝ) : ℂ) •
        (twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) g) (shiftedResolvent H S (timeOf J) (E : ℂ) g)ᴴ * cplx S)) ∧
      matOpNorm (continuedTransfer S J Jp
          (twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) g) (shiftedResolvent H S (timeOf J) (E : ℂ) g)ᴴ) -
        (continuedTransfer S J Jp
          (twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) g) (shiftedResolvent H S (timeOf J) (E : ℂ) g)ᴴ))ᵀ) ≤ κ)

/-- The tested family of the statement: the input is Hermitian of range one and passes the inequalities at every prescribed list
of upper parameters and at every prescribed energy. -/
def Passes (S : Matrix Λ Λ ℝ) (𝒢 : Finpartition Λ) (Cpr Cemp q₀ J : ℝ) (ext : Bool) (Jp : ℝ) (Us : List (List ℂ))
    (Es : List ℝ) (R μ σ ρ δ a κ : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  H.IsHermitian ∧ IsRangeOne H ∧ (∀ U ∈ Us, UpperPasses S 𝒢 Cpr Cemp q₀ J U R μ δ H) ∧
    ∀ E ∈ Es, RealPasses S 𝒢 Cpr Cemp q₀ J ext Jp E R μ σ ρ δ a κ H

variable {S : Matrix Λ Λ ℝ} {𝒢 : Finpartition Λ} {Cpr ν₀ Cemp q₀ J μ₀ R R' μ μ' σ σ' ρ ρ' δ δ' e : ℝ}
  {H H₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

lemma upper_init {U : List ℂ} (h : UpperPasses S 𝒢 Cpr Cemp q₀ J U R μ δ H) (hH : H.IsHermitian) (hr : IsRangeOne H)
    (hp : ∀ x y : Λ, 0 ≤ profile Cpr q₀ J x.1 y.1) (hR0 : 0 < R) (hR : R ≤ J ^ ν₀) (hμ : μ ≤ μ₀) (hδ : δ ≤ 1 / 4) :
    M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ₀ 𝒢 U H := by
  obtain ⟨gU, hsol, hcr, hex, hpair, hdisp⟩ := h
  exact ⟨hH, hr, gU, hsol, fun z hz => crude_mono (hcr z hz) hp hR0 hR,
    fun z hz Q hQ hb => ⟨(hex z hz Q hQ hb).1.trans hμ, (hex z hz Q hQ hb).2.trans hμ⟩,
    fun z₁ h1 z₂ h2 => ⟨(hpair z₁ h1 z₂ h2).1.trans (ENNReal.ofReal_le_ofReal hμ), (hpair z₁ h1 z₂ h2).2.trans hμ⟩,
    fun z hz i => (hdisp z hz i).trans hδ⟩

lemma real_init {ext : Bool} {Jp E a κ : ℝ} (h : RealPasses S 𝒢 Cpr Cemp q₀ J ext Jp E R μ σ ρ δ a κ H)
    (hH : H.IsHermitian) (hr : IsRangeOne H) (hp : ∀ x y : Λ, 0 ≤ profile Cpr q₀ J x.1 y.1) (hR0 : 0 < R)
    (hR : R ≤ J ^ ν₀) (hμ : μ ≤ μ₀) (hσ : σ ≤ μ₀) (hρ : ρ ≤ μ₀) (hδ : δ ≤ 1 / 4) :
    M6.InitialEstimateReal S Cpr ν₀ Cemp q₀ J μ₀ 𝒢 E H := by
  obtain ⟨g, hg, hcr, hex, hsame, hunit, hrel, hrms, hdisp, -⟩ := h
  exact ⟨hH, hr, g, hg, crude_mono hcr hp hR0 hR,
    fun Q hQ hb => ⟨(hex Q hQ hb).1.trans hμ, (hex Q hQ hb).2.trans hμ⟩, hsame.trans hσ, hunit,
    hrel.trans (ENNReal.ofReal_le_ofReal hρ), fun Q hQ => (hrms Q hQ).trans hμ, fun i => (hdisp i).trans hδ⟩

lemma upper_relax {U : List ℂ} {η : ℝ} (h : UpperPasses S 𝒢 Cpr Cemp q₀ J U R μ δ H) (hη : 0 ≤ η)
    (hηz : ∀ z ∈ U, z.im = η) (hτ : 0 ≤ tauOf J) (hp : ∀ x y : Λ, 0 ≤ profile Cpr q₀ J x.1 y.1) (he : 0 < e)
    (hR : R + e ≤ R') (hRi : R'⁻¹ + e ≤ R⁻¹) (hμ : μ + e ≤ μ') (hδ : δ + e ≤ δ')
    (hex' : ∀ z ∈ U, ∃ g' : Λ → ℂ, IsUpperSolution H₂ S (timeOf J) z g')
    (hch : ∀ gU gU' : ℂ → Λ → ℂ, (∀ z ∈ U, IsUpperSolution H S (timeOf J) z (gU z)) →
      (∀ z ∈ U, IsUpperSolution H₂ S (timeOf J) z (gU' z)) →
      (∀ z ∈ U,
        let G := shiftedResolvent H S (timeOf J) z (gU z)
        let G₂ := shiftedResolvent H₂ S (timeOf J) z (gU' z)
        |matOpNorm H₂ - matOpNorm H| ≤ e ∧
        (∀ x, ‖gU' z x - gU z x‖ ≤ e) ∧
        (∀ x y, matOpNorm (block (G₂ - G) x y) ≤ e * profile Cpr q₀ J x.1 y.1) ∧
        (∀ x, matOpNorm (matImPart (block G₂ x x) - matImPart (block G x x)) ≤ e) ∧
        (∀ Q ⊆ Λ, IsBoxWithSidesAtLeast J Q →
          |excessNorm Q Cemp (fun x => matOpNorm (block G₂ x x)) -
              excessNorm Q Cemp (fun x => matOpNorm (block G x x))| ≤ e ∧
          |excessNorm Q Cemp (fun x => ((gU' z x).im)⁻¹) - excessNorm Q Cemp (fun x => ((gU z x).im)⁻¹)| ≤ e) ∧
        (∀ i : Fin 3,
          |displacementError (tauOf J) z.im i (twoRes G₂ G₂ᴴ)
              (walkKernel S (timeOf J) (scStieltjes z) (conj (scStieltjes z))) -
            displacementError (tauOf J) z.im i (twoRes G Gᴴ)
              (walkKernel S (timeOf J) (scStieltjes z) (conj (scStieltjes z)))| ≤ e)) ∧
      ∀ z₁ ∈ U, ∀ z₂ ∈ U,
        distOpp S (cellAverage 𝒢) (tauOf J) (specGap z₁ (conj z₂))
            (vStarPair (scStieltjes z₁) (scStieltjes (conj z₂))) (traceGap (gU' z₁) fun x => conj (gU' z₂ x))
            (twoRes (shiftedResolvent H₂ S (timeOf J) z₁ (gU' z₁)) (shiftedResolvent H₂ S (timeOf J) z₂ (gU' z₂))ᴴ)
            (traceGap (gU z₁) fun x => conj (gU z₂ x))
            (twoRes (shiftedResolvent H S (timeOf J) z₁ (gU z₁)) (shiftedResolvent H S (timeOf J) z₂ (gU z₂))ᴴ) ≤
          ENNReal.ofReal e ∧
        distSame (tauOf J) η
            (twoRes (shiftedResolvent H₂ S (timeOf J) z₁ (gU' z₁)) (shiftedResolvent H₂ S (timeOf J) z₂ (gU' z₂)))
            (twoRes (shiftedResolvent H S (timeOf J) z₁ (gU z₁)) (shiftedResolvent H S (timeOf J) z₂ (gU z₂))) ≤ e) :
    UpperPasses S 𝒢 Cpr Cemp q₀ J U R' μ' δ' H₂ := by
  classical
  obtain ⟨gU, hsol, hcr, hex, hpair, hdisp⟩ := h
  have hch' : ∀ z, ∃ g' : Λ → ℂ, z ∈ U → IsUpperSolution H₂ S (timeOf J) z g' := by
    intro z
    by_cases hz : z ∈ U
    · obtain ⟨g', hg'⟩ := hex' z hz
      exact ⟨g', fun _ => hg'⟩
    · exact ⟨0, fun h' => absurd h' hz⟩
  choose gU' hgU' using hch'
  obtain ⟨hch1, hch2⟩ := hch gU gU' hsol hgU'
  have h1τ : 1 - timeOf J = tauOf J := by
    unfold timeOf tauOf
    ring
  refine ⟨gU', hgU', fun z hz => ?_, fun z hz Q hQ hbox => ?_, fun z₁ h1 z₂ h2 => ?_, fun z hz i => ?_⟩
  · obtain ⟨c1, -, c3, c4, -, -⟩ := hch1 z hz
    exact crude_relax (hcr z hz) c1 c3 c4 hp he hR hRi
  · obtain ⟨-, -, -, -, c5, -⟩ := hch1 z hz
    exact excess_relax (hex z hz Q hQ hbox) (c5 Q hQ hbox).1 (c5 Q hQ hbox).2 hμ
  · obtain ⟨q1, q2⟩ := hpair z₁ h1 z₂ h2
    obtain ⟨p1, p2⟩ := hch2 z₁ h1 z₂ h2
    have hz0 : 0 ≤ z₁.im := by
      rw [hηz z₁ h1]
      exact hη
    have hμ0 : 0 ≤ μ := le_trans (mul_nonneg (add_nonneg hτ hz0) (norm_nonneg _)) q2
    refine ⟨distFromWalk_relax h1τ hτ q1 p1 hμ0 he.le hμ, ?_⟩
    rw [← hηz z₁ h1] at p2
    refine (QD.Lib.distSame_triangle (add_nonneg hτ hz0) _
      (twoRes (shiftedResolvent H S (timeOf J) z₁ (gU z₁)) (shiftedResolvent H S (timeOf J) z₂ (gU z₂))) _).trans ?_
    exact (add_le_add p2 q2).trans (by linarith)
  · obtain ⟨-, -, -, -, -, c6⟩ := hch1 z hz
    have h6 := (abs_le.1 (c6 i)).2
    rw [← QD.Lib.Semicircle.scStieltjes_conj] at h6
    have h' := hdisp z hz i
    linarith

lemma real_relax {ext : Bool} {Jp E a a' κ κ' C : ℝ} (h : RealPasses S 𝒢 Cpr Cemp q₀ J ext Jp E R μ σ ρ δ a κ H)
    (hJ : 0 < J) (hJp : J ≤ Jp) (hp : ∀ x y : Λ, 0 ≤ profile Cpr q₀ J x.1 y.1) (hp1 : ∀ x : Λ, profile Cpr q₀ J x.1 x.1 = 1)
    (he : 0 < e) (hR0 : 0 < R) (hR : R + e ≤ R') (hRi : R'⁻¹ + e ≤ R⁻¹) (hμ : μ + e ≤ μ') (hσ : σ + e ≤ σ') (hρ0 : 0 ≤ ρ)
    (hρ : ρ + e ≤ ρ') (hδ : δ + e ≤ δ') (ha : a + e ≤ a') (ha' : a + e / R'⁻¹ ^ 2 ≤ a') (hκ : κ + 2 * (C * e) ≤ κ')
    (hex' : ∃ g' : Λ → ℂ, IsPositiveBranch H₂ S (timeOf J) E g')
    (hch : ∀ g g' : Λ → ℂ, IsPositiveBranch H S (timeOf J) E g → IsPositiveBranch H₂ S (timeOf J) E g' →
      let G := shiftedResolvent H S (timeOf J) (E : ℂ) g
      let G₂ := shiftedResolvent H₂ S (timeOf J) (E : ℂ) g'
      let X := twoRes G Gᴴ
      let X' := twoRes G₂ G₂ᴴ
      (|matOpNorm H₂ - matOpNorm H| ≤ e ∧
        (∀ x, ‖g' x - g x‖ ≤ e) ∧
        (∀ x y, matOpNorm (block (G₂ - G) x y) ≤ e * profile Cpr q₀ J x.1 y.1) ∧
        (∀ x, matOpNorm (matImPart (block G₂ x x) - matImPart (block G x x)) ≤ e) ∧
        (∀ Q ⊆ Λ, IsBoxWithSidesAtLeast J Q →
          |excessNorm Q Cemp (fun x => matOpNorm (block G₂ x x)) -
              excessNorm Q Cemp (fun x => matOpNorm (block G x x))| ≤ e ∧
          |excessNorm Q Cemp (fun x => ((g' x).im)⁻¹) - excessNorm Q Cemp (fun x => ((g x).im)⁻¹)| ≤ e) ∧
        (∀ i : Fin 3,
          |displacementError (tauOf J) (E : ℂ).im i X'
              (walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E))) -
            displacementError (tauOf J) (E : ℂ).im i X
              (walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E)))| ≤ e)) ∧
      IsUnit (1 + (tauOf J : ℂ) • (X' * (1 - cplx S))) ∧
      relError S (tauOf J) (realT (cellAverage 𝒢) (timeOf J) E g') X' ≤
        relError S (tauOf J) (realT (cellAverage 𝒢) (timeOf J) E g) X + ENNReal.ofReal e ∧
      (∀ Q ∈ 𝒢.parts, |rmsDeviation Q g' (mscBoundary E) - rmsDeviation Q g (mscBoundary E)| ≤ e) ∧
      distSame (tauOf J) 0 (twoRes G₂ G₂) (twoRes G G) ≤ e ∧
      ∀ τ' : ℝ, 0 < τ' → τ' ≤ tauOf J →
        IsUnit (1 - ((tauOf J - τ' : ℝ) : ℂ) • (X' * cplx S)) ∧
        matOpNorm (transfer S τ' (continuation S (tauOf J - τ') X') - transfer S τ' (continuation S (tauOf J - τ') X)) ≤
          C * e) :
    RealPasses S 𝒢 Cpr Cemp q₀ J ext Jp E R' μ' σ' ρ' δ' a' κ' H₂ := by
  obtain ⟨g, hg, hcr, hex, hsame, -, hrel, hrms, hdisp, hext⟩ := h
  obtain ⟨g', hg'⟩ := hex'
  obtain ⟨⟨c1, c2, c3, c4, c5, c6⟩, hu, hre, hrmsc, hsm, hcont⟩ := hch g g' hg hg'
  have hτ : 0 ≤ tauOf J := Real.rpow_nonneg hJ.le _
  have hR'0 : 0 < R' := by linarith
  have hcr' := crude_relax hcr c1 c3 c4 hp he hR hRi
  refine ⟨g', hg', hcr', fun Q hQ hb => ?_, ?_, hu, ?_, fun Q hQ => ?_, fun i => ?_, fun hx => ?_⟩
  · exact excess_relax (hex Q hQ hb) (c5 Q hQ hb).1 (c5 Q hQ hb).2 hμ
  · refine (QD.Lib.distSame_triangle (add_nonneg hτ le_rfl) _
      (twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) g) (shiftedResolvent H S (timeOf J) (E : ℂ) g)) _).trans ?_
    exact (add_le_add hsm hsame).trans (by linarith)
  · refine hre.trans ((add_le_add hrel le_rfl).trans ?_)
    rw [← ENNReal.ofReal_add hρ0 he.le]
    exact ENNReal.ofReal_le_ofReal hρ
  · have h1 := (abs_le.1 (hrmsc Q hQ)).2
    have h2 := hrms Q hQ
    linarith
  · have h1 := (abs_le.1 (c6 i)).2
    have h2 := hdisp i
    rw [Complex.ofReal_im] at h1
    linarith
  · obtain ⟨hG2, -, hk⟩ := hext hx
    have hlo : ∀ (x : Λ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b : Λ → ℂ), IsPositiveBranch A S (timeOf J) E b →
        CrudeBoundsCore Cpr q₀ J R' A (shiftedResolvent A S (timeOf J) (E : ℂ) b) → R'⁻¹ ≤ (b x).im :=
      fun x A b hb hcb => le_im_of_posSemidef (pos_of_positiveBranch hg x) (hcb.2.1 x).1 (hb.2.1.2 x)
    have hcrR : CrudeBoundsCore Cpr q₀ J R' H (shiftedResolvent H S (timeOf J) (E : ℂ) g) :=
      crude_mono hcr hp hR0 (by linarith)
    have hτp : 0 < tauOf Jp := Real.rpow_pos_of_pos (lt_of_lt_of_le hJ hJp) _
    have hτle : tauOf Jp ≤ tauOf J := Real.rpow_le_rpow_of_nonpos hJ hJp (by norm_num)
    have htime : timeOf Jp - timeOf J = tauOf J - tauOf Jp := by
      unfold timeOf tauOf
      ring
    obtain ⟨u2, hF⟩ := hcont (tauOf Jp) hτp hτle
    rw [← htime] at u2 hF
    refine ⟨regularG2_relax hG2 he.le c2 (fun x => (c3 x x).trans_eq (by rw [hp1 x, mul_one])) (inv_pos.2 hR'0)
      (fun x => hlo x H g hg hcrR) (fun x => hlo x H₂ g' hg' hcr') ha ha', u2, ?_⟩
    exact (norm_sub_transpose_le hk hF).trans hκ

end QD.M9Selection
