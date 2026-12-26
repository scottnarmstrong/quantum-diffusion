module

public import QD.Proofs.PHomresp.CoreU
public import QD.Proofs.PHomresp.Fields
public import QD.Proofs.PHomresp.DecayApp

/-!
# Proposition 16.3: the three bounds on one good sample

`det_resid`, `det_u`, `det_mass`: on a sample where the conclusions of the inputs hold (coercivity and boundedness of `B^Λ`,
Lemma 16.7, the kernel of `B_J`, the correctors and (16.30), (16.31) on the cells, `CommutatorClaim`,
Lemma 16.5, the weak equation, and the decay of `ū`), the residual is at most `resErr · tnorm` and the three bounds of
(the response bounds) hold with the explicit errors `errU`, `errM`.
-/

@[expose] public section

open scoped ComplexConjugate Matrix

namespace QD.PHomresp

open QD.Lib.ResponseWeight


variable {M : ℕ}

/-- The error of the first bound. -/
noncomputable def errU (cst r J εI CA Rc δ Cc κ Cb Pu K ρ : ℝ) (ℓ : ℕ) (ζ : ℂ) : ℝ :=
  3 * (2 * resErr (2 ^ 3 * Cb * Pu) r J 1 εI (CA * Rc + 1) CA (CA * Rc) δ Cc CA ((9 * 1 + ‖ζ‖ * |ρ|) * (2 ^ 3 * Cb * Pu))
      (CA * Rc + J * CA) κ (2 ^ 10 * (K * (1 + K) ^ 10) * (3 * ℓ / r)) (‖ζ‖ * (2 ^ 3 * Cb * Pu) + K * (1 + K) ^ 10) εI
      (CA * Rc) δ ζ / min (cst / 2) (ζ.re / 2) +
    2 ^ 11 * (2 ^ 3 * Cb * Pu) * (CA * Rc + J * CA) / r + 6 * Pu / r) +
  6 * (2 ^ 10 * Pu * (3 * ℓ / r)) * √(2 ^ 10 * κ)

/-- The error of the mass averages. -/
noncomputable def errM (r εI CA Rc δ Pu K ρ : ℝ) : ℝ :=
  27 * (εI * (2 * K * Pu)) + 27 * (3 * 2 ^ 15 * (2 * K * Pu) * (CA * Rc) / r) + 27 * (2 ^ 5 * (2 * K * Pu) * δ) +
    |ρ| * (2 * (2 * K + 5) ^ 3 * (2 * K * Pu) / r)

lemma norm_sub_ofReal_of_im {z : ℂ} (hz : z.im = 0) (m : ℝ) : ‖z - (m : ℂ)‖ = |z.re - m| := by
  have e : z - (m : ℂ) = ((z.re - m : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hz]
  rw [e, Complex.norm_real, Real.norm_eq_abs]

/-- **The residual on one sample.** -/
theorem det_resid (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (a₀ : Site) (n : ℕ) (r : ℝ) (ℓ : ℕ)
    (hc : IsCubeCenteredNear 0 n (cube a₀ n)) (hJ : 1 ≤ J) (hr : 1 ≤ r) (hℓ : 3 * (ℓ : ℝ) ≤ r)
    (hgeo1 : 3 * (2 * (⌈J ^ (150 : ℝ)⌉₊ : ℝ) + 20 * (⌈J ^ (101 : ℝ)⌉₊ : ℝ)) ≤ r)
    (hgeo2 : 2 * r ^ 2 + J ^ (102 : ℝ) + 4 ≤ (n : ℝ) / 2)
    (Qc : EdgeScalarField Site → ℝ) (Bc : LinearMap.BilinForm ℝ (EdgeScalarField Site)) (hQc : ∀ p, Qc p = Bc p p)
    {cst : ℝ} (hcst : 0 < cst)
    (hell : ∀ p, cst / 2 * cubeNorm (cube a₀ n) p ^ 2 ≤ polarize Qc p p ∧ polarize Qc p p ≤ 2 * cubeNorm (cube a₀ n) p ^ 2)
    {εI : ℝ} (hεI : 0 ≤ εI)
    (hint : ∀ P P' : EdgeScalarField Site,
      (∀ x c, P x c ≠ 0 → x ∈ cube a₀ n ∧ ∀ y : Site, y ∉ cube a₀ n → J ^ (102 : ℝ) ≤ (supDist x y : ℝ)) →
      (∀ x c, P' x c ≠ 0 → x ∈ cube a₀ n) →
      |polarize Qc P' P - statFormB sol E J ω P' P| ≤ εI * cubeNorm (cube a₀ n) P' * fnorm P)
    (υ : cube a₀ n → ℝ)
    (hmassI : ∀ x : cube a₀ n, (x.1 ∈ cube a₀ n ∧ ∀ y : Site, y ∉ cube a₀ n → J ^ (102 : ℝ) ≤ (supDist x.1 y : ℝ)) →
      |(transposeSum (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ) x).re - auxMass sol E J ω x.1| ≤ εI)
    (hs : ∀ x a y b, statKernel sol E J ω x a y b = statKernel sol E J ω y b x a)
    (hrange : ∀ x a y b, J ^ (101 : ℝ) < (supDist x y : ℝ) → statKernel sol E J ω x a y b = 0)
    (hcov : ∀ z x a y b, statKernel sol E J (inputShift z ω) x a y b = statKernel sol E J ω (x + z) a (y + z) b)
    (hcovm : ∀ z x, auxMass sol E J (inputShift z ω) x = auxMass sol E J ω (x + z))
    (v w : Fin 3 → Input M → ℝ) (Sig : Fin 3 → Input M → Fin 3 → Fin 3 → ℝ) (Sig₀ : Input M → Fin 3 → ℝ)
    (Y : Fin 3 → Input M → Option (Fin 3) → ℝ) (Y₀ : Input M → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ)
    (ha : ∀ i j, |A i j| ≤ 1)
    (hSig : ∀ i ω' k l, Sig i ω' k l = -Sig i ω' l k)
    (hres : ∀ i ω' c, statApply sol E J (ptOf v w i) ω' c = mainRes A Sig i ω' c + Y i ω' c)
    (hmass : ∀ ω', auxMass sol E J ω' 0 - ρ = fieldDiv inputShift Sig₀ ω' + Y₀ ω')
    {CA Rc δ : ℝ} (hRc : 0 < Rc)
    (hAvg : ∀ Q : Finset Site, IsBoxWithSidesAtLeast (J ^ (125 : ℝ)) Q →
      (∑ i : Fin 3, (boxRms Q (fun x => ptOf v w i (inputShift x ω)) +
          Rc⁻¹ * boxRms Q (fun x (_ : Unit) => v i (inputShift x ω)))) +
        (boxRms Q (fun x (_ : Unit) => Y₀ (inputShift x ω)) + Rc⁻¹ * boxRms Q (fun x => Sig₀ (inputShift x ω))) +
        (∑ i : Fin 3, (boxRms Q (fun x => Y i (inputShift x ω)) +
          Rc⁻¹ * boxRms Q (fun x (kl : Fin 3 × Fin 3) => Sig i (inputShift x ω) kl.1 kl.2))) ≤ CA)
    (Pt : Finpartition (cube a₀ n)) (hPt : IsCellPartition ⌈J ^ (150 : ℝ)⌉₊ Pt)
    (hsmall : ∀ Q ∈ Pt.parts,
      boxRms Q (fun x (_ : Unit) => Y₀ (inputShift x ω)) + ∑ i : Fin 3, boxRms Q (fun x => Y i (inputShift x ω)) ≤ δ)
    {Cc : ℝ} (hCc : 0 ≤ Cc)
    (hcomm : ∀ (qlo qhi : Site), IsBoxWithSidesAtLeast (J ^ (150 : ℝ)) (box qlo qhi) →
      ∀ (Yf : Site → ℝ) (K : ℝ), 0 ≤ K → (∀ x ∈ boxPlus J qlo qhi, ∀ y ∈ boxPlus J qlo qhi, |Yf x - Yf y| ≤ K * Site.norm (x - y)) →
      ∀ p : EdgeScalarField Site, boxRms (box qlo qhi) (comm sol E J ω Yf p) ≤ Cc * J ^ (101 : ℝ) * K * boxRms (boxPlus J qlo qhi) p)
    {δF : ℝ} (hδF : δF ≤ 1 / 2)
    (hϖ : ∀ x, ‖transposeSum (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ) x - 1‖ ≤ δF)
    {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ x : cube a₀ n, ∑ y, QD.Lib.SlidingAverage.avgReal (cube a₀ n) ℓ y x * |υ y - 1| ^ 2 ≤ κ)
    {Cb : ℝ} (hCb : ∀ k ≤ 3, ∀ y : EuclideanSpace ℝ (Fin 3), ‖iteratedFDeriv ℝ k bump0 y‖ ≤ Cb)
    {Pu K : ℝ} {ubar f : EuclideanSpace ℝ (Fin 3) → ℂ} (hu4 : ContDiff ℝ 4 ubar) (hDu : DecayBound 4 Pu ubar)
    (hK0 : 0 ≤ K) (hKr : K + 2 ≤ r)
    {ζ : ℂ}
    (heq : ∀ y, -(∑ i : Fin 3, ∑ j : Fin 3, ((A i j : ℝ) : ℂ) * secondPartial ubar i j y) + ζ * (ρ : ℂ) * ubar y = (ρ : ℂ) * f y)
    (hf : IsTestFunctionWithin K f)
    (vw' : (cube a₀ n → ℂ) × (cube a₀ n → ℂ)) :
    ‖aform (polarize Qc) r J ζ (transposeSum (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ)) vw'
        (trialPair (cube a₀ n) r (cutPsi r ubar) (fun i => atS (v i) ω) (fun i => atS (w i) ω)) -
      scaledInner r (vw'.1 + (J : ℂ) • vw'.2) (cubeSource (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ) r f)‖ ≤
      resErr (2 ^ 3 * Cb * Pu) r J 1 εI (CA * Rc + 1) CA (CA * Rc) δ Cc CA ((9 * 1 + ‖ζ‖ * |ρ|) * (2 ^ 3 * Cb * Pu))
        (CA * Rc + J * CA) κ (2 ^ 10 * (K * (1 + K) ^ 10) * (3 * ℓ / r)) (‖ζ‖ * (2 ^ 3 * Cb * Pu) + K * (1 + K) ^ 10) εI
        (CA * Rc) δ ζ * tnorm r J vw' := by
  have hr0 : 0 < r := by linarith
  have hJ0 : 0 ≤ J := by linarith
  have hPu := decay_P_nonneg hDu
  have hKr' : K < r := by linarith
  have hJ102 : 0 ≤ J ^ (102 : ℝ) := Real.rpow_nonneg hJ0 _
  obtain ⟨hΨ, hD3⟩ := psi_decay hCb hr hu4 hDu
  obtain ⟨hgeo, hfar', hvan, hvan', hvanh'⟩ := support_facts hc hr0 hKr'.le hJ102 hgeo2 ubar (ζ := ζ) hf
  obtain ⟨hdiam, hV, hY2, hS, hYs, hPtb, hVt, hWt, hS0, hY0⟩ :=
    cell_bounds hJ hRc Pt hPt hgeo1 ω v w Sig Sig₀ Y Y₀ hAvg hsmall
  have h0Λ : (0 : Site) ∈ cube a₀ n := (hgeo 0 (by rw [QD.Lib.M11CorrectorFields.siteNorm_zero]; positivity)).1.1
  have hQ0 : Pt.part 0 ∈ Pt.parts := Pt.part_mem.2 h0Λ
  have hCA : 0 ≤ CA := (boxRms_nonneg _ _).trans (hY2 0 _ hQ0)
  have hδ : 0 ≤ δ := (boxRms_nonneg _ _).trans (hY0 _ hQ0)
  have hCARc : 0 ≤ CA * Rc := mul_nonneg hCA hRc.le
  have hϖim : ∀ x, ((transposeSum (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ)) x).im = 0 := fun x => transposeSum_im ℓ υ x
  have hϖ2 : ∀ x, ‖(transposeSum (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ)) x‖ ≤ 2 := fun x => by
    have h1 := norm_le_norm_add_norm_sub' ((transposeSum (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ)) x) 1
    rw [norm_one] at h1
    linarith [hϖ x]
  have hpos : ∀ p, 0 ≤ Qc p := fun p => by
    rw [← polarize_self hQc]
    have := (hell p).1
    have : 0 ≤ cst / 2 * cubeNorm (cube a₀ n) p ^ 2 := by positivity
    linarith
  have hN : ∀ p, Qc p ≤ 2 * cubeNorm (cube a₀ n) p ^ 2 := fun p => by
    rw [← polarize_self hQc]
    exact (hell p).2
  have hrange' : ∀ x a y b, ((⌈J ^ (101 : ℝ)⌉₊ : ℕ) : ℝ) < (supDist x y : ℝ) → statKernel sol E J ω x a y b = 0 :=
    fun x a y b h => hrange x a y b (lt_of_le_of_lt (Nat.le_ceil _) h)
  have hcut := cutRes_sample_le ha hr (hu4.of_le (by norm_num)) heq (decayBound_mono hD3 (by norm_num))
    (fun y hy => test_eq_zero hf (by linarith))
  have hfc : ContDiff ℝ (12 : ℕ) f := contDiff_infty.1 hf.1 12
  have hDf := decayBound_of_test hK0 hf
  have hF : ∀ x y : Site, supDist y x ≤ ℓ → ‖f (samplePt r y) - f (samplePt r x)‖ ≤
      2 ^ 10 * (K * (1 + K) ^ 10) * (3 * ℓ / r) * wt r y := fun x y h => by
    rw [norm_sub_rev]
    exact diff_decay hfc hDf (by norm_num) hr0 hℓ x y (by rwa [supDist_comm'])
  obtain ⟨hh0, hh1⟩ := source_decay (ζ := ζ) hr hK0 hΨ hD3 hf
  have hm : ∀ x, auxMass sol E J ω x - ρ = ∑ k, (Sig₀ (inputShift (x - coordVec k) ω) k - Sig₀ (inputShift x ω) k) +
      Y₀ (inputShift x ω) := fun x => by
    have h := hmass (inputShift x ω)
    rw [hcovm, zero_add] at h
    rw [h]
    congr 1
    simp only [fieldDiv, LinearMap.coe_mk, AddHom.coe_mk, QD.Lib.InputShift.inputShift_inputShift, neg_add_eq_sub]
  have hεM : ∀ x : cube a₀ n, ζ * psiS r (cutPsi r ubar) x.1 - f (samplePt r x.1) ≠ 0 →
      ‖(transposeSum (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ)) x - (auxMass sol E J ω x.1 : ℂ)‖ ≤ εI := fun x hx => by
    rw [norm_sub_ofReal_of_im (hϖim x)]
    exact hmassI x (hgeo x.1 (hvanh' x.1 hx)).2
  have hvanh : ∀ x, ζ * psiS r (cutPsi r ubar) x - f (samplePt r x) ≠ 0 → IsInner (cube a₀ n) x :=
    fun x hx => (hgeo x (hvanh' x hx)).1
  have hKt : 0 ≤ CA * Rc + J * CA := add_nonneg hCARc (mul_nonneg hJ0 hCA)
  have hP₃0 : 0 ≤ 2 ^ 3 * Cb * Pu := decay_P_nonneg hD3
  have hBcut : 0 ≤ (9 * 1 + ‖ζ‖ * |ρ|) * (2 ^ 3 * Cb * Pu) := by positivity
  have hDf0 : 0 ≤ 2 ^ 10 * (K * (1 + K) ^ 10) * (3 * ℓ / r) := by positivity
  exact residual_le hΨ hD3 hr hJ0 hQc hpos hN hεI (fun x => x ∈ cube a₀ n ∧ ∀ y : Site, y ∉ cube a₀ n → J ^ (102 : ℝ) ≤ (supDist x y : ℝ)) hint hfar' hs hrange' hcov v w A zero_le_one ha Sig hSig Y
      hres hvan hvan' Pt hdiam (by linarith) hCA hCARc hδ hCA (fun i j Q hQ => (hV i j Q hQ).trans (by linarith)) hY2
      hS hYs hCc hcomm hPtb υ hϖ2 hBcut (fun x => by
        have := hcut x
        exact ⟨this.1.trans_eq (by ring), this.2⟩) hKt hVt hWt hκ0 hκ hDf0 hF (fun x => auxMass sol E J ω x)
      (fun x k => Sig₀ (inputShift x ω) k) (fun x => Y₀ (inputShift x ω)) hm hh0 hh1 hvanh hεI hεM hCARc hδ
      hS0 hY0 vw'.1 vw'.2

/-- **The mass averages on one sample.** -/
theorem det_mass (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (a₀ : Site) (n : ℕ) (r : ℝ) (ℓ : ℕ)
    (hc : IsCubeCenteredNear 0 n (cube a₀ n)) (hJ : 1 ≤ J) (hr : 1 ≤ r) (hℓ : 3 * (ℓ : ℝ) ≤ r)
    (hgeo1 : 3 * (2 * (⌈J ^ (150 : ℝ)⌉₊ : ℝ) + 20 * (⌈J ^ (101 : ℝ)⌉₊ : ℝ)) ≤ r)
    (hgeo2 : 2 * r ^ 2 + J ^ (102 : ℝ) + 4 ≤ (n : ℝ) / 2)
    {εI : ℝ} (hεI : 0 ≤ εI)
    (υ : cube a₀ n → ℝ)
    (hmassI : ∀ x : cube a₀ n, (x.1 ∈ cube a₀ n ∧ ∀ y : Site, y ∉ cube a₀ n → J ^ (102 : ℝ) ≤ (supDist x.1 y : ℝ)) →
      |(transposeSum (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ) x).re - auxMass sol E J ω x.1| ≤ εI)
    (hcovm : ∀ z x, auxMass sol E J (inputShift z ω) x = auxMass sol E J ω (x + z))
    (v w : Fin 3 → Input M → ℝ) (Sig : Fin 3 → Input M → Fin 3 → Fin 3 → ℝ) (Sig₀ : Input M → Fin 3 → ℝ)
    (Y : Fin 3 → Input M → Option (Fin 3) → ℝ) (Y₀ : Input M → ℝ) (ρ : ℝ)
    (hmass : ∀ ω', auxMass sol E J ω' 0 - ρ = fieldDiv inputShift Sig₀ ω' + Y₀ ω')
    {CA Rc δ : ℝ} (hRc : 0 < Rc)
    (hAvg : ∀ Q : Finset Site, IsBoxWithSidesAtLeast (J ^ (125 : ℝ)) Q →
      (∑ i : Fin 3, (boxRms Q (fun x => ptOf v w i (inputShift x ω)) +
          Rc⁻¹ * boxRms Q (fun x (_ : Unit) => v i (inputShift x ω)))) +
        (boxRms Q (fun x (_ : Unit) => Y₀ (inputShift x ω)) + Rc⁻¹ * boxRms Q (fun x => Sig₀ (inputShift x ω))) +
        (∑ i : Fin 3, (boxRms Q (fun x => Y i (inputShift x ω)) +
          Rc⁻¹ * boxRms Q (fun x (kl : Fin 3 × Fin 3) => Sig i (inputShift x ω) kl.1 kl.2))) ≤ CA)
    (Pt : Finpartition (cube a₀ n)) (hPt : IsCellPartition ⌈J ^ (150 : ℝ)⌉₊ Pt)
    (hsmall : ∀ Q ∈ Pt.parts,
      boxRms Q (fun x (_ : Unit) => Y₀ (inputShift x ω)) + ∑ i : Fin 3, boxRms Q (fun x => Y i (inputShift x ω)) ≤ δ)
    {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ x : cube a₀ n, ∑ y, QD.Lib.SlidingAverage.avgReal (cube a₀ n) ℓ y x * |υ y - 1| ^ 2 ≤ κ)
    {Pu K : ℝ} {ubar f₂ : EuclideanSpace ℝ (Fin 3) → ℂ} (hu4 : ContDiff ℝ 4 ubar) (hDu : DecayBound 4 Pu ubar)
    (hK0 : 0 ≤ K) (hKr : K + 2 ≤ r)
    (hf₂ : IsTestFunctionWithin K f₂) :
    ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : cube a₀ n, (transposeSum (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ)) x *
          (fun y => f₂ y * ubar y) (samplePt r x.1) - (ρ : ℂ) * ∫ y, f₂ y * ubar y‖ ≤ errM r εI CA Rc δ Pu K ρ ∧
      ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : cube a₀ n, (υ x : ℂ) * (fun y => f₂ y * ubar y) (samplePt r x.1) -
          (ρ : ℂ) * ∫ y, f₂ y * ubar y‖ ≤
        errM r εI CA Rc δ Pu K ρ + 27 * (2 ^ 10 * (2 * K * Pu) * (3 * ℓ / r) * √(2 ^ 10 * κ)) := by
  have hr0 : 0 < r := by linarith
  have hJ0 : 0 ≤ J := by linarith
  have hPu := decay_P_nonneg hDu
  have hKr' : K < r := by linarith
  have hJ102 : 0 ≤ J ^ (102 : ℝ) := Real.rpow_nonneg hJ0 _
  obtain ⟨hgeo, -⟩ := support_facts hc hr0 hKr'.le hJ102 hgeo2 ubar (ζ := 0) hf₂
  obtain ⟨hdiam, -, hY2, -, -, -, -, -, hS0, hY0⟩ :=
    cell_bounds hJ hRc Pt hPt hgeo1 ω v w Sig Sig₀ Y Y₀ hAvg hsmall
  have h0Λ : (0 : Site) ∈ cube a₀ n := (hgeo 0 (by rw [QD.Lib.M11CorrectorFields.siteNorm_zero]; positivity)).1.1
  have hQ0 : Pt.part 0 ∈ Pt.parts := Pt.part_mem.2 h0Λ
  have hCA : 0 ≤ CA := (boxRms_nonneg _ _).trans (hY2 0 _ hQ0)
  have hδ : 0 ≤ δ := (boxRms_nonneg _ _).trans (hY0 _ hQ0)
  have hCARc : 0 ≤ CA * Rc := mul_nonneg hCA hRc.le
  have hϖim : ∀ x, ((transposeSum (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ)) x).im = 0 := fun x => transposeSum_im ℓ υ x
  have hm : ∀ x, auxMass sol E J ω x - ρ = ∑ k, (Sig₀ (inputShift (x - coordVec k) ω) k - Sig₀ (inputShift x ω) k) +
      Y₀ (inputShift x ω) := fun x => by
    have h := hmass (inputShift x ω)
    rw [hcovm, zero_add] at h
    rw [h]
    congr 1
    simp only [fieldDiv, LinearMap.coe_mk, AddHom.coe_mk, QD.Lib.InputShift.inputShift_inputShift, neg_add_eq_sub]
  obtain ⟨hc1, hD1, hFd, hL, hKs⟩ := prod_decay hK0 hf₂ hu4 hDu
  have hPh : 0 ≤ 2 * K * Pu := by positivity
  have hh0F : ∀ x, ‖(fun y => f₂ y * ubar y) (samplePt r x)‖ ≤ 2 * K * Pu * wt r x := fun x => by
    have h := hD1 0 (Nat.zero_le _) (samplePt r x)
    rwa [norm_iteratedFDeriv_zero, decay_samplePt hr0] at h
  have hh1F : ∀ x k, ‖(fun y => f₂ y * ubar y) (samplePt r (x + coordVec k)) - (fun y => f₂ y * ubar y) (samplePt r x)‖ ≤
      2 ^ 10 * (2 * K * Pu) * wt r x / r := fun x k => by
    have hn : Site.norm (x + coordVec k - x) = 1 := by rw [add_sub_cancel_left, site_norm_coordVec]
    have h := sample_diff_le hc1 hD1 le_rfl hr0 (x := x) (y := x + coordVec k) (by rw [hn]; exact hr)
    rw [hn] at h
    exact h.trans_eq (by ring)
  have hsuppF : ∀ x, (fun y => f₂ y * ubar y) (samplePt r x) ≠ 0 → Site.norm x ≤ 2 * r ^ 2 := fun x hx => by
    have h1 : f₂ (samplePt r x) ≠ 0 := fun h => hx (by simp [h])
    have := test_sample_ne_zero hr0 hf₂ h1
    nlinarith
  have hSΛ : ∀ x, Site.norm x ≤ r * (K + 2) → x ∈ cube a₀ n := fun x hx =>
    (hgeo x (by nlinarith)).1.1
  have hfarI : ∀ x : cube a₀ n, (fun y => f₂ y * ubar y) (samplePt r x.1) ≠ 0 →
      ‖(transposeSum (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ)) x - (auxMass sol E J ω x.1 : ℂ)‖ ≤ εI := fun x hx => by
    rw [norm_sub_ofReal_of_im (hϖim x)]
    exact hmassI x (hgeo x.1 (hsuppF x.1 hx)).2
  have hM := avg_mass_le hr hPh hεI hCARc hδ (transposeSum (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ)) (fun x => auxMass sol E J ω x)
    (fun x k => Sig₀ (inputShift x ω) k) (fun x => Y₀ (inputShift x ω)) hm hFd hL hK0 hKs hSΛ hh0F hh1F
    (fun x hx => (hgeo x (hsuppF x hx)).1) hfarI Pt hdiam hS0 hY0
  refine ⟨hM.trans_eq (by unfold errM; rfl), ?_⟩
  have hD₂ : 0 ≤ 2 ^ 10 * (2 * K * Pu) * (3 * ℓ / r) := by positivity
  exact avg_upsilon_le hr hℓ hκ0 hD₂ υ hκ (fun z => (fun y => f₂ y * ubar y) (samplePt r z))
    (fun x y h => diff_decay hc1 hD1 le_rfl hr0 hℓ x y h) _ (hM.trans_eq (by unfold errM; rfl))

/-- **The first bound on one sample.** -/
theorem det_u (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (a₀ : Site) (n : ℕ) (r : ℝ) (ℓ : ℕ)
    (hc : IsCubeCenteredNear 0 n (cube a₀ n)) (hJ : 1 ≤ J) (hr : 1 ≤ r) (hℓ : 3 * (ℓ : ℝ) ≤ r)
    (hgeo1 : 3 * (2 * (⌈J ^ (150 : ℝ)⌉₊ : ℝ) + 20 * (⌈J ^ (101 : ℝ)⌉₊ : ℝ)) ≤ r)
    (hgeo2 : 2 * r ^ 2 + J ^ (102 : ℝ) + 4 ≤ (n : ℝ) / 2)
    (Qc : EdgeScalarField Site → ℝ) (Bc : LinearMap.BilinForm ℝ (EdgeScalarField Site)) (hQc : ∀ p, Qc p = Bc p p)
    {cst : ℝ} (hcst : 0 < cst)
    (hell : ∀ p, cst / 2 * cubeNorm (cube a₀ n) p ^ 2 ≤ polarize Qc p p ∧ polarize Qc p p ≤ 2 * cubeNorm (cube a₀ n) p ^ 2)
    {εI : ℝ} (hεI : 0 ≤ εI)
    (hint : ∀ P P' : EdgeScalarField Site,
      (∀ x c, P x c ≠ 0 → x ∈ cube a₀ n ∧ ∀ y : Site, y ∉ cube a₀ n → J ^ (102 : ℝ) ≤ (supDist x y : ℝ)) →
      (∀ x c, P' x c ≠ 0 → x ∈ cube a₀ n) →
      |polarize Qc P' P - statFormB sol E J ω P' P| ≤ εI * cubeNorm (cube a₀ n) P' * fnorm P)
    (υ : cube a₀ n → ℝ)
    (hmassI : ∀ x : cube a₀ n, (x.1 ∈ cube a₀ n ∧ ∀ y : Site, y ∉ cube a₀ n → J ^ (102 : ℝ) ≤ (supDist x.1 y : ℝ)) →
      |(transposeSum (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ) x).re - auxMass sol E J ω x.1| ≤ εI)
    (hs : ∀ x a y b, statKernel sol E J ω x a y b = statKernel sol E J ω y b x a)
    (hrange : ∀ x a y b, J ^ (101 : ℝ) < (supDist x y : ℝ) → statKernel sol E J ω x a y b = 0)
    (hcov : ∀ z x a y b, statKernel sol E J (inputShift z ω) x a y b = statKernel sol E J ω (x + z) a (y + z) b)
    (hcovm : ∀ z x, auxMass sol E J (inputShift z ω) x = auxMass sol E J ω (x + z))
    (v w : Fin 3 → Input M → ℝ) (Sig : Fin 3 → Input M → Fin 3 → Fin 3 → ℝ) (Sig₀ : Input M → Fin 3 → ℝ)
    (Y : Fin 3 → Input M → Option (Fin 3) → ℝ) (Y₀ : Input M → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ)
    (ha : ∀ i j, |A i j| ≤ 1)
    (hSig : ∀ i ω' k l, Sig i ω' k l = -Sig i ω' l k)
    (hres : ∀ i ω' c, statApply sol E J (ptOf v w i) ω' c = mainRes A Sig i ω' c + Y i ω' c)
    (hmass : ∀ ω', auxMass sol E J ω' 0 - ρ = fieldDiv inputShift Sig₀ ω' + Y₀ ω')
    {CA Rc δ : ℝ} (hRc : 0 < Rc)
    (hAvg : ∀ Q : Finset Site, IsBoxWithSidesAtLeast (J ^ (125 : ℝ)) Q →
      (∑ i : Fin 3, (boxRms Q (fun x => ptOf v w i (inputShift x ω)) +
          Rc⁻¹ * boxRms Q (fun x (_ : Unit) => v i (inputShift x ω)))) +
        (boxRms Q (fun x (_ : Unit) => Y₀ (inputShift x ω)) + Rc⁻¹ * boxRms Q (fun x => Sig₀ (inputShift x ω))) +
        (∑ i : Fin 3, (boxRms Q (fun x => Y i (inputShift x ω)) +
          Rc⁻¹ * boxRms Q (fun x (kl : Fin 3 × Fin 3) => Sig i (inputShift x ω) kl.1 kl.2))) ≤ CA)
    (Pt : Finpartition (cube a₀ n)) (hPt : IsCellPartition ⌈J ^ (150 : ℝ)⌉₊ Pt)
    (hsmall : ∀ Q ∈ Pt.parts,
      boxRms Q (fun x (_ : Unit) => Y₀ (inputShift x ω)) + ∑ i : Fin 3, boxRms Q (fun x => Y i (inputShift x ω)) ≤ δ)
    {Cc : ℝ} (hCc : 0 ≤ Cc)
    (hcomm : ∀ (qlo qhi : Site), IsBoxWithSidesAtLeast (J ^ (150 : ℝ)) (box qlo qhi) →
      ∀ (Yf : Site → ℝ) (K : ℝ), 0 ≤ K → (∀ x ∈ boxPlus J qlo qhi, ∀ y ∈ boxPlus J qlo qhi, |Yf x - Yf y| ≤ K * Site.norm (x - y)) →
      ∀ p : EdgeScalarField Site, boxRms (box qlo qhi) (comm sol E J ω Yf p) ≤ Cc * J ^ (101 : ℝ) * K * boxRms (boxPlus J qlo qhi) p)
    {δF : ℝ} (hδF : δF ≤ 1 / 2) (hT : matOpNorm (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ - 1) ≤ δF)
    (hϖ : ∀ x, ‖transposeSum (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ) x - 1‖ ≤ δF)
    {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ x : cube a₀ n, ∑ y, QD.Lib.SlidingAverage.avgReal (cube a₀ n) ℓ y x * |υ y - 1| ^ 2 ≤ κ)
    {Cb : ℝ} (hCb : ∀ k ≤ 3, ∀ y : EuclideanSpace ℝ (Fin 3), ‖iteratedFDeriv ℝ k bump0 y‖ ≤ Cb)
    {Pu K : ℝ} {ubar f : EuclideanSpace ℝ (Fin 3) → ℂ} (hu4 : ContDiff ℝ 4 ubar) (hDu : DecayBound 4 Pu ubar)
    (hK0 : 0 ≤ K) (hKr : K + 2 ≤ r)
    {ζ : ℂ}
    (hζ : 0 < ζ.re)
    (heq : ∀ y, -(∑ i : Fin 3, ∑ j : Fin 3, ((A i j : ℝ) : ℂ) * secondPartial ubar i j y) + ζ * (ρ : ℂ) * ubar y = (ρ : ℂ) * f y)
    (hf : IsTestFunctionWithin K f)
    {L : (cube a₀ n → ℂ) → (cube a₀ n → ℂ) × (cube a₀ n → ℂ)} (hsplit : ∀ u, (L u).1 + (J : ℂ) • (L u).2 = u)
    {u : cube a₀ n → ℂ}
    (hweak : ∀ vw' : (cube a₀ n → ℂ) × (cube a₀ n → ℂ),
      aform (polarize Qc) r J ζ (transposeSum (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ)) vw' (L u) =
        scaledInner r (vw'.1 + (J : ℂ) • vw'.2) (cubeSource (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ) r f)) :
    scaledNorm r (u - fun x => ubar (samplePt r x.1)) +
        scaledNorm r ((slidingTransform (slidingAverage (cube a₀ n) ℓ) υ) *ᵥ u - fun x => (υ x : ℂ) * ubar (samplePt r x.1)) ≤
      errU cst r J εI CA Rc δ Cc κ Cb Pu K ρ ℓ ζ := by
  have hr0 : 0 < r := by linarith
  have hJ0 : 0 ≤ J := by linarith
  have hPu := decay_P_nonneg hDu
  have hKr' : K < r := by linarith
  have hJ102 : 0 ≤ J ^ (102 : ℝ) := Real.rpow_nonneg hJ0 _
  have hres' := fun vw' => det_resid sol E J ω a₀ n r ℓ hc hJ hr hℓ hgeo1 hgeo2 Qc Bc hQc hcst hell hεI hint υ hmassI
    hs hrange hcov hcovm v w Sig Sig₀ Y Y₀ A ρ ha hSig hres hmass hRc hAvg Pt hPt hsmall hCc hcomm hδF hϖ hκ0 hκ hCb hu4
    hDu hK0 hKr heq hf vw'
  obtain ⟨hΨ, hD3⟩ := psi_decay hCb hr hu4 hDu
  obtain ⟨hgeo, -⟩ := support_facts hc hr0 hKr'.le hJ102 hgeo2 ubar (ζ := ζ) hf
  obtain ⟨hdiam, -, hY2, -, -, -, hVt, hWt, -, hY0⟩ :=
    cell_bounds hJ hRc Pt hPt hgeo1 ω v w Sig Sig₀ Y Y₀ hAvg hsmall
  have h0Λ : (0 : Site) ∈ cube a₀ n := (hgeo 0 (by rw [QD.Lib.M11CorrectorFields.siteNorm_zero]; positivity)).1.1
  have hQ0 : Pt.part 0 ∈ Pt.parts := Pt.part_mem.2 h0Λ
  have hCA : 0 ≤ CA := (boxRms_nonneg _ _).trans (hY2 0 _ hQ0)
  have hδ : 0 ≤ δ := (boxRms_nonneg _ _).trans (hY0 _ hQ0)
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0 (by norm_num) 0)
  have hCc' : 0 ≤ Cc := hCc
  have hJ101 : 0 ≤ J ^ (101 : ℝ) := Real.rpow_nonneg hJ0 _
  have hKt : 0 ≤ CA * Rc + J * CA := add_nonneg (mul_nonneg hCA hRc.le) (mul_nonneg hJ0 hCA)
  have hε0 : 0 ≤ resErr (2 ^ 3 * Cb * Pu) r J 1 εI (CA * Rc + 1) CA (CA * Rc) δ Cc CA ((9 * 1 + ‖ζ‖ * |ρ|) * (2 ^ 3 * Cb * Pu))
        (CA * Rc + J * CA) κ (2 ^ 10 * (K * (1 + K) ^ 10) * (3 * ℓ / r)) (‖ζ‖ * (2 ^ 3 * Cb * Pu) + K * (1 + K) ^ 10) εI
        (CA * Rc) δ ζ := by
    unfold resErr
    positivity
  have hϖim : ∀ x, ((transposeSum (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ)) x).im = 0 := fun x => transposeSum_im ℓ υ x
  have hϖ1' : ∀ x, 1 / 2 ≤ ((transposeSum (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ)) x).re := fun x => by
    have h1 := (Complex.abs_re_le_norm ((transposeSum (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ)) x - 1)).trans (hϖ x)
    rw [Complex.sub_re, Complex.one_re, abs_le] at h1
    linarith
  have hFu : ∀ x y : Site, supDist x y ≤ ℓ → ‖ubar (samplePt r x) - ubar (samplePt r y)‖ ≤
      2 ^ 10 * Pu * (3 * ℓ / r) * wt r y := fun x y h => diff_decay hu4 hDu (by norm_num) hr0 hℓ x y h
  have hU := u_bounds (src := fun g => cubeSource (slidingTransform (slidingAverage (cube a₀ n) ℓ) υ) r g) hQc hr hcst hζ hε0 (fun p => (hell p).1) υ hϖim hϖ1'
    hsplit hweak hD3 (decayBound_mono hDu (Nat.zero_le _)) hKt Pt hdiam (fun i => atS (v i) ω) (fun i => atS (w i) ω)
    hVt hWt hres' (hT.trans (by linarith)) hℓ hκ0 (by positivity) hκ hFu
  exact hU.trans_eq (by unfold errU; rfl)

end QD.PHomresp
