module

public import QD.Proofs.PHomresp.ResSplit

/-!
# Proposition 16.3: the residual of the trial pair ((16.40))

"The difference of the two sides of (16.16) at the trial pair (16.37) is therefore bounded, uniformly over the
normalized tests, by `P(J^{-3} + R/r + J^{-c_av})`."

`residual_le`: for every test pair `vw'`, `|aform(vw', vwᵃ) - ⟨u', Tᵗf_r⟩_{(r)}| ≤ ε t` with the explicit `ε = resErr …` collecting
the six parts of `residual_split`.
-/

@[expose] public section

open scoped ComplexConjugate Matrix

namespace QD.PHomresp

open QD.Lib.ResponseWeight


variable {M : ℕ} {sol : UpperSolMap M} {E J : ℝ} {ω : Input M}

lemma scaledNorm_smul_real {Λ : Finset Site} {r : ℝ} (J : ℝ) (hJ : 0 ≤ J) (w : Λ → ℂ) :
    scaledNorm r ((J : ℂ) • w) = J * scaledNorm r w := by
  unfold scaledNorm
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hJ, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hJ]
  ring

lemma scaledNorm_w_le {Λ : Finset Site} {r : ℝ} (hr : 0 < r) (J : ℝ) (v w : Λ → ℂ) :
    scaledNorm r w ≤ tnorm r J (v, w) / r := by
  rw [scaledNorm_eq hr]
  have h1 := (sqrt_sum_w_le v w).trans (cn_le_tnorm hr J v w)
  have hs : 0 < √r := Real.sqrt_pos.2 hr
  rw [le_div_iff₀ hr]
  calc (r * √r)⁻¹ * √(∑ x, ‖w x‖ ^ 2) * r ≤ (r * √r)⁻¹ * (√r * tnorm r J (v, w)) * r := by gcongr
    _ = tnorm r J (v, w) := by field_simp

lemma decayBound_mono {N N' : ℕ} {P : ℝ} {F : EuclideanSpace ℝ (Fin 3) → ℂ} (h : DecayBound N P F) (hN : N' ≤ N) : DecayBound N' P F :=
  fun m hm y => h m (hm.trans hN) y

lemma norm_six_le (a b c d e f : ℂ) : ‖a + b - c + d - e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  have h1 := norm_add_le (a + b - c + d - e) f
  have h2 := norm_sub_le (a + b - c + d) e
  have h3 := norm_add_le (a + b - c) d
  have h4 := norm_sub_le (a + b) c
  have h5 := norm_add_le a b
  linarith

/-- The error of the residual. -/
noncomputable def resErr (P r J a εI K₁ K₂ K₃ K₄ Cc Kp Bcut Kt κ Df Ph εM K₅ K₆ : ℝ) (ζ : ℂ) : ℝ :=
  2 ^ 24 * P * (K₁ / r + εI * K₂ + a * (1 + J) / r + K₃ / r + K₄ + Cc * J ^ (101 : ℝ) * Kp / r) + 6 * Bcut / r +
    54 * a * P * J / r + 2 ^ 12 * ‖ζ‖ * P * Kt / r + 6 * √κ * Df + 2 ^ 21 * Ph * (εM + K₅ * (1 + J) / r + K₆)

/-- **The residual of the trial pair.** -/
theorem residual_le {c₀ : Site} {n ℓ : ℕ} {Qc : EdgeScalarField Site → ℝ} {Bc : LinearMap.BilinForm ℝ (EdgeScalarField Site)}
    {R : ℕ} {P r a εI ρ : ℝ} {ζ : ℂ} {f Ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hΨ : ContDiff ℝ 3 Ψ) (hD : DecayBound 3 P Ψ) (hr : 1 ≤ r)
    (hJ0 : 0 ≤ J)
    (hQc : ∀ p, Qc p = Bc p p) (hpos : ∀ p, 0 ≤ Qc p) (hN : ∀ p, Qc p ≤ 2 * cubeNorm (cube c₀ n) p ^ 2) (hεI : 0 ≤ εI)
    (far : Site → Prop)
    (hint : ∀ P P' : EdgeScalarField Site, (∀ x c, P x c ≠ 0 → far x) → (∀ x c, P' x c ≠ 0 → x ∈ cube c₀ n) →
      |polarize Qc P' P - statFormB sol E J ω P' P| ≤ εI * cubeNorm (cube c₀ n) P' * fnorm P)
    (hfar : ∀ x i, psiD r Ψ i x ≠ 0 → far x)
    (hs : ∀ x a y b, statKernel sol E J ω x a y b = statKernel sol E J ω y b x a)
    (hrange : ∀ x a y b, (R : ℝ) < (supDist x y : ℝ) → statKernel sol E J ω x a y b = 0)
    (hcov : ∀ z x a y b, statKernel sol E J (inputShift z ω) x a y b = statKernel sol E J ω (x + z) a (y + z) b)
    (v w : Fin 3 → Input M → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (ha0 : 0 ≤ a) (ha : ∀ i j, |A i j| ≤ a)
    (Sig : Fin 3 → Input M → Fin 3 → Fin 3 → ℝ) (hSig : ∀ i ω' k l, Sig i ω' k l = -Sig i ω' l k)
    (Y : Fin 3 → Input M → Option (Fin 3) → ℝ)
    (hres : ∀ i ω' c, statApply sol E J (ptOf v w i) ω' c = mainRes A Sig i ω' c + Y i ω' c)
    (hvan : ∀ x i, psiD r Ψ i x ≠ 0 → IsInner (cube c₀ n) x)
    (hvan' : ∀ x ∈ cube c₀ n, ∀ i', x + coordVec i' ∉ cube c₀ n → ∀ i, psiD r Ψ i x = 0)
    (Pt : Finpartition (cube c₀ n)) (hdiam : ∀ Q ∈ Pt.parts, ∀ x ∈ Q, ∀ y ∈ Q, Site.norm (x - y) ≤ r)
    {K₁ K₂ K₃ K₄ Cc Kp : ℝ} (hK₁ : 1 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄) (hKp : 0 ≤ Kp)
    (hV : ∀ i j, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => atS (v i) ω (x + coordVec j)) ≤ K₁)
    (hY2 : ∀ i, ∀ Q ∈ Pt.parts, boxRms Q (liftField (ptOf v w i) ω) ≤ K₂)
    (hS : ∀ i k l, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => sigLat Sig ω i x k l) ≤ K₃)
    (hYs : ∀ i, ∀ Q ∈ Pt.parts, boxRms Q (fun x => Y i (inputShift x ω)) ≤ K₄)
    (hCc : 0 ≤ Cc)
    (hcomm : ∀ (qlo qhi : Site), IsBoxWithSidesAtLeast (J ^ (150 : ℝ)) (box qlo qhi) →
      ∀ (Yf : Site → ℝ) (K : ℝ), 0 ≤ K →
        (∀ x ∈ boxPlus J qlo qhi, ∀ y ∈ boxPlus J qlo qhi, |Yf x - Yf y| ≤ K * Site.norm (x - y)) →
      ∀ p : EdgeScalarField Site, boxRms (box qlo qhi) (comm sol E J ω Yf p) ≤ Cc * J ^ (101 : ℝ) * K * boxRms (boxPlus J qlo qhi) p)
    (hPt : ∀ Q ∈ Pt.parts, ∃ qlo qhi : Site, Q = box qlo qhi ∧ IsBoxWithSidesAtLeast (J ^ (150 : ℝ)) (box qlo qhi) ∧
      (∀ y ∈ boxPlus J qlo qhi, ∀ z ∈ boxPlus J qlo qhi, Site.norm (y - z) ≤ r) ∧
      ∀ i, boxRms (boxPlus J qlo qhi) (liftField (ptOf v w i) ω) ≤ Kp)
    -- the transform and the mass
    (υ : cube c₀ n → ℝ) (hϖ2 : ∀ x, ‖transposeSum (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ) x‖ ≤ 2)
    -- the cutoff residual
    {Bcut : ℝ} (hBcut : 0 ≤ Bcut)
    (hcut : ∀ x : Site, ‖cutRes A ρ ζ f Ψ (samplePt r x)‖ ≤ Bcut * wt r x ∧
      (Site.norm x < r ^ 2 → cutRes A ρ ζ f Ψ (samplePt r x) = 0))
    -- the trial error
    {Kt : ℝ} (hKt : 0 ≤ Kt) (hVt : ∀ i, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => atS (v i) ω x) ≤ Kt)
    (hWt : ∀ i, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => J * atS (w i) ω x) ≤ Kt)
    -- the source
    {κ Df : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ x : cube c₀ n, ∑ y, QD.Lib.SlidingAverage.avgReal (cube c₀ n) ℓ y x * |υ y - 1| ^ 2 ≤ κ)
    (hDf : 0 ≤ Df) (hF : ∀ x y : Site, supDist y x ≤ ℓ → ‖f (samplePt r y) - f (samplePt r x)‖ ≤ Df * wt r y)
    -- the mass part
    (m : Site → ℝ) (S0 : Site → Fin 3 → ℝ) (Y0 : Site → ℝ)
    (hm : ∀ x, m x - ρ = ∑ k, (S0 (x - coordVec k) k - S0 x k) + Y0 x) {Ph εM K₅ K₆ : ℝ}
    (hh0 : ∀ x, ‖ζ * psiS r Ψ x - f (samplePt r x)‖ ≤ Ph * wt r x)
    (hh1 : ∀ x k, ‖(ζ * psiS r Ψ (x + coordVec k) - f (samplePt r (x + coordVec k))) - (ζ * psiS r Ψ x - f (samplePt r x))‖ ≤
      2 ^ 10 * Ph * wt r x / r)
    (hvanh : ∀ x, ζ * psiS r Ψ x - f (samplePt r x) ≠ 0 → IsInner (cube c₀ n) x) (hεM0 : 0 ≤ εM)
    (hεM : ∀ x : cube c₀ n, ζ * psiS r Ψ x.1 - f (samplePt r x.1) ≠ 0 →
      ‖transposeSum (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ) x - m x.1‖ ≤ εM)
    (hK₅ : 0 ≤ K₅) (hK₆ : 0 ≤ K₆) (hS0 : ∀ k, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => S0 x k) ≤ K₅)
    (hY0 : ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => Y0 x) ≤ K₆)
    (v' w' : cube c₀ n → ℂ) :
    ‖aform (polarize Qc) r J ζ (transposeSum (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ)) (v', w')
        (trialPair (cube c₀ n) r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω)) -
      scaledInner r ((v', w').1 + (J : ℂ) • (v', w').2)
        (cubeSource (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ) r f)‖ ≤
      resErr P r J a εI K₁ K₂ K₃ K₄ Cc Kp Bcut Kt κ Df Ph εM K₅ K₆ ζ * tnorm r J (v', w') := by
  have hr0 : 0 < r := by linarith
  have hP := decay_P_nonneg hD
  set t := tnorm r J (v', w') with ht
  have ht0 : 0 ≤ t := tnorm_nonneg hr0 J (v', w')
  have hsu : scaledNorm r (v' + (J : ℂ) • w') ≤ t := scaledNorm_le_tnorm hr0 J (v', w')
  rw [residual_split (polarize Qc) hr0.ne' J ζ _ (v', w') _ _
    (fun x => opL A Ψ (samplePt r x.1)) (fun x => cutRes A ρ ζ f Ψ (samplePt r x.1)) (fun x => psiS r Ψ x.1)
    (fun x => f (samplePt r x.1)) ρ (fun x => rfl)]
  -- the six bounds
  have b1 := bc_numeric hΨ hD hr hJ0 hQc hpos hN hεI far hint hfar hs hrange hcov v w A ha0 ha Sig hSig Y hres hvan hvan'
    Pt hdiam hK₁ hK₂ hK₃ hK₄ hKp hV hY2 hS hYs hCc hcomm hPt v' w'
  have b2 : ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x, conj ((v' + (J : ℂ) • w') x) * cutRes A ρ ζ f Ψ (samplePt r x.1)‖ ≤
      6 * Bcut / r * t := by
    refine (pair_tail_le hr hBcut _ _ (fun x => (hcut x.1).1) (fun x hx => (hcut x.1).2 hx)).trans ?_
    calc scaledNorm r (v' + (J : ℂ) • w') * (6 * Bcut / r) ≤ t * (6 * Bcut / r) :=
          mul_le_mul_of_nonneg_right hsu (by positivity)
      _ = _ := by ring
  have b3 : ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x, conj (((J : ℂ) • w') x) * opL A Ψ (samplePt r x.1)‖ ≤ 54 * a * P * J / r * t := by
    refine (pair_wt_le (B := 9 * a * P) hr (by positivity) _ _ fun x => ?_).trans ?_
    · have h := norm_opL_le ha (decayBound_mono hD (by norm_num)) (samplePt r x.1)
      rwa [decay_samplePt hr0] at h
    · rw [scaledNorm_smul_real J hJ0]
      have hw := scaledNorm_w_le hr0 J v' w'
      calc 6 * (9 * a * P) * (J * scaledNorm r w') ≤ 6 * (9 * a * P) * (J * (t / r)) := by gcongr
        _ = _ := by ring
  have b4 : ‖ζ * (((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x, conj ((v' + (J : ℂ) • w') x) *
      (transposeSum (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ) x *
        (((trialPair (cube c₀ n) r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω)).1 +
          (J : ℂ) • (trialPair (cube c₀ n) r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω)).2) x - psiS r Ψ x.1)))‖ ≤ 2 ^ 12 * ‖ζ‖ * P * Kt / r * t := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_scaled_pair_le hr0 _ _) (norm_nonneg _)).trans ?_
    have hE := sum_trialErr_sq_le hD hr Pt hdiam _ _ hVt hWt
    have h1 : √(∑ x : cube c₀ n, ‖transposeSum (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ) x *
        (((trialPair (cube c₀ n) r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω)).1 +
          (J : ℂ) • (trialPair (cube c₀ n) r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω)).2) x - psiS r Ψ x.1)‖ ^ 2) ≤
        2 * (P / r * (6 * 2 ^ 5 * Kt) * √((1 + 2 * r) ^ 3)) := by
      refine (le_mul_sqrt_of_sq_le (Z := 2 * (P / r * (6 * 2 ^ 5 * Kt))) (N := (1 + 2 * r) ^ 3) (by positivity) ?_).trans_eq
        (by ring)
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      calc ∑ x : cube c₀ n, ‖transposeSum (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ) x *
            (((trialPair (cube c₀ n) r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω)).1 +
              (J : ℂ) • (trialPair (cube c₀ n) r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω)).2) x - psiS r Ψ x.1)‖ ^ 2
          ≤ ∑ x : cube c₀ n, 2 ^ 2 * ‖trialV r Ψ (fun i => atS (v i) ω) x.1 + (J : ℂ) * trialW r Ψ (fun i => atS (w i) ω) x.1 -
              psiS r Ψ x.1‖ ^ 2 := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hϖ2 x) 2) (sq_nonneg _)
        _ = 2 ^ 2 * ∑ x ∈ cube c₀ n, ‖trialV r Ψ (fun i => atS (v i) ω) x + (J : ℂ) * trialW r Ψ (fun i => atS (w i) ω) x -
              psiS r Ψ x‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_coe_sort (cube c₀ n)
              (fun x => ‖trialV r Ψ (fun i => atS (v i) ω) x + (J : ℂ) * trialW r Ψ (fun i => atS (w i) ω) x - psiS r Ψ x‖ ^ 2)]
        _ ≤ 2 ^ 2 * ((P / r) ^ 2 * 6 ^ 2 * (2 ^ 10 * Kt ^ 2 * (1 + 2 * r) ^ 3)) := by gcongr
        _ = (2 * (P / r * (6 * 2 ^ 5 * Kt))) ^ 2 * (1 + 2 * r) ^ 3 := by ring
    have h6 := geom_le' hr
    have hi : 0 ≤ (r * √r)⁻¹ := inv_nonneg.2 (mul_nonneg hr0.le (Real.sqrt_nonneg _))
    calc ‖ζ‖ * (scaledNorm r (v' + (J : ℂ) • w') * ((r * √r)⁻¹ * √(∑ x : cube c₀ n,
          ‖transposeSum (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ) x *
            (((trialPair (cube c₀ n) r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω)).1 +
              (J : ℂ) • (trialPair (cube c₀ n) r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω)).2) x - psiS r Ψ x.1)‖ ^ 2)))
        ≤ ‖ζ‖ * (t * ((r * √r)⁻¹ * (2 * (P / r * (6 * 2 ^ 5 * Kt) * √((1 + 2 * r) ^ 3))))) := by
          gcongr
      _ = ‖ζ‖ * t * (2 * (P / r * (6 * 2 ^ 5 * Kt))) * ((r * √r)⁻¹ * √((1 + 2 * r) ^ 3)) := by ring
      _ ≤ ‖ζ‖ * t * (2 * (P / r * (6 * 2 ^ 5 * Kt))) * 6 := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ ≤ _ := by
          have : 0 ≤ ‖ζ‖ * t * (P / r * Kt) := by positivity
          have e1 : ‖ζ‖ * t * (2 * (P / r * (6 * 2 ^ 5 * Kt))) * 6 = 2304 * (‖ζ‖ * t * (P / r * Kt)) := by ring
          have e2 : 2 ^ 12 * ‖ζ‖ * P * Kt / r * t = 4096 * (‖ζ‖ * t * (P / r * Kt)) := by ring
          rw [e1, e2]
          linarith
  have b5 : ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x, conj ((v' + (J : ℂ) • w') x) * (cubeSource (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ) r f x -
        transposeSum (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ) x * f (samplePt r x.1))‖ ≤
      6 * √κ * Df * t := by
    refine (norm_scaled_pair_le hr0 _ _).trans ?_
    have hsrc := sum_source_sq_le hr0 υ hκ hκ0 (fun z => f (samplePt r z)) hF
    have h1 : √(∑ x : cube c₀ n, ‖cubeSource (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ) r f x -
        transposeSum (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ) x * f (samplePt r x.1)‖ ^ 2) ≤
        √κ * Df * √((1 + 2 * r) ^ 3) := by
      rw [← Real.sqrt_sq hDf, ← Real.sqrt_mul hκ0, ← Real.sqrt_mul (mul_nonneg hκ0 (sq_nonneg _))]
      exact Real.sqrt_le_sqrt hsrc
    have h6 := geom_le' hr
    have hi : 0 ≤ (r * √r)⁻¹ := inv_nonneg.2 (mul_nonneg hr0.le (Real.sqrt_nonneg _))
    calc scaledNorm r (v' + (J : ℂ) • w') * ((r * √r)⁻¹ * √(∑ x : cube c₀ n,
          ‖cubeSource (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ) r f x -
            transposeSum (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ) x * f (samplePt r x.1)‖ ^ 2))
        ≤ t * ((r * √r)⁻¹ * (√κ * Df * √((1 + 2 * r) ^ 3))) := by gcongr
      _ = t * (√κ * Df) * ((r * √r)⁻¹ * √((1 + 2 * r) ^ 3)) := by ring
      _ ≤ t * (√κ * Df) * 6 := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring
  have b6 := mass_numeric hr hJ0 v' w' (transposeSum (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ)) m S0 Y0 hm (fun x => ζ * psiS r Ψ x - f (samplePt r x)) hh0 hh1 hvanh hεM0 hεM
    Pt hdiam hK₅ hK₆ hS0 hY0
  refine (norm_six_le _ _ _ _ _ _).trans ?_
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b1 b2) b3) b4) b5) b6
  refine hsum.trans (le_of_eq ?_)
  unfold resErr
  ring

end QD.PHomresp
