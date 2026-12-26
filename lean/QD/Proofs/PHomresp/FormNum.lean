module

public import QD.Proofs.PHomresp.BcResidual
public import QD.Proofs.PHomresp.Norms

/-!
# Proposition 16.3: the form part of the residual as a number

The six error terms of `bc_residual`, bounded in terms of the test norm `t = tnorm r J (v', w')` (16.38),
(16.39) and Step 3: with the cell bounds `K₁` (shifted potentials, (16.30)), `K₂` (corrected fields), `K₃`
(the tensors `Σ_i`), `K₄` (the residuals `Y_i`, (16.31)), `Kp` (corrected fields on the enlarged boxes) and `ε_I`
((16.19)), the form part is at most
`2^{24} P (K₁/r + ε_I K₂ + a(1 + J)/r + K₃/r + K₄ + C_c J^{101} K_p/r) t`.
-/

@[expose] public section

open scoped ComplexConjugate

namespace QD.PHomresp

open QD.Lib.ResponseWeight


variable {M : ℕ} {sol : UpperSolMap M} {E J : ℝ} {ω : Input M} {Λ : Finset Site}

lemma sum_unit_eq (f : Unit → ℝ) : ∑ k : Unit, f k = f () := by
  simp

lemma sqrt_sum_wt_sq_le {r b : ℝ} (hr : 0 < r) (Pt : Finpartition Λ)
    (hdiam : ∀ Q ∈ Pt.parts, ∀ x ∈ Q, ∀ y ∈ Q, Site.norm (x - y) ≤ r) (y : Site → ℝ) (hb : 0 ≤ b)
    (hY : ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => y x) ≤ b) :
    √(∑ x ∈ Λ, (wt r x * y x) ^ 2) ≤ 2 ^ 5 * b * √((1 + 2 * r) ^ 3) := by
  have h := sum_wt_sq_le hr Pt (fun x (_ : Unit) => y x) hdiam hY
  simp only [sum_unit_eq] at h
  have h2 : ∑ x ∈ Λ, (wt r x * y x) ^ 2 ≤ ∑ x ∈ Λ, wt r x * y x ^ 2 := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [wt_pos hr x, wt_le_one hr x]) (sq_nonneg _)
  refine le_mul_sqrt_of_sq_le (by positivity) ?_
  calc (√(∑ x ∈ Λ, (wt r x * y x) ^ 2)) ^ 2 = ∑ x ∈ Λ, (wt r x * y x) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ 2 ^ 10 * b ^ 2 * (1 + 2 * r) ^ 3 := h2.trans h
    _ = (2 ^ 5 * b) ^ 2 * (1 + 2 * r) ^ 3 := by ring

lemma sum_norm_wt_le {r : ℝ} (hr : 0 < r) (v' : Λ → ℂ) :
    ∑ x : Λ, ‖v' x‖ * wt r x.1 ≤ √(∑ x, ‖v' x‖ ^ 2) * √((1 + 2 * r) ^ 3) := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => ‖v' x‖) (fun x => wt r x.1)).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  calc ∑ x : Λ, wt r x.1 ^ 2 ≤ ∑ x : Λ, wt r x.1 :=
        Finset.sum_le_sum fun x _ => by nlinarith [wt_pos hr x.1, wt_le_one hr x.1]
    _ = ∑ x ∈ Λ, wt r x := Finset.sum_coe_sort Λ (fun x => wt r x)
    _ ≤ (1 + 2 * r) ^ 3 := sum_wt_le hr _

/-- **The form part as a number.** -/
theorem bc_numeric {Qc : EdgeScalarField Site → ℝ} {Bc : LinearMap.BilinForm ℝ (EdgeScalarField Site)} {R : ℕ}
    {P r a εI : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hΨ : ContDiff ℝ 3 Ψ) (hD : DecayBound 3 P Ψ) (hr : 1 ≤ r) (hJ0 : 0 ≤ J)
    (hQc : ∀ p, Qc p = Bc p p) (hpos : ∀ p, 0 ≤ Qc p) (hN : ∀ p, Qc p ≤ 2 * cubeNorm Λ p ^ 2) (hεI : 0 ≤ εI)
    (far : Site → Prop)
    (hint : ∀ P P' : EdgeScalarField Site, (∀ x c, P x c ≠ 0 → far x) → (∀ x c, P' x c ≠ 0 → x ∈ Λ) →
      |polarize Qc P' P - statFormB sol E J ω P' P| ≤ εI * cubeNorm Λ P' * fnorm P)
    (hfar : ∀ x i, psiD r Ψ i x ≠ 0 → far x)
    (hs : ∀ x a y b, statKernel sol E J ω x a y b = statKernel sol E J ω y b x a)
    (hrange : ∀ x a y b, (R : ℝ) < (supDist x y : ℝ) → statKernel sol E J ω x a y b = 0)
    (hcov : ∀ z x a y b, statKernel sol E J (inputShift z ω) x a y b = statKernel sol E J ω (x + z) a (y + z) b)
    (v w : Fin 3 → Input M → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (ha0 : 0 ≤ a) (ha : ∀ i j, |A i j| ≤ a)
    (Sig : Fin 3 → Input M → Fin 3 → Fin 3 → ℝ) (hSig : ∀ i ω' k l, Sig i ω' k l = -Sig i ω' l k)
    (Y : Fin 3 → Input M → Option (Fin 3) → ℝ)
    (hres : ∀ i ω' c, statApply sol E J (ptOf v w i) ω' c = mainRes A Sig i ω' c + Y i ω' c)
    (hvan : ∀ x i, psiD r Ψ i x ≠ 0 → IsInner Λ x)
    (hvan' : ∀ x ∈ Λ, ∀ i', x + coordVec i' ∉ Λ → ∀ i, psiD r Ψ i x = 0)
    (Pt : Finpartition Λ) (hdiam : ∀ Q ∈ Pt.parts, ∀ x ∈ Q, ∀ y ∈ Q, Site.norm (x - y) ≤ r)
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
    (v' w' : Λ → ℂ) :
    ‖(r⁻¹ : ℂ) * sesq (polarize Qc) (pOf Λ v' w')
        (pOf Λ (trialPair Λ r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω)).1
          (trialPair Λ r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω)).2) -
      ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, conj (v' x) * opL A Ψ (samplePt r x.1)‖ ≤
      2 ^ 24 * P * (K₁ / r + εI * K₂ + a * (1 + J) / r + K₃ / r + K₄ + Cc * J ^ (101 : ℝ) * Kp / r) *
        tnorm r J (v', w') := by
  have hr0 : 0 < r := by linarith
  have hP := decay_P_nonneg hD
  have h := bc_residual hΨ hD hr hQc hpos hN hεI far hint hfar hs hrange hcov v w A ha Sig hSig Y hres hvan v' w'
  refine h.trans ?_
  set t := tnorm r J (v', w') with ht
  set N : ℝ := (1 + 2 * r) ^ 3 with hNdef
  have ht0 : 0 ≤ t := tnorm_nonneg hr0 J (v', w')
  have hN0 : 0 ≤ N := by positivity
  set p' := pOf Λ v' w' with hp'
  have hcn : cn Λ p' ≤ √r * t := cn_le_tnorm hr0 J v' w'
  have hcn0 : 0 ≤ cn Λ p' := cn_nonneg _
  set G := (r ^ 2)⁻¹ * (√r * √N) with hG
  have hG6 : G ≤ 6 := geom_le hr
  have hG0 : 0 ≤ G := by positivity
  -- b1
  have b1 : cn Λ ((r : ℂ) • pOf Λ (restr Λ (trialV r Ψ fun i => atS (v i) ω)) (restr Λ (trialW r Ψ fun i => atS (w i) ω)) -
      qField r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω)) ≤ 2 ^ 18 * (P * K₁ / r) * √N := by
    refine le_mul_sqrt_of_sq_le (by positivity) ?_
    refine (cn_gradErr_sq_le hΨ hD hr Pt hdiam hK₁ _ _ hV hvan').trans ?_
    have e : 3 * ((2 ^ 10 * P / r) ^ 2 * 4 ^ 2 * (2 ^ 10 * K₁ ^ 2 * (1 + 2 * r) ^ 3)) =
        3 * 2 ^ 34 * (P * K₁ / r) ^ 2 * N := by rw [hNdef]; ring
    rw [e]
    nlinarith [mul_nonneg (sq_nonneg (P * K₁ / r)) hN0]
  -- b2
  have b2 : cn Λ (qField r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω)) ≤ 2 ^ 8 * (P * K₂) * √N := by
    refine le_mul_sqrt_of_sq_le (by positivity) ?_
    rw [qField_eq]
    refine (cn_sq_psiY_le hD hr0 Pt hdiam _ hY2).trans ?_
    have e : 4 * (P ^ 2 * 3 ^ 2 * (2 ^ 10 * K₂ ^ 2 * (1 + 2 * r) ^ 3)) = 9 * 2 ^ 12 * (P * K₂) ^ 2 * N := by
      rw [hNdef]; ring
    rw [e]
    nlinarith [mul_nonneg (sq_nonneg (P * K₂)) hN0]
  -- b3
  have b3 : ∑ x : Λ, ‖v' x‖ * wt r x.1 ≤ r * √r * ((1 + J) * t) * √N :=
    (sum_norm_wt_le hr0 v').trans (mul_le_mul_of_nonneg_right (sqrt_sum_v_le hr hJ0 v' w') (Real.sqrt_nonneg _))
  -- b4
  have b4 : ‖sigRem Λ r Ψ (sigLat Sig ω) p'‖ ≤ 2 ^ 10 * P / r * (27 * (2 ^ 5 * K₃ * √N)) * cn Λ p' := by
    refine (norm_sigRem_le hΨ hD hr _ p' (pOf_supp v' w')).trans ?_
    have hterm : ∀ i k i', √(∑ x ∈ Λ, (wt r x * sigLat Sig ω i x k i') ^ 2) * cn Λ p' ≤ 2 ^ 5 * K₃ * √N * cn Λ p' :=
      fun i k i' => mul_le_mul_of_nonneg_right (sqrt_sum_wt_sq_le hr0 Pt hdiam _ hK₃ (hS i k i')) hcn0
    have hsum : ∑ i : Fin 3, ∑ k : Fin 3, ∑ i' : Fin 3, √(∑ x ∈ Λ, (wt r x * sigLat Sig ω i x k i') ^ 2) * cn Λ p' ≤
        27 * (2 ^ 5 * K₃ * √N) * cn Λ p' := by
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i' _ => hterm i k i').trans
        (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    calc 2 ^ 10 * P / r * ∑ i, ∑ k, ∑ i', √(∑ x ∈ Λ, (wt r x * sigLat Sig ω i x k i') ^ 2) * cn Λ p'
        ≤ 2 ^ 10 * P / r * (27 * (2 ^ 5 * K₃ * √N) * cn Λ p') :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  -- b5
  have b5 : ‖yTerm Λ r Ψ Y ω p'‖ ≤ cn Λ p' * (2 ^ 8 * (P * K₄) * √N) := by
    refine (norm_yTerm_le hD hr0 Pt hdiam Y ω hYs p').trans (mul_le_mul_of_nonneg_left ?_ hcn0)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hN0]
    have e : 4 * (P ^ 2 * 3 ^ 2 * (2 ^ 10 * K₄ ^ 2 * (1 + 2 * r) ^ 3)) = 9 * 2 ^ 12 * (P * K₄) ^ 2 * N := by
      rw [hNdef]; ring
    rw [e]
    nlinarith [mul_nonneg (sq_nonneg (P * K₄)) hN0]
  -- b6
  have b6 : ‖commTerm Λ sol E J ω r Ψ v w p'‖ ≤ cn Λ p' * (6 * (Cc * J ^ (101 : ℝ) * 2 ^ 10 * P * Kp / r) * √N) := by
    refine (norm_commTerm_le hΨ hD hr0 hCc hJ0 hcomm v w Pt hPt p').trans (mul_le_mul_of_nonneg_left ?_ hcn0)
    have hX : 0 ≤ Cc * J ^ (101 : ℝ) * 2 ^ 10 * P * Kp / r := by
      have : 0 ≤ J ^ (101 : ℝ) := Real.rpow_nonneg hJ0 _
      positivity
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 6 * (Cc * J ^ (101 : ℝ) * 2 ^ 10 * P * Kp / r) by positivity),
      ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt (le_of_eq ?_)
    ring
  -- assemble: every term is at most `G t (const)`
  have hJ101 : 0 ≤ J ^ (101 : ℝ) := Real.rpow_nonneg hJ0 _
  set Z := 2 ^ 21 * (P * K₁ / r) + 2 ^ 10 * εI * (P * K₂) + 9 * 2 ^ 10 * a * P * (1 + J) / r + 27 * 2 ^ 15 * P * K₃ / r +
    2 ^ 8 * (P * K₄) + 6 * 2 ^ 10 * Cc * J ^ (101 : ℝ) * P * Kp / r with hZ
  have hsr : 0 ≤ √r := Real.sqrt_nonneg _
  have hsN : 0 ≤ √N := Real.sqrt_nonneg _
  have c1 : 4 * 2 * cn Λ p' * cn Λ ((r : ℂ) • pOf Λ (restr Λ (trialV r Ψ fun i => atS (v i) ω))
      (restr Λ (trialW r Ψ fun i => atS (w i) ω)) - qField r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω)) ≤
      (√r * √N) * t * (2 ^ 21 * (P * K₁ / r)) := by
    calc _ ≤ 4 * 2 * (√r * t) * (2 ^ 18 * (P * K₁ / r) * √N) := by
          gcongr
          exact cn_nonneg _
      _ = _ := by ring
  have c2 : 4 * εI * cn Λ p' * cn Λ (qField r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω)) ≤
      (√r * √N) * t * (2 ^ 10 * εI * (P * K₂)) := by
    calc _ ≤ 4 * εI * (√r * t) * (2 ^ 8 * (P * K₂) * √N) := by
          gcongr
          exact cn_nonneg _
      _ = _ := by ring
  have c3 : 9 * a * (2 ^ 10 * P / r ^ 2) * ∑ x : Λ, ‖v' x‖ * wt r x.1 ≤
      (√r * √N) * t * (9 * 2 ^ 10 * a * P * (1 + J) / r) := by
    calc _ ≤ 9 * a * (2 ^ 10 * P / r ^ 2) * (r * √r * ((1 + J) * t) * √N) := by gcongr
      _ = _ := by field_simp
  have c4 : ‖sigRem Λ r Ψ (sigLat Sig ω) p'‖ ≤ (√r * √N) * t * (27 * 2 ^ 15 * P * K₃ / r) := by
    calc _ ≤ 2 ^ 10 * P / r * (27 * (2 ^ 5 * K₃ * √N)) * (√r * t) := by
          refine b4.trans (mul_le_mul_of_nonneg_left hcn (by positivity))
      _ = _ := by ring
  have c5 : ‖yTerm Λ r Ψ Y ω p'‖ ≤ (√r * √N) * t * (2 ^ 8 * (P * K₄)) := by
    calc _ ≤ (√r * t) * (2 ^ 8 * (P * K₄) * √N) := b5.trans (mul_le_mul_of_nonneg_right hcn (by positivity))
      _ = _ := by ring
  have c6 : ‖commTerm Λ sol E J ω r Ψ v w p'‖ ≤ (√r * √N) * t * (6 * 2 ^ 10 * Cc * J ^ (101 : ℝ) * P * Kp / r) := by
    calc _ ≤ (√r * t) * (6 * (Cc * J ^ (101 : ℝ) * 2 ^ 10 * P * Kp / r) * √N) :=
          b6.trans (mul_le_mul_of_nonneg_right hcn (by positivity))
      _ = _ := by ring
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add c1 c2) c3) c4) c5) c6
  have hZ0 : 0 ≤ Z := by positivity
  have hfin : (r ^ 2)⁻¹ * ((√r * √N) * t * Z) ≤ 6 * t * Z := by
    have : (r ^ 2)⁻¹ * ((√r * √N) * t * Z) = G * (t * Z) := by rw [hG]; ring
    rw [this]
    calc G * (t * Z) ≤ 6 * (t * Z) := mul_le_mul_of_nonneg_right hG6 (by positivity)
      _ = 6 * t * Z := by ring
  have hZle : 6 * Z ≤ 2 ^ 24 * P * (K₁ / r + εI * K₂ + a * (1 + J) / r + K₃ / r + K₄ + Cc * J ^ (101 : ℝ) * Kp / r) := by
    have e : 2 ^ 24 * P * (K₁ / r + εI * K₂ + a * (1 + J) / r + K₃ / r + K₄ + Cc * J ^ (101 : ℝ) * Kp / r) =
        2 ^ 24 * (P * K₁ / r) + 2 ^ 24 * εI * (P * K₂) + 2 ^ 24 * a * P * (1 + J) / r + 2 ^ 24 * P * K₃ / r +
          2 ^ 24 * (P * K₄) + 2 ^ 24 * Cc * J ^ (101 : ℝ) * P * Kp / r := by ring
    rw [e, hZ]
    have t1 : 0 ≤ P * K₁ / r := by positivity
    have t2 : 0 ≤ εI * (P * K₂) := by positivity
    have t3 : 0 ≤ a * P * (1 + J) / r := by positivity
    have t4 : 0 ≤ P * K₃ / r := by positivity
    have t5 : 0 ≤ P * K₄ := by positivity
    have t6 : 0 ≤ Cc * J ^ (101 : ℝ) * P * Kp / r := by positivity
    have e2 : 6 * (2 ^ 21 * (P * K₁ / r) + 2 ^ 10 * εI * (P * K₂) + 9 * 2 ^ 10 * a * P * (1 + J) / r +
        27 * 2 ^ 15 * P * K₃ / r + 2 ^ 8 * (P * K₄) + 6 * 2 ^ 10 * Cc * J ^ (101 : ℝ) * P * Kp / r) =
        6 * 2 ^ 21 * (P * K₁ / r) + 6 * 2 ^ 10 * (εI * (P * K₂)) + 54 * 2 ^ 10 * (a * P * (1 + J) / r) +
          162 * 2 ^ 15 * (P * K₃ / r) + 6 * 2 ^ 8 * (P * K₄) + 36 * 2 ^ 10 * (Cc * J ^ (101 : ℝ) * P * Kp / r) := by ring
    have e3 : 2 ^ 24 * (P * K₁ / r) + 2 ^ 24 * εI * (P * K₂) + 2 ^ 24 * a * P * (1 + J) / r + 2 ^ 24 * P * K₃ / r +
        2 ^ 24 * (P * K₄) + 2 ^ 24 * Cc * J ^ (101 : ℝ) * P * Kp / r =
        2 ^ 24 * (P * K₁ / r) + 2 ^ 24 * (εI * (P * K₂)) + 2 ^ 24 * (a * P * (1 + J) / r) + 2 ^ 24 * (P * K₃ / r) +
          2 ^ 24 * (P * K₄) + 2 ^ 24 * (Cc * J ^ (101 : ℝ) * P * Kp / r) := by ring
    rw [e2, e3]
    linarith
  have hsum' : (√r * √N) * t * (2 ^ 21 * (P * K₁ / r)) + (√r * √N) * t * (2 ^ 10 * εI * (P * K₂)) +
      (√r * √N) * t * (9 * 2 ^ 10 * a * P * (1 + J) / r) + (√r * √N) * t * (27 * 2 ^ 15 * P * K₃ / r) +
      (√r * √N) * t * (2 ^ 8 * (P * K₄)) + (√r * √N) * t * (6 * 2 ^ 10 * Cc * J ^ (101 : ℝ) * P * Kp / r) =
      (√r * √N) * t * Z := by rw [hZ]; ring
  rw [hsum'] at hsum
  calc (r ^ 2)⁻¹ * _ ≤ (r ^ 2)⁻¹ * ((√r * √N) * t * Z) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 6 * t * Z := hfin
    _ = t * (6 * Z) := by ring
    _ ≤ t * (2 ^ 24 * P * (K₁ / r + εI * K₂ + a * (1 + J) / r + K₃ / r + K₄ + Cc * J ^ (101 : ℝ) * Kp / r)) :=
        mul_le_mul_of_nonneg_left hZle ht0
    _ = _ := by ring

end QD.PHomresp
