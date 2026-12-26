module

public import QD.Statements.M15.IncrementsCharacter
public import QD.Statements.M15.IncrementsColumns
public import QD.Statements.M15.IncrementsTime
public import QD.Proofs.IncrementsCharacter.Inputs
public import QD.Proofs.IncrementsCharacter.Pieces
public import QD.Proofs.IncrementsCharacter.Plateau

/-!
# Lemma 20.5: increments of the position character

 .

The proof from the statements of Lemma 20.3 (order zero), Lemma 20.4 (order `2m₂`),
`AvNormClaim` and the algebra of the Borel calculus.

* Step 1 (`Algebra`, `Plateau`, `Inputs`): the difference is `δ^{-1}⟨w₁, [Ψ_q, T]w₂⟩`, `T = (e^{-iuH} - 1_{|u|δ≤1}e^{-iuE})F₀(H)`, and
  `‖T‖ ≤ C ι_u`, `ι_u = min(1, |u|δ)`.
* Step 2 (`Cutoffs`, `Square`, `AvUse`, `Pieces`): the dyadic pieces of the commutator and their averaged norms (20.11).
* Step 3 (this file, `Sums`): the moments of the pieces on `Ωe` and their sum.
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped InnerProductSpace ContDiff

namespace QD.IncrementsCharacter

open QD.Lib.ResolventLimit QD.Lib.MatrixCalculus

variable {M : ℕ}

/-- **The averaged norm of a dyadic piece** (20.11), from the whole column of `F₀(H)` and the tails of `T`. -/
lemma integral_colv_piece {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (T G B : Ω → Hil M →L[ℂ] Hil M)
    (q : R3) {r δ Tu b₀ ι CT W : ℝ} (hr : 0 < r) (hTu : 1 ≤ Tu) (j m : ℕ) (hδ : 0 ≤ δ) (hCT : 0 ≤ CT)
    (hW : 0 ≤ W)
    (hB : ∀ w, ∀ a b : Site × Fin M, ⟪basisVec a.1 a.2, B w (basisVec b.1 b.2)⟫_ℂ =
      (ph q r a.1 - ph q r b.1) * wt j (Site.toE a.1 - Site.toE b.1) *
        ⟪basisVec a.1 a.2, T w (basisVec b.1 b.2)⟫_ℂ)
    (hTG : ∀ w v, ‖T w v‖ ≤ b₀ * ι * ‖G w v‖) (hGi : Integrable (fun w => colv (G w)) P)
    (hGW : ∫ w, colv (G w) ∂P ≤ W * δ)
    (htail : ∀ R : ℝ, 1 ≤ R → Integrable (fun w => tailcol R (T w)) P ∧ ∫ w, tailcol R (T w) ∂P ≤
      CT * δ * min 1 (Real.sqrt Tu * (Real.sqrt Tu / R) ^ (2 * (2 * m))) * ι ^ 2) :
    ∫ w, colv (B w) ∂P ≤ (‖q‖ * 2 ^ j / r) ^ 2 * (4 * 8 ^ (2 * (2 * m)) * (CT + b₀ ^ 2 * W) * δ * ι ^ 2) *
      min 1 (Real.sqrt Tu * (Real.sqrt Tu / 2 ^ j) ^ (2 * (2 * m))) := by
  set n := 2 * (2 * m) with hn
  set μj := min 1 (Real.sqrt Tu * (Real.sqrt Tu / 2 ^ j) ^ n) with hμ
  have hμ0 : 0 ≤ μj := le_min zero_le_one
    (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (div_nonneg (Real.sqrt_nonneg _) (pow_nonneg zero_le_two _)) _))
  have hc : (2 * ‖q‖ * 2 ^ j / r) ^ 2 = 4 * (‖q‖ * 2 ^ j / r) ^ 2 := by ring
  have h8 : (0 : ℝ) ≤ 8 ^ n := pow_nonneg (by norm_num) _
  have hfin : ∀ (g : Ω → ℝ) (V : ℝ), Integrable g P → (∫ w, g w ∂P ≤ V) →
      (∀ w, colv (B w) ≤ 4 * (‖q‖ * 2 ^ j / r) ^ 2 * g w) →
      V ≤ 8 ^ n * μj * ((CT + b₀ ^ 2 * W) * δ * ι ^ 2) →
      ∫ w, colv (B w) ∂P ≤ (‖q‖ * 2 ^ j / r) ^ 2 * (4 * 8 ^ n * (CT + b₀ ^ 2 * W) * δ * ι ^ 2) * μj := by
    intro g V hg hgV hBg hV
    refine (integral_mono_of_nonneg (ae_of_all _ fun w => colv_nonneg _) (hg.const_mul _) (ae_of_all _ hBg)).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hgV.trans hV) (mul_nonneg (by norm_num) (sq_nonneg _))).trans_eq ?_
    ring
  have hrest : 0 ≤ 8 ^ n * μj * (δ * ι ^ 2) := mul_nonneg (mul_nonneg h8 hμ0) (mul_nonneg hδ (sq_nonneg _))
  have hbW : 0 ≤ b₀ ^ 2 * W := mul_nonneg (sq_nonneg _) hW
  by_cases hj : j < 3
  · refine hfin (fun w => (b₀ * ι) ^ 2 * colv (G w)) ((b₀ * ι) ^ 2 * (W * δ)) (hGi.const_mul _) ?_ (fun w => ?_) ?_
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hGW (sq_nonneg _)
    · rw [← hc]
      exact (colv_piece_le hr (hB w)).trans
        (mul_le_mul_of_nonneg_left (colv_mono (hTG w)) (sq_nonneg _))
    · have h1 : 1 ≤ 8 ^ n * μj := one_le_mu hTu hj n
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hbW (mul_nonneg hδ (sq_nonneg ι)))
      have h3 := mul_nonneg hrest hCT
      nlinarith only [h2, h3]
  · have hj3 : 3 ≤ j := not_lt.1 hj
    obtain ⟨hi, hle⟩ := htail (2 ^ (j - 3)) (one_le_pow₀ one_le_two)
    refine hfin (fun w => tailcol (2 ^ (j - 3)) (T w)) _ hi hle (fun w => ?_) ?_
    · rw [← hc]
      exact colv_piece_tail_le hr hj3 (hB w)
    · have h1 := mn_shift Tu hj3 n
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hCT (mul_nonneg hδ (sq_nonneg ι)))
      have h3 := mul_nonneg hrest hbW
      nlinarith only [h2, h3]

/-- The difference of `Υ_q` for the chosen calculus `Φ` is `δ^{-1}⟨w₁, [Ψ_q, T]w₂⟩` for the canonical calculus of a good
matrix. -/
lemma inner_upsilon_sub_psi (hAlg : BorelCalculusAlgebra.Stmt) {h : Mat M} (gh : QD.Lib.ResolventLimit.Good h)
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus (hamOp h).closure Φ) {χ₀ χ₁ χ₂ : ℝ → ℝ} {E δ : ℝ}
    (hχ₀ : Continuous χ₀) (hχ₁ : Continuous χ₁) (hχ₂ : Continuous χ₂) (hf₀s : HasCompactSupport (filterFn χ₀ E δ))
    (hf₁s : HasCompactSupport (filterFn χ₁ E δ)) (hf₂s : HasCompactSupport (filterFn χ₂ E δ)) {Kp : ℝ}
    (hb₀ : ∀ θ, |χ₀ θ| ≤ 1) (hb₁ : ∀ θ, |χ₁ θ| ≤ Kp) (hb₂ : ∀ θ, |χ₂ θ| ≤ Kp)
    (h₁ : ∀ s, filterFn χ₀ E δ s * filterFn χ₁ E δ s = filterFn χ₁ E δ s)
    (h₂ : ∀ s, filterFn χ₀ E δ s * filterFn χ₂ E δ s = filterFn χ₂ E δ s) (r : ℝ) (q : R3) (t t' : ℝ)
    (ψ₁ ψ₂ : Hil M) :
    ⟪ψ₁, (upsilonOp Φ χ₁ χ₂ E δ r q t' - upsilonOp Φ χ₁ χ₂ E δ r q t) ψ₂⟫_ℂ =
      (δ : ℂ)⁻¹ * ⟪psi h (esymb (r ^ 2 * t') * filterFn χ₁ E δ) ψ₁,
        (phaseMultiplier M q r ∘L psi h (kfun χ₀ E δ (r ^ 2 * (t' - t))) -
          psi h (kfun χ₀ E δ (r ^ 2 * (t' - t))) ∘L phaseMultiplier M q r)
          (psi h (esymb (r ^ 2 * t) * filterFn χ₂ E δ) ψ₂)⟫_ℂ := by
  have hf₀ : Continuous (filterFn χ₀ E δ) := continuous_filterFn hχ₀
  have hf₁ : Continuous (filterFn χ₁ E δ) := continuous_filterFn hχ₁
  have hf₂ : Continuous (filterFn χ₂ E δ) := continuous_filterFn hχ₂
  have un : ∀ f : ℝ → ℂ, Continuous f → HasCompactSupport f → Φ f = psi h f := fun f hf hfs =>
    calc_unique gh hΦ (psi_calc gh) hf hfs
  have u₁ := un (esymb (r ^ 2 * t') * filterFn χ₁ E δ) ((continuous_esymb _).mul hf₁) hf₁s.mul_left
  have u₂ := un (esymb (r ^ 2 * t) * filterFn χ₂ E δ) ((continuous_esymb _).mul hf₂) hf₂s.mul_left
  have uk := un (kfun χ₀ E δ (r ^ 2 * (t' - t)))
    (((continuous_esymb _).sub continuous_const).mul hf₀) hf₀s.mul_left
  have key := inner_upsilon_sub hAlg hΦ χ₀ χ₁ χ₂ E δ r q t t' (cphase (r ^ 2 * (t' - t)) δ E) hf₀.measurable
    ⟨1, norm_filterFn_le hb₀⟩ hf₁.measurable ⟨Kp, norm_filterFn_le hb₁⟩ hf₂.measurable ⟨Kp, norm_filterFn_le hb₂⟩
    h₁ h₂ ψ₁ ψ₂
  rw [← u₁, ← u₂, ← uk]
  exact key

/-- A cutoff equal to one on the support of `χ` absorbs its filter. -/
lemma filterFn_mul_of_one {χ₀ χ : ℝ → ℝ} {E δ : ℝ} (h : ∀ θ ∈ tsupport χ, χ₀ θ = 1) (s : ℝ) :
    filterFn χ₀ E δ s * filterFn χ E δ s = filterFn χ E δ s := by
  by_cases h0 : χ ((s - E) / δ) = 0
  · rw [filterFn, filterFn, h0, Complex.ofReal_zero, mul_zero]
  · rw [filterFn, filterFn, h _ (subset_tsupport χ h0), Complex.ofReal_one, one_mul]

/-- **Lemma 20.5**. -/
theorem proof (hCol : IncrementsColumns.Stmt) (hTime : IncrementsTime.Stmt) (hAv : AvNormClaim.Stmt)
    (hAlg : BorelCalculusAlgebra.Stmt) : IncrementsCharacter.Stmt := by
  intro μc cstar Rdep hlaw margin Lb Kp hmargin m hm
  set mg := min margin 1 with hmg
  have hmg0 : 0 < mg := lt_min hmargin one_pos
  have hmg1 : mg ≤ 1 := min_le_right _ _
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_uniform_cover (2 * m + 4) (r := mg / 2) (by positivity)
  set L := |Lb| + 1 with hL
  have hL0 : 0 ≤ L := by positivity
  obtain ⟨M₁, h₁⟩ := tail_bound hTime hAlg hlaw (margin := mg / 4) (by positivity) L K₀ m
  obtain ⟨M₂, h₂⟩ := column_bound hCol hlaw (a := -2 + mg / 4) (b := 2 - mg / 4) (by linarith) (by linarith)
    (by linarith) L
  obtain ⟨KF, hKF0, hKF⟩ := exists_pieces
  refine ⟨max M₁ M₂, fun M hM => ?_⟩
  obtain ⟨CT, hCT0, hT⟩ := h₁ M ((le_max_left _ _).trans hM)
  obtain ⟨CC, hCC0, hC⟩ := h₂ M ((le_max_right _ _).trans hM)
  set W := CC * K₀ ^ 2 with hW
  have hW0 : 0 ≤ W := mul_nonneg hCC0 (sq_nonneg _)
  set A := 4 * 8 ^ (2 * (2 * m)) * (CT + (L + 1) ^ 2 * W) with hA
  set D := max 1 ((KF * (L + 1)) ^ (2 * (m - 1)) * (M * Kp ^ 2 * A)) with hD
  have hD0 : 0 ≤ D := zero_le_one.trans (le_max_left _ _)
  refine ⟨4 ^ (2 * m) * D, ?_⟩
  intro Ω _ P c H hP hc hH Φf hΦ χ₁ χ₂ E δ hχ₁ hs₁ hd₁ hχ₂ hs₂ hd₂ ha₁ ha₂ hδ0 hδ1 x₀ y₀ ψ₁ ψ₂ hψ₁ hψ₂ hx hy
    Ωe 𝒦 hΩm h𝒦 hΩ r q t t' hr u Tu g
  have hr0 : 0 < r := two_pos.trans_le hr
  have hHm : Measurable H := hH.2.1
  have hgood := ae_good_sample hlaw hc hH
  -- the plateau
  obtain ⟨χ₀, hχ₀, hone, hle1, hcov, hd₀⟩ := hK₀ (tsupport χ₁ ∪ tsupport χ₂)
    (isCompact_Icc.of_isClosed_subset ((isClosed_tsupport _).union (isClosed_tsupport _))
      (Set.union_subset hs₁ hs₂))
  obtain ⟨hs₀, ha₀, hwin⟩ := cover_window hmargin hδ0 hδ1 hs₁ hs₂ ha₁ ha₂ hcov
  have hf₁c : Continuous (filterFn χ₁ E δ) := continuous_filterFn hχ₁.continuous
  have hf₂c : Continuous (filterFn χ₂ E δ) := continuous_filterFn hχ₂.continuous
  have hf₀s : HasCompactSupport (filterFn χ₀ E δ) := hasCompactSupport_filterFn hs₀ hδ0
  have hf₁s : HasCompactSupport (filterFn χ₁ E δ) := hasCompactSupport_filterFn hs₁ hδ0
  have hf₂s : HasCompactSupport (filterFn χ₂ E δ) := hasCompactSupport_filterFn hs₂ hδ0
  have hKp₁ : ∀ θ, |χ₁ θ| ≤ Kp := fun θ => by simpa only [iteratedDeriv_zero] using hd₁ 0 (by norm_num) θ
  have hKp₂ : ∀ θ, |χ₂ θ| ≤ Kp := fun θ => by simpa only [iteratedDeriv_zero] using hd₂ 0 (by norm_num) θ
  have hKp0 : 0 ≤ Kp := (abs_nonneg _).trans (hKp₁ 0)
  -- the functions of `H`
  set k : ℝ → ℂ := kfun χ₀ E δ u with hk
  set e₁ : ℝ → ℂ := esymb (r ^ 2 * t') * filterFn χ₁ E δ with he₁
  set e₂ : ℝ → ℂ := esymb (r ^ 2 * t) * filterFn χ₂ E δ with he₂
  have hkc : Continuous k := continuous_kfun hχ₀.continuous u
  have hks : HasCompactSupport k := hasCompactSupport_kfun hs₀ hδ0 u
  have he₁c : Continuous e₁ := (continuous_esymb _).mul hf₁c
  have he₂c : Continuous e₂ := (continuous_esymb _).mul hf₂c
  have he₁s : HasCompactSupport e₁ := hf₁s.mul_left
  have he₂s : HasCompactSupport e₂ := hf₂s.mul_left
  have he₁b : ∀ s, ‖e₁ s‖ ≤ Kp := fun s => by
    rw [he₁, Pi.mul_apply, norm_mul, norm_esymb, one_mul]
    exact norm_filterFn_le hKp₁ s
  have he₂b : ∀ s, ‖e₂ s‖ ≤ Kp := fun s => by
    rw [he₂, Pi.mul_apply, norm_mul, norm_esymb, one_mul]
    exact norm_filterFn_le hKp₂ s
  set ι : ℝ := min 1 (|u| * δ) with hι
  have hι0 : 0 ≤ ι := le_min zero_le_one (mul_nonneg (abs_nonneg _) hδ0.le)
  have hTu : 1 ≤ Tu := ((one_le_inv₀ hδ0).2 hδ1).trans (le_max_right _ _)
  set Tf : Mat M → Hil M →L[ℂ] Hil M := fun h => psi h k with hTf
  have hTG : ∀ h v, ‖Tf h v‖ ≤ (L + 1) * ι * ‖psi h (filterFn χ₀ E δ) v‖ := fun h v =>
    norm_kfun_apply_le hAlg hχ₀.continuous hle1 hs₀ hL0 hδ0 u h v
  have hTb : ∀ h, ‖Tf h‖ ≤ (L + 1) * ι := fun h => norm_kfun_le hAlg hχ₀.continuous hle1 hs₀ hL0 hδ0 u h
  have hGi : Integrable (fun w => colv (psi (H w) (filterFn χ₀ E δ))) P :=
    integrable_colv (T := fun w => psi (H w) (filterFn χ₀ E δ))
      (fun a b => (entryMeasurable_psi (continuous_filterFn hχ₀.continuous) hf₀s a b).comp hHm) (b := 1)
      fun w => norm_psi_le hAlg (H w) (continuous_filterFn hχ₀.continuous).measurable zero_le_one
        (norm_filterFn_le hle1)
  have hGW : ∫ w, colv (psi (H w) (filterFn χ₀ E δ)) ∂P ≤ W * δ :=
    hC Ω P c H hc hH χ₀ E δ K₀ hχ₀ hle1 hs₀ hδ0 hδ1 hwin fun i hi θ => hd₀ i (by omega) θ
  -- the dyadic pieces
  choose Bf hBn hBe hBl using fun h : Mat M => hKF M r hr0 q (Tf h)
  have hBm : ∀ j, EntryMeasurable fun h => Bf h j := fun j =>
    entryMeasurable_piece (fun h => Bf h j) Tf q r j (fun h => hBe h j) (entryMeasurable_psi hkc hks)
  have hBb : ∀ j h, ‖Bf h j‖ ≤ KF * (2 ^ j / r) * ‖q‖ * ((L + 1) * ι) := fun j h =>
    (hBn h j).trans (mul_le_mul_of_nonneg_left (hTb h) (by positivity))
  set a : ℕ → ℝ := fun j => ‖q‖ * 2 ^ j / r with ha
  set μj : ℕ → ℝ := fun j => min 1 (Real.sqrt Tu * (Real.sqrt Tu / 2 ^ j) ^ (2 * (2 * m))) with hμj
  have hμ0 : ∀ j, 0 ≤ μj j := fun j => le_min zero_le_one
    (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (div_nonneg (Real.sqrt_nonneg _) (pow_nonneg zero_le_two _)) _))
  have hav : ∀ j, ∫ w, colv (Bf (H w) j) ∂P ≤ a j ^ 2 * (A * δ * ι ^ 2) * μj j := fun j =>
    integral_colv_piece (fun w => Tf (H w)) (fun w => psi (H w) (filterFn χ₀ E δ)) (fun w => Bf (H w) j) q hr0
      hTu j m hδ0.le hCT0 hW0 (fun w => hBe (H w) j) (fun w => hTG (H w)) hGi hGW
      (fun R hR => hT Ω P c H hP hc hH χ₀ E δ hχ₀ hs₀ hd₀ hδ0 hδ1 ha₀ u R hR)
  have hX : ∀ j, Integrable (fun w => ‖Bf (H w) j (psi (H w) e₂ ψ₂)‖ ^ 2) P ∧
      ∫ w, ‖Bf (H w) j (psi (H w) e₂ ψ₂)‖ ^ 2 ∂P ≤ M * Kp ^ 2 * (a j ^ 2 * (A * δ * ι ^ 2) * μj j) := by
    intro j
    have h := piece_apply hAv hAlg hlaw hc hH hkc hks he₂c he₂s hKp0 he₂b (fun h => Bf h j) q r j
      (fun h => hBe h j) (hBb j) y₀ ψ₂ hψ₂ hy
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left (hav j) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))⟩
  -- the pairings `Y_j`
  set Y : ℕ → Ω → ℂ := fun j w => (δ : ℂ)⁻¹ * ⟪psi (H w) e₁ ψ₁, Bf (H w) j (psi (H w) e₂ ψ₂)⟫_ℂ with hY
  set Yl : Ω → ℂ := fun w => (δ : ℂ)⁻¹ * ⟪psi (H w) e₁ ψ₁,
    (phaseMultiplier M q r ∘L Tf (H w) - Tf (H w) ∘L phaseMultiplier M q r) (psi (H w) e₂ ψ₂)⟫_ℂ with hYl
  have hw : ∀ (f : ℝ → ℂ), Measurable f → (∀ s, ‖f s‖ ≤ Kp) → ∀ (ψ : Hil M), ‖ψ‖ = 1 → ∀ h : Mat M,
      ‖psi h f ψ‖ ≤ Kp := by
    intro f hf hfb ψ hψ h
    refine ((psi h f).le_opNorm ψ).trans ?_
    rw [hψ, mul_one]
    exact norm_psi_le hAlg h hf hKp0 hfb
  have hYm : ∀ j, Measurable (Y j) := fun j =>
    ((measurable_pairing he₁c he₁s he₂c he₂s (fun h => Bf h j) (hBm j) ψ₁ ψ₂).comp hHm).const_mul _
  have hYb : ∀ j, ∃ C : ℝ, ∀ w, ‖Y j w‖ ≤ C := by
    intro j
    refine ⟨‖(δ : ℂ)⁻¹‖ * (Kp * (KF * (2 ^ j / r) * ‖q‖ * ((L + 1) * ι) * Kp)), fun w => ?_⟩
    rw [hY]
    dsimp only
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul (hw e₁ he₁c.measurable he₁b ψ₁ hψ₁ (H w)) ?_ (norm_nonneg _) hKp0)) (norm_nonneg _)
    exact ((Bf (H w) j).le_opNorm _).trans (mul_le_mul (hBb j (H w)) (hw e₂ he₂c.measurable he₂b ψ₂ hψ₂ (H w))
      (norm_nonneg _) (by positivity))
  have hΩae : ∀ᵐ w ∂P.restrict Ωe, ‖psi (H w) e₁ ψ₁‖ ^ 2 ≤ 𝒦 * δ ∧ ‖psi (H w) e₂ ψ₂‖ ^ 2 ≤ 𝒦 * δ := by
    rw [ae_restrict_iff' hΩm]
    filter_upwards [hΦ, hgood] with w hΦw gw hwΩ
    have key : ∀ (f : ℝ → ℂ), Continuous f → HasCompactSupport f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) → ∀ (τ : ℝ)
        (ψ : Hil M), ‖Φf w f ψ‖ ^ 2 ≤ 𝒦 * δ → ‖psi (H w) (esymb τ * f) ψ‖ ^ 2 ≤ 𝒦 * δ := by
      intro f hf hfs hfb τ ψ h
      rw [calc_unique gw hΦw (psi_calc gw) hf hfs] at h
      exact (pow_le_pow_left₀ (norm_nonneg _)
        (norm_evolved_le hAlg (psi_calc gw) hf.measurable hfb τ ψ) 2).trans h
    exact ⟨key _ hf₁c hf₁s ⟨Kp, norm_filterFn_le hKp₁⟩ _ ψ₁ (hΩ w hwΩ).1,
      key _ hf₂c hf₂s ⟨Kp, norm_filterFn_le hKp₂⟩ _ ψ₂ (hΩ w hwΩ).2⟩
  have h𝒦0 : 0 ≤ 𝒦 := zero_le_one.trans h𝒦
  have hYm2 : ∀ j, ∫ w in Ωe, ‖Y j w‖ ^ (2 * m) ∂P ≤
      D * Real.sqrt Tu * ((𝒦 * ι * ‖q‖ / r) * (2 ^ j * min 1 (Tu / 4 ^ j))) ^ (2 * m) := by
    intro j
    have ha0 : 0 ≤ a j := by positivity
    have hpt : ∀ᵐ w ∂P.restrict Ωe, ‖Y j w‖ ≤ 𝒦 * (KF * (L + 1) * (ι * a j)) ∧
        ‖Y j w‖ ^ 2 ≤ 𝒦 / δ * ‖Bf (H w) j (psi (H w) e₂ ψ₂)‖ ^ 2 := by
      refine hΩae.mono fun w hwb => ?_
      have hβ : KF * (2 ^ j / r) * ‖q‖ * ((L + 1) * ι) = KF * (L + 1) * (ι * a j) := by
        rw [ha]
        ring
      exact norm_pairing_le _ _ _ hδ0 hwb.1 hwb.2 ((hBb j (H w)).trans_eq hβ)
    have hV : ∫ w in Ωe, ‖Bf (H w) j (psi (H w) e₂ ψ₂)‖ ^ 2 ∂P ≤
        M * Kp ^ 2 * (a j ^ 2 * (A * δ * ι ^ 2) * μj j) :=
      (setIntegral_le_integral (hX j).1 (ae_of_all _ fun w => sq_nonneg _)).trans (hX j).2
    refine (piece_moment (μ := P.restrict Ωe) (Y j) _ (hX j).1.restrict h𝒦 (by positivity) hι0 ha0 hδ0 hD0
      (hμ0 j) m hm hpt hV (le_max_right _ _) (mu_le hTu j m)).trans_eq ?_
    have e : 𝒦 * (ι * a j) * min 1 (Tu / 4 ^ j) = (𝒦 * ι * ‖q‖ / r) * (2 ^ j * min 1 (Tu / 4 ^ j)) := by
      rw [ha]
      ring
    rw [e]
  -- the sum of the pieces
  have hlim : ∀ w, Tendsto (fun n => ∑ j ∈ Finset.range (n + 1), Y j w) atTop (𝓝 (Yl w)) := by
    intro w
    have h := (hBl (H w) (psi (H w) e₁ ψ₁) (psi (H w) e₂ ψ₂)).const_mul (δ : ℂ)⁻¹
    refine h.congr fun n => ?_
    rw [sum_apply, inner_sum, Finset.mul_sum]
  obtain ⟨hI, hIle⟩ := moment_sum (μ := P.restrict Ωe) m hm Y Yl hYm hYb hlim hD0 hTu
    (a := 𝒦 * ι * ‖q‖ / r) (by positivity) hYm2
  have hg : ∀ᵐ w ∂P, ‖Yl w‖ ^ (2 * m) = g w := by
    filter_upwards [hΦ, hgood] with w hΦw gw
    have h := inner_upsilon_sub_psi hAlg gw hΦw hχ₀.continuous hχ₁.continuous hχ₂.continuous hf₀s hf₁s hf₂s
      hle1 hKp₁ hKp₂ (filterFn_mul_of_one fun θ hθ => hone θ (Or.inl hθ))
      (filterFn_mul_of_one fun θ hθ => hone θ (Or.inr hθ)) r q t t' ψ₁ ψ₂
    exact (congrArg (fun z : ℂ => ‖z‖ ^ (2 * m)) h).symm
  have hgr : (fun w => ‖Yl w‖ ^ (2 * m)) =ᵐ[P.restrict Ωe] g := ae_restrict_of_ae hg
  refine ⟨hI.congr hgr, ?_⟩
  rw [← integral_congr_ae hgr]
  refine hIle.trans ?_
  have hιu : ι ^ 2 * Tu ≤ r ^ 2 * |t' - t| := by
    refine (iota_sq_mul_le u hδ0).trans_eq ?_
    rw [show u = r ^ 2 * (t' - t) from rfl, abs_mul, abs_of_nonneg (sq_nonneg r)]
  exact final_bound hD0 h𝒦0 (norm_nonneg q) hr0 (zero_le_one.trans hTu) hιu m

end QD.IncrementsCharacter
