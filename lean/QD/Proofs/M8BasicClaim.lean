module

public import QD.Statements.M8.M8BasicClaim
public import QD.Statements.M1.M1Walk
public import QD.Statements.P1.MscEquationClaim
public import QD.Lib.UpperUniqueHermitian
public import QD.Lib.M8Lengths
public import QD.Lib.HeightLength
public import QD.Lib.OrbitalNorms
public import QD.Lib.Walk
public import QD.Lib.Semicircle
public import QD.Lib.ProfileBounds
public import QD.Lib.M8Shared
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Proof of claim `M8BasicClaim` (the bounds before stopping)

§13.2. The initial estimate gives the crude bounds of `G_{s₀}`, the stopping clauses give the block change
`< ℓ_in^{-0.01}` and the two distances; `|msc(z)|^{-2} = 1 + η / Im msc(z)` gives `‖K⁺‖ ≤ h²`, and (5.12) gives
`‖K⁺‖_{1→2} ≤ C √h`. The shifted resolvents of the statement and of the clauses are identified by the uniqueness of the upper
solution (`QD.Lib.UpperUniqueHermitian`).
-/

public section

open scoped Matrix ComplexOrder ComplexConjugate Topology Matrix.Norms.L2Operator
open Filter QD.Lib.UpperUniqueHermitian QD.Lib.M8Lengths QD.Lib.HeightLength QD.Lib.ProfileBounds QD.Lib.M8Shared

namespace QD.M8BasicClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `|msc(z)|^{-2} ≥ 1 + Im z` in the form of the walk parameter `λ`. -/
lemma one_add_le_walkLambda (hmsc : QD.MscEquationClaim.Stmt) {z : ℂ} (hz : 0 < z.im) :
    1 + z.im ≤ ‖walkLambda (scStieltjes z) (conj (scStieltjes z))‖ := by
  obtain ⟨heq, him⟩ := hmsc.1 z hz
  set m := scStieltjes z with hm
  have hm0 : m ≠ 0 := fun h => by simp [h] at him
  have hN : 0 < Complex.normSq m := Complex.normSq_pos.2 hm0
  have h1 : m.im + (-m.im / Complex.normSq m) = -z.im := by
    have := congrArg Complex.im heq
    rwa [Complex.add_im, Complex.inv_im, Complex.neg_im] at this
  have h2 : z.im * Complex.normSq m = m.im * (1 - Complex.normSq m) := by
    field_simp at h1
    linear_combination h1
  have h3 : Complex.normSq m ≤ 1 := by
    by_contra hc
    have h4 := mul_pos hz hN
    have h5 := mul_nonneg him.le (sub_nonneg.2 (not_le.1 hc).le)
    nlinarith
  have h6 : m.im ≤ 1 := by
    have h7 : m.im * m.im ≤ Complex.normSq m := by
      rw [Complex.normSq_apply]
      nlinarith [mul_self_nonneg m.re]
    nlinarith
  have h8 : ‖walkLambda m (conj m)‖ = (Complex.normSq m)⁻¹ := by
    rw [walkLambda, Complex.mul_conj, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN.le]
  rw [h8, inv_eq_one_div, le_div_iff₀ hN]
  have h9 := mul_le_mul_of_nonneg_right h6 (sub_nonneg.2 h3)
  linarith

/-- The bounds on the blocks and on the trace field from the crude bounds of `G₀` and a small block change. -/
lemma near_initial (hM : 0 < M) {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} {R ε : ℝ} (hR : 2 ≤ R)
    (hε : ε ≤ (R ^ 2)⁻¹ / 10)
    (hdiag : ∀ x, Matrix.PosSemidef (matImPart (block G₀ x x) - ((R⁻¹ : ℝ) : ℂ) • 1) ∧
      Matrix.PosSemidef (((R : ℝ) : ℂ) • 1 - matImPart (block G₀ x x)))
    (hblock : ∀ x y, matOpNorm (block G₀ x y) ≤ R) (hchange : ∀ x y, matOpNorm (block (G - G₀) x y) ≤ ε)
    (hg : ∀ x, g x = siteTrace G x) :
    (∀ x, matOpNorm (block G x x - block G₀ x x) ≤ (R ^ 2)⁻¹ / 10) ∧ (∀ x y, matOpNorm (block G x y) ≤ R ^ 2) ∧
      ∀ x, (R ^ 2)⁻¹ ≤ (g x).im ∧ (g x).im ≤ R ^ 2 := by
  have hR0 : 0 < R := by linarith
  have hR2 : 4 ≤ R ^ 2 := by nlinarith
  have hi : (R ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hR2
  have hi0 : 0 < (R ^ 2)⁻¹ := by positivity
  have hsub : ∀ x y, block G x y - block G₀ x y = block (G - G₀) x y := fun x y => rfl
  refine ⟨fun x => ?_, fun x y => ?_, fun x => ?_⟩
  · rw [hsub]
    exact (hchange x x).trans hε
  · have e : block G x y = block G₀ x y + block (G - G₀) x y := by
      rw [← hsub]
      abel
    have h1 : matOpNorm (block G x y) ≤ matOpNorm (block G₀ x y) + matOpNorm (block (G - G₀) x y) := by
      rw [e]
      unfold matOpNorm
      rw [map_add]
      exact norm_add_le _ _
    have h2 := hblock x y
    have h3 := hchange x y
    nlinarith
  · have hent : ∀ a, R⁻¹ - (R ^ 2)⁻¹ / 10 ≤ (G (x, a) (x, a)).im ∧ (G (x, a) (x, a)).im ≤ R + (R ^ 2)⁻¹ / 10 := by
      intro a
      have hlo := (hdiag x).1.diag_nonneg (i := a)
      have hhi := (hdiag x).2.diag_nonneg (i := a)
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, QD.Lib.matImPart_diag, smul_eq_mul, mul_one,
        sub_nonneg, Complex.real_le_real] at hlo hhi
      have h1 : ‖(G - G₀) (x, a) (x, a)‖ ≤ (R ^ 2)⁻¹ / 10 :=
        (QD.Lib.Walk.norm_entry_le_norm (block (G - G₀) x x) a a).trans ((hchange x x).trans hε)
      have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans h1)
      rw [Matrix.sub_apply, Complex.sub_im] at h2
      change R⁻¹ ≤ (G₀ (x, a) (x, a)).im at hlo
      change (G₀ (x, a) (x, a)).im ≤ R at hhi
      constructor
      · linarith [h2.1]
      · linarith [h2.2]
    have : NeZero M := ⟨hM.ne'⟩
    have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
    have h2 : (g x).im = (M : ℝ)⁻¹ * ∑ a, (G (x, a) (x, a)).im := by
      rw [hg x, siteTrace, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum]
    have hmean : ∀ c : ℝ, (M : ℝ)⁻¹ * ∑ _a : Fin M, c = c := fun c => by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hMr.ne']
    have hlo : R⁻¹ - (R ^ 2)⁻¹ / 10 ≤ (g x).im := by
      rw [h2, ← hmean (R⁻¹ - (R ^ 2)⁻¹ / 10)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => (hent a).1) (by positivity)
    have hhi : (g x).im ≤ R + (R ^ 2)⁻¹ / 10 := by
      rw [h2, ← hmean (R + (R ^ 2)⁻¹ / 10)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => (hent a).2) (by positivity)
    have h3 : 2 * (R ^ 2)⁻¹ ≤ R⁻¹ := by
      have e : R⁻¹ = R * (R ^ 2)⁻¹ := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right hR hi0.le
    constructor
    · linarith
    · nlinarith

theorem proof : QD.M1Walk.Stmt → QD.MscEquationClaim.Stmt → QD.M8BasicClaim.Stmt := by
  intro walk msc cstar hc0 hc12 a b ha hab hb Cpr hCpr c₁ C₁ _ _ _
  refine ⟨1 / 16, by norm_num, le_rfl, fun μ hμ hμ16 => ?_⟩
  refine ⟨μ / 2, by positivity, by linarith, fun μ₀ _ _ => ?_⟩
  intro b₁ b₂ _ _ Cvol _ qpol _
  refine ⟨0, fun qStar _ qin cbox _ Cgrid _ => ?_⟩
  obtain ⟨C, c, hC, -, Cm, hwalk⟩ := walk cstar hc0 hc12 (min a 0) (max b 0) (lt_min ha (by norm_num))
    (min_le_max.trans (max_le_max hab le_rfl)) (max_lt hb (by norm_num)) 1 le_rfl 1 one_pos
  refine ⟨C, hC, ?_⟩
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (large_length Cvol)
  have hexp : (0 : ℝ) < 9 / 10 * (10 : ℝ) ^ (-9 : ℤ) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop L₀ |>.and (eventually_ge_atTop 1))
  refine ⟨N, fun M hM Θ ℓ hset _ E hE Λ _ hcube Λobs _ _ cf hcf hdeg 𝒢 _ hord => ?_⟩
  intro S 𝒬 ℓin R s₀ sFin jfin H₀ hH₀ _ hinit g₀ hg₀ t ht0 ht1 qm H hH hstop j hj g hg z m G G₀ h Kp
  obtain ⟨hML, hM1⟩ := hN M (by exact_mod_cast hM)
  have hM0 : 0 < M := hM1
  obtain ⟨hlow, hLℓ, hℓ1⟩ := ellIn_bounds hM1 hset
  obtain ⟨hL2, hR2, hlog, hsmall⟩ := hL₀ ℓin (le_trans hML hlow)
  have hL0 : 0 < ℓin := by linarith
  have hL1 : 1 ≤ ℓin := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hcf0 : ∀ x j, 0 ≤ cf x j := fun x j => hc0.le.trans (hcf x j)
  -- the times
  have hLm : ℓin ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hLm0 : 0 ≤ ℓin ^ (-2 : ℝ) := Real.rpow_nonneg hL0.le _
  have hℓm : 0 < ℓ ^ (-2 : ℝ) := Real.rpow_pos_of_pos hℓ0 _
  have hs0 : 0 ≤ s₀ := sub_nonneg.2 hLm
  have hs1 : s₀ ≤ 1 := sub_le_self _ hLm0
  have ht00 : 0 ≤ t := hs0.trans ht0
  have hτℓ : ℓ ^ (-2 : ℝ) ≤ 1 - t := by
    have : t ≤ 1 - ℓ ^ (-2 : ℝ) := ht1
    linarith
  have hτL : 1 - t ≤ ℓin ^ (-2 : ℝ) := by
    have : 1 - ℓin ^ (-2 : ℝ) ≤ t := ht0
    linarith
  have ht11 : t ≤ 1 := by linarith
  have hτ0 : 0 < 1 - t := lt_of_lt_of_le hℓm hτℓ
  -- the parameter
  have hzim : z.im = M8.eta ℓ j := by simp [z, M8.param]
  have hzre : z.re = Real.sqrt (M8.finTime ℓ) * E := by simp [z, M8.param]
  have hη0 : 0 < z.im := hg.1
  have hηL : z.im ≤ 2 * ℓin ^ (-2 : ℝ) := hzim ▸ eta_le hL1 hLℓ hj
  have hsum : 0 < 1 - t + z.im := add_pos hτ0 hη0
  have hh : h = heightLength (1 - t) z.im := by rw [hzim]
  have hhsq : h ^ 2 = (1 - t + z.im)⁻¹ := by rw [hh, heightLength_sq hsum]
  have hh0 : 0 ≤ h := by rw [hh]; exact Real.rpow_nonneg hsum.le _
  -- the initial data
  obtain ⟨-, hinit⟩ := hinit
  obtain ⟨g₁, hg₁, hcl⟩ := hinit j hj
  obtain rfl : g₁ = g₀ j := upperSolution_unique hM0 hH₀ hcf0 hdeg hs0 hs1 hg₁ (hg₀ j hj)
  obtain ⟨g₂, hg₂, hst⟩ := hstop j hj
  obtain rfl : g₂ = g := upperSolution_unique hM0 hH hcf0 hdeg ht00 ht11 hg₂ hg
  obtain ⟨hcrude, -⟩ := hcl
  obtain ⟨hdist, hsame, hchange, -⟩ := hst
  obtain ⟨-, hIm, hdec⟩ := hcrude
  have hR2' : 2 ≤ R := hR2
  have hblock₀ : ∀ x y, matOpNorm (block G₀ x y) ≤ R := fun x y =>
    (hdec x y).trans (mul_le_of_le_one_right (zero_le_two.trans hR2')
      (profile_le_one (zero_le_one.trans hCpr) (Nat.cast_nonneg _) hL0.le _ _))
  obtain ⟨hdiagG, hblockG, hgb⟩ := near_initial hM0 hR2' hsmall hIm hblock₀ (fun x y => (hchange x y).le)
    hg.2.1.2
  -- the walk kernels
  have hmconj : scStieltjes (conj z) = conj m := QD.Lib.Semicircle.scStieltjes_conj z
  have hX : ‖twoRes G Gᴴ - Kp‖ ≤ μ * h ^ 2 := by
    have h1 : ENNReal.ofReal ((1 - t + ‖specGap z (conj z)‖) *
        matOpNorm (twoRes G Gᴴ - walkKernel S t m (scStieltjes (conj z)))) < ENNReal.ofReal μ :=
      lt_of_le_of_lt (le_add_self.trans le_self_add) hdist
    have h2 : specGap z (conj z) = (z.im : ℂ) := by
      rw [specGap, Complex.sub_conj]
      push_cast
      field_simp
    rw [ENNReal.ofReal_lt_ofReal_iff hμ, h2, Complex.norm_real, Real.norm_of_nonneg hη0.le, hmconj] at h1
    rw [hhsq, ← div_eq_mul_inv, le_div_iff₀ hsum, mul_comm]
    exact h1.le
  have hXX : ‖twoRes G G - walkKernel S t m m‖ ≤ μ * h ^ 2 := by
    rw [hhsq, ← div_eq_mul_inv, le_div_iff₀ hsum, mul_comm]
    exact hsame.le
  have hK : ‖Kp‖ ≤ h ^ 2 := by
    have hS1 : ‖cplx S‖ ≤ 1 := QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic S QD.Lib.Walk.walkMatrix_symm
      (QD.Lib.Walk.walkMatrix_nonneg hcf0 hdeg) QD.Lib.Walk.walkMatrix_row_sum
    have hA : ‖(t : ℂ) • cplx S‖ ≤ t := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht00]
      exact mul_le_of_le_one_right ht00 hS1
    have hlam := one_add_le_walkLambda msc hη0
    have hlt : t < ‖walkLambda m (conj m)‖ := by linarith
    refine (QD.Lib.Walk.isUnit_and_norm_inv_le hA hlt).2.trans ?_
    rw [hhsq]
    exact inv_anti₀ hsum (by linarith)
  have hXp : ‖twoRes G Gᴴ‖ ≤ 4 * h ^ 2 := by
    have h1 := norm_add_le (twoRes G Gᴴ - Kp) Kp
    rw [sub_add_cancel] at h1
    have h2 : μ * h ^ 2 ≤ h ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (by linarith)
    have h3 := sq_nonneg h
    linarith
  -- the lengths
  have hhℓ : h ≤ ℓ := by
    refine (sq_le_sq₀ hh0 hℓ0.le).1 ?_
    rw [hhsq]
    refine inv_le_of_inv_le₀ (by positivity) ?_
    have e : (ℓ ^ 2)⁻¹ = ℓ ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hℓ0.le, Real.rpow_two]
    rw [e]
    linarith
  have hhn : h ≤ (M8.sideLength ℓ : ℝ) := by
    refine hhℓ.trans (le_trans ?_ (Nat.le_ceil _))
    conv_lhs => rw [← Real.rpow_one ℓ]
    exact Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
  have hLh : ℓin / 2 ≤ h := by
    refine (sq_le_sq₀ (by positivity) hh0).1 ?_
    rw [hhsq]
    have e : ℓin ^ (-2 : ℝ) = (ℓin ^ 2)⁻¹ := by
      rw [Real.rpow_neg hL0.le, Real.rpow_two]
    refine le_inv_of_le_inv₀ hsum ?_
    have e2 : ((ℓin / 2) ^ 2)⁻¹ = 4 * (ℓin ^ 2)⁻¹ := by
      field_simp
      ring
    rw [e2, ← e]
    linarith
  -- the logarithm
  have hlogn : Real.log ((M8.sideLength ℓ : ℝ) + M) ≤ R := by
    set n := M8.sideLength ℓ with hn
    have hn1 : (1 : ℝ) ≤ n := by
      have : 0 < n := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hℓ0 _)
      exact_mod_cast this
    have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have hΘ : 0 ≤ Θ := le_trans (Real.rpow_nonneg (Nat.cast_nonneg _) _) hset.2.2.2.1
    have h1 : (n : ℝ) + M ≤ ℓin ^ Cvol := by
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ 3 := le_self_pow₀ hn1 (by norm_num)
      have h3 : (M : ℝ) ≤ (M : ℝ) ^ 2 := le_self_pow₀ hMr (by norm_num)
      have h4 : Θ + ℓ ^ 2 + (n : ℝ) ^ 3 + (M : ℝ) ^ 2 ≤ ℓin ^ Cvol := hord.1
      have h5 := sq_nonneg ℓ
      linarith
    refine (Real.log_le_log (by linarith) h1).trans ?_
    rw [Real.log_rpow hL0]
    exact hlog
  refine ⟨⟨hlogn, hLh, fun x => ⟨(hIm x).1, (hIm x).2, hdiagG x⟩⟩,
    ⟨hblockG, hgb, hXp, hXX, hhn, hX⟩, hK, ?_⟩
  · -- the column bound (5.12)
    obtain ⟨a₀, ha₀⟩ := hcube
    set n := M8.sideLength ℓ with hn
    have hn1 : 0 < n := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hℓ0 _)
    have hside : ∀ i, boxSide (fun i => a₀ i + 1) (fun i => a₀ i + n) i = n := fun i => by
      rw [boxSide]
      ring
    have hlohi : (fun i => a₀ i + 1) ≤ fun i => a₀ i + (n : ℤ) := fun i => by
      change a₀ i + 1 ≤ a₀ i + (n : ℤ)
      omega
    obtain ⟨-, -, -, -, hres⟩ := hwalk Λ _ _ n hlohi ha₀ (fun i => (hside i).le)
      (fun i => by rw [hside i, one_mul]; simp) cf hcf hdeg
    have hsq1 : Real.sqrt (M8.finTime ℓ) ≤ 1 := by
      rw [Real.sqrt_le_one]
      exact sub_le_self _ hℓm.le
    have hsq0 := Real.sqrt_nonneg (M8.finTime ℓ)
    have hmem : z.re ∈ Set.Icc (min a 0) (max b 0) := by
      rw [hzre]
      constructor
      · rcases le_total 0 E with hE0 | hE0
        · exact (min_le_right _ _).trans (mul_nonneg hsq0 hE0)
        · refine (min_le_left _ _).trans (hE.1.trans ?_)
          exact (one_mul E).symm.le.trans (mul_le_mul_of_nonpos_right hsq1 hE0)
      · rcases le_total 0 E with hE0 | hE0
        · refine le_trans (le_trans ?_ hE.2) (le_max_left _ _)
          exact mul_le_of_le_one_left hE0 hsq1
        · exact (mul_nonpos_of_nonneg_of_nonpos hsq0 hE0).trans (le_max_right _ _)
    have hη1 : z.im ≤ 1 := by
      have : ℓin ^ (-2 : ℝ) ≤ 1 / 4 := by
        rw [Real.rpow_neg hL0.le, Real.rpow_two, one_div]
        refine inv_anti₀ (by norm_num) (le_trans ?_ (pow_le_pow_left₀ zero_le_two hL2 2))
        norm_num
      linarith
    have h1 := hres z.re z.re z.im hmem hmem hη0.le hη1 true false t ht00 ht11 hsum
    simp only [hη0, ite_true, Bool.false_eq_true, ite_false] at h1
    have e1 : (⟨z.re, z.im⟩ : ℂ) = z := rfl
    have e2 : (⟨z.re, -z.im⟩ : ℂ) = conj z := rfl
    rw [e1, e2, hmconj, ← hh, one_mul] at h1
    obtain ⟨-, -, hcol, -⟩ := h1 hhn
    refine Finset.sup'_le _ _ fun y _ => ?_
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hcol y y)

end QD.M8BasicClaim
