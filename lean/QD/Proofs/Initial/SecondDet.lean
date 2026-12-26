module

public import QD.Statements.M6.Initial
public import QD.Lib.ImaginaryTools
public import QD.Lib.DiagonalBound
public import QD.Lib.DiagonalTail
public import QD.Lib.M9RemovalProfile
public import QD.Lib.SqProfileSum
public import QD.Lib.OrbProfileTools
public import QD.Lib.HeightStart
public import QD.Lib.BoxBounds

/-!
# Proposition 10.3, second conjunct: the deterministic steps (§10

At the time `s_J`, `J = L₀`, for one solution `g` with the bounds of the first conjunct and the diagonal bounds
(`QD.Lib.DiagonalEvent`): the crude bounds with a fixed constant and with `R = L₀^{ν₀}` (monotonicity of the profile in the length,
`h(s_J) ≤ L₀`), the vanishing excesses (`‖G_{xx}‖ ≤ C₁`, `Im gₓ ≥ c₁`), and the repeated pair `(τ + η)‖X⁺⁺ - K⁺⁺‖ ≤ C M^{-0.49}`
(Schur's test, `QD.Lib.SqProfileSum`). Also the arithmetic of the probabilities.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder

namespace QD.Initial.SecondDet

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A lower and an upper Loewner bound with constants `c₁, C₁` give those with any `R` with `R⁻¹ ≤ c₁`, `C₁ ≤ R`. -/
lemma loewner_mono {A : Matrix (Fin M) (Fin M) ℂ} {c₁ C₁ R : ℝ}
    (h : (A - ((c₁ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
      (((C₁ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - A).PosSemidef)
    (hRc : R⁻¹ ≤ c₁) (hRC : C₁ ≤ R) :
    (A - ((R⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
      (((R : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - A).PosSemidef := by
  have hpos : ∀ t : ℝ, 0 ≤ t → (((t : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := fun t ht =>
    Matrix.PosSemidef.one.smul (by exact_mod_cast ht)
  constructor
  · have e : A - ((R⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
        (A - ((c₁ : ℝ) : ℂ) • 1) + (((c₁ - R⁻¹ : ℝ) : ℝ) : ℂ) • 1 := by
      rw [Complex.ofReal_sub, sub_smul]
      abel
    rw [e]
    exact h.1.add (hpos _ (by linarith))
  · have e : ((R : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - A =
        (((C₁ : ℝ) : ℂ) • 1 - A) + (((R - C₁ : ℝ) : ℝ) : ℂ) • 1 := by
      rw [Complex.ofReal_sub, sub_smul]
      abel
    rw [e]
    exact h.2.add (hpos _ (by linarith))

/-- The crude bounds with constant `R` at the length `J ≥ h`. -/
lemma crude_of {Cpr q J h R C₂ c₁ C₁ Cq : ℝ} {H G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hC : 0 < Cpr) (hq : 0 < q) (hh : 0 < h) (hhJ : h ≤ J) (hR0 : 0 < R)
    (hH : matOpNorm H ≤ C₂)
    (hdiag : ∀ x, (matImPart (block G x x) - ((c₁ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
      (((C₁ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart (block G x x)).PosSemidef)
    (hG : ∀ x y, matOpNorm (block G x y) ≤ Cq * profile Cpr q h x.1 y.1)
    (hR2 : C₂ ≤ R) (hRc : R⁻¹ ≤ c₁) (hRC : C₁ ≤ R) (hRq : Cq ≤ R) :
    CrudeBoundsCore Cpr q J R H G := by
  refine ⟨hH.trans hR2, fun x => loewner_mono (hdiag x) hRc hRC, fun x y => (hG x y).trans ?_⟩
  have hp : 0 ≤ profile Cpr q h x.1 y.1 := by
    unfold profile
    positivity
  exact mul_le_mul hRq (QD.Lib.OrbProfileTools.profile_mono_length hC hq hh hhJ _ _) hp hR0.le

/-- The vanishing excesses: `‖G_{xx}‖ ≤ C₁ ≤ C_emp` and `(Im gₓ)⁻¹ ≤ c₁⁻¹ ≤ C_emp`. -/
lemma excesses_zero {Cemp c₁ C₁ : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (hM : 0 < M) (hc₁ : 0 < c₁)
    (hdiag : ∀ x, (matImPart (block G x x) - ((c₁ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
      matOpNorm (block G x x) ≤ C₁)
    (hg : ∀ x, g x = siteTrace G x) (h1 : C₁ ≤ Cemp) (h2 : c₁⁻¹ ≤ Cemp) (Q : Finset (Fin 3 → ℤ)) :
    ExcessesAtMost Cemp 0 Q G g := by
  refine ⟨(QD.Lib.BoxBounds.excessNorm_eq_zero Q Cemp _ fun x => (hdiag x).2.trans h1).le,
    (QD.Lib.BoxBounds.excessNorm_eq_zero Q Cemp _ fun x => ?_).le⟩
  have hdi : ∀ a : Fin M, c₁ ≤ (G (x, a) (x, a)).im := fun a => by
    have h := (hdiag x).1.diag_nonneg (i := a)
    rw [Complex.nonneg_iff] at h
    have h' := h.1
    rw [Matrix.sub_apply, Complex.sub_re, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.ofReal_re, QD.Lib.DiagonalBound.re_matImPart_diag] at h'
    change 0 ≤ (G (x, a) (x, a)).im - c₁ at h'
    linarith
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have him : c₁ ≤ (g x).im := by
    rw [hg x, siteTrace, show ((M : ℂ))⁻¹ = (((M : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul,
      Complex.im_sum]
    have hs : (M : ℝ) * c₁ ≤ ∑ a : Fin M, (G (x, a) (x, a)).im := by
      calc (M : ℝ) * c₁ = ∑ _a : Fin M, c₁ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun a _ => hdi a
    rw [le_inv_mul_iff₀ hMr]
    exact hs
  exact (inv_anti₀ hc₁ him).trans h2

/-- An event of probability at most `r` outside of which `p` holds. -/
lemma exists_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : Ω → Prop} {r : ENNReal}
    (h : P {ω | ¬ p ω} ≤ r) : ∃ A : Set Ω, P A ≤ r ∧ ∀ ω, ω ∉ A → p ω :=
  ⟨_, h, fun _ hω => not_not.1 hω⟩

/-- An event of probability at most `r` outside of which `p` fails. -/
lemma exists_good' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : Ω → Prop} {r : ENNReal}
    (h : P {ω | p ω} ≤ r) : ∃ A : Set Ω, P A ≤ r ∧ ∀ ω, ω ∉ A → ¬ p ω :=
  ⟨_, h, fun _ hω => hω⟩

/-- The diagonal bounds at a solution with the path estimates: the event of `QD.Lib.DiagonalEvent` fails. -/
lemma of_not_exists {α : Type*} {A B C D Q : α → Prop} (h : ¬ ∃ g, A g ∧ B g ∧ C g ∧ D g ∧ ¬ Q g) {g : α}
    (ha : A g) (hb : B g) (hc : C g) (hd : D g) : Q g := by
  by_contra hq
  exact h ⟨g, ha, hb, hc, hd, hq⟩

/-- `1 - s_J = τ_J`. -/
lemma one_sub_timeOf (J : ℝ) : 1 - timeOf J = tauOf J := by
  unfold timeOf tauOf
  ring

/-- `L^{-p} ≤ 1/2` for `L ≥ 2`, `p ≥ 1`. -/
lemma rpow_neg_le_half {L p : ℝ} (hL : 2 ≤ L) (hp : 1 ≤ p) : L ^ (-p) ≤ 1 / 2 := by
  have h1 : L ^ (-p) ≤ L ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [Real.rpow_neg_one] at h1
  refine h1.trans ?_
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- **The deterministic part at one solution** (proof of Proposition 10.3). -/
lemma per_g {S : Matrix Λ Λ ℝ} {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s : ℝ} {z m : ℂ} {g : Λ → ℂ}
    {Cpr q₀ ν₀ Cemp L₀ Cfix C₂ c₁ C₁ Cq err : ℝ} (hM : 0 < M) (hCpr : 1 ≤ Cpr) (hq₀ : 4 ≤ q₀)
    (hL₀ : 2 ≤ L₀) (hs : s = timeOf L₀) (hη : 0 ≤ z.im) (hηL : tauOf L₀ + z.im ≤ 1) (hc₁ : 0 < c₁)
    (hg : ∀ x, g x = siteTrace (shiftedResolvent H' S s z g) x)
    (hG : ∀ x y, matOpNorm (block (shiftedResolvent H' S s z g) x y) ≤
      Cq * profile Cpr q₀ (heightLength (1 - s) z.im) x.1 y.1)
    (hHn : matOpNorm H' ≤ C₂)
    (hXX : ∀ x y, ‖(twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g) - walkKernel S s m m) x y‖ ≤
      Cq * (M : ℝ) ^ (-0.5 : ℝ) * M6.sqProfile Cpr q₀ (heightLength (1 - s) z.im) x.1 y.1)
    (hdiag : ∀ x,
      (matImPart (block (shiftedResolvent H' S s z g) x x) - ((c₁ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
      (((C₁ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart (block (shiftedResolvent H' S s z g) x x)).PosSemidef ∧
      matOpNorm (block (shiftedResolvent H' S s z g) x x) ≤ C₁)
    (hR : max (max C₂ c₁⁻¹) (max C₁ Cq) ≤ L₀ ^ ν₀) (hfix : max (max C₂ c₁⁻¹) (max C₁ Cq) ≤ Cfix)
    (hemp : max C₁ c₁⁻¹ ≤ Cemp) (herr : 54 * (Cpr * q₀) ^ 2 * (Cq * (M : ℝ) ^ (-0.5 : ℝ)) ≤ err) (hCq : 0 ≤ Cq) :
    CrudeBoundsCore Cpr q₀ L₀ (L₀ ^ ν₀) H' (shiftedResolvent H' S s z g) ∧
      CrudeBoundsCore Cpr q₀ L₀ Cfix H' (shiftedResolvent H' S s z g) ∧
      (∀ Q, ExcessesAtMost Cemp 0 Q (shiftedResolvent H' S s z g) g) ∧
      distSame (tauOf L₀) z.im (twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g))
        (walkKernel S s m m) ≤ err := by
  subst hs
  rw [one_sub_timeOf] at hG hXX
  have hL0 : 0 < L₀ := by linarith
  have hτ : 0 < tauOf L₀ := Real.rpow_pos_of_pos hL0 _
  have hτη : 0 < tauOf L₀ + z.im := by linarith
  have hh0 : 0 < heightLength (tauOf L₀) z.im := Real.rpow_pos_of_pos hτη _
  have hh1 : 1 ≤ heightLength (tauOf L₀) z.im :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτη hηL (by norm_num)
  have hhL : heightLength (tauOf L₀) z.im ≤ L₀ := by
    rw [← one_sub_timeOf]
    exact QD.Lib.heightLength_start_le hL0 hη
  have hc1' : 0 < c₁⁻¹ := inv_pos.2 hc₁
  have hm1 : C₂ ≤ max (max C₂ c₁⁻¹) (max C₁ Cq) := (le_max_left _ _).trans (le_max_left _ _)
  have hm2 : c₁⁻¹ ≤ max (max C₂ c₁⁻¹) (max C₁ Cq) := (le_max_right _ _).trans (le_max_left _ _)
  have hm3 : C₁ ≤ max (max C₂ c₁⁻¹) (max C₁ Cq) := (le_max_left _ _).trans (le_max_right _ _)
  have hm4 : Cq ≤ max (max C₂ c₁⁻¹) (max C₁ Cq) := (le_max_right _ _).trans (le_max_right _ _)
  have hcr : ∀ R, max (max C₂ c₁⁻¹) (max C₁ Cq) ≤ R →
      CrudeBoundsCore Cpr q₀ L₀ R H' (shiftedResolvent H' S (timeOf L₀) z g) := fun R hRR => by
    have hR0 : 0 < R := hc1'.trans_le (hm2.trans hRR)
    refine crude_of (by linarith) (by linarith) hh0 hhL hR0 hHn (fun x => ⟨(hdiag x).1, (hdiag x).2.1⟩) hG
      (hm1.trans hRR) ?_ (hm3.trans hRR) (hm4.trans hRR)
    rw [inv_le_comm₀ hR0 hc₁]
    exact hm2.trans hRR
  refine ⟨hcr _ hR, hcr _ hfix,
    excesses_zero hM hc₁ (fun x => ⟨(hdiag x).1, (hdiag x).2.2⟩) hg ((le_max_left _ _).trans hemp)
      ((le_max_right _ _).trans hemp), ?_⟩
  refine (QD.Lib.SqProfileSum.distSame_le_of_sqProfile hτη ?_ (by linarith)
    (mul_nonneg hCq (Real.rpow_nonneg (Nat.cast_nonneg _) _)) _ _ hXX).trans herr
  have h4 : (4 : ℝ) ≤ Cpr * q₀ := by nlinarith
  nlinarith

/-- **The probabilities** (confidence `D + 1` and `n³ e^{-M}`, under `log(n+1) ≤ M^{0.95}`). -/
lemma prob_arith {n M : ℕ} {D : ℝ} (hD : 0 ≤ D) (hM : 2 ≤ (M : ℝ)) (hM5 : 3 * (D + 3) + 1 ≤ (M : ℝ) ^ (0.05 : ℝ))
    (hlog : Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ)) :
    ENNReal.ofReal (((n : ℝ) + M) ^ (-(D + 1))) + ENNReal.ofReal ((n : ℝ) ^ 3 * Real.exp (-(M : ℝ))) ≤
      ENNReal.ofReal (((n : ℝ) + M) ^ (-D)) := by
  set N : ℝ := (n : ℝ) + M with hN
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hN2 : 2 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hND : 0 < N ^ (-D) := Real.rpow_pos_of_pos hN0 _
  have h1 : N ^ (-(D + 1)) ≤ N ^ (-D) / 2 := by
    rw [show -(D + 1) = -D + (-1) by ring, Real.rpow_add hN0, Real.rpow_neg_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hN2) hND.le
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hP1 : 1 ≤ (M : ℝ) ^ (0.95 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
  have hlogM : Real.log M ≤ (M : ℝ) ^ (0.95 : ℝ) / 0.95 := Real.log_le_rpow_div hM0.le (by norm_num)
  have hNle : N ≤ ((n : ℝ) + 1) * M := by nlinarith
  have hlogN : Real.log N ≤ 3 * (M : ℝ) ^ (0.95 : ℝ) := by
    have h := Real.log_le_log hN0 hNle
    rw [Real.log_mul (by positivity) hM0.ne'] at h
    have h' : (M : ℝ) ^ (0.95 : ℝ) / 0.95 ≤ 2 * (M : ℝ) ^ (0.95 : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      nlinarith
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hkey : Real.log 2 + (D + 3) * Real.log N ≤ M := by
    have e : (M : ℝ) = (M : ℝ) ^ (0.05 : ℝ) * (M : ℝ) ^ (0.95 : ℝ) := by
      rw [← Real.rpow_add hM0]
      norm_num
    have hD3 : 0 ≤ D + 3 := by linarith
    calc Real.log 2 + (D + 3) * Real.log N ≤ 1 * (M : ℝ) ^ (0.95 : ℝ) + (D + 3) * (3 * (M : ℝ) ^ (0.95 : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hlogN hD3
          linarith
      _ = (3 * (D + 3) + 1) * (M : ℝ) ^ (0.95 : ℝ) := by ring
      _ ≤ (M : ℝ) ^ (0.05 : ℝ) * (M : ℝ) ^ (0.95 : ℝ) := mul_le_mul_of_nonneg_right hM5 (by positivity)
      _ = M := e.symm
  have h2 : (n : ℝ) ^ 3 * Real.exp (-(M : ℝ)) ≤ N ^ (-D) / 2 := by
    have hn3 : (n : ℝ) ^ 3 ≤ N ^ (3 : ℝ) := by
      rw [show N ^ (3 : ℝ) = N ^ (3 : ℕ) by norm_cast]
      exact pow_le_pow_left₀ hn0 (by linarith) 3
    have hexp : 2 * N ^ (D + 3) ≤ Real.exp M := by
      rw [Real.rpow_def_of_pos hN0, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith
    calc (n : ℝ) ^ 3 * Real.exp (-(M : ℝ)) ≤ N ^ (3 : ℝ) * Real.exp (-(M : ℝ)) :=
          mul_le_mul_of_nonneg_right hn3 (Real.exp_pos _).le
      _ = N ^ (3 : ℝ) / Real.exp M := by rw [Real.exp_neg, div_eq_mul_inv]
      _ ≤ N ^ (3 : ℝ) / (2 * N ^ (D + 3)) := div_le_div_of_nonneg_left (by positivity) (by positivity) hexp
      _ = N ^ (-D) / 2 := by
          have h3 : 0 < N ^ (3 : ℝ) := by positivity
          have hD' : 0 < N ^ D := by positivity
          rw [Real.rpow_add hN0, Real.rpow_neg hN0.le]
          field_simp
  have hp1 : 0 ≤ N ^ (-(D + 1)) := by positivity
  have hp2 : 0 ≤ (n : ℝ) ^ 3 * Real.exp (-(M : ℝ)) := by positivity
  rw [← ENNReal.ofReal_add hp1 hp2]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- `C δ ≤ ε` and `C² δ ≤ ε` for `δ = ε/(1 + C)²`. -/
lemma cq_delta {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) : C * (ε / (1 + C) ^ 2) ≤ ε ∧ C * (C * (ε / (1 + C) ^ 2)) ≤ ε := by
  have h1 : 0 < (1 + C) ^ 2 := by positivity
  constructor
  · rw [← mul_div_assoc, div_le_iff₀ h1]
    nlinarith [mul_pos hε hC, mul_pos (mul_pos hε hC) hC]
  · rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ h1]
    nlinarith [mul_pos hε hC, mul_pos (mul_pos hε hC) hC]

/-- The setup `M6.IsInitialSetup` at `L₀ = M^b` (proof of Proposition 10.3: "`max(M, log(n+M)) ≤ M^{bν₀} = R`"), and
the comparisons of
`M`, `L₀`, `R = L₀^{ν₀}` and `n`. -/
lemma setup_of {M n : ℕ} {b ν₀ : ℝ} (hM : 2 ≤ (M : ℝ)) (hν₀ : 0 < ν₀) (hν₀' : ν₀ ≤ 10 ^ (-16 : ℝ))
    (hbν : 10 ^ (3 : ℕ) / ν₀ < b) (hn : ((M : ℝ) ^ b) ^ (90 : ℝ) ≤ n)
    (hlog : Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ)) :
    M6.IsInitialSetup ν₀ ((M : ℝ) ^ b) n M ∧ 2 * (M : ℝ) ≤ ((M : ℝ) ^ b) ^ ν₀ ∧ (M : ℝ) ≤ (M : ℝ) ^ b ∧
      (M : ℝ) ^ b ≤ n := by
  have hMr1 : (1 : ℝ) ≤ M := by linarith
  have hMr0 : (0 : ℝ) < M := by linarith
  have hν1 : ν₀ ≤ 1 := hν₀'.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
  have hbν' : (1000 : ℝ) < b * ν₀ := by
    have h := (div_lt_iff₀ hν₀).1 hbν
    norm_num at h
    exact h
  have hb0 : 0 < b := by
    by_contra h
    push Not at h
    have : b * ν₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hν₀.le
    linarith
  have hbν1 : b * ν₀ ≤ b := by
    have := mul_le_mul_of_nonneg_left hν1 hb0.le
    linarith
  have hb1 : 1 ≤ b := by linarith
  have hL₀M : (M : ℝ) ≤ (M : ℝ) ^ b := Real.self_le_rpow_of_one_le hMr1 hb1
  have hRpow : (M : ℝ) ^ (2 : ℝ) ≤ ((M : ℝ) ^ b) ^ ν₀ := by
    rw [← Real.rpow_mul hMr0.le]
    exact Real.rpow_le_rpow_of_exponent_le hMr1 (by linarith)
  have hMsq : (M : ℝ) ^ (2 : ℝ) = M * M := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hMR : 2 * (M : ℝ) ≤ ((M : ℝ) ^ b) ^ ν₀ :=
    (mul_le_mul_of_nonneg_right hM hMr0.le).trans (hMsq ▸ hRpow)
  have hnL : (M : ℝ) ^ b ≤ n := (Real.self_le_rpow_of_one_le (by linarith) (by norm_num)).trans hn
  refine ⟨⟨by linarith, hν₀, hν₀', hn, max_le (by linarith) ?_⟩, hMR, hL₀M, hnL⟩
  have h1 : (n : ℝ) + M ≤ ((n : ℝ) + 1) * M := by
    have := mul_le_mul_of_nonneg_left hMr1 (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) hMr0.ne'] at h2
  have h3 : (M : ℝ) ^ (0.95 : ℝ) ≤ M := Real.rpow_le_self_of_one_le hMr1 (by norm_num)
  have h4 := Real.log_le_self hMr0.le
  linarith

/-- The conditions on `M` "sufficiently large". -/
lemma eventually_large (X δ D : ℝ) (hδ : 0 < δ) :
    ∀ᶠ M : ℕ in Filter.atTop, X ≤ (M : ℝ) ∧ (M : ℝ) ^ (-0.5 : ℝ) ≤ δ ∧ (M : ℝ) ^ (-0.47 : ℝ) ≤ 1 / 4 ∧
      3 * (D + 3) + 1 ≤ (M : ℝ) ^ (0.05 : ℝ) := by
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  refine (hc.eventually_ge_atTop X).and (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
  · exact ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.5)).comp hc).eventually (Iic_mem_nhds hδ)
  · exact ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.47)).comp hc).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  · exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.05)).comp hc).eventually_ge_atTop _

end QD.Initial.SecondDet
