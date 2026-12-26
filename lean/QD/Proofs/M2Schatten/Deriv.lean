module

public import QD.Proofs.M2Schatten.Matrix
public import QD.Lib.LineDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Derivatives of `(F_q + ε)^{1/q}` for Lemma 6.7
-/

@[expose] public section

open scoped Matrix ComplexConjugate ContDiff Topology

namespace QD.M2Schatten

open QD.Lib.LineDeriv

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-! ### Entrywise calculus -/

section Entries

variable {l o p : Type*} [Fintype o]

/-- Entrywise smoothness. -/
def SmoothEntries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (X : E → Matrix l o ℂ) : Prop :=
  ∀ i j, ContDiff ℝ ∞ fun z => X z i j

lemma SmoothEntries.mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : E → Matrix l o ℂ}
    {Y : E → Matrix o p ℂ} (hX : SmoothEntries X) (hY : SmoothEntries Y) : SmoothEntries fun z => X z * Y z := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (hX i k).mul (hY k j)

lemma SmoothEntries.pow [DecidableEq o] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → Matrix o o ℂ} (hX : SmoothEntries X) (k : ℕ) : SmoothEntries fun z => X z ^ k := by
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero]
    exact contDiff_const
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul hX

/-- Entrywise derivative at `t`. -/
def DerivEntries (X : ℝ → Matrix l o ℂ) (X' : Matrix l o ℂ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun s => X s i j) (X' i j) t

lemma DerivEntries.mul {X : ℝ → Matrix l o ℂ} {Y : ℝ → Matrix o p ℂ} {X' : Matrix l o ℂ} {Y' : Matrix o p ℂ}
    {t : ℝ} (hX : DerivEntries X X' t) (hY : DerivEntries Y Y' t) :
    DerivEntries (fun s => X s * Y s) (X' * Y t + X t * Y') t := by
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hX i k).mul (hY k j)

lemma DerivEntries.pow [DecidableEq o] {X : ℝ → Matrix o o ℂ} {X' : Matrix o o ℂ} {t : ℝ}
    (hX : DerivEntries X X' t) (k : ℕ) :
    DerivEntries (fun s => X s ^ k) (∑ j ∈ Finset.range k, X t ^ j * X' * X t ^ (k - 1 - j)) t := by
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, Matrix.zero_apply]
    exact hasDerivAt_const _ _
  | succ k ih =>
    have h := ih.mul hX
    have e : ∑ j ∈ Finset.range (k + 1), X t ^ j * X' * X t ^ (k + 1 - 1 - j) =
        (∑ j ∈ Finset.range k, X t ^ j * X' * X t ^ (k - 1 - j)) * X t + X t ^ k * X' := by
      rw [Finset.sum_range_succ, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [Matrix.mul_assoc _ (X t ^ (k - 1 - j)), ← pow_succ]
        congr 2
        omega
      · rw [show k + 1 - 1 - k = 0 by omega, pow_zero, Matrix.mul_one]
    rw [e]
    simpa only [pow_succ] using h

lemma DerivEntries.trace_re [DecidableEq o] {X : ℝ → Matrix o o ℂ} {X' : Matrix o o ℂ} {t : ℝ}
    (hX : DerivEntries X X' t) : HasDerivAt (fun s => (X s).trace.re) X'.trace.re t := by
  have h : HasDerivAt (fun s => (X s).trace) X'.trace t := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact HasDerivAt.fun_sum fun i _ => hX i i
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

end Entries

/-! ### `F_q` along a line -/

/-- `F_q` on the Pi type. -/
noncomputable def Fq (q : ℕ) (Z : m → n → ℂ) : ℝ :=
  trPow q (Matrix.of Z)

omit [DecidableEq m] in
lemma contDiff_Fq (q : ℕ) : ContDiff ℝ ∞ (Fq q : (m → n → ℂ) → ℝ) := by
  have h1 : SmoothEntries fun Z : m → n → ℂ => Matrix.of Z := fun i j =>
    contDiff_apply_apply (𝕜 := ℝ) (E := ℂ) i j
  have h2 : SmoothEntries fun Z : m → n → ℂ => (Matrix.of Z)ᴴ := fun i j =>
    Complex.conjCLE.contDiff.comp (contDiff_apply_apply (𝕜 := ℝ) (E := ℂ) j i)
  have h3 := (h2.mul h1).pow q
  change ContDiff ℝ ∞ fun Z : m → n → ℂ => Complex.reCLM (Matrix.trace (((Matrix.of Z)ᴴ * Matrix.of Z) ^ q))
  exact Complex.reCLM.contDiff.comp (ContDiff.sum fun i _ => h3 i i)

/-- `F_q(M + tH)`. -/
noncomputable def lineG (M H : Matrix m n ℂ) (t : ℝ) : Matrix m n ℂ :=
  M + (t : ℂ) • H

/-- The derivative of `(M + tH)^*(M + tH)`. -/
noncomputable def gramD (M H : Matrix m n ℂ) (t : ℝ) : Matrix n n ℂ :=
  Hᴴ * lineG M H t + (lineG M H t)ᴴ * H

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
lemma deriv_line (M H : Matrix m n ℂ) (t : ℝ) : DerivEntries (lineG M H) H t := by
  intro i j
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have h2 := (h.mul_const (H i j)).const_add (M i j)
  rw [one_mul] at h2
  exact h2

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
lemma deriv_line_star (M H : Matrix m n ℂ) (t : ℝ) : DerivEntries (fun s => (lineG M H s)ᴴ) Hᴴ t := by
  intro i j
  exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (deriv_line M H t j i)

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
lemma deriv_gram (M H : Matrix m n ℂ) (t : ℝ) :
    DerivEntries (fun s => (lineG M H s)ᴴ * lineG M H s) (gramD M H t) t :=
  (deriv_line_star M H t).mul (deriv_line M H t)

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
lemma deriv_gramD (M H : Matrix m n ℂ) (t : ℝ) :
    DerivEntries (gramD M H) ((2 : ℂ) • (Hᴴ * H)) t := by
  have h1 : DerivEntries (fun _ : ℝ => Hᴴ) 0 t := fun i j => hasDerivAt_const _ _
  have h2 : DerivEntries (fun _ : ℝ => H) 0 t := fun i j => hasDerivAt_const _ _
  have h3 := h1.mul (deriv_line M H t)
  have h4 := (deriv_line_star M H t).mul h2
  intro i j
  have h := (h3 i j).add (h4 i j)
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] at h
  rw [two_smul]
  exact h

/-- `g'(t)`. -/
noncomputable def line1 (q : ℕ) (M H : Matrix m n ℂ) (t : ℝ) : ℝ :=
  q * (((lineG M H t)ᴴ * lineG M H t) ^ (q - 1) * gramD M H t).trace.re

/-- `g''(0)`. -/
noncomputable def line2 (q : ℕ) (M H : Matrix m n ℂ) : ℝ :=
  q * ((∑ j ∈ Finset.range (q - 1), (Mᴴ * M) ^ j * (Hᴴ * M + Mᴴ * H) * (Mᴴ * M) ^ (q - 1 - 1 - j) *
      (Hᴴ * M + Mᴴ * H)).trace.re + ((Mᴴ * M) ^ (q - 1) * ((2 : ℂ) • (Hᴴ * H))).trace.re)

omit [DecidableEq m] in
lemma hasDerivAt_line0 {q : ℕ} (M H : Matrix m n ℂ) (t : ℝ) :
    HasDerivAt (fun s => trPow q (lineG M H s)) (line1 q M H t) t := by
  have h := ((deriv_gram M H t).pow q).trace_re
  refine h.congr_deriv ?_
  set G := (lineG M H t)ᴴ * lineG M H t
  rw [Matrix.trace_sum]
  have e : ∀ j ∈ Finset.range q, (G ^ j * gramD M H t * G ^ (q - 1 - j)).trace = (G ^ (q - 1) * gramD M H t).trace := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Matrix.trace_mul_cycle, ← pow_add]
    congr 3
    omega
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  unfold line1
  rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]

omit [DecidableEq m] in
lemma hasDerivAt_line1 (q : ℕ) (M H : Matrix m n ℂ) : HasDerivAt (line1 q M H) (line2 q M H) 0 := by
  have h := ((((deriv_gram M H 0).pow (q - 1)).mul (deriv_gramD M H 0)).trace_re).const_mul (q : ℝ)
  refine h.congr_deriv ?_
  have e0 : lineG M H 0 = M := by simp [lineG]
  unfold line2 gramD
  rw [e0, Matrix.trace_add, Complex.add_re, Finset.sum_mul]

/-- The bound `g''(0) ≤ 4 q² S(H)`. -/
lemma line2_le {q : ℕ} (hq : 1 ≤ q) (M H : Matrix m n ℂ) : line2 q M H ≤ 4 * (q : ℝ) ^ 2 * secondBound q M H := by
  have hS := secondBound_nonneg q M H
  have h1 : (∑ j ∈ Finset.range (q - 1), (Mᴴ * M) ^ j * (Hᴴ * M + Mᴴ * H) * (Mᴴ * M) ^ (q - 1 - 1 - j) *
      (Hᴴ * M + Mᴴ * H)).trace.re ≤ (q - 1 : ℕ) * (4 * secondBound q M H) := by
    rw [Matrix.trace_sum, Complex.re_sum]
    refine (Finset.sum_le_card_nsmul _ _ (4 * secondBound q M H) fun j hj => ?_).trans_eq ?_
    · rw [Finset.mem_range] at hj
      exact second_term_le q M H (by omega)
    · rw [Finset.card_range, nsmul_eq_mul]
  have h2 : ((Mᴴ * M) ^ (q - 1) * ((2 : ℂ) • (Hᴴ * H))).trace.re ≤ 2 * secondBound q M H := by
    have h3 : 0 ≤ ((M * Mᴴ) ^ (q - 1) * (H * Hᴴ)).trace.re := by
      obtain ⟨d⟩ := nonempty_diag M
      have e : ((M * Mᴴ) ^ (q - 1) * (H * Hᴴ)).trace =
          (udiag d.U (fun _ => 1) * Hᴴ * udiag d.V (d.b ^ (q - 1)) * H).trace := by
        rw [udiag_one, Matrix.one_mul, d.hB, udiag_pow, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
      rw [e, trace_udiag_sandwich]
      exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun r _ =>
        mul_nonneg (mul_nonneg zero_le_one (pow_nonneg (d.hb r) _)) (sq_nonneg _)
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
    norm_num only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    unfold secondBound
    linarith
  have hq' : ((q - 1 : ℕ) : ℝ) = q - 1 := by
    rw [Nat.cast_sub hq, Nat.cast_one]
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  rw [hq'] at h1
  unfold line2
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hq0
  have h5 := mul_nonneg hq0 hS
  linarith only [h4, h5]

/-! ### `(F_q + ε)^{1/q}` -/

/-- `(F_q + ε)^{1/q}`. -/
noncomputable def reg (q : ℕ) (ε : ℝ) (Z : m → n → ℂ) : ℝ :=
  (Fq q Z + ε) ^ (1 / q : ℝ)

/-- The formula for its derivative. -/
noncomputable def dReg (q : ℕ) (ε : ℝ) (Z H : m → n → ℂ) : ℝ :=
  2 * (Fq q Z + ε) ^ ((1 / q : ℝ) - 1) *
    (((Matrix.of Z)ᴴ * Matrix.of Z) ^ (q - 1) * ((Matrix.of Z)ᴴ * Matrix.of H)).trace.re

omit [DecidableEq m] in
lemma contDiffAt_reg (q : ℕ) (ε : ℝ) (Z : m → n → ℂ) (h : Fq q Z + ε ≠ 0) :
    ContDiffAt ℝ 2 (reg q ε) Z :=
  (((contDiff_Fq q).of_le (by norm_cast)).contDiffAt.add contDiffAt_const).rpow_const_of_ne h

lemma contDiff_reg (q : ℕ) {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (reg q ε : (m → n → ℂ) → ℝ) :=
  contDiff_iff_contDiffAt.2 fun Z => contDiffAt_reg q ε Z
    (add_pos_of_nonneg_of_pos (trPow_nonneg _ _) hε).ne'

omit [DecidableEq m] in
lemma Fq_line (q : ℕ) (Z H : m → n → ℂ) (t : ℝ) :
    Fq q (Z + t • H) = trPow q (lineG (Matrix.of Z) (Matrix.of H) t) := by
  unfold Fq lineG
  congr 1

omit [DecidableEq m] in
lemma hasDerivAt_reg_line {q : ℕ} (ε : ℝ) (Z H : m → n → ℂ) (t : ℝ) (h : Fq q (Z + t • H) + ε ≠ 0) :
    HasDerivAt (fun s : ℝ => reg q ε (Z + s • H))
      (line1 q (Matrix.of Z) (Matrix.of H) t * (1 / q : ℝ) * (Fq q (Z + t • H) + ε) ^ ((1 / q : ℝ) - 1)) t := by
  have h1 := ((hasDerivAt_line0 (q := q) (Matrix.of Z) (Matrix.of H) t).add_const ε).rpow_const
    (p := (1 / q : ℝ)) (Or.inl (by rwa [← Fq_line]))
  simp only [← Fq_line] at h1
  exact h1

omit [DecidableEq m] in
lemma fderiv_reg {q : ℕ} (hq : 1 ≤ q) (ε : ℝ) (Z H : m → n → ℂ) (h : Fq q Z + ε ≠ 0) :
    fderiv ℝ (reg q ε) Z H = dReg q ε Z H := by
  have h0 : Z + (0 : ℝ) • H = Z := by simp
  have h1 := hasDerivAt_reg_line (q := q) ε Z H 0 (by rwa [h0])
  have h2 : HasDerivAt (fun s : ℝ => reg q ε (Z + s • H)) (fderiv ℝ (reg q ε) Z H) 0 := by
    have hd := ((contDiffAt_reg q ε Z h).differentiableAt (by norm_num)).hasFDerivAt
    rw [← h0] at hd
    have := hd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_add_smul Z H 0)
    rwa [h0] at this
  rw [h2.unique h1, h0]
  set M := Matrix.of Z with hM
  set K := Matrix.of H with hK
  have e0 : lineG M K 0 = M := by simp [lineG]
  have e1 : ((Mᴴ * M) ^ (q - 1) * (Kᴴ * M)).trace.re = ((Mᴴ * M) ^ (q - 1) * (Mᴴ * K)).trace.re := by
    have hh : ((Mᴴ * M) ^ (q - 1))ᴴ = (Mᴴ * M) ^ (q - 1) :=
      ((Matrix.isHermitian_conjTranspose_mul_self M).pow (q - 1)).eq
    have e2 : ((Mᴴ * M) ^ (q - 1) * (Kᴴ * M))ᴴ = (Mᴴ * K) * (Mᴴ * M) ^ (q - 1) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hh]
    have e3 := congrArg Matrix.trace e2
    rw [Matrix.trace_conjTranspose, Matrix.trace_mul_comm (Mᴴ * K)] at e3
    rw [← e3, Complex.star_def, Complex.conj_re]
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  unfold line1 gramD dReg
  rw [e0, Matrix.mul_add, Matrix.trace_add, Complex.add_re, e1, ← hM, ← hK]
  field_simp
  ring

/-- `½∑` of the second derivatives, one direction. -/
lemma fderiv2_reg_le {q : ℕ} (hq : 1 ≤ q) (ε : ℝ) (Z H : m → n → ℂ) (h : 0 < Fq q Z + ε) :
    fderiv ℝ (fderiv ℝ (reg q ε)) Z H H ≤
      (1 / q : ℝ) * (Fq q Z + ε) ^ ((1 / q : ℝ) - 1) * (4 * (q : ℝ) ^ 2 * secondBound q (Matrix.of Z) (Matrix.of H)) := by
  have h0 : Z + (0 : ℝ) • H = Z := by simp
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hc : ContDiffAt ℝ 2 (reg q ε) Z := contDiffAt_reg q ε Z h.ne'
  set g : ℝ → ℝ := fun t => trPow q (lineG (Matrix.of Z) (Matrix.of H) t) + ε with hg
  have hg0 : g 0 = Fq q Z + ε := by
    simp only [hg, ← Fq_line, h0]
  have hgd : ∀ t, HasDerivAt g (line1 q (Matrix.of Z) (Matrix.of H) t) t := fun t =>
    (hasDerivAt_line0 (q := q) (Matrix.of Z) (Matrix.of H) t).add_const ε
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < g t :=
    (hgd 0).continuousAt.eventually_const_lt (by rwa [hg0])
  -- the first derivative near `0`
  have hev2 : ∀ᶠ t in 𝓝 (0 : ℝ), fderiv ℝ (reg q ε) (Z + t • H) H =
      line1 q (Matrix.of Z) (Matrix.of H) t * (1 / q : ℝ) * g t ^ ((1 / q : ℝ) - 1) := by
    filter_upwards [hev] with t ht
    have e : Fq q (Z + t • H) + ε = g t := by simp only [hg, Fq_line]
    have hne : Fq q (Z + t • H) + ε ≠ 0 := by rw [e]; exact ht.ne'
    have h1 := hasDerivAt_reg_line (q := q) ε Z H t hne
    have h2 : HasDerivAt (fun s : ℝ => reg q ε (Z + s • H)) (fderiv ℝ (reg q ε) (Z + t • H) H) t := by
      have hd := ((contDiffAt_reg q ε _ hne).differentiableAt (by norm_num)).hasFDerivAt
      have := hd.comp_hasDerivAt t (hasDerivAt_add_smul Z H t)
      exact this
    rw [h2.unique h1, e]
  have hA : HasDerivAt (fun t : ℝ => fderiv ℝ (reg q ε) (Z + t • H) H) (fderiv ℝ (fderiv ℝ (reg q ε)) Z H H) 0 := by
    have hd : DifferentiableAt ℝ (fderiv ℝ (reg q ε)) Z :=
      (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h1 := hd.hasFDerivAt
    rw [← h0] at h1
    have h2 := h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_add_smul Z H 0)
    rw [h0] at h2
    have h3 := h2.clm_apply (hasDerivAt_const (0 : ℝ) H)
    simpa using h3
  have hB := ((hasDerivAt_line1 q (Matrix.of Z) (Matrix.of H)).mul_const (1 / q : ℝ)).mul
    ((hgd 0).rpow_const (p := (1 / q : ℝ) - 1) (Or.inl (hg0 ▸ h.ne')))
  rw [hA.unique (hB.congr_of_eventuallyEq hev2), hg0]
  set l1 := line1 q (Matrix.of Z) (Matrix.of H) 0
  have hneg : l1 * (1 / q : ℝ) * (l1 * ((1 / q : ℝ) - 1) * (Fq q Z + ε) ^ ((1 / q : ℝ) - 1 - 1)) ≤ 0 := by
    have h1 : (1 / q : ℝ) - 1 ≤ 0 := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have := (div_le_one (show (0 : ℝ) < q by positivity)).2 this
      linarith
    have h2 : 0 ≤ (1 / q : ℝ) * (Fq q Z + ε) ^ ((1 / q : ℝ) - 1 - 1) * l1 ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg h.le _)) (sq_nonneg _)
    have := mul_nonpos_of_nonneg_of_nonpos h2 h1
    linarith only [this]
  have hl := line2_le hq (Matrix.of Z) (Matrix.of H)
  have h3 := mul_le_mul_of_nonneg_left hl
    (mul_nonneg (show (0 : ℝ) ≤ 1 / q by positivity) (Real.rpow_nonneg h.le ((1 / q : ℝ) - 1)))
  linarith only [hneg, h3]

end QD.M2Schatten
