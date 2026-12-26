module

public import QD.Proofs.M6Rows.Bounds
public import QD.Proofs.M6Rows.Numeric
public import QD.Proofs.M6Rows.Facts

/-!
# Lemma 10.11: the bound of a row along one path

`Common` collects the deterministic facts of the walk, the reference kernel and the profiles on `[0, s]`; `Orient` those of one
path `P` (the matrix `X⁺_u`, or its transpose) up to the time `s`: the entries ((10.10)), the Ward equation, the trace field
near `m`, the continued error ((10.41)), the forcing ((10.25)), continuity and `P_0 = K_0`.
`omega_orient`: every row of `P_s - K_s` has norm at most `bnd · √h`, with `s_a` of length `max(h(0), h/ϱ)` (proof of Lemma 10.11).
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Rows

open QD.Lib.ContinuationCompose

variable {Λ : Finset (Fin 3 → ℤ)}

/-- (10.44), first inequality: the signed sum of a row of `X - K` from the two Ward equations. -/
lemma mass_bound {S : Matrix Λ Λ ℝ} (hS1 : ∀ c : ℂ, cplx S *ᵥ (fun _ => c) = fun _ => c)
    (hSrow : ∀ y, ∑ w, ‖cplx S y w‖ ≤ 1) {X K : Matrix Λ Λ ℂ} {g : Λ → ℂ} {m : ℂ} {η τ ε B : ℝ}
    (hX : X *ᵥ (fun x => (η : ℂ) + ((τ : ℂ) • (cplx S *ᵥ fun y => ((g y).im : ℂ))) x) = fun y => ((g y).im : ℂ))
    (hK : K *ᵥ (fun _ => (η : ℂ) + (τ : ℂ) * (m.im : ℂ)) = fun _ => (m.im : ℂ)) (hg : ∀ x, ‖g x - m‖ ≤ ε)
    (hB : ∀ p, ∑ u, ‖X p u‖ ≤ B) (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hκ : 0 < η + τ * m.im) (x : Λ) :
    ‖∑ u, (X - K) x u‖ ≤ (ε + τ * B * ε) / (η + τ * m.im) := by
  have hX' : X *ᵥ (fun y => (η : ℂ) + (τ : ℂ) * (cplx S *ᵥ fun y => ((g y).im : ℂ)) y) =
      fun y => ((g y).im : ℂ) := by
    simpa only [Pi.smul_apply, smul_eq_mul] using hX
  have hid := mass_identity hX' hK (hS1 _) x
  have hv : ∀ y, ‖((g y).im : ℂ) - (m.im : ℂ)‖ ≤ ε := fun y => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hg y)
  have hA : ‖((X * cplx S) *ᵥ fun y => ((g y).im : ℂ) - (m.im : ℂ)) x‖ ≤ B * ε := by
    simp only [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ u, ‖(X * cplx S) x u * (((g u).im : ℂ) - (m.im : ℂ))‖ ≤ ∑ u, ‖(X * cplx S) x u‖ * ε :=
          Finset.sum_le_sum fun u _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hv u) (norm_nonneg _)
      _ = (∑ u, ‖(X * cplx S) x u‖) * ε := (Finset.sum_mul _ _ _).symm
      _ ≤ (B * 1) * ε := mul_le_mul_of_nonneg_right (sum_norm_mul_le X (cplx S) x hSrow |>.trans
          (mul_le_mul_of_nonneg_right (hB x) zero_le_one)) hε
      _ = B * ε := by ring
  have hn : ‖((η : ℂ) + (τ : ℂ) * (m.im : ℂ))‖ = η + τ * m.im := by
    rw [show ((η : ℂ) + (τ : ℂ) * (m.im : ℂ)) = ((η + τ * m.im : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hκ.le]
  rw [le_div_iff₀ hκ, mul_comm, ← hn, ← norm_mul, hid]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ]
  nlinarith [hv x, hA]

/-- The deterministic facts of the walk, the reference kernel and the profiles on `[0, s]`. -/
structure Common (S : Matrix Λ Λ ℝ) (η : ℝ) (m : ℂ) (k : Consts) (s : ℝ) (f : ℝ → Λ → Λ → ℝ) : Prop where
  srow : ∀ y, ∑ w, ‖cplx S y w‖ ≤ 1
  ssum : ∀ u, ∑ y, cplx S u y = 1
  snorm : ‖cplx S‖ ≤ 1
  sloc : ∀ u y : Λ, cplx S u y ≠ 0 → supDist u.1 y.1 ≤ 1
  sconst : ∀ c : ℂ, cplx S *ᵥ (fun _ => c) = fun _ => c
  η0 : 0 ≤ η
  s0 : 0 ≤ s
  s1 : s ≤ 1
  τs : 0 < 1 - s + η
  imm : 0 < m.im
  c₀le : k.c₀ ≤ m.im
  imm1 : m.im ≤ 1
  lam : walkLambda m (conj m) = ((1 + η / m.im : ℝ) : ℂ)
  kunit : ∀ u ∈ Icc 0 s, IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (u : ℂ) • cplx S)
  kent : ∀ u ∈ Icc 0 s, ∀ p q, ‖walkKernel S u m (conj m) p q‖ ≤ k.CK * f u p q
  knorm : ∀ u ∈ Icc 0 s, ‖walkKernel S u m (conj m)‖ ≤ heightLength (1 - u) η ^ 2
  osc : ∀ x y : Λ, √(∑ w, ‖walkKernel S s m (conj m) x w - walkKernel S s m (conj m) y w‖ ^ 2) ≤
    k.Cosc * √(heightLength (1 - s) η) * min 1 (((1 + (supDist x.1 y.1 : ℝ)) / heightLength (1 - s) η) ^ k.ϑ)
  f1 : ∀ u ∈ Icc 0 s, ∀ p, ∑ w, f u p w ≤ k.Cf * heightLength (1 - u) η ^ 2
  f2 : ∀ u ∈ Icc 0 s, ∀ p, ∑ w, f u p w ^ 2 ≤ k.Cf * heightLength (1 - u) η
  fm : ∀ u ∈ Icc 0 s, ∀ p, ∑ w, f u p w * (1 + (supDist p.1 w.1 : ℝ)) ^ k.ϑ ≤
    k.Cm * heightLength (1 - u) η ^ k.ϑ * heightLength (1 - u) η ^ 2
  Cpos : 0 ≤ k.Cpos
  CK : 0 ≤ k.CK
  Cf : 0 ≤ k.Cf
  Cc : 0 ≤ k.Cc
  Cosc : 0 ≤ k.Cosc
  Cm : 0 ≤ k.Cm
  c₀ : 0 < k.c₀
  ϑ0 : 0 ≤ k.ϑ
  ϑ1 : k.ϑ ≤ 1

/-- The facts of one path `P` up to the time `s`. -/
structure Orient (S : Matrix Λ Λ ℝ) (η : ℝ) (m : ℂ) (k : Consts) (ε₁ e s : ℝ) (P : ℝ → Matrix Λ Λ ℂ)
    (gq : ℝ → Λ → ℂ) (f : ℝ → Λ → Λ → ℝ) : Prop where
  ent : ∀ u ∈ Icc 0 s, ∀ p q, ‖P u p q‖ ≤ k.Cpos * f u p q
  ward : ∀ u ∈ Icc 0 s, P u *ᵥ (fun x => (η : ℂ) + (((1 - u : ℝ) : ℂ) • (cplx S *ᵥ fun y => ((gq u y).im : ℂ))) x) =
    fun y => ((gq u y).im : ℂ)
  near : ∀ u ∈ Icc 0 s, ∀ x, ‖gq u x - m‖ ≤ e
  cont : ∀ sa ∈ Icc 0 s, ∀ u ∈ Icc sa s, IsUnit (1 - ((u - sa : ℝ) : ℂ) • (P sa * cplx S)) ∧
    ‖continuation S (u - sa) (P sa) - walkKernel S u m (conj m)‖ ≤ k.Cc * e * heightLength (1 - u) η ^ 2
  force : ∀ u ∈ Icc 0 s, ∀ sa ∈ Icc 0 u, ∀ p q,
    ‖(P u - P sa) p q - ∫ v in sa..u, (P v * cplx S * P v) p q‖ ≤ ε₁ * f u p q
  contin : ∀ p q, ContinuousOn (fun u => P u p q) (Icc 0 s)
  zero : P 0 = walkKernel S 0 m (conj m)

/-- The bound of a row for `s_a = 0` (Step 1 only). -/
lemma numeric_zero (k : Consts) {ε₁ e ϱ H δ : ℝ} (hCpos : 0 ≤ k.Cpos) (hCK : 0 ≤ k.CK) (hCf : 0 ≤ k.Cf)
    (hCc : 0 ≤ k.Cc) (hCosc : 0 ≤ k.Cosc) (hCm : 0 ≤ k.Cm) (hc₀ : 0 < k.c₀) (hε₁ : 0 ≤ ε₁) (he : 0 ≤ e)
    (hϱ : 1 ≤ ϱ) (hH : 0 < H) (hδH : δ * H ^ 2 ≤ ϱ ^ 2) :
    ε₁ * √(k.Cf * H) * Real.exp ((k.Cpos * (k.Cf * H ^ 2) + (H ^ 2 + k.Cc * H ^ 2)) * δ) ≤ k.bnd ε₁ e ϱ * √H := by
  have hϱ0 : 0 < ϱ := by linarith
  have e1 : (k.Cpos * (k.Cf * H ^ 2) + (H ^ 2 + k.Cc * H ^ 2)) * δ = (k.Cpos * k.Cf + 1 + k.Cc) * (δ * H ^ 2) := by
    ring
  rw [e1, Real.sqrt_mul hCf H]
  have hx := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hδH (by positivity : 0 ≤ k.Cpos * k.Cf + 1 + k.Cc))
  have h0 : 0 ≤ ε₁ * √k.Cf * √H := by positivity
  have hrest : 0 ≤ (k.Cpos + k.CK) * √k.Cf / √ϱ + ϱ ^ 2 * (k.Cpos * √k.Cf * k.Cc * e) +
      (1 + k.Cpos * k.Cf) / k.c₀ * e * (k.CK * √k.Cf) + 2 * k.Cosc * (k.Cpos + k.CK) * k.Cm * ϱ ^ (-k.ϑ) := by
    positivity
  unfold Consts.bnd
  have hsH := Real.sqrt_nonneg H
  nlinarith [Real.exp_pos ((k.Cpos * k.Cf + 1 + k.Cc) * (δ * H ^ 2)), mul_nonneg hrest hsH]

variable {S : Matrix Λ Λ ℝ} {η : ℝ} {m : ℂ} {k : Consts} {s ε₁ e ϱ : ℝ} {P : ℝ → Matrix Λ Λ ℂ}
  {gq : ℝ → Λ → ℂ} {f : ℝ → Λ → Λ → ℝ}

lemma Common.τu (C : Common S η m k s f) {u : ℝ} (hu : u ∈ Icc 0 s) : 0 < 1 - u + η := by
  linarith [C.τs, hu.2]

lemma Common.hgt_le (C : Common S η m k s f) {u : ℝ} (hu : u ∈ Icc 0 s) :
    heightLength (1 - u) η ≤ heightLength (1 - s) η :=
  QD.Lib.DoublingScales.heightLength_le hu.2 C.τs

lemma Common.hgt_sq_le (C : Common S η m k s f) {u : ℝ} (hu : u ∈ Icc 0 s) :
    heightLength (1 - u) η ^ 2 ≤ heightLength (1 - s) η ^ 2 :=
  pow_le_pow_left₀ (QD.Lib.BlockRun.heightLength_pos' (C.τu hu)).le (C.hgt_le hu) 2

/-- `K_s = K_{s_a} + (s - s_a) K_{s_a} S K_s`. -/
lemma Common.kcont (C : Common S η m k s f) {sa : ℝ} (hsa : sa ∈ Icc 0 s) :
    walkKernel S s m (conj m) = walkKernel S sa m (conj m) +
      ((s - sa : ℝ) : ℂ) • (walkKernel S sa m (conj m) * cplx S * walkKernel S s m (conj m)) := by
  have hs : s ∈ Icc 0 s := ⟨C.s0, le_rfl⟩
  obtain ⟨hu, he⟩ := continuation_walkKernel S sa (s - sa) m (conj m) (C.kunit sa hsa)
    (by rw [show sa + (s - sa) = s by ring]; exact C.kunit s hs)
  have h := continuation_eq_add S (s - sa) _ hu
  rw [he, show sa + (s - sa) = s by ring] at h
  exact h

lemma Common.err (C : Common S η m k s f) (hε₁ : 0 ≤ ε₁) {u : ℝ} (hu : u ∈ Icc 0 s) (p : Λ) :
    √(∑ w, (ε₁ * f u p w) ^ 2) ≤ ε₁ * √(k.Cf * heightLength (1 - s) η) := by
  rw [sqrt_sum_mul_sq hε₁]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((C.f2 u hu p).trans
    (mul_le_mul_of_nonneg_left (C.hgt_le hu) C.Cf))) hε₁

lemma Orient.rows (C : Common S η m k s f) (O : Orient S η m k ε₁ e s P gq f) {u : ℝ} (hu : u ∈ Icc 0 s) (p : Λ) :
    ∑ w, ‖P u p w‖ ≤ k.Cpos * (k.Cf * heightLength (1 - u) η ^ 2) := by
  refine (Finset.sum_le_sum fun w _ => O.ent u hu p w).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (C.f1 u hu p) C.Cpos

lemma Orient.cont_norm (C : Common S η m k s f) (O : Orient S η m k ε₁ e s P gq f) (he0 : 0 ≤ e) (he1 : e ≤ 1) {sa : ℝ}
    (hsa : sa ∈ Icc 0 s) {u : ℝ} (hu : u ∈ Icc sa s) :
    ‖continuation S (u - sa) (P sa)‖ ≤ heightLength (1 - s) η ^ 2 + k.Cc * heightLength (1 - s) η ^ 2 := by
  have hu0 : u ∈ Icc 0 s := ⟨hsa.1.trans hu.1, hu.2⟩
  have h := norm_add_le (continuation S (u - sa) (P sa) - walkKernel S u m (conj m)) (walkKernel S u m (conj m))
  rw [sub_add_cancel] at h
  have h1 := (O.cont sa hsa u hu).2
  have h2 := C.knorm u hu0
  have h3 := C.hgt_sq_le hu0
  nlinarith [mul_le_mul_of_nonneg_left he1 C.Cc, mul_nonneg C.Cc he0, sq_nonneg (heightLength (1 - u) η)]

end QD.M6Rows
