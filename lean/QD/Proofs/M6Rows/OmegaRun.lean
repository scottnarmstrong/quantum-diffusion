module

public import QD.Proofs.M6Rows.Omega
public import QD.Lib.SupDist

/-!
# Lemma 10.11: the two cases of the time `s_a`

`orient_zero`: if `h(0) ≥ h/ϱ`, then `s_a = 0`, `X̄_s = K_s` (proof of Lemma 10.11, "If `s_a = 0`, then `X̄_s = K⁺_s`") and Step 1
bounds the
row. `orient_pos`: otherwise `h(s_a) = h/ϱ` and Steps 1 and 2 bound it. `omega_orient`: the bound `bnd · √h` in both cases.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Rows

open QD.Lib.ContinuationCompose

variable {Λ : Finset (Fin 3 → ℤ)} [Nonempty Λ] {S : Matrix Λ Λ ℝ} {η : ℝ} {m : ℂ} {k : Consts} {s ε₁ e ϱ : ℝ}
  {P : ℝ → Matrix Λ Λ ℂ} {gq : ℝ → Λ → ℂ} {f : ℝ → Λ → Λ → ℝ}

lemma orient_zero (C : Common S η m k s f) (O : Orient S η m k ε₁ e s P gq f) (hε₁ : 0 ≤ ε₁) (he0 : 0 ≤ e)
    (he1 : e ≤ 1) (hϱ : 1 ≤ ϱ) (hA : 1 + η ≤ ϱ ^ 2 * (1 - s + η)) (x : Λ) :
    rowNorm (P s - walkKernel S s m (conj m)) x ≤ k.bnd ε₁ e ϱ * √(heightLength (1 - s) η) := by
  set H := heightLength (1 - s) η with hH
  have hmem0 : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, C.s0⟩
  have hKs : continuation S (s - 0) (P 0) = walkKernel S s m (conj m) := by
    have h := (continuation_walkKernel S 0 (s - 0) m (conj m) (C.kunit 0 hmem0)
      (by rw [show (0 : ℝ) + (s - 0) = s by ring]; exact C.kunit s ⟨C.s0, le_rfl⟩)).2
    rw [show (0 : ℝ) + (s - 0) = s by ring] at h
    rw [O.zero]
    exact h
  have h1 := step_one_cont (f := f) (c₀ := ε₁ * √(k.Cf * H)) (B₁ := k.Cpos * (k.Cf * H ^ 2))
    (B₂ := H ^ 2 + k.Cc * H ^ 2) C.s0 C.srow C.snorm (fun p q => O.contin p q)
    (fun u hu => (O.cont 0 hmem0 u hu).1) (fun u hu p q => O.force u hu 0 ⟨le_rfl, hu.1⟩ p q)
    (fun u hu p => C.err hε₁ hu p) (by have := C.Cpos; have := C.Cf; positivity)
    (by have := C.Cc; positivity)
    (fun u hu p => (O.rows C hu p).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (C.hgt_sq_le hu) C.Cf) C.Cpos))
    (fun u hu => O.cont_norm C he0 he1 hmem0 hu) x
  rw [hKs] at h1
  refine h1.trans (numeric_zero k C.Cpos C.CK C.Cf C.Cc C.Cosc C.Cm C.c₀ hε₁ he0 hϱ
    (QD.Lib.BlockRun.heightLength_pos' C.τs) ?_)
  rw [hH, QD.Lib.BlockRun.heightLength_sq C.τs, sub_zero, ← div_eq_mul_inv, div_le_iff₀ C.τs]
  nlinarith [C.s1, C.η0]

lemma orient_pos (C : Common S η m k s f) (O : Orient S η m k ε₁ e s P gq f) (hε₁ : 0 ≤ ε₁) (he0 : 0 ≤ e)
    (he1 : e ≤ 1) (hϱ : 1 ≤ ϱ) {sa : ℝ} (hsa : sa ∈ Icc 0 s) (hB : 1 - sa + η = ϱ ^ 2 * (1 - s + η)) (x : Λ) :
    rowNorm (P s - walkKernel S s m (conj m)) x ≤ k.bnd ε₁ e ϱ * √(heightLength (1 - s) η) := by
  set H := heightLength (1 - s) η with hH
  set Ha := heightLength (1 - sa) η with hHadef
  have hHa : Ha = H / ϱ := hgt_scale (by linarith) C.τs hB
  have hs : s ∈ Icc 0 s := ⟨C.s0, le_rfl⟩
  have hss' : s ∈ Icc sa s := ⟨hsa.2, le_rfl⟩
  have hτa := C.τu hsa
  have hH0 : 0 < H := QD.Lib.BlockRun.heightLength_pos' C.τs
  have hsub : ∀ u ∈ Icc sa s, u ∈ Icc 0 s := fun u hu => ⟨hsa.1.trans hu.1, hu.2⟩
  have hc₀1 : k.c₀ ≤ 1 := C.c₀le.trans C.imm1
  have hω0 : 0 ≤ 1 - sa := by linarith [hsa.2, C.s1]
  have hκ : k.c₀ * (1 - sa + η) ≤ η + (1 - sa) * m.im := by
    nlinarith [mul_le_mul_of_nonneg_left C.c₀le hω0, mul_le_mul_of_nonneg_right hc₀1 C.η0]
  have hκ0 : 0 < η + (1 - sa) * m.im := lt_of_lt_of_le (mul_pos C.c₀ hτa) hκ
  have hosc : ∀ y : Λ, √(∑ w, ‖walkKernel S s m (conj m) y w - walkKernel S s m (conj m) x w‖ ^ 2) ≤
      k.Cosc * √H / H ^ k.ϑ * (1 + (supDist x.1 y.1 : ℝ)) ^ k.ϑ := by
    intro y
    refine (C.osc y x).trans ?_
    rw [QD.Lib.SupDist.supDist_comm y.1 x.1]
    have h := min_rpow_le (ϑ := k.ϑ) (Nat.cast_nonneg (supDist x.1 y.1)) hH0
    have h0 : 0 ≤ k.Cosc * √H := mul_nonneg C.Cosc (Real.sqrt_nonneg _)
    calc k.Cosc * √H * min 1 (((1 + (supDist x.1 y.1 : ℝ)) / H) ^ k.ϑ)
        ≤ k.Cosc * √H * ((1 + (supDist x.1 y.1 : ℝ)) ^ k.ϑ / H ^ k.ϑ) := mul_le_mul_of_nonneg_left h h0
      _ = k.Cosc * √H / H ^ k.ϑ * (1 + (supDist x.1 y.1 : ℝ)) ^ k.ϑ := by ring
  have h := orient_rows (P := P) (K := fun u => walkKernel S u m (conj m)) (f := f) (sa := sa) (s := s) (ε₁ := ε₁)
    (Cpos := k.Cpos) (CK := k.CK) (D₁ := k.Cc * H ^ 2) (D₂ := H ^ 2) (D₃ := k.Cc * e * H ^ 2) (Ff₁ := k.Cf * H ^ 2)
    (Ff₂ := √(k.Cf * H)) (Fa₂ := √(k.Cf * Ha)) (Fm := k.Cm * Ha ^ k.ϑ * Ha ^ 2)
    (μ := (e + (1 - sa) * (k.Cpos * (k.Cf * Ha ^ 2)) * e) / (η + (1 - sa) * m.im)) (b₃ := k.CK * √(k.Cf * H))
    (Co := k.Cosc * √H / H ^ k.ϑ) (ϑ := k.ϑ)
    C.srow C.ssum C.snorm C.sloc hsa.2 hε₁ C.Cpos C.CK (by have := C.Cc; positivity) (by positivity)
    (by have := C.Cf; positivity) (by have := C.Cosc; positivity) C.ϑ0 C.ϑ1
    (fun p q => (O.contin p q).mono (Icc_subset_Icc hsa.1 le_rfl)) (fun u hu => (O.cont sa hsa u hu).1)
    (fun u hu => (O.cont sa hsa u hu).2.trans (by
      have h1 := C.hgt_sq_le (hsub u hu)
      have h2 := mul_le_mul_of_nonneg_left he1 C.Cc
      have h3 := sq_nonneg (heightLength (1 - u) η)
      nlinarith [mul_nonneg C.Cc he0]))
    (fun u hu => (C.knorm u (hsub u hu)).trans (C.hgt_sq_le (hsub u hu))) (O.cont sa hsa s hss').2
    (fun u hu p q => O.force u (hsub u hu) sa ⟨hsa.1, hu.1⟩ p q)
    (fun u hu p => (C.f1 u (hsub u hu) p).trans (mul_le_mul_of_nonneg_left (C.hgt_sq_le (hsub u hu)) C.Cf))
    (fun u hu p => Real.sqrt_le_sqrt ((C.f2 u (hsub u hu) p).trans
      (mul_le_mul_of_nonneg_left (C.hgt_le (hsub u hu)) C.Cf)))
    (fun u hu => O.ent u (hsub u hu)) x (Real.sqrt_le_sqrt (C.f2 sa hsa x)) (C.fm sa hsa x) (C.kent sa hsa x)
    (rowNorm_le_profile C.CK x (C.kent s hs x) (Real.sqrt_le_sqrt (C.f2 s hs x))) (C.kcont hsa)
    (mass_bound C.sconst C.srow (O.ward sa hsa)
      (walkKernel_ward S (C.sconst 1) C.imm C.lam hκ0 (C.kunit sa hsa)) (O.near sa hsa) (fun p => O.rows C hsa p)
      hω0 he0 hκ0 x) hosc
  refine h.trans (numeric_pos k C.Cpos C.CK C.Cf C.Cc C.Cosc C.Cm C.c₀ hε₁ he0 hϱ hH0 hHa ?_ ?_ hτa ?_ hω0 ?_ hκ)
  · rw [hH, QD.Lib.BlockRun.heightLength_sq C.τs, ← div_eq_mul_inv, div_le_iff₀ C.τs]
    nlinarith
  · rw [hHadef, QD.Lib.BlockRun.heightLength_sq hτa, ← div_eq_mul_inv, div_le_iff₀ hτa]
    nlinarith [C.τs]
  · nlinarith [C.τs]
  · rw [hHadef, QD.Lib.BlockRun.heightLength_sq hτa, ← div_eq_mul_inv, div_le_iff₀ hτa]
    nlinarith [C.η0]

/-- **The row bound along one path**, with `s_a` of length `max(h(0), h/ϱ)`. -/
lemma omega_orient (C : Common S η m k s f) (O : Orient S η m k ε₁ e s P gq f) (hε₁ : 0 ≤ ε₁) (he0 : 0 ≤ e)
    (he1 : e ≤ 1) (hϱ : 1 ≤ ϱ) (x : Λ) :
    rowNorm (P s - walkKernel S s m (conj m)) x ≤ k.bnd ε₁ e ϱ * √(heightLength (1 - s) η) := by
  by_cases hA : 1 + η ≤ ϱ ^ 2 * (1 - s + η)
  · exact orient_zero C O hε₁ he0 he1 hϱ hA x
  · push Not at hA
    have hτ := C.τs
    have h1 : 1 - s + η ≤ ϱ ^ 2 * (1 - s + η) := le_mul_of_one_le_left hτ.le (one_le_pow₀ hϱ)
    refine orient_pos C O hε₁ he0 he1 hϱ (sa := 1 + η - ϱ ^ 2 * (1 - s + η)) ⟨by linarith, by linarith⟩ (by ring) x

end QD.M6Rows
