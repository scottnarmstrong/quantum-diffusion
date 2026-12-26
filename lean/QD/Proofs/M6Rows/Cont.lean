module

public import QD.Proofs.M6Rows.Omega
public import QD.Proofs.M6Rows.Kernel
public import QD.Lib.DistOppSelf

/-!
# Lemma 10.11: the continued error (10.41) (proof of Lemma 10.11)

`ref_ward`: the reference pair `(Im m 𝟙, K_t)` satisfies the Ward pair. `cont_bound`: from Proposition 5.9 (A) at the opposite
signs `z, z̄` (Lipschitz bound against the reference, whose continuation is again the reference), the continuation `X̄_u` of a datum
`(v, X)` at the time `s_a` with distance at most `e' ≤ R₀` from the walk exists and `‖X̄_u - K_u‖ ≤ C e' h(u)²`.
-/

@[expose] public section

open Set
open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator

namespace QD.M6Rows

open QD.Lib.ContinuationCompose

variable {Λ : Finset (Fin 3 → ℤ)} {S : Matrix Λ Λ ℝ} {η : ℝ} {m : ℂ} {k : Consts} {s : ℝ} {f : ℝ → Λ → Λ → ℝ}

/-- The reference pair `(Im m 𝟙, K_t)` is a Ward pair at `Δ = η`. -/
lemma Common.ref_ward (C : Common S η m k s f) (hsym : (cplx S)ᵀ = cplx S) {t : ℝ} (ht : t ∈ Icc 0 s) :
    WardPair S (1 - t) (η : ℂ) (fun _ => (m.im : ℂ)) (walkKernel S t m (conj m)) := by
  have hκ : 0 < η + (1 - t) * m.im := by
    have h1 := mul_pos C.imm (C.τu ht)
    have h2 := mul_le_mul_of_nonneg_left C.imm1 C.η0
    nlinarith
  have hw := walkKernel_ward S (C.sconst 1) C.imm C.lam hκ (C.kunit t ht)
  have hv : (fun x => (η : ℂ) + (((1 - t : ℝ) : ℂ) • (cplx S *ᵥ fun _ => (m.im : ℂ))) x) =
      fun _ => (η : ℂ) + ((1 - t : ℝ) : ℂ) * (m.im : ℂ) := by
    funext x
    rw [C.sconst, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [hv, hw]
  · rw [hv, transpose_walkKernel S hsym, hw]

/-- The hypothesis (A) of Proposition 5.9 at `z, z̄` on the singleton grid, with the reference rewritten. -/
def ContA (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (η : ℝ) (m : ℂ) (R₀ Cc : ℝ) : Prop :=
  ∀ t t' : ℝ, 0 ≤ t → t ≤ t' → t' ≤ 1 → 0 < ‖(η : ℂ)‖ + (1 - t') →
    (∀ (v : Λ → ℂ) (X : Matrix Λ Λ ℂ), WardPair S (1 - t) (η : ℂ) v X →
      distOpp S 𝒬 (1 - t) (η : ℂ) (m.im : ℂ) v X (fun _ => (m.im : ℂ)) (walkKernel S t m (conj m)) ≤ ENNReal.ofReal R₀ →
      IsUnit (1 - ((t' - t : ℝ) : ℂ) • (X * cplx S))) ∧
    (∀ (v v' : Λ → ℂ) (X X' : Matrix Λ Λ ℂ), WardPair S (1 - t) (η : ℂ) v X → WardPair S (1 - t) (η : ℂ) v' X' →
      distOpp S 𝒬 (1 - t) (η : ℂ) (m.im : ℂ) v X (fun _ => (m.im : ℂ)) (walkKernel S t m (conj m)) ≤ ENNReal.ofReal R₀ →
      distOpp S 𝒬 (1 - t) (η : ℂ) (m.im : ℂ) v' X' (fun _ => (m.im : ℂ)) (walkKernel S t m (conj m)) ≤
        ENNReal.ofReal R₀ →
      distOpp S 𝒬 (1 - t') (η : ℂ) (m.im : ℂ) v (continuation S (t' - t) X) v' (continuation S (t' - t) X') ≤
        ENNReal.ofReal Cc * distOpp S 𝒬 (1 - t) (η : ℂ) (m.im : ℂ) v X v' X')

lemma norm_le_of_distOpp {𝒬 : Matrix Λ Λ ℂ} {τ : ℝ} {Δ vs : ℂ} {v v' : Λ → ℂ} {X X' : Matrix Λ Λ ℂ} {b : ℝ}
    (hτ : 0 < τ + ‖Δ‖) (hb : 0 ≤ b) (h : distOpp S 𝒬 τ Δ vs v X v' X' ≤ ENNReal.ofReal b) : ‖X - X'‖ ≤ b / (τ + ‖Δ‖) := by
  have h1 : ENNReal.ofReal ((τ + ‖Δ‖) * matOpNorm (X - X')) ≤ ENNReal.ofReal b := by
    refine le_trans ?_ h
    unfold distOpp
    exact le_add_self.trans le_self_add
  rw [ENNReal.ofReal_le_ofReal_iff hb, mul_comm] at h1
  rw [le_div_iff₀ hτ]
  exact h1

/-- **(10.41)**: the continuation from `s_a` exists on `[s_a, s]` and stays near the reference. -/
lemma Common.cont_bound (C : Common S η m k s f) (hsym : (cplx S)ᵀ = cplx S) {𝒬 : Matrix Λ Λ ℂ} {R₀ Cc e' : ℝ}
    (hA : ContA S 𝒬 η m R₀ Cc) (hCc : 0 ≤ Cc) (he0 : 0 ≤ e') {sa : ℝ} (hsa : sa ∈ Icc 0 s) {v : Λ → ℂ} {X : Matrix Λ Λ ℂ}
    (hX : WardPair S (1 - sa) (η : ℂ) v X)
    (hd : distOpp S 𝒬 (1 - sa) (η : ℂ) (m.im : ℂ) v X (fun _ => (m.im : ℂ)) (walkKernel S sa m (conj m)) ≤
      ENNReal.ofReal e') (he' : e' ≤ R₀) {u : ℝ} (hu : u ∈ Icc sa s) :
    IsUnit (1 - ((u - sa : ℝ) : ℂ) • (X * cplx S)) ∧
      ‖continuation S (u - sa) X - walkKernel S u m (conj m)‖ ≤ Cc * e' * heightLength (1 - u) η ^ 2 := by
  have hu0 : u ∈ Icc 0 s := ⟨hsa.1.trans hu.1, hu.2⟩
  have hτ : 0 < ‖(η : ℂ)‖ + (1 - u) := by
    rw [Complex.norm_real, Real.norm_of_nonneg C.η0]
    linarith [C.τu hu0]
  have hR := hd.trans (ENNReal.ofReal_le_ofReal he')
  obtain ⟨h1, h2⟩ := hA sa u hsa.1 hu.1 (hu.2.trans C.s1) hτ
  refine ⟨h1 v X hX hR, ?_⟩
  have href := C.ref_ward hsym hsa
  have h0 : distOpp S 𝒬 (1 - sa) (η : ℂ) (m.im : ℂ) (fun _ => (m.im : ℂ)) (walkKernel S sa m (conj m))
      (fun _ => (m.im : ℂ)) (walkKernel S sa m (conj m)) ≤ ENNReal.ofReal R₀ := by
    rw [QD.Lib.distOpp_self]
    exact bot_le
  have hL := h2 v _ X _ hX href hR h0
  obtain ⟨-, hK⟩ := continuation_walkKernel S sa (u - sa) m (conj m) (C.kunit sa hsa)
    (by rw [show sa + (u - sa) = u by ring]; exact C.kunit u hu0)
  rw [hK, show sa + (u - sa) = u by ring] at hL
  have hL' : _ ≤ ENNReal.ofReal Cc * ENNReal.ofReal e' := hL.trans (by gcongr)
  rw [← ENNReal.ofReal_mul hCc] at hL'
  have hτ' : 0 < (1 - u) + ‖(η : ℂ)‖ := by linarith
  have := norm_le_of_distOpp hτ' (mul_nonneg hCc he0) hL'
  rw [Complex.norm_real, Real.norm_of_nonneg C.η0] at this
  rw [QD.Lib.BlockRun.heightLength_sq (C.τu hu0), ← div_eq_mul_inv]
  exact this

end QD.M6Rows
