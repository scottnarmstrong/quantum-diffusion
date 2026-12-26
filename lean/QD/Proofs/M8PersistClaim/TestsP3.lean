module

public import QD.Proofs.M8PersistClaim.TestsOne
public import QD.Defs.M4.Bounds

/-!
# (P3) from the jumps at the single corrections (§13.3)

"Each absolute jump of a normalized test in (P3) and each norm of a jump of a normalized block is at most `ℓ_in^{-900}` ...
This calculation includes an exiting jump. The sum over all later corrections is `o(1)` as required in (P3)." `StepBounds`
is the bound `ε` on the four jumps at one time; it holds with `ε = 32 ℓ_in^{-999}` under `JumpData` (`JumpData.stepBounds`)
and with any `ε ≥ 0` when the correction is zero (`stepBounds_self`). `persistP3_of_steps` sums over the corrections.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator NNReal

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The jumps of the four normalized tests of (P3) at the time `t`, from `G` to `G'`, are at most `ε`, for the orders
`q_* ≤ |k| ≤ q`. -/
def StepBounds (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (L η t : ℝ) (qpol qstar q : ℕ)
    (G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ε : ℝ) : Prop :=
  ∀ adj : Bool,
    let ori : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun G => if adj then Gᴴ else G
    let hh := heightLength (1 - t) η
    let γ := M3.jumpDenominators L (heightLength (1 - t) 0) qstar
    (∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ →
      |M4.normFourth (M4.wJump L hh) (ori G') x₀ ψ - M4.normFourth (M4.wJump L hh) (ori G) x₀ ψ| ≤ ε ∧
      ∀ k : Fin 3 → ℕ, qstar ≤ multiIndexAbs k → multiIndexAbs k ≤ q →
        |M4.normColumn hh S g₀ G₀ (orbDisplaceNorm γ k (ori G')) x₀ ψ -
          M4.normColumn hh S g₀ G₀ (orbDisplaceNorm γ k (ori G)) x₀ ψ| ≤ ε) ∧
    ∀ k : Fin 3 → ℕ, qstar ≤ multiIndexAbs k → multiIndexAbs k ≤ q →
      |M4.normSchatten (M4.fJump L) hh qpol (M4.weightedDisplaced S g₀ γ k (ori G')) Λ -
        M4.normSchatten (M4.fJump L) hh qpol (M4.weightedDisplaced S g₀ γ k (ori G)) Λ| ≤ ε ∧
      ∀ x y : Λ, matOpNorm (M4.normBlock (M4.bJump L) (orbDisplaceNorm γ k (ori G')) x y -
        M4.normBlock (M4.bJump L) (orbDisplaceNorm γ k (ori G)) x y) ≤ ε

/-- A zero jump. -/
lemma stepBounds_self {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L η t : ℝ}
    {qpol qstar q : ℕ} {ε : ℝ} (hε : 0 ≤ ε) : StepBounds S g₀ G₀ L η t qpol qstar q G G ε := by
  intro adj
  refine ⟨fun x₀ ψ _ => ⟨by simpa using hε, fun k _ _ => by simpa using hε⟩, fun k _ _ => ⟨by simpa using hε,
    fun x y => ?_⟩⟩
  rw [sub_self, QD.Lib.BranchRegularity.matOpNorm_eq_norm, norm_zero]
  exact hε

/-- One correction under `JumpData`. -/
lemma JumpData.stepBounds {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L η t K : ℝ}
    {qpol qstar qm : ℕ} (D : JumpData S g₀ G₀ G G' L η t K qpol qstar qm) :
    StepBounds S g₀ G₀ L η t qpol qstar (qm - 3) G G' (32 * L ^ (-999 : ℝ)) :=
  fun adj => ⟨fun x₀ _ hψ => ⟨D.fourth adj x₀ hψ, fun _ hk1 hk2 => D.column adj x₀ hψ hk1 hk2⟩,
    fun _ hk1 hk2 => ⟨D.schatten adj hk1 hk2, D.block adj hk2⟩⟩

lemma sum_le_card_mul {C : Finset ℝ≥0} {p : ℝ≥0 → Prop} [DecidablePred p] {f : ℝ≥0 → ℝ} {ε : ℝ}
    (hf : ∀ t ∈ C.filter p, f t ≤ ε) (hε : 0 ≤ ε) (hC : (C.card : ℝ) * ε ≤ 1 / 8) :
    ∑ t ∈ C.filter p, f t ≤ 1 / 8 := by
  refine (Finset.sum_le_sum hf).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine le_trans ?_ hC
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hε

/-- (P3) from bounds at each correction, when the number of corrections times the bound is at most `1/8`. -/
theorem persistP3_of_steps {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L η : ℝ}
    {qpol qstar : ℕ} {qmax : ℝ≥0 → ℕ} {C : Finset ℝ≥0} {Gpre Gpost : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (hC : (C.card : ℝ) * ε ≤ 1 / 8)
    (hstep : ∀ t ∈ C, StepBounds S g₀ G₀ L η t qpol qstar (qmax t) (Gpre t) (Gpost t) ε) :
    M4.PersistP3 S g₀ G₀ L η qpol qstar qmax C Gpre Gpost := by
  intro adj x₀ ψ hψ k
  have hb : ∀ t ∈ C.filter fun t => qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax t,
      StepBounds S g₀ G₀ L η t qpol qstar (qmax t) (Gpre t) (Gpost t) ε ∧ qstar ≤ multiIndexAbs k ∧
        multiIndexAbs k ≤ qmax t := fun t ht => by
    rw [Finset.mem_filter] at ht
    exact ⟨hstep t ht.1, ht.2⟩
  refine ⟨sum_le_card_mul (fun t ht => ?_) hε hC, sum_le_card_mul (fun t ht => ?_) hε hC,
    sum_le_card_mul (fun t ht => ?_) hε hC, fun x y => sum_le_card_mul (fun t ht => ?_) hε hC⟩
  · obtain ⟨h, -, -⟩ := hb t ht; exact ((h adj).1 x₀ ψ hψ).1
  · obtain ⟨h, h1, h2⟩ := hb t ht; exact ((h adj).1 x₀ ψ hψ).2 k h1 h2
  · obtain ⟨h, h1, h2⟩ := hb t ht; exact ((h adj).2 k h1 h2).1
  · obtain ⟨h, h1, h2⟩ := hb t ht; exact ((h adj).2 k h1 h2).2 x y

end QD.M8PersistClaim
