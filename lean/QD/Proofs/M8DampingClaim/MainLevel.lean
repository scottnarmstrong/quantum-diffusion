module

public import QD.Proofs.M8DampingClaim.Numeric
public import QD.Lib.M8GoodSet.Clauses
public import QD.Proofs.M8DampingClaim.LiveSolve

/-!
# Main part of (13.21): the level stops (proof of Lemma 13.8)

Lemma 7.12 bounds the error at a live time `t` by `e^{-101b}u₀ + (1 - e^{-101b})/101 (10m_* + ε₃) + Δᵢ` when `m_*` bounds the
errors on the **whole** stopped interval `[s_a, σ]`, while the statement's `u_*` bounds them only on `[s_a, t]`. Instead of capping
the stop at rational times below `t` (which would need the damped solutions of the capped stops to agree, so that one cutoff
estimate serves all caps), the stop is taken at a **level**: for `v = k/K` (`k ≤ K`, `K` fixed by `δ`), the good set carries the
condition `levelQ v` (the three errors `≤ v`), closed along limits (`qClosed_levelQ`). A bad sample with `u_*` lies in the stop of
the level `v = ⌈K min(u_*, 1)⌉/K` (`exists_level`), and the bound of Lemma 7.12 with `m_* = v` gives the statement's bound with
`+δ` (`level_bound`). The levels are finitely many, so the union bound only gains the factor `K + 1`.

**Names.** `levelQ`, `qClosed_levelQ`, `errors_lt_one_of_clauses` (clause (ii) at one time with `h̃ ≤ 2h`), `exists_level`,
`level_bound`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Matrix NNReal ComplexConjugate ENNReal

namespace QD.M8DampingClaim

open QD.Lib.M8GoodSet

open QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The three displacement errors at most `v` (the condition of the level stop). -/
def levelQ (c : Cond) (E' η v : ℝ) :
    ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop :=
  fun u A _ g => ∀ i : Fin 3, displacementError (1 - u) η i
    (twoRes (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)ᴴ)
    (walkKernel (walkMatrix c Λ) u (scStieltjes ⟨E', η⟩) (conj (scStieltjes ⟨E', η⟩))) ≤ v

/-- **The level condition is closed along limits.** -/
lemma qClosed_levelQ {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {E' η v : ℝ}
    (hη : 0 < η) (hE : E' ^ 2 ≤ 4) (hlam : 1 / 2 < ‖(mscBoundary E' * mscBoundary E')⁻¹ - 1 / 2‖) :
    QClosed (Λ := Λ) (M := M) c E' η (levelQ c E' η v) := by
  intro uk Ak A₀k gk u A A₀ g hu hA hA₀ hg hG hu0 hu1 hQ i
  have hK := (walkKernels_continuousAt (Λ := Λ) hc hdeg hη hE hlam hu0 hu1).2
  have hX := (continuous_twoRes_adj.tendsto _).comp hG
  have ht := tendsto_displacementError (η := η) (i := i) hu hX hK (by linarith)
  exact le_of_tendsto ht (Eventually.of_forall fun k => hQ k i)

variable {cstar : ℝ} {c : Cond} {𝒬 : Matrix Λ Λ ℂ} {μ E ℓ ℓin : ℝ} {qpol qstar qmax : ℕ}

/-- **Clause (ii) at one time**: where `h̃ ≤ 2h`, the three errors of the upper solution are `< 1`. -/
theorem errors_lt_one_of_clauses (hstab : QD.Stability.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin)
    {E' η : ℝ} (hz : M8.param E ℓ j = ⟨E', η⟩) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hh : heightLength (1 - u) 0 ≤ 2 * heightLength (1 - u) η) {A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hA : A.IsHermitian) {g₀ : ℕ → Λ → ℂ}
    (hcl : M8.StopClausesAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar A₀ g₀ u A qmax) {g' : Λ → ℂ}
    (hg' : IsUpperSolution A (walkMatrix c Λ) u ⟨E', η⟩ g') (i : Fin 3) :
    displacementError (1 - u) η i
      (twoRes (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g') (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g')ᴴ)
      (walkKernel (walkMatrix c Λ) u (scStieltjes ⟨E', η⟩) (conj (scStieltjes ⟨E', η⟩))) < 1 := by
  obtain ⟨g, hg, -, -, -, hii, -⟩ := hcl j hj
  rw [hz] at hg hii
  have e : g = g' := branch_unique hstab hc0 hc1 hbox hc hdeg hM hA hu0 hu1 (Or.inl hg) (Or.inl hg')
  subst e
  have h := hii hh i
  rwa [QD.Lib.Semicircle.scStieltjes_conj] at h

/-- **The level of a bad sample**: for `K ≥ 1` and `x ≥ 0` there is `k ≤ K` with `min(x, 1) ≤ k/K ≤ x + 1/K`. -/
lemma exists_level {K : ℕ} (hK : 1 ≤ K) {x : ℝ} (hx : 0 ≤ x) :
    ∃ k : ℕ, k ≤ K ∧ min x 1 ≤ (k : ℝ) / K ∧ (k : ℝ) / K ≤ x + 1 / K := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set y := min x 1 with hy
  have hy0 : 0 ≤ y := le_min hx zero_le_one
  have hy1 : y ≤ 1 := min_le_right _ _
  have hyx : y ≤ x := min_le_left _ _
  refine ⟨⌈y * K⌉₊, ?_, ?_, ?_⟩
  · have : y * K ≤ K := by nlinarith
    exact_mod_cast (Nat.ceil_le.2 this)
  · rw [le_div_iff₀ hK0]
    exact Nat.le_ceil _
  · rw [div_le_iff₀ hK0, add_mul, one_div_mul_cancel hK0.ne']
    have := Nat.ceil_lt_add_one (mul_nonneg hy0 hK0.le)
    nlinarith

end QD.M8DampingClaim
