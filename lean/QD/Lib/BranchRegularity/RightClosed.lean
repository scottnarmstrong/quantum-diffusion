module

public import QD.Lib.BranchRegularity.ClosedTests
public import QD.Statements.M1.Stability

/-!
# Persistence: the branch and the walk kernels at a limit of good times

Proposition 8.11, Definition 8.10. Along times `q_k → t` at which the bounds hold, the trace
field at `t` (the branch wherever it exists) is the limit of a subsequence of the trace fields (`QD.Lib.BranchRegularity.exists_branch_limit`
and the uniqueness clauses of Proposition 5.1), and the walk kernels `K⁺⁺_s`, `K⁺_s` are continuous at `t`. With
`QD.Lib.BranchRegularity.ClosedBounds` and `QD.Lib.BranchRegularity.ClosedTests` this gives the bounds at `t`.
(Moved from the proof of Proposition 8.11.)
-/

public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **Uniqueness of the branch** (Proposition 5.1). -/
lemma branch_unique (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ}
    {g₁ g₂ : Λ → ℂ} (h₁ : M4.IsStabilityBranch H (walkMatrix c Λ) t z g₁)
    (h₂ : M4.IsStabilityBranch H (walkMatrix c Λ) t z g₂) : g₁ = g₂ := by
  obtain ⟨hup, -, hreal⟩ := hstab cstar hc0 hc1 Λ hbox c hc hdeg M hM H hH t ht0 ht1
  rcases h₁ with h₁ | ⟨hz, h₁⟩
  · rcases h₂ with h₂ | ⟨hz, -⟩
    · exact (hup z h₁.1).unique h₁ h₂
    · exact absurd hz h₁.1.ne'
  · rcases h₂ with h₂ | ⟨-, h₂⟩
    · exact absurd hz h₂.1.ne'
    · exact ((hreal (by linarith [h₁.1]) z.re g₁ h₁).1 g₂ h₂).symm

/-- `‖w⁻¹ - 1/2‖ > 1/2` when `0 < ‖w‖ < 1`. -/
lemma half_lt_norm_inv_sub {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < 1) : 1 / 2 < ‖w⁻¹ - 1 / 2‖ := by
  have h1 : 1 < ‖w⁻¹‖ := by
    rw [norm_inv]
    exact one_lt_inv₀ (norm_pos_iff.2 hw0) |>.2 hw
  have := norm_sub_norm_le w⁻¹ (1 / 2)
  rw [norm_div, norm_one, Complex.norm_ofNat] at this
  linarith

/-- `1 - sS` is invertible for `0 ≤ s < 1`, `S = (1 + B)/2`, `‖B‖ ≤ 1`. -/
lemma isUnit_one_sub_walk {S B : Matrix Λ Λ ℂ} (hSB : S = (2⁻¹ : ℂ) • (1 + B)) (hB : ‖B‖ ≤ 1) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) : IsUnit ((1 : ℂ) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • S) := by
  have e : (1 : ℂ) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • S = (((1 - s / 2 : ℝ)) : ℂ) • (1 : Matrix Λ Λ ℂ) -
      (((s / 2 : ℝ)) : ℂ) • B := by
    rw [hSB]; push_cast; module
  have hA : ‖(((s / 2 : ℝ)) : ℂ) • B‖ ≤ s / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    nlinarith
  have ha : s / 2 < ‖(((1 - s / 2 : ℝ)) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  rw [e]
  exact (QD.Lib.Walk.isUnit_and_norm_inv_le hA ha).1

/-- The semicircle value at an upper parameter lies in the punctured unit disc. -/
lemma scStieltjes_mem {z : ℂ} (hz : 0 < z.im) : scStieltjes z ≠ 0 ∧ ‖scStieltjes z‖ < 1 := by
  obtain ⟨m, hroot, hm1⟩ := QD.Lib.Semicircle.exists_small_root hz
  rw [QD.Lib.Semicircle.scStieltjes_eq_small_root hz hroot hm1]
  refine ⟨?_, hm1⟩
  rintro rfl
  simp at hroot

/-- **The walk kernels are continuous** at the times of the setting: `K⁺⁺_s = K_s(z, z)` and `K⁺_s = K_s(z, z̄)` with
`m = msc(z)` for `η > 0`, `m = msc(E + i0)` for `η = 0` and `s < 1`. -/
theorem continuousAt_walkKernels {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {E η t : ℝ}
    (hη : 0 ≤ η) (hE : E ^ 2 ≤ 4) (hlam : 1 / 2 < ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (ht : η = 0 → t < 1) :
    let m : ℂ := if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E
    ContinuousAt (fun u => walkKernel (walkMatrix c Λ) u m m) t ∧
      ContinuousAt (fun u => walkKernel (walkMatrix c Λ) u m (conj m)) t := by
  intro m
  obtain ⟨B, hSB, hB, -, -⟩ := walk_facts (Λ := Λ) hc hdeg
  unfold walkKernel walkLambda
  rcases hη.eq_or_lt with h0 | hpos
  · have hm : m = mscBoundary E := ite_eq_right (by rw [← h0]; exact lt_irrefl 0)
    have ht' := ht h0.symm
    rw [hm]
    refine ⟨continuousAt_walkKernel (isUnit_lam_sub hSB hB ht0 ht1 hlam), continuousAt_walkKernel ?_⟩
    have e : (mscBoundary E * conj (mscBoundary E))⁻¹ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mscBoundary hE]
      simp
    rw [e]
    exact isUnit_one_sub_walk hSB hB ht0 ht'
  · have hm : m = scStieltjes ⟨E, η⟩ := ite_eq_left hpos
    obtain ⟨hm0, hm1⟩ := scStieltjes_mem (z := ⟨E, η⟩) hpos
    rw [hm]
    refine ⟨continuousAt_walkKernel (isUnit_lam_sub hSB hB ht0 ht1 ?_),
      continuousAt_walkKernel (isUnit_lam_sub hSB hB ht0 ht1 ?_)⟩
    · refine half_lt_norm_inv_sub (mul_ne_zero hm0 hm0) ?_
      rw [norm_mul]
      nlinarith [norm_nonneg (scStieltjes ⟨E, η⟩)]
    · refine half_lt_norm_inv_sub (mul_ne_zero hm0 ((map_ne_zero _).2 hm0)) ?_
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg (scStieltjes ⟨E, η⟩)]

/-- **The trace field at a limit of good times**: along `q_k → t` with inputs `H_k → H`, trace fields on the branch with the
bounds of (8.3) and of the evolution, the branch exists at `(H, t)`; the trace field `g` there (the branch wherever it exists)
is the limit of a subsequence of the trace fields, and the resolvents converge. -/
theorem branch_limit_eq (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {E η δ ε₂ R : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hE : E ^ 2 ≤ 4) (hδ : 0 < δ)
    (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖) (hε : 2 * ε₂ < δ) {m : ℂ}
    (hm : η = 0 → m = mscBoundary E) {q : ℕ → ℝ} {t : ℝ} (hq : Tendsto q atTop (𝓝 t))
    (hq01 : ∀ k, 0 ≤ q k ∧ q k ≤ 1) (ht1 : η = 0 → t < 1) {Hn : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : Tendsto Hn atTop (𝓝 H)) (hHerm : H.IsHermitian) {gn : ℕ → Λ → ℂ}
    {g : Λ → ℂ} (hg : (∃ g', M4.IsStabilityBranch H (walkMatrix c Λ) t ⟨E, η⟩ g') →
      M4.IsStabilityBranch H (walkMatrix c Λ) t ⟨E, η⟩ g)
    (hbr : ∀ k, M4.IsStabilityBranch (Hn k) (walkMatrix c Λ) (q k) ⟨E, η⟩ (gn k))
    {n : ℕ} (hE' : ∀ k, M4.EvolutionCore (walkMatrix c Λ) (q k) η m n R ε₂
      (shiftedResolvent (Hn k) (walkMatrix c Λ) (q k) ⟨E, η⟩ (gn k)) (gn k)) :
    M4.IsStabilityBranch H (walkMatrix c Λ) t ⟨E, η⟩ g ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => gn (φ k)) atTop (𝓝 g) ∧
        Tendsto (fun k => shiftedResolvent (Hn (φ k)) (walkMatrix c Λ) (q (φ k)) ⟨E, η⟩ (gn (φ k))) atTop
          (𝓝 (shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ g)) := by
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  obtain ⟨g', hbr', -, φ, hφ, hg', hG'⟩ := exists_branch_limit hc' hdeg hM hR hη hE hδ hlam hε hq hq01 ht1 hH hHerm hbr
    (fun k x => (hE' k).1 x x) (fun k x => ((hE' k).2.1 x).1) (fun h0 k => by
      have := (hE' k).2.2.2.1
      rwa [hm h0] at this)
  have ht : 0 ≤ t ∧ t ≤ 1 := ⟨ge_of_tendsto' hq fun k => (hq01 k).1, le_of_tendsto' hq fun k => (hq01 k).2⟩
  have hgb := hg ⟨g', hbr'⟩
  have e : g = g' := branch_unique hstab hc0 hc1 hbox hc hdeg hM hHerm ht.1 ht.2 hgb hbr'
  subst e
  exact ⟨hgb, φ, hφ, hg', hG'⟩

end QD.Lib.BranchRegularity
