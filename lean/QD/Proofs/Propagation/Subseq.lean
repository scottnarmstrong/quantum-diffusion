module

public import QD.Lib.BranchRegularity.Branch

/-!
# Proposition 11.1: limits of the branches for all parameters at once

Source: (the common stop `σ` and the "extension of the branch"). The set of data at which the
conditions of the common stop hold is closed: along a convergent sequence of times and inputs, with branches of Proposition 5.1
satisfying the bounds of the evolution for every parameter of the finite list `U`, one subsequence makes the branches converge for
all parameters at once, to branches at the limit (`exists_branch_limit` of the library, applied parameter by parameter).
-/

@[expose] public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Propagation

open QD.Lib.BranchRegularity

variable {M : ℕ}

/-- **Branch limits for a list of parameters.** For a convergent sequence of times `q k → t` and inputs `Hn k → H` (Hermitian),
with branches `gn k z` for every `z ∈ U` satisfying the bounds of `exists_branch_limit`, there are one subsequence `φ` and branches
`g z` at the limit to which `gn (φ k) z` and the resolvents converge, for every `z ∈ U`. -/
theorem exists_branch_limit_list {c : Cond} {Λ : Finset (Fin 3 → ℤ)} (hc : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {η δ ε₂ R : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hδ : 0 < δ)
    (hε : 2 * ε₂ < δ) (U : List ℂ) (hU : ∀ z ∈ U, z.im = η ∧ z.re ^ 2 ≤ 4 ∧
      1 / 2 + δ ≤ ‖(mscBoundary z.re * mscBoundary z.re)⁻¹ - 1 / 2‖)
    {q : ℕ → ℝ} {t : ℝ} (hq : Tendsto q atTop (𝓝 t)) (hq01 : ∀ k, 0 ≤ q k ∧ q k ≤ 1) (ht1 : η = 0 → t < 1)
    {Hn : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : Tendsto Hn atTop (𝓝 H))
    (hHerm : H.IsHermitian) {gn : ℕ → ℂ → Λ → ℂ}
    (hbr : ∀ k, ∀ z ∈ U, M4.IsStabilityBranch (Hn k) (walkMatrix c Λ) (q k) z (gn k z))
    (hblock : ∀ k, ∀ z ∈ U, ∀ x,
      matOpNorm (block (shiftedResolvent (Hn k) (walkMatrix c Λ) (q k) z (gn k z)) x x) ≤ R ^ 2)
    (him : ∀ k, ∀ z ∈ U, ∀ x, (R ^ 2)⁻¹ ≤ (gn k z x).im)
    (hX : η = 0 → ∀ k, ∀ z ∈ U, matOpNorm (twoRes (shiftedResolvent (Hn k) (walkMatrix c Λ) (q k) z (gn k z))
        (shiftedResolvent (Hn k) (walkMatrix c Λ) (q k) z (gn k z)) -
        walkKernel (walkMatrix c Λ) (q k) (mscBoundary z.re) (mscBoundary z.re)) ≤
          ε₂ * heightLength (1 - q k) η ^ 2) :
    ∃ g : ℂ → Λ → ℂ, (∀ z ∈ U, M4.IsStabilityBranch H (walkMatrix c Λ) t z (g z) ∧ ∀ x, (R ^ 2)⁻¹ ≤ (g z x).im) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ U, Tendsto (fun k => gn (φ k) z) atTop (𝓝 (g z)) ∧
        Tendsto (fun k => shiftedResolvent (Hn (φ k)) (walkMatrix c Λ) (q (φ k)) z (gn (φ k) z)) atTop
          (𝓝 (shiftedResolvent H (walkMatrix c Λ) t z (g z))) := by
  classical
  induction U generalizing q Hn gn with
  | nil => exact ⟨fun _ => 0, by simp, id, strictMono_id, by simp⟩
  | cons z U ih =>
    have hU' : ∀ w ∈ U, w.im = η ∧ w.re ^ 2 ≤ 4 ∧ 1 / 2 + δ ≤ ‖(mscBoundary w.re * mscBoundary w.re)⁻¹ - 1 / 2‖ :=
      fun w hw => hU w (List.mem_cons_of_mem z hw)
    obtain ⟨g', hg', φ', hφ', hconv'⟩ := ih hU' hq hq01 hH (fun k w hw => hbr k w (List.mem_cons_of_mem z hw))
      (fun k w hw => hblock k w (List.mem_cons_of_mem z hw)) (fun k w hw => him k w (List.mem_cons_of_mem z hw))
      (fun h0 k w hw => hX h0 k w (List.mem_cons_of_mem z hw))
    obtain ⟨hzη, hzE, hzlam⟩ := hU z List.mem_cons_self
    obtain ⟨E, e⟩ := z
    obtain rfl : e = η := hzη
    have hφt : Tendsto φ' atTop atTop := hφ'.tendsto_atTop
    obtain ⟨gz, hgz, himz, ψ, hψ, hgψ, hGψ⟩ := exists_branch_limit (Λ := Λ) (M := M) hc hdeg hM hR hη hzE hδ hzlam hε
      (q := fun k => q (φ' k)) (hq.comp hφt) (fun k => hq01 (φ' k)) ht1 (Hn := fun k => Hn (φ' k)) (hH.comp hφt)
      hHerm (gn := fun k => gn (φ' k) ⟨E, e⟩) (fun k => hbr (φ' k) _ List.mem_cons_self)
      (fun k x => hblock (φ' k) _ List.mem_cons_self x) (fun k x => him (φ' k) _ List.mem_cons_self x)
      (fun h0 k => hX h0 (φ' k) _ List.mem_cons_self)
    have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
    refine ⟨Function.update g' ⟨E, e⟩ gz, fun w hw => ?_, φ' ∘ ψ, hφ'.comp hψ, fun w hw => ?_⟩
    · by_cases hwz : w = ⟨E, e⟩
      · subst hwz
        rw [Function.update_self]
        exact ⟨hgz, himz⟩
      · rw [Function.update_of_ne hwz]
        exact hg' w ((List.mem_cons.1 hw).resolve_left hwz)
    · by_cases hwz : w = ⟨E, e⟩
      · subst hwz
        rw [Function.update_self]
        exact ⟨hgψ, hGψ⟩
      · rw [Function.update_of_ne hwz]
        obtain ⟨h1, h2⟩ := hconv' w ((List.mem_cons.1 hw).resolve_left hwz)
        exact ⟨h1.comp hψt, h2.comp hψt⟩

end QD.Propagation
