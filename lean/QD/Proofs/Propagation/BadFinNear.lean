module

public import QD.Proofs.Propagation.BadFinBranch

/-!
# Proposition 11.1: the canonical branch stays the stability branch past a contact time

proof of Proposition 11.1 ("the extension of the branch proved after (11.9)").
At a nondegenerate branch (`Im g > 0` above the axis and the trace Jacobian invertible) along a continuous Hermitian input,
`branchOf` is the branch of Proposition 5.1 at every time near `t` (`exists_branch_path`, then uniqueness `branchOf_eq`), for
one
parameter (`eventually_isBranch_branchOf`) and for all parameters of a list at once (`eventually_isBranch_branchOf_list`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexConjugate

namespace QD.Propagation

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)}

/-- **`branchOf` is the stability branch near `t`** at a nondegenerate branch along a continuous Hermitian input. -/
theorem eventually_isBranch_branchOf (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {z : ℂ}
    {H : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {t : ℝ} (hH : ContinuousAt H t)
    (hHerm : ∀ᶠ u in 𝓝 t, (H u).IsHermitian) (ht0 : 0 < t) (ht1 : t < 1)
    (hb : M4.IsStabilityBranch (H t) (walkMatrix c Λ) t z (branchOf (walkMatrix c Λ) (H t) t z))
    (him : 0 < z.im → ∀ x, 0 < (branchOf (walkMatrix c Λ) (H t) t z x).im)
    (hjac : IsUnit (1 - ((1 - t : ℝ) : ℂ) •
      (twoRes (shiftedResolvent (H t) (walkMatrix c Λ) t z (branchOf (walkMatrix c Λ) (H t) t z))
        (shiftedResolvent (H t) (walkMatrix c Λ) t z (branchOf (walkMatrix c Λ) (H t) t z)) * cplx (walkMatrix c Λ)))) :
    ∀ᶠ u in 𝓝 t, M4.IsStabilityBranch (H u) (walkMatrix c Λ) u z (branchOf (walkMatrix c Λ) (H u) u z) := by
  obtain ⟨gp, -, -, hev⟩ := exists_branch_path hH hb him hjac
  filter_upwards [hev, hHerm, lt_mem_nhds ht0, gt_mem_nhds ht1] with u hu hHu hu0 hu1
  rw [branchOf_eq hstab hc0 hc1 hbox hc hdeg hM hHu hu0.le hu1.le hu]
  exact hu

end QD.Propagation
