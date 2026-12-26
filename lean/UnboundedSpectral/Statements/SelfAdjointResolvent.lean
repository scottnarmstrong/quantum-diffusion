module

public import UnboundedSpectral.Defs.Operator
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The resolvent of a self-adjoint operator: existence off the real axis, uniqueness, norm, adjoint, resolvent identity, Ward
-/

@[expose] public section

open scoped InnerProductSpace

namespace UnboundedSpectral.SelfAdjointResolvent

/-- **The resolvent of a self-adjoint operator** (Reed–Simon I, Section VIII.1 and Theorem VIII.3, with `±i` replaced by
any non-real `z`; the first resolvent formula, Reed–Simon I, Chapter VI; the Ward identity is `Im⟪ψ, R(z)ψ⟫ =
Im z ‖R(z)ψ‖²`).

Clause map (textbook clause; Lean form; difference and reason):
* "a bounded two-sided inverse of `A - z` is unique" (any `A`): `IsResolvent A z R → IsResolvent A z R' → R = R'`. Stated
  for every `A`, not only self-adjoint ones (it is the uniqueness of an inverse).
* "the spectrum of a self-adjoint operator is real": `IsSelfAdjoint A → ∀ z, z.im ≠ 0 → z ∈ resolventSet A`.
* "the resolvent family exists": `∃ G, IsResolventFamily A G` (by choice from the previous clause; stated so that statements
  quantifying `∀ G, IsResolventFamily A G → …` are visibly non-vacuous).
* "`‖(A - z)⁻¹‖ ≤ |Im z|⁻¹`": `‖G z‖ ≤ |z.im|⁻¹`.
* "`(A - z)⁻¹* = (A - z̄)⁻¹`": `ContinuousLinearMap.adjoint (G z) = G (starRingEnd ℂ z)`.
* first resolvent identity "`R(z) - R(w) = (z - w) R(z) R(w)`": `G z - G w = (z - w) • (G z * G w)` (product = composition)
  for non-real `z, w`.
* Ward identity "`Im⟪ψ, R(z)ψ⟫ = Im z ‖R(z)ψ‖²`": `(⟪ψ, G z ψ⟫_ℂ).im = z.im * ‖G z ψ‖ ^ 2` (inner product conjugate-linear in
  the first slot, Mathlib's convention). In particular `Im⟪ψ, G(E + iη)ψ⟫ ≥ 0` for `η > 0`, the positivity used for
  `Im G(E + i0) ⪰ 0`.

Uses: §3.3 ("`G(z) = (H - z)⁻¹` is its resolvent on the whole lattice"); Proposition 15.1, proof of Proposition 15.1 (the bound
`‖G^∞(z)‖ ≤ η⁻¹` and "the same estimate holds for the two adjoints") (the cut identity, from the two defining
equations of `IsResolvent`), proof of Lemma 15.5 (Lipschitz bound by the resolvent identity), proof of Proposition 15.2 (block
minus adjoint of the reversed
block), Lemma 15.6, proof of Lemma 15.6 (positivity of `Im G(E + i0)`), proof of Proposition 15.3 (Ward identity and
`⟪(H - z̄)ψ, G(z)ψ⟫ = ‖ψ‖²`); proof of Proposition 21.4
(resolvent identity); `SpectralMeasureUnique` (existence of `(A - z)⁻¹ψ`). -/
def Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →ₗ.[ℂ] E),
    (∀ (z : ℂ) (R R' : E →L[ℂ] E), IsResolvent A z R → IsResolvent A z R' → R = R') ∧
    (IsSelfAdjoint A →
      (∀ z : ℂ, z.im ≠ 0 → z ∈ resolventSet A) ∧
      (∃ G : ℂ → E →L[ℂ] E, IsResolventFamily A G) ∧
      ∀ G : ℂ → E →L[ℂ] E, IsResolventFamily A G → ∀ z : ℂ, z.im ≠ 0 →
        ‖G z‖ ≤ |z.im|⁻¹ ∧
        ContinuousLinearMap.adjoint (G z) = G (starRingEnd ℂ z) ∧
        (∀ w : ℂ, w.im ≠ 0 → G z - G w = (z - w) • (G z * G w)) ∧
        ∀ ψ : E, (⟪ψ, G z ψ⟫_ℂ).im = z.im * ‖G z ψ‖ ^ 2)

end UnboundedSpectral.SelfAdjointResolvent
