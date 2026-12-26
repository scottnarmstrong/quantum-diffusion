module

public import QD.Defs.M1.Semicircle

/-!
# Text claim `MscEquationClaim` (the self-consistent equation of `m_sc` and its boundary values): the exact statement

Source: §2.1, with
§1.2.
-/

@[expose] public section

open Filter Topology

namespace QD.MscEquationClaim

/-- **Text claim `MscEquationClaim`**, §2.1: "Since the rows of `S` sum to one, this equation is
solved by the constant `m_sc(z)`, the Stieltjes transform of the semicircle law: `m_sc + 1/m_sc = -z` and `Im m_sc > 0` for
`Im z > 0`. In the bulk, `|m_sc(E+i0)| = 1` and `v_*(E) := Im m_sc(E+i0) = √(4-E²)/2`"; and §1.2: "`m_sc`
the Stieltjes transform of the semicircle law, for which `m_sc(E+i0) = -E/2 + (i/2)√(4-E²)`".

Clause map (paper clause; Lean form; difference and reason):
* "`m_sc + 1/m_sc = -z` and `Im m_sc > 0` for `Im z > 0`": for `0 < z.im`, `scStieltjes z + (scStieltjes z)⁻¹ = -z` and
  `0 < (scStieltjes z).im` (`QD.scStieltjes` is the integral against `QD.semicircleLaw`). The first identity includes
  `scStieltjes z ≠ 0` implicitly (with `0⁻¹ = 0` it would read `0 = -z`, false for `Im z > 0`), so no junk reading.
* "`m_sc(E+i0) = -E/2 + (i/2)√(4-E²)`", "in the bulk": for `-2 < E < 2`, `scStieltjes (E + iη) → mscBoundary E` as
  `η ↓ 0` (`QD.mscBoundary` is literal formula; that it is the boundary value is this clause).
* "`|m_sc(E+i0)| = 1`": `‖mscBoundary E‖ = 1`.
* "`v_*(E) := Im m_sc(E+i0) = √(4-E²)/2`": `vStarReal E = √(4-E²)/2` (`QD.vStarReal E` is `Im (mscBoundary E)`), and
  `0 < vStarReal E` (in the bulk; the positivity every reader of `v_*(E)⁻¹` needs).

Uses: Lemma 5.5 (§5.2, `|m_sc(z)|⁻² = 1 + η/Im m_sc(z)`, from the equation), Lemma 6.5 (§6.4),
Proposition 5.9, Theorem 1 (§4.1, `2v_*(E) = √(4-E²)`); and every statement that reads `mscBoundary` as
`m_sc(E+i0)`.

Not vacuous: `z = i`, `E = 0`. -/
def Stmt : Prop :=
  (∀ z : ℂ, 0 < z.im → scStieltjes z + (scStieltjes z)⁻¹ = -z ∧ 0 < (scStieltjes z).im) ∧
  ∀ E : ℝ, -2 < E → E < 2 →
    Tendsto (fun η : ℝ => scStieltjes ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (mscBoundary E)) ∧
    ‖mscBoundary E‖ = 1 ∧ vStarReal E = Real.sqrt (4 - E ^ 2) / 2 ∧ 0 < vStarReal E

end QD.MscEquationClaim
