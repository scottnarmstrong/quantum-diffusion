module

public import QD.Proofs.PHomresp.Tail
public import QD.Proofs.PHomresp.Slide

/-!
# Proposition 16.3: the residual of the trial pair split into its seven parts (proof of Proposition 16.3)

"Combining Steps 3 and 4 leaves the pairing of `u'` with the sampled continuum residual of (16.35)."

For a test pair `vw' = (v', w')`, `u' = v' + Jw'`, and the trial pair `vwᵃ` with `uᵃ = vᵃ + Jwᵃ`, the residual
`aform(vw', vwᵃ) - ⟨u', Tᵗf_r⟩_{(r)}` is exactly (`residual_split`)
* the form part `r⁻¹B(p', pᵃ) - r^{-3}∑conj(v')(LΨ)_r` (bounded in `FormNum`);
* `r^{-3}∑conj(u') ((L + ζρ)Ψ - ρf)_r` (the cutoff residual, `Tail`);
* `-r^{-3}∑conj(Jw')(LΨ)_r` (the scalar part of the test);
* `ζ r^{-3}∑conj(u')ϖ(uᵃ - Ψ_r)` (16.38);
* `-r^{-3}∑conj(u')(Tᵗf_r - ϖf_r)` (the source, `Slide`);
* `r^{-3}∑conj(u')(ϖ - ρ)(ζΨ_r - f_r)` (the mass part, `MassNum`).
-/

@[expose] public section

open scoped ComplexConjugate Matrix

namespace QD.PHomresp

variable {Λ : Finset Site}

/-- **The split of the residual** (exact). -/
theorem residual_split (b : EdgeScalarField Site → EdgeScalarField Site → ℝ) {r : ℝ} (hr : r ≠ 0) (J : ℝ) (ζ : ℂ)
    (ϖ : Λ → ℂ) (vw' vwa : (Λ → ℂ) × (Λ → ℂ)) (src Lx cr Ψr fr : Λ → ℂ) (ρ : ℝ)
    (hcr : ∀ x, cr x = Lx x + ζ * (ρ : ℂ) * Ψr x - (ρ : ℂ) * fr x) :
    aform b r J ζ ϖ vw' vwa - scaledInner r (vw'.1 + (J : ℂ) • vw'.2) src =
      ((r⁻¹ : ℂ) * sesq b (pOf Λ vw'.1 vw'.2) (pOf Λ vwa.1 vwa.2) -
          ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x, conj (vw'.1 x) * Lx x) +
        ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x, conj ((vw'.1 + (J : ℂ) • vw'.2) x) * cr x -
        ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x, conj (((J : ℂ) • vw'.2) x) * Lx x +
        ζ * (((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x, conj ((vw'.1 + (J : ℂ) • vw'.2) x) *
          (ϖ x * ((vwa.1 + (J : ℂ) • vwa.2) x - Ψr x))) -
        ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x, conj ((vw'.1 + (J : ℂ) • vw'.2) x) * (src x - ϖ x * fr x) +
        ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x, conj ((vw'.1 + (J : ℂ) • vw'.2) x) * ((ϖ x - ρ) * (ζ * Ψr x - fr x)) := by
  have hc : ((r ^ 2 * r ^ (-3 : ℤ) : ℝ) : ℂ) = (r⁻¹ : ℂ) := by
    have : r ^ 2 * r ^ (-3 : ℤ) = r⁻¹ := by
      rw [zpow_neg, show (3 : ℤ) = ((2 + 1 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_succ]
      field_simp
    rw [this, Complex.ofReal_inv]
  unfold aform scaledInner
  rw [hc]
  set u := vw'.1 + (J : ℂ) • vw'.2 with hu
  set ua := vwa.1 + (J : ℂ) • vwa.2 with hua
  have key : ∀ x, -(conj (vw'.1 x) * Lx x) + conj (u x) * cr x - conj (((J : ℂ) • vw'.2) x) * Lx x +
      ζ * (conj (u x) * (ϖ x * (ua x - Ψr x))) - conj (u x) * (src x - ϖ x * fr x) +
      conj (u x) * ((ϖ x - ρ) * (ζ * Ψr x - fr x)) = ζ * (conj (u x) * (ϖ x * ua x)) - conj (u x) * src x := by
    intro x
    have hux : conj (u x) = conj (vw'.1 x) + conj (((J : ℂ) • vw'.2) x) := by
      rw [hu, Pi.add_apply, map_add]
    rw [hcr x, hux]
    ring
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset Λ)) rfl fun x _ => key x
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
  simp only [starRingEnd_apply] at hsum ⊢
  linear_combination (-((r ^ (-3 : ℤ) : ℝ) : ℂ)) * hsum

end QD.PHomresp
