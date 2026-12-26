module

public import UnboundedSpectral.Statements.SpectralSupport
public import UnboundedSpectral.Statements.BorelCalculusExists
public import UnboundedSpectral.Statements.BorelCalculusAlgebra
public import UnboundedSpectral.Statements.BorelCalculusMeasures
import UnboundedSpectral.Proofs.BorelCalculusMeasures
import UnboundedSpectral.Proofs.BorelCalculusMeasures.Resolvent

/-!
# Spectral measures vanish near real points of the resolvent set

Let `R = (A - e)⁻¹`, `ε = (‖R‖ + 1)⁻¹`, `B = (e - ε, e + ε)` and `P = 1_B(A)`. Since `1_B = (s - i)⁻¹ (s - i) 1_B` and
`Φ((s - i)⁻¹)` is the resolvent at `i`, `P ψ` lies in `dom A` and `(A - e) P ψ = g(A) ψ = g(A) P ψ` with `g = (s - e) 1_B`,
`|g| ≤ ε`. Hence `‖P ψ‖ = ‖R (A - e) P ψ‖ ≤ ‖R‖ ε ‖P ψ‖`, so `P ψ = 0` and `μ_ψ(B) = ‖P ψ‖² = 0`.
-/

@[expose] public section

open MeasureTheory

namespace UnboundedSpectral.SpectralSupport

open UnboundedSpectral.BorelCalculusMeasures (measurable_indicator bounded_indicator measurable_inv_sub bounded_inv_sub
  sub_ne_zero_of_im_ne_zero I_im_ne_zero)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E}

/-- The range of `1_B(A)`, for `B` within `ε` of `e`, lies in `dom A`, and `‖(A - e) 1_B(A) ψ‖ ≤ ε ‖1_B(A) ψ‖`. -/
lemma exists_mem_domain_norm_sub_le (hAlg : BorelCalculusAlgebra.Stmt) (hM : BorelCalculusMeasures.Stmt)
    (hΦ : IsBorelCalculus A Φ) {B : Set ℝ} (hB : MeasurableSet B) {e ε : ℝ} (hε : 0 ≤ ε) (hBe : ∀ s ∈ B, |s - e| ≤ ε)
    (ψ : E) : ∃ x : A.domain, (x : E) = Φ (B.indicator 1) ψ ∧ ‖A x - (e : ℂ) • (x : E)‖ ≤ ε * ‖(x : E)‖ := by
  set χ : ℝ → ℂ := B.indicator 1 with hχ
  set g : ℝ → ℂ := fun s => ((s : ℂ) - e) * χ s with hg
  set h : ℝ → ℂ := fun s => ((s : ℂ) - Complex.I) * χ s with hh
  set r : ℝ → ℂ := fun s => ((s : ℂ) - Complex.I)⁻¹ with hr
  have hmχ : Measurable χ := measurable_indicator hB
  have hbχ : ∃ C : ℝ, ∀ s, ‖χ s‖ ≤ C := bounded_indicator B
  have hmg : Measurable g := (Complex.measurable_ofReal.sub_const _).mul hmχ
  have hmh : Measurable h := (Complex.measurable_ofReal.sub_const _).mul hmχ
  have hmr : Measurable r := measurable_inv_sub _
  have hbr : ∃ C : ℝ, ∀ s, ‖r s‖ ≤ C := bounded_inv_sub I_im_ne_zero
  have hgε : ∀ s, ‖g s‖ ≤ ε := fun s => by
    by_cases hs : s ∈ B
    · simp only [hg, hχ, Set.indicator_of_mem hs, Pi.one_apply, mul_one]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hBe s hs
    · simpa [hg, hχ, Set.indicator_of_notMem hs] using hε
  have hsplit : h = g + ((e : ℂ) - Complex.I) • χ := by
    funext s
    simp only [hh, hg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hbsm : ∃ C : ℝ, ∀ s, ‖(((e : ℂ) - Complex.I) • χ) s‖ ≤ C := by
    obtain ⟨C, hC⟩ := hbχ
    refine ⟨‖(e : ℂ) - Complex.I‖ * C, fun s => ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC s) (norm_nonneg _)
  have hbh : ∃ C : ℝ, ∀ s, ‖h s‖ ≤ C := by
    obtain ⟨C, hC⟩ := hbsm
    refine ⟨ε + C, fun s => ?_⟩
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (hgε s) (hC s))
  have hA := (hAlg E A Φ hΦ).2
  have hrh : χ = r * h := by
    funext s
    rw [Pi.mul_apply, hr, hh]
    exact (inv_mul_cancel_left₀ (sub_ne_zero_of_im_ne_zero I_im_ne_zero s) _).symm
  have hgχ : g = g * χ := by
    funext s
    by_cases hs : s ∈ B <;> simp [hg, hχ, hs]
  have hP : Φ χ ψ = Φ r (Φ h ψ) := by
    rw [hrh, (hA r h hmr hbr hmh hbh).2.2.1]
    rfl
  obtain ⟨hmem, heq⟩ := ((hM E A Φ hΦ).1 Complex.I I_im_ne_zero).1 (Φ h ψ)
  refine ⟨⟨Φ r (Φ h ψ), hmem⟩, hP.symm, ?_⟩
  have hAe : A ⟨Φ r (Φ h ψ), hmem⟩ - (e : ℂ) • Φ r (Φ h ψ) = Φ g (Φ χ ψ) := by
    have h1 : Φ h ψ = Φ g ψ + ((e : ℂ) - Complex.I) • Φ χ ψ := by
      rw [hsplit, (hA g _ hmg ⟨ε, hgε⟩ (hmχ.const_smul _) hbsm).1, (hA χ χ hmχ hbχ hmχ hbχ).2.1]
      rfl
    have h2 : Φ g ψ = Φ g (Φ χ ψ) := by
      conv_lhs => rw [hgχ, (hA g χ hmg ⟨ε, hgε⟩ hmχ hbχ).2.2.1]
      rfl
    rw [sub_eq_iff_eq_add.mp heq, ← h2, ← hP, h1, sub_smul]
    abel
  change ‖A ⟨Φ r (Φ h ψ), hmem⟩ - (e : ℂ) • Φ r (Φ h ψ)‖ ≤ ε * ‖Φ r (Φ h ψ)‖
  rw [hAe, ← hP]
  exact (Φ g).le_of_opNorm_le ((hA g g hmg ⟨ε, hgε⟩ hmg ⟨ε, hgε⟩).2.2.2.2 ε hgε) _

/-- The support of every spectral measure lies in the spectrum. -/
theorem proof : UnboundedSpectral.BorelCalculusExists.Stmt → UnboundedSpectral.BorelCalculusAlgebra.Stmt →
    UnboundedSpectral.BorelCalculusMeasures.Stmt → UnboundedSpectral.SpectralSupport.Stmt := by
  intro hEx hAlg hM E _ _ _ A hA e he
  obtain ⟨R, hR⟩ := he
  obtain ⟨Φ, hΦ⟩ := hEx E A hA
  have hpos : 0 < ‖R‖ + 1 := by positivity
  refine ⟨(‖R‖ + 1)⁻¹, inv_pos.mpr hpos, fun ψ μ hμ => ?_⟩
  set ε := (‖R‖ + 1)⁻¹ with hε
  have hB : MeasurableSet (Set.Ioo (e - ε) (e + ε)) := measurableSet_Ioo
  obtain ⟨x, hx, hle⟩ := exists_mem_domain_norm_sub_le hAlg hM hΦ hB (e := e) (ε := ε) (inv_pos.mpr hpos).le
    (fun s hs => abs_sub_le_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩) ψ
  have hlt : ‖R‖ * ε < 1 := by
    rw [hε, ← div_eq_mul_inv, div_lt_one hpos]
    exact lt_add_one _
  have hself : ‖(x : E)‖ ≤ ‖R‖ * ε * ‖(x : E)‖ := by
    calc ‖(x : E)‖ = ‖R (A x - (e : ℂ) • (x : E))‖ := by rw [hR.2 x]
      _ ≤ ‖R‖ * (ε * ‖(x : E)‖) := R.le_opNorm_of_le hle
      _ = ‖R‖ * ε * ‖(x : E)‖ := (mul_assoc _ _ _).symm
  have h0 : ‖(x : E)‖ = 0 := by
    by_contra hne
    exact (mul_lt_of_lt_one_left ((norm_nonneg _).lt_of_ne' hne) hlt).not_ge hself
  rw [((hM E A Φ hΦ).2.2.1 ψ μ).mpr hμ _ hB, ← hx, h0]
  simp

end UnboundedSpectral.SpectralSupport
