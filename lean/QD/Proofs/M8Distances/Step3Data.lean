module

public import QD.Proofs.M8Distances.Step3
public import QD.Defs.M3.Data
public import QD.Defs.Setting.Inputs
public import QD.Lib.ContinuationInverses
public import QD.Lib.MomentKernel
public import QD.Lib.SiteFacts
public import QD.Lib.BranchRegularity.Limit

/-!
# Lemma 13.8, Step 3: the data bounds (7.2) of Proposition 7.1 from the stop (§13.2)

"Before stopping, (8.3) follows from the initial bounds and `log(n + M) ≤ R`. The block change gives `‖(G_s)_{xy}‖ ≤ R²` and
`R⁻² ≤ Im gₓ ≤ R²`. Since `|msc(z_j)|⁻² - 1 = η_j/Im msc(z_j) ≥ η_j`, we have `‖K_s^+‖ ≤ h²`. Thus the distances imply … and
`‖X_s^+ - K_s^+‖ ≤ μh²`."

At a time-side where clause (i) of the stop holds strictly, with the initial crude bounds of Definition 13.1 for `G₀`:
* `norm_block_le_sq`: `‖G_{xy}‖ ≤ ‖G₀_{xy}‖ + ‖(G - G₀)_{xy}‖ ≤ R + 1 ≤ R²` (`profile ≤ 1`, `profile_le_one`);
* `im_trace_bounds`: `Im gₓ ≥ Im ⟨G₀⟩ₓ - ‖(G - G₀)_{xx}‖ ≥ R⁻¹ - δ ≥ R⁻²` and `Im gₓ ≤ ‖G_{xx}‖ ≤ R²`, for `2δ ≤ R⁻¹`
  (`two_rpow_le_inv`: `2ℓ_in^{-0.01} ≤ R⁻¹` for `R = ℓ_in^ν ≥ 2`, `ν ≤ 1/200`);
* `norm_twoRes_le_four`: the distance from the walk `< μ ≤ 3` gives `(τ + η)‖X⁺ - K⁺‖ < μ`, and `‖K⁺‖ ≤ h²`, so `‖X⁺‖ ≤ 4h²`;
* `dataBounds_of_clauses`: all of `QD.M3.DataBounds` at `ε₂ ≥ μ` (the last clause is `opNorm_sub_le_of_distSame`).

**Constraint for the assembly.** `ε₂ = μ` is admissible in Proposition 7.1 only if `μ ≤ ε₂₀` (the constant of
`QD.Increments.Stmt` at `I, c_*`), so `μ_max ≤ min(1/16, ε₂₀)`. `L = ℓ_in`, `ν₀ = 10⁻¹⁶`, `R = ℓ_in^{ν₀}` (the radius of
Definition 13.1); `log(n + M) ≤ R`, `ℓ_in/2 ≤ h` and `R ≥ 2` are "for large `ℓ_in`" facts of the setting.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `‖K⁺‖ ≤ h²` (§13.2): the walk kernel at the conjugate pair `(z, z̄)`, `z = E + iη`, `|E| ≤ A < 2`, `0 < η ≤ 1`.
-/
lemma norm_walkKernel_conj_le {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {A E η t : ℝ}
    (hA : A < 2) (hE : |E| ≤ A) (hη : 0 < η) (hη1 : η ≤ 1) (ht : 0 ≤ t) (hpos : 0 < 1 - t + η) :
    ‖walkKernel (walkMatrix c Λ) t (scStieltjes ⟨E, η⟩) (scStieltjes (conj ⟨E, η⟩))‖ ≤
      heightLength (1 - t) η ^ 2 := by
  obtain ⟨-, h1, him⟩ := QD.Lib.ContinuationInverses.msc_facts hA hE hη.le hη1 (m := scStieltjes ⟨E, η⟩) (by simp [hη])
  have hm0 : scStieltjes ⟨E, η⟩ ≠ 0 := fun h0 => by
    have : 0 < √((4 - A ^ 2) / 64) := Real.sqrt_pos.2 (by nlinarith [abs_nonneg E])
    rw [h0, Complex.zero_im] at him
    linarith
  rw [QD.Lib.Semicircle.scStieltjes_conj, QD.Lib.HeightLength.heightLength_sq hpos]
  refine QD.Lib.ContinuationInverses.norm_walkKernel_le (QD.Lib.Moment.norm_cplx_walkMatrix_le hc hdeg) ht hpos hη.le
    h1 (by rwa [Complex.norm_conj]) hm0 ((map_ne_zero _).2 hm0)

end QD.M8Distances
