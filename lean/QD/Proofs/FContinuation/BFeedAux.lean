module

public import QD.Proofs.FContinuation.BFeedPt
public import QD.Proofs.FContinuation.BStep2Form
public import QD.Proofs.FContinuation.BStep2LiveBlk
public import QD.Proofs.FContinuation.BStep1
public import QD.Lib.HeightLength

/-!
# Proposition 11.5, part (b): auxiliary facts for the estimates at one mesh point

proof of Proposition 11.5. The state of Steps 1–2 at one time on the event (`state_facts`: the clamped resolvents of
`step1_groups` and the selected resolvents of `step2_mesh` are those of the statement); the floor `h_a` of `ℰ_{τ',a}` and
`K_g = 2K` (`floor_kg`, from `isEnergyFloor_energyForm` and `relNorm_energyForm_le`); the change of the continued data from that
of `(h_a²)⁻¹𝒴` (`norm_le_of_smul`); `meshEst` at `s₁ = s₂` (`meshEst_self`); nonnegativity of the bounds.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ENNReal NNReal ComplexConjugate

namespace QD.FContinuation

open QD.Lib QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The state at one time on the event.** Where the input of the stop is the input `H` of the statement and the selected
trace fields are the solutions `g₁`, `g₂`, the states of `step1_groups` (`l = true`, and the data for `l = false`) and of
`step2_mesh` are `(v, 𝒴)` of the statement. -/
lemma state_facts {Ω : Type} {c : Cond} {sa sb t : ℝ≥0} {s' : ℝ} {ζ₁ ζ₂ : ℂ}
    {Ht : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ω : Ω} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₁ g₂ : Λ → ℂ}
    (hH : (Ht t ω).IsHermitian) (h1 : sa ≤ t) (h2 : t ≤ sb) (hHt : Ht t ω = H) (e₁ : selF c t ζ₁ H = g₁)
    (e₂ : selF c t ζ₂ H = g₂) (hs₁ : SolvesShifted H (walkMatrix c Λ) t ζ₁ g₁)
    (hs₂ : SolvesShifted H (walkMatrix c Λ) t ζ₂ g₂) :
    M7.contPoint (walkMatrix c Λ) t s' (shiftedResolvent (Ht t ω) (walkMatrix c Λ) t ζ₁ (clampSel c sa sb ζ₁ Ht t ω))
        (sideRes (Ht t ω) (walkMatrix c Λ) t true ζ₂ (clampSel c sa sb ζ₂ Ht t ω)) =
      (traceGap g₁ (fun x => conj (g₂ x)), Matrix.of.symm (continuation (walkMatrix c Λ) (s' - t)
        (twoRes (shiftedResolvent H (walkMatrix c Λ) t ζ₁ g₁) (shiftedResolvent H (walkMatrix c Λ) t ζ₂ g₂)ᴴ))) ∧
    (M7.contPoint (walkMatrix c Λ) t s' (shiftedResolvent (Ht t ω) (walkMatrix c Λ) t ζ₁ (clampSel c sa sb ζ₁ Ht t ω))
        (sideRes (Ht t ω) (walkMatrix c Λ) t false ζ₂ (clampSel c sa sb ζ₂ Ht t ω))).2 =
      Matrix.of.symm (continuation (walkMatrix c Λ) (s' - t)
        (twoRes (shiftedResolvent H (walkMatrix c Λ) t ζ₁ g₁) (shiftedResolvent H (walkMatrix c Λ) t ζ₂ g₂))) ∧
    M7.contPoint (walkMatrix c Λ) t s' (selR c t ζ₁ (Ht t ω)) (selR c t ζ₂ (Ht t ω))ᴴ =
      (traceGap g₁ (fun x => conj (g₂ x)), Matrix.of.symm (continuation (walkMatrix c Λ) (s' - t)
        (twoRes (shiftedResolvent H (walkMatrix c Λ) t ζ₁ g₁) (shiftedResolvent H (walkMatrix c Λ) t ζ₂ g₂)ᴴ))) := by
  have hc1 := (sideRes_clampSel (c := c) (z := ζ₁) hH h1 h2 true).1
  have hc2 := (sideRes_clampSel (c := c) (z := ζ₂) hH h1 h2 true).2
  have hc3 := (sideRes_clampSel (c := c) (z := ζ₂) hH h1 h2 false).2
  have hP := contPoint_sel_eq (s' := s') e₁ e₂ hs₁ hs₂
  refine ⟨?_, ?_, ?_⟩
  · rw [hc1, hc2, hHt]
    exact hP
  · rw [hc1, hc3, hHt]
    exact contPoint_sel_snd e₁ e₂
  · rw [hHt]
    exact hP

/-- **The floor and `K_g`** of `ℰ_{τ,a}` for the walk: the floor `h` for `h²τ ≤ 1`, and `‖Z‖_{τ,a} ≤ 2K‖Z‖` on zero sums. -/
lemma floor_kg {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {τ a K h : ℝ} (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (ha : 0 ≤ a) (hb : 0 < a + τ) (hr : h ^ 2 * τ ≤ 1) (hK : 1 ≤ K) (haK : 0 < a → 1 ≤ K * a)
    (hgap : ∀ f : Λ → ℂ, ∑ x, f x = 0 →
      ∑ x, ‖f x‖ ^ 2 ≤ K * (star f ⬝ᵥ ((1 - cplx (walkMatrix c Λ)) *ᵥ f)).re) :
    IsEnergyFloor (walkMatrix c Λ) (energyForm (walkMatrix c Λ) τ a) h (1 / 2) ∧
      ∀ Z : Matrix Λ Λ ℂ, HasZeroSums Z → relNorm (energyForm (walkMatrix c Λ) τ a) Z ≤ ENNReal.ofReal (2 * K * ‖Z‖) := by
  obtain ⟨-, -, -, -, -, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hc hdeg
  have hS : (walkMatrix c Λ).IsSymm := Matrix.IsSymm.ext fun x y => QD.Lib.Walk.walkMatrix_symm y x
  exact ⟨isEnergyFloor_energyForm hS hL hτ ha hb hr,
    fun Z hZ => relNorm_energyForm_le hc hdeg hτ hτ1 ha hb hK haK hgap hZ⟩

/-- The change of `𝒴` from that of `(h²)⁻¹𝒴`. -/
lemma norm_le_of_smul {h b : ℝ} (hh : 0 < h) {X : Matrix Λ Λ ℂ}
    (hX : matOpNorm ((((h ^ 2)⁻¹ : ℝ) : ℂ) • X) ≤ b) : ‖X‖ ≤ h ^ 2 * b := by
  have h2 : 0 < h ^ 2 := by positivity
  change ‖((((h ^ 2)⁻¹ : ℝ) : ℂ) • X)‖ ≤ b at hX
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 h2.le)] at hX
  calc ‖X‖ = h ^ 2 * ((h ^ 2)⁻¹ * ‖X‖) := by field_simp
    _ ≤ h ^ 2 * b := mul_le_mul_of_nonneg_left hX h2.le

/-- `meshEst` at `s₁ = s₂`: every difference vanishes. -/
lemma meshEst_self {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {η : ℝ} {z₁ z₂ : ℂ}
    {G : ℂ → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℂ → ℝ≥0 → Λ → ℂ} {s s' : ℝ≥0} {e : ℝ} (he : 0 ≤ e) :
    meshEst S 𝒬 η z₁ z₂ G g s s s' e := by
  have h0 : matOpNorm (0 : Matrix Λ Λ ℂ) = 0 := by simp [matOpNorm]
  unfold meshEst distSame distOppCirc circDiff M7.realDataDiff
  simp only [sub_self, h0, mul_zero, Matrix.diagonal_zero, Matrix.zero_mul, ENNReal.ofReal_zero, zero_add,
    Transforms.relNorm_zero, he, zero_le, implies_true, and_self]

lemma feedErr_nonneg {τ η a w D d St₁ St₂ KF : ℝ} (hτ : 0 ≤ τ) (hη : 0 ≤ η) (ha : 0 ≤ a) (hw : 0 ≤ w) (hD : 0 ≤ D)
    (hd : 0 ≤ d) (hSt₁ : 0 ≤ St₁) (hSt₂ : 0 ≤ St₂) (hKF : 0 ≤ KF) : 0 ≤ feedErr τ η a w D d St₁ St₂ KF := by
  unfold feedErr
  positivity

lemma step2Bound_nonneg {C r Kg N β δ₁ δ₂ : ℝ} (L R₁ R₂ : ℕ) (hC : 0 ≤ C) (hKg : 0 ≤ Kg) (hN : 0 ≤ N)
    (hβ : 0 ≤ β) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) : 0 ≤ step2Bound C r L R₁ R₂ Kg N β δ₁ δ₂ := by
  unfold step2Bound
  positivity

/-- The bound of Proposition 7.1 is nonnegative. -/
lemma incrementBound_nonneg {C R w υ : ℝ} (hC : 0 ≤ C) (hυ : 0 ≤ υ) : 0 ≤ M3.incrementBound C R w υ := by
  unfold M3.incrementBound
  have : 0 ≤ R ^ 2000 := by
    rw [show (2000 : ℕ) = 2 * 1000 by norm_num, pow_mul]
    exact pow_nonneg (sq_nonneg R) _
  positivity

end QD.FContinuation
