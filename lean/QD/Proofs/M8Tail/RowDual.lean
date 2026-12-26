module

public import QD.Proofs.M8Tail.WardWeight
public import QD.Proofs.M8Tail.DualBound
public import QD.Proofs.M8Tail.Step1Trans
public import QD.Proofs.M8Tail.OpTrans
public import QD.Lib.Walk

/-!
# The data at `s₁` in either orientation (proof of Lemma 13.9)

"`u_s := f + (s' - s)S X̄_{s'} f` … `X̄` is positive, its row sums are bounded through the Ward identity."

`dual_facts`: for `X₁ = op 𝒳(G, G*)` at `s₁` (`G` the resolvent of an upper solution `g` of a Hermitian input with
`R⁻² ≤ Im g ≤ R²`, `op = opM tr`): `1 - (r - s₁)X₁S` is invertible for `r ∈ [s₁, s']` (`s' < 1`; the `hunit` of `row_glue`),
`op X̄_{s'}` is the continuation of `X₁` (`continuation_transpose`), and `‖u_r‖_∞ ≤ 1 + R⁴(1 - s₁)/(1 - s')` for `‖f‖_∞ ≤ 1`
(`continuation_pos`, `norm_dual_le`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma isNonneg_opM {σ : Type*} {A : Matrix σ σ ℂ} (h : IsNonneg A) (tr : Bool) : IsNonneg (opM tr A) := by
  cases tr
  · exact h
  · exact fun x y => h y x

/-- The Ward identity of `op 𝒳(G, G*)`. -/
lemma opM_ward (hM : 0 < M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {S : Matrix Λ Λ ℝ}
    (hS : ∀ x y, 0 ≤ S x y) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ} {g : Λ → ℂ} (hg : IsUpperSolution H S t z g)
    (tr : Bool) :
    opM tr (twoRes (shiftedResolvent H S t z g) (shiftedResolvent H S t z g)ᴴ) *ᵥ
        ((fun _ => (z.im : ℂ)) + ((1 - t : ℝ) : ℂ) • (cplx S *ᵥ fun y => ((g y).im : ℂ))) =
      fun x => ((g x).im : ℂ) := by
  cases tr
  · exact twoRes_mulVec_ward hM hH hS ht0 ht1 hg
  · exact twoRes_transpose_mulVec_ward hM hH hS ht0 ht1 hg

/-- **The data at `s₁`.** -/
theorem dual_facts (hM : 0 < M) {cd : Cond} (hcf : ∀ x j, 0 ≤ cd x j) (hcd : ∀ x, cd.degree x ≤ 1 / 2)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {s₁ s' : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s')
    (hs' : s' < 1) {z : ℂ} (hz : 0 < z.im) {g : Λ → ℂ} (hg : IsUpperSolution H (walkMatrix cd Λ) s₁ z g) {R : ℝ}
    (hR : 0 < R) (hlo : ∀ x, (R ^ 2)⁻¹ ≤ (g x).im) (hhi : ∀ x, (g x).im ≤ R ^ 2) (tr : Bool) :
    let S := walkMatrix cd Λ
    let X := twoRes (shiftedResolvent H S s₁ z g) (shiftedResolvent H S s₁ z g)ᴴ
    (∀ r ∈ Set.Icc s₁ s', IsUnit (1 - ((r - s₁ : ℝ) : ℂ) • (opM tr X * cplx S))) ∧
      opM tr (continuation S (s' - s₁) X) = continuation S (s' - s₁) (opM tr X) ∧
      ∀ f : Λ → ℂ, (∀ x, ‖f x‖ ≤ 1) → ∀ r, s₁ ≤ r → r ≤ s' → ∀ x,
        ‖dualVec S (opM tr X) s₁ s' f r x‖ ≤ 1 + R ^ 4 * ((1 - s₁) / (1 - s')) := by
  intro S X
  have hS := QD.Lib.Walk.walkMatrix_nonneg hcf hcd (Λ := Λ)
  have hX : IsNonneg X := isNonneg_twoRes _
  have hc : (0 : Λ → ℂ) ≤ fun _ => (z.im : ℂ) := fun _ => Complex.zero_le_real.2 hz.le
  have hv : ∀ x, (0 : ℂ) < ((g x).im : ℂ) := fun x =>
    Complex.zero_lt_real.2 (lt_of_lt_of_le (by positivity) (hlo x))
  have hW := opM_ward hM hH hS hs₁ (hs.trans hs'.le) hg
  have hpos : ∀ op : Bool, ∀ δ, 0 ≤ δ → δ < 1 - s₁ → _ := fun op δ hδ hδτ =>
    continuation_pos (isNonneg_opM hX op) hS hc hv hδ hδτ (hW op)
  have hS' : (walkMatrix cd Λ)ᵀ = walkMatrix cd Λ := by
    ext x y
    exact QD.Lib.Walk.walkMatrix_symm y x
  refine ⟨fun r hr => (hpos tr (r - s₁) (by linarith [hr.1]) (by linarith [hr.2])).1, ?_, ?_⟩
  · cases tr
    · rfl
    · exact continuation_transpose S hS' _ X (by
        simpa using (hpos false (s' - s₁) (by linarith) (by linarith)).1)
  · intro f hf r hr1 hr2 x
    obtain ⟨-, -, -, hnn, hWb⟩ := hpos tr (s' - s₁) (by linarith) (by linarith)
    have hτ : 1 - s₁ - (s' - s₁) = 1 - s' := by ring
    rw [hτ] at hWb
    have hd : 0 < (1 - s') * (R ^ 2)⁻¹ := by
      have : 0 < 1 - s' := by linarith
      positivity
    have hrow := QD.Lib.Walk.walkMatrix_row_sum (cf := cd) (Λ := Λ)
    have hw : ∀ y, (((1 - s') * (R ^ 2)⁻¹ : ℝ) : ℂ) ≤ (((fun _ => (z.im : ℂ)) +
        ((1 - s' : ℝ) : ℂ) • (cplx S *ᵥ fun y => ((g y).im : ℂ)) : Λ → ℂ) y) := by
      intro y
      have e : (((fun _ => (z.im : ℂ)) + ((1 - s' : ℝ) : ℂ) • (cplx S *ᵥ fun y => ((g y).im : ℂ)) : Λ → ℂ) y) =
          ((z.im + (1 - s') * ∑ x, S y x * (g x).im : ℝ) : ℂ) := by
        simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, cplx, Matrix.map_apply, smul_eq_mul]
        push_cast
        rfl
      rw [e, Complex.real_le_real]
      have h1 : (R ^ 2)⁻¹ ≤ ∑ x, S y x * (g x).im := by
        calc (R ^ 2)⁻¹ = ∑ x, S y x * (R ^ 2)⁻¹ := by rw [← Finset.sum_mul, hrow y, one_mul]
          _ ≤ ∑ x, S y x * (g x).im := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hlo x) (hS y x)
      have : 0 ≤ 1 - s' := by linarith
      nlinarith
    have h := norm_dual_le hnn hS hrow hWb hd hw (V := R ^ 2) (fun x => by simpa using hhi x) hf
      (δ := s' - r) (by linarith) x
    have e : dualVec S (opM tr X) s₁ s' f r = f + ((s' - r : ℝ) : ℂ) •
        ((cplx S * continuation S (s' - s₁) (opM tr X)) *ᵥ f) := by
      simp only [dualVec, dirOf, Complex.coe_smul]
    rw [e]
    refine h.trans ?_
    have hq : R ^ 2 / ((1 - s') * (R ^ 2)⁻¹) = R ^ 4 / (1 - s') := by
      have : 0 < 1 - s' := by linarith
      field_simp
    rw [hq]
    have h1s : 0 < 1 - s' := by linarith
    have : (s' - r) * (R ^ 4 / (1 - s')) ≤ R ^ 4 * ((1 - s₁) / (1 - s')) := by
      rw [mul_div_assoc', mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ h1s.le
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

end QD.M8Tail
