module

public import QD.Proofs.M6Repeated.Ident

/-!
# Lemma 10.6: the two clauses on one path

* `ForcingGood.mono`: a larger bound.
* `repeated_clause`: the repeated parameter (10.24) on one path from `pathwise` (in the form `hpw`), the forcing from
  time zero, the start `X_0 = m²` and the stopping bound.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Matrix

namespace QD.M6Repeated

variable {Λ : Finset (Fin 3 → ℤ)}

lemma ForcingGood.mono {Sc : Matrix Λ Λ ℂ} {X : ℝ≥0 → Matrix Λ Λ ℂ} {s : ℝ≥0} {B B' : Λ → Λ → ℝ}
    (h : ForcingGood Sc X s B) (hB : ∀ x y, B x y ≤ B' x y) : ForcingGood Sc X s B' :=
  ⟨h.1, fun sa hsa x y => ⟨(h.2 sa hsa x y).1, (h.2 sa hsa x y).2.trans (hB x y)⟩⟩

/-- **(10.24) on one path.** -/
lemma repeated_clause {S : Matrix Λ Λ ℝ} {η Cpr q b ε Cpw : ℝ} {m : ℂ} {M : ℕ} {Y : ℝ≥0 → Matrix Λ Λ ℂ} {s : ℝ≥0}
    (hpw : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < 1 - s + η → heightLength (1 - s) η ≤ (M : ℝ) ^ b →
      ∀ X : ℝ → Matrix Λ Λ ℂ, ContinuousOn X (Icc 0 s) → X 0 = m ^ 2 • 1 → ∀ ε : ℝ, 0 ≤ ε →
      (∀ u ∈ Icc 0 s, ∀ x y, ‖X u x y - X 0 x y - ∫ v in (0 : ℝ)..u, (X v * cplx S * X v) x y‖ ≤
        ε * prof η Cpr q x y s) →
      (∀ u ∈ Icc 0 s, ∀ x y, ‖(X u - walkKernel S u m m) x y‖ ≤ (M : ℝ) ^ (-0.49 : ℝ) * prof η Cpr q x y u) →
      ∀ x y, ‖(X s - walkKernel S s m m) x y‖ ≤
        Cpw * (ε + (M : ℝ) ^ (-0.98 : ℝ) * (1 + Real.log M)) * prof η Cpr q x y s)
    (hCpq : 0 < Cpr * q) (hq : 0 ≤ q) (hs1 : (s : ℝ) ≤ 1) (hsη : 0 < 1 - (s : ℝ) + η)
    (hHs : heightLength (1 - s) η ≤ (M : ℝ) ^ b) (hε : 0 ≤ ε) (hY0 : Y 0 = m ^ 2 • 1)
    (hcont : ContinuousOn (fun u : ℝ => Y u.toNNReal) (Icc 0 s))
    (hforce : ∀ u ≤ s, ∀ x y,
      ‖(Y u - Y 0) x y - timeIntegral (fun v => (Y v * cplx S * Y v) x y) 0 u‖ ≤ ε * prof η Cpr q x y u)
    (hstop : ∀ u ≤ s, ∀ x y, ‖(Y u - walkKernel S u m m) x y‖ ≤ (M : ℝ) ^ (-0.49 : ℝ) * prof η Cpr q x y u)
    (x y : Λ) :
    ‖(Y s - walkKernel S s m m) x y‖ ≤
      Cpw * (ε + (M : ℝ) ^ (-0.98 : ℝ) * (1 + Real.log M)) * prof η Cpr q x y s := by
  have h0 : (fun u : ℝ => Y u.toNNReal) 0 = m ^ 2 • 1 := by
    simp only [Real.toNNReal_zero]
    exact hY0
  have h := hpw s s.coe_nonneg hs1 hsη hHs (fun u : ℝ => Y u.toNNReal) hcont h0 ε hε (fun u hu x y => ?_)
    (fun u hu x y => ?_) x y
  · simpa only [Real.toNNReal_coe] using h
  · have hu' : u.toNNReal ≤ s := toNNReal_le_of_le hu.2
    have h1 := hforce u.toNNReal hu' x y
    have e : timeIntegral (fun v => (Y v * cplx S * Y v) x y) 0 u.toNNReal =
        ∫ v in (0 : ℝ)..u, (Y v.toNNReal * cplx S * Y v.toNNReal) x y := by
      rw [timeIntegral, NNReal.coe_zero, Real.coe_toNNReal u hu.1]
    rw [e, Matrix.sub_apply, Real.coe_toNNReal u hu.1] at h1
    simp only [Real.toNNReal_zero]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hε)
    exact prof_mono hCpq hq hu.2 hsη x y
  · have h1 := hstop u.toNNReal (toNNReal_le_of_le hu.2) x y
    rwa [Real.coe_toNNReal u hu.1] at h1

end QD.M6Repeated
