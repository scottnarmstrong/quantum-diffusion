module

public import QD.Defs.M1.Shifted
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The algebra of the dual vector (proof of Lemma 13.9)

Step 1 of Lemma 13.9: with `X̄_s` the continuation of `X₁` from `s₁` and `u_s = f + (s' - s)g`, `g = S X̄_{s'} f`:

* `X̄_a + (b - a)X̄_a S X̄_b = X̄_b` (`continuation_add`), so `X̄_s u_s = X̄_{s'} f` is constant (`bar_mulVec_dual`);
* hence for `dX = (XSX + Z)ds + dN` the drift `(XSX + Z)u - Xg` of `X_s u_s` (`QD.M8Tail.dual_ito`) is
  `XS(X - X̄)u + Zu` (`dual_drift`), the right side of (13.23): `X_s u_s - X̄_{s'} f = (X_s - X̄_s)u_s`.
-/

@[expose] public section

open scoped Matrix

namespace QD.M8Tail

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The continuations of `X₁` over `a` and `b`: `X̄_a + (b - a)X̄_a S X̄_b = X̄_b`. -/
lemma continuation_add (S : Matrix σ σ ℝ) (X₁ : Matrix σ σ ℂ) {a b : ℝ}
    (ha : IsUnit (1 - (a : ℂ) • (X₁ * cplx S))) (hb : IsUnit (1 - (b : ℂ) • (X₁ * cplx S))) :
    continuation S a X₁ + ((b - a : ℝ) : ℂ) • (continuation S a X₁ * cplx S * continuation S b X₁) =
      continuation S b X₁ := by
  unfold continuation
  set A := X₁ * cplx S with hA
  set Ra := (1 - (a : ℂ) • A)⁻¹ with hRa
  set Rb := (1 - (b : ℂ) • A)⁻¹ with hRb
  have h1 : Ra * (1 - (a : ℂ) • A) = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 ha)
  have h2 : (1 - (b : ℂ) • A) * Rb = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hb)
  have hsplit : (1 - (a : ℂ) • A) = (1 - (b : ℂ) • A) + ((b - a : ℝ) : ℂ) • A := by
    push_cast
    rw [sub_smul]
    abel
  have key : X₁ + ((b - a : ℝ) : ℂ) • (A * (Rb * X₁)) = (1 - (a : ℂ) • A) * (Rb * X₁) := by
    rw [hsplit, add_mul, ← Matrix.mul_assoc (1 - (b : ℂ) • A) Rb X₁, h2, Matrix.one_mul, smul_mul_assoc]
  calc Ra * X₁ + ((b - a : ℝ) : ℂ) • (Ra * X₁ * cplx S * (Rb * X₁))
      = Ra * (X₁ + ((b - a : ℝ) : ℂ) • (A * (Rb * X₁))) := by
        rw [mul_add, mul_smul_comm, hA]
        simp only [Matrix.mul_assoc]
    _ = Ra * ((1 - (a : ℂ) • A) * (Rb * X₁)) := by rw [key]
    _ = Rb * X₁ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- `X̄_s u_s = X̄_{s'} f` for `u_s = f + (s' - s)S X̄_{s'} f`. -/
lemma bar_mulVec_dual (S : Matrix σ σ ℝ) (X₁ : Matrix σ σ ℂ) {s₁ s s' : ℝ}
    (hs : IsUnit (1 - ((s - s₁ : ℝ) : ℂ) • (X₁ * cplx S))) (hs' : IsUnit (1 - ((s' - s₁ : ℝ) : ℂ) • (X₁ * cplx S)))
    (f : σ → ℂ) :
    continuation S (s - s₁) X₁ *ᵥ (f + (s' - s) • ((cplx S * continuation S (s' - s₁) X₁) *ᵥ f)) =
      continuation S (s' - s₁) X₁ *ᵥ f := by
  have h := continuation_add S X₁ hs hs'
  rw [show s' - s₁ - (s - s₁) = s' - s by ring] at h
  conv_rhs => rw [← h]
  rw [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, ← Complex.coe_smul, Matrix.smul_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

omit [DecidableEq σ] in
/-- The drift of the dual pairing: `(XSX + Z)u - X S X̄' f = XS(Xu - X̄u) + Zu` when `X̄u = X̄' f`. -/
lemma dual_drift (S : Matrix σ σ ℝ) (X Z Xbar Xbar' : Matrix σ σ ℂ) (u f : σ → ℂ) (hu : Xbar *ᵥ u = Xbar' *ᵥ f) :
    (X * cplx S * X + Z) *ᵥ u - X *ᵥ ((cplx S * Xbar') *ᵥ f) =
      (X * cplx S) *ᵥ (X *ᵥ u - Xbar *ᵥ u) + Z *ᵥ u := by
  rw [← Matrix.mulVec_mulVec, ← hu, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc X (cplx S) Xbar]
  abel

end QD.M8Tail
