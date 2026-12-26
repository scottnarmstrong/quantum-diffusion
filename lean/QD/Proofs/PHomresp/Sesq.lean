module

public import QD.Proofs.PHomresp.CubeBilin

/-!
# Proposition 16.3: the sesquilinear extension of a real form to complex fields (§16.3, proof of Proposition 16.3)

The weak equation (16.16) uses the sesquilinear extension of the real form of `B^Λ` to complex fields `(∂v, w)`:
`B(p', p) = b(Re p', Re p) + b(Im p', Im p) + i(b(Re p', Im p) - b(Im p', Re p))` (`sesq`, the expression of
`QD.WeakClaim.Stmt`). For a symmetric bilinear `b` (a polarization), `sesq b` is additive and complex linear in `p`
(`sesq_add_right`, `sesq_smul_right`), its diagonal has real part `b(Re p, Re p) + b(Im p, Im p)` (`re_sesq_self`), it is linear in
`b` (`sesq_sub_form`), and it is bounded by the bounds of `b` on the four pairs of parts (`norm_sesq_le`).
-/

@[expose] public section

namespace QD.PHomresp

/-- Complex lattice fields with edge and scalar components. -/
abbrev CField : Type := Site → Option (Fin 3) → ℂ

/-- The real part of a complex field. -/
def reF (p : CField) : EdgeScalarField Site := fun x c => (p x c).re

/-- The imaginary part of a complex field. -/
def imF (p : CField) : EdgeScalarField Site := fun x c => (p x c).im

/-- The sesquilinear extension of a real form. -/
noncomputable def sesq (b : EdgeScalarField Site → EdgeScalarField Site → ℝ) (p' p : CField) : ℂ :=
  ((b (reF p') (reF p) + b (imF p') (imF p) : ℝ) : ℂ) + Complex.I * ((b (reF p') (imF p) - b (imF p') (reF p) : ℝ) : ℂ)

lemma reF_sub (p q : CField) : reF (p - q) = reF p - reF q := by
  funext x c
  simp [reF]

lemma imF_sub (p q : CField) : imF (p - q) = imF p - imF q := by
  funext x c
  simp [imF]

lemma reF_smul (z : ℂ) (p : CField) : reF (z • p) = z.re • reF p - z.im • imF p := by
  funext x c
  simp [reF, imF]

lemma imF_smul (z : ℂ) (p : CField) : imF (z • p) = z.re • imF p + z.im • reF p := by
  funext x c
  simp [reF, imF]

section Bilin

variable {Q : EdgeScalarField Site → ℝ} {B : LinearMap.BilinForm ℝ (EdgeScalarField Site)}

lemma sesq_sub_right (hQ : ∀ p, Q p = B p p) (p' p q : CField) :
    sesq (polarize Q) p' (p - q) = sesq (polarize Q) p' p - sesq (polarize Q) p' q := by
  simp only [sesq, reF_sub, imF_sub, polarize_sub_right hQ]
  push_cast
  ring

lemma sesq_smul_right (hQ : ∀ p, Q p = B p p) (p' : CField) (z : ℂ) (p : CField) :
    sesq (polarize Q) p' (z • p) = z * sesq (polarize Q) p' p := by
  simp only [sesq, reF_smul, imF_smul, polarize_sub_right hQ, polarize_add_right hQ, polarize_smul_right hQ]
  apply Complex.ext <;> simp <;> ring

lemma re_sesq_self (p : CField) (b : EdgeScalarField Site → EdgeScalarField Site → ℝ) :
    (sesq b p p).re = b (reF p) (reF p) + b (imF p) (imF p) := by
  simp [sesq]

end Bilin

lemma sesq_sub_form (b₁ b₂ : EdgeScalarField Site → EdgeScalarField Site → ℝ) (p' p : CField) :
    sesq b₁ p' p - sesq b₂ p' p = sesq (fun P P' => b₁ P P' - b₂ P P') p' p := by
  simp only [sesq]
  push_cast
  ring

/-- **The bound of the sesquilinear extension** from bounds on the four pairs of parts. -/
lemma norm_sesq_le (b : EdgeScalarField Site → EdgeScalarField Site → ℝ) (p' p : CField) {N' N : EdgeScalarField Site → ℝ}
    {K : ℝ} (h : ∀ P' ∈ ({reF p', imF p'} : Set (EdgeScalarField Site)), ∀ P ∈ ({reF p, imF p} : Set (EdgeScalarField Site)),
      |b P' P| ≤ K * N' P' * N P) :
    ‖sesq b p' p‖ ≤ K * (N' (reF p') + N' (imF p')) * (N (reF p) + N (imF p)) := by
  have h1 := h _ (Or.inl rfl) _ (Or.inl rfl)
  have h2 := h _ (Or.inr rfl) _ (Or.inr rfl)
  have h3 := h _ (Or.inl rfl) _ (Or.inr rfl)
  have h4 := h _ (Or.inr rfl) _ (Or.inl rfl)
  have hn : ‖sesq b p' p‖ ≤ |(sesq b p' p).re| + |(sesq b p' p).im| := Complex.norm_le_abs_re_add_abs_im _
  have hre : (sesq b p' p).re = b (reF p') (reF p) + b (imF p') (imF p) := by simp [sesq]
  have him : (sesq b p' p).im = b (reF p') (imF p) - b (imF p') (reF p) := by simp [sesq]
  rw [hre, him] at hn
  calc ‖sesq b p' p‖ ≤ |b (reF p') (reF p) + b (imF p') (imF p)| + |b (reF p') (imF p) - b (imF p') (reF p)| := hn
    _ ≤ (|b (reF p') (reF p)| + |b (imF p') (imF p)|) + (|b (reF p') (imF p)| + |b (imF p') (reF p)|) :=
        add_le_add (abs_add_le _ _) (abs_sub _ _)
    _ ≤ (K * N' (reF p') * N (reF p) + K * N' (imF p') * N (imF p)) +
          (K * N' (reF p') * N (imF p) + K * N' (imF p') * N (reF p)) := by linarith
    _ = K * (N' (reF p') + N' (imF p')) * (N (reF p) + N (imF p)) := by ring

end QD.PHomresp
