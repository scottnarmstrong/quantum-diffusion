module

public import QD.Lib.M9TransportShared
public import QD.Proofs.M9Transport.Iterate
public import QD.Proofs.M9Transport.Compare
public import QD.Lib.MatImPart
public import QD.Lib.ImaginaryTools

/-!
# Lemma 14.8, Step 3: the comparison in the order of the final cube

"By Step 2 and (14.8), `Y ⪯ Φ - LY''`, `Φ = L[Im G_next]_{QQ} + (δ + L(Θ^{-100} + J_-^{-0.1b₄}))Id`."

All matrices of the chain are extended to the final cube `Λ` (`push`). `compare_psd` turns the Step 2 bound
`‖P_Q(G_b - ι G_s ιᴴ)P_Q‖ ≤ θ` on the cube `Λ_b` into the order inequality `P_Q Im G_s P_Q ⪯ P_Q Im G_b P_Q + θ P_Q` on `Λ`,
the hypothesis `hXc` of `clip_step`.
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.M9Transport

variable {M : ℕ}

lemma matImPart_compress {n : Type*} [Fintype n] {P : Matrix n n ℂ} (hP : Pᴴ = P) (A : Matrix n n ℂ) :
    P * matImPart A * P = matImPart (P * A * P) := by
  rw [matImPart, matImPart, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc P (Aᴴ) P]

/-- **The comparison as an order inequality on the final cube** (proof of Lemma 14.8): from the Step 2 bound on
`Λ_b`, for
`Q ⊆ Λ_s ⊆ Λ_b ⊆ Λ`, `θ P_Q - (P_Q Im(ι G_s ιᴴ) P_Q - P_Q Im(ι G_b ιᴴ) P_Q) ⪰ 0` on `Λ`. -/
lemma compare_psd {Λs Λb Λ : Finset (Fin 3 → ℤ)} (h' : Λs ⊆ Λb) (hb : Λb ⊆ Λ) {Q : Finset (Fin 3 → ℤ)}
    (Gs : Matrix (Λs × Fin M) (Λs × Fin M) ℂ) (Gb : Matrix (Λb × Fin M) (Λb × Fin M) ℂ) {θ : ℝ}
    (hθ : ‖orbProjSet M Q * (Gb - push h' Gs) * orbProjSet M Q‖ ≤ θ) :
    ((θ : ℂ) • orbProjSet (Λ := Λ) M Q -
      (orbProjSet M Q * matImPart (push (h'.trans hb) Gs) * orbProjSet M Q -
        orbProjSet M Q * matImPart (push hb Gb) * orbProjSet M Q)).PosSemidef := by
  set P' := orbProjSet (Λ := Λb) M Q with hP'
  set P := orbProjSet (Λ := Λ) M Q with hP
  set X := P' * (push h' Gs - Gb) * P' with hX
  have hPh : P.IsHermitian := orbProjSet_conjTranspose Q
  have hPP : P * P = P := orbProjSet_mul_self Q
  have hP'P' : P' * P' = P' := orbProjSet_mul_self Q
  have hXn : ‖X‖ ≤ θ := by
    have e : X = -(P' * (Gb - push h' Gs) * P') := by
      rw [hX, ← neg_sub, Matrix.mul_neg, Matrix.neg_mul]
    rw [e, norm_neg]
    exact hθ
  set E := push hb (matImPart X) with hE
  have hEeq : P * matImPart (push (h'.trans hb) Gs) * P - P * matImPart (push hb Gb) * P = E := by
    rw [← push_push h' hb, matImPart_push hb, matImPart_push hb, push_compress hb Q, push_compress hb Q, ← push_sub,
      ← compress_sub, ← QD.Lib.M9TransportShared.matImPart_sub_eq, matImPart_compress (orbProjSet_conjTranspose Q)]
  have hEh : E.IsHermitian := by
    rw [hE]
    unfold Matrix.IsHermitian
    rw [conjTranspose_push, (QD.Lib.ImaginaryTools.isHermitian_matImPart X).eq]
  have hEn : ‖-E‖ ≤ θ := by
    rw [norm_neg]
    exact (norm_push_le hb _).trans ((QD.Lib.MatImPart.norm_matImPart_le X).trans hXn)
  have hPEP : P * E * P = E := by
    rw [hE, push_compress, matImPart_compress (orbProjSet_conjTranspose Q), hX, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hP'P', Matrix.mul_assoc, Matrix.mul_assoc, hP'P', ← Matrix.mul_assoc]
  have h1 := psd_compress hPh (psd_smul_one_add hEh.neg hEn)
  have e2 : P * ((θ : ℂ) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) + -E) * P = (θ : ℂ) • P - E := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPP, Matrix.mul_neg,
      Matrix.neg_mul, hPEP, sub_eq_add_neg]
  rw [hEeq, ← e2]
  exact h1

lemma posSemidef_matImPart_resolvent {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) : (matImPart (matResolvent H z)).PosSemidef := by
  have e := (QD.Lib.ImaginaryTools.matImPart_resolvent hH hz).1
  rw [matResolvent, e]
  refine (Matrix.posSemidef_conjTranspose_mul_self _).smul ?_
  exact_mod_cast hz.le

/-- The compressed imaginary part of an extended resolvent is positive semidefinite and compressed. -/
lemma compressed_im_push {Λs Λ : Finset (Fin 3 → ℤ)} (h : Λs ⊆ Λ) (Q : Finset (Fin 3 → ℤ))
    {H : Matrix (Λs × Fin M) (Λs × Fin M) ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    (orbProjSet (Λ := Λ) M Q * matImPart (push h (matResolvent H z)) * orbProjSet M Q).PosSemidef ∧
      orbProjSet M Q * (orbProjSet (Λ := Λ) M Q * matImPart (push h (matResolvent H z)) * orbProjSet M Q) *
        orbProjSet M Q = orbProjSet (Λ := Λ) M Q * matImPart (push h (matResolvent H z)) * orbProjSet M Q := by
  have hPP : orbProjSet (Λ := Λ) M Q * orbProjSet M Q = orbProjSet M Q := orbProjSet_mul_self Q
  refine ⟨psd_compress (orbProjSet_conjTranspose Q) ?_, ?_⟩
  · rw [matImPart_push]
    exact posSemidef_push h (posSemidef_matImPart_resolvent hH hz)
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP, Matrix.mul_assoc, hPP]

/-- **One step of the chain on the final cube** (proof of Lemma 14.8): the comparison on `Λ_b` and the
decomposition of
Lemma 14.7 on `Λ_b`, extended to `Λ`, are the step hypothesis of `clip_iterate`. -/
lemma step_clause {Λs Λb Λ : Finset (Fin 3 → ℤ)} (h' : Λs ⊆ Λb) (hb : Λb ⊆ Λ) {Q : Finset (Fin 3 → ℤ)}
    (Gs : Matrix (Λs × Fin M) (Λs × Fin M) ℂ) (G₁ G₂ Y₁ Y₂ : Matrix (Λb × Fin M) (Λb × Fin M) ℂ) {θ ε : ℝ} {r : ℕ}
    (hθ : ‖orbProjSet M Q * (G₁ - push h' Gs) * orbProjSet M Q‖ ≤ θ) (hY₁ : Y₁.IsHermitian) (hY₂ : Y₂.IsHermitian)
    (hr : Y₂.rank ≤ r) (hε : matOpNorm Y₁ ≤ ε)
    (hdec : orbProjSet M Q * (matImPart G₂ - matImPart G₁) * orbProjSet M Q = Y₁ + Y₂) :
    ((θ : ℂ) • orbProjSet (Λ := Λ) M Q -
        (orbProjSet M Q * matImPart (push (h'.trans hb) Gs) * orbProjSet M Q -
          orbProjSet M Q * matImPart (push hb G₁) * orbProjSet M Q)).PosSemidef ∧
      orbProjSet (Λ := Λ) M Q * matImPart (push hb G₂) * orbProjSet M Q =
        orbProjSet M Q * matImPart (push hb G₁) * orbProjSet M Q + push hb Y₁ + push hb Y₂ ∧
      (push hb Y₁).IsHermitian ∧ ‖push hb Y₁‖ ≤ ε ∧ (push hb Y₂).IsHermitian ∧ (push hb Y₂).rank ≤ r := by
  refine ⟨compare_psd h' hb Gs G₁ hθ, ?_, isHermitian_push hb hY₁, (norm_push_le hb Y₁).trans hε,
    isHermitian_push hb hY₂, (rank_push_le hb Y₂).trans hr⟩
  have e : orbProjSet (Λ := Λ) M Q * matImPart (push hb G₂) * orbProjSet M Q -
      orbProjSet M Q * matImPart (push hb G₁) * orbProjSet M Q = push hb Y₁ + push hb Y₂ := by
    rw [matImPart_push, matImPart_push, push_compress, push_compress, ← push_sub, ← compress_sub, hdec, push_add]
  rw [add_assoc, ← e]
  abel

end QD.M9Transport
