module

public import QD.Lib.MomentDuhamel
public import QD.Lib.Resolvent

/-!
# Proposition 10.3: the reference `K⁺` along the path and the start (§10.2)

`∂_u K⁺_u = K⁺_u S K⁺_u` integrated over `[0, s]` (`QD.Lib.Moment.hasDerivAt_walkKernel_entry`), and at `s = 0`, where
`G_0 = msc·Id`, `X⁺_0 = |msc|² Id = K⁺_0`.
-/

@[expose] public section

namespace QD.Initial

open QD.Lib.Moment MeasureTheory Set
open scoped Matrix ComplexConjugate

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The reference forcing** `K⁺_s - K⁺_0 = ∫₀ˢ K⁺ S K⁺`, entrywise, with the integrand integrable. -/
lemma walkKernel_forcing {S : Matrix Λ Λ ℝ} {m : ℂ} {s : ℝ} (hs0 : 0 ≤ s)
    (hu : ∀ u ∈ Icc 0 s, IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (u : ℂ) • cplx S)) (x y : Λ) :
    IntervalIntegrable (fun u => (walkKernel S u m (conj m) * cplx S * walkKernel S u m (conj m)) x y) volume 0 s ∧
      (walkKernel S s m (conj m) - walkKernel S 0 m (conj m)) x y =
        ∫ u in (0 : ℝ)..s, (walkKernel S u m (conj m) * cplx S * walkKernel S u m (conj m)) x y := by
  have hKc : ∀ p q, ContinuousOn (fun w => walkKernel S w m (conj m) p q) (Icc 0 s) := fun p q v hv =>
    (hasDerivAt_walkKernel_entry (hu v hv) p q).continuousAt.continuousWithinAt
  have hKSK : ContinuousOn (fun w => (walkKernel S w m (conj m) * cplx S * walkKernel S w m (conj m)) x y) (Icc 0 s) :=
    continuousOn_mul_entry (A := fun w => walkKernel S w m (conj m) * cplx S)
      (B := fun w => walkKernel S w m (conj m))
      (continuousOn_mul_entry (A := fun w => walkKernel S w m (conj m)) (B := fun _ => cplx S) hKc
        (fun _ _ => continuousOn_const)) hKc x y
  have hint : IntervalIntegrable (fun u => (walkKernel S u m (conj m) * cplx S * walkKernel S u m (conj m)) x y)
      volume 0 s := by
    exact hKSK.intervalIntegrable_of_Icc (μ := volume) hs0
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv => by
    rw [uIcc_of_le hs0] at hv
    exact hasDerivAt_walkKernel_entry (hu v hv) x y) hint]
  rfl

/-- The resolvent `m·Id` has `𝒳(G, G^*) = |m|² Id`. -/
lemma twoRes_smul_one (hM : 0 < M) (m : ℂ) (x y : Λ) :
    twoRes (m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) (m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))ᴴ x y =
      if x = y then ((‖m‖ ^ 2 : ℝ) : ℂ) else 0 := by
  rw [QD.Lib.Resolvent.twoRes_conjTranspose]
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  split_ifs with hxy
  · subst hxy
    have e : ∀ a b : Fin M, ‖(m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) (x, a) (x, b)‖ ^ 2 =
        if a = b then ‖m‖ ^ 2 else 0 := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp
      · have : ((x, a) : Λ × Fin M) ≠ (x, b) := fun h => hab (Prod.ext_iff.1 h).2
        simp [Matrix.one_apply_ne this, hab]
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    congr 1
    field_simp
  · have e : ∀ a b : Fin M, ‖(m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) (x, a) (y, b)‖ ^ 2 = 0 := by
      intro a b
      have : ((x, a) : Λ × Fin M) ≠ (y, b) := fun h => hxy (Prod.ext_iff.1 h).1
      simp [Matrix.one_apply_ne this]
    simp only [e, Finset.sum_const_zero, mul_zero, Complex.ofReal_zero]

/-- At `s = 0`, `K⁺_0 = |m|² Id` (`λ = |m|^{-2}`). -/
lemma walkKernel_zero (S : Matrix Λ Λ ℝ) {m : ℂ} (hm : m ≠ 0) (x y : Λ) :
    walkKernel S 0 m (conj m) x y = if x = y then ((‖m‖ ^ 2 : ℝ) : ℂ) else 0 := by
  have hn : (‖m‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have e : walkKernel S 0 m (conj m) = (((‖m‖ ^ 2 : ℝ) : ℂ)) • (1 : Matrix Λ Λ ℂ) := by
    rw [walkKernel, walkLambda_conj, Complex.ofReal_zero, zero_smul, sub_zero]
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_smul, Matrix.one_mul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn, Complex.ofReal_one, one_smul]
  rw [e, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

end QD.Initial
