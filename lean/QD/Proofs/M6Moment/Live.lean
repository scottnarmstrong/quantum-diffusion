module

public import QD.Proofs.M6Moment.Good
public import QD.Lib.BlockRunLive

/-!
# Lemma 10.9: up to the stopping time the path is good

At a time `t ≤ T` with the branch and the stopping bounds, the conclusions of `M6ToStopClaim` (part one) give the basic
conditions
`Setup.Base` with `G` the resolvent and `J = 𝓘` (`base_of_stop`), and those of Lemma 10.8 with the moment bound give the
bounds of the block (`bounds_of_bracket`). The hypotheses are written in the form of the conclusions of these statements.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Moment

open QD.Lib.BlockRun

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The conclusions of Lemma 10.8, the moment bound and the position of the time relative to the far interval give the
bounds of the block. -/
lemma bounds_of_bracket (D : Setup Λ M) (K : Consts) (x y : Λ) {t : ℝ} (htT : t ≤ D.T)
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hfar : t < K.Tf → M6.IsFarTime K.Cpr K.q D.z.im x.1 y.1 t)
    (hnear : K.Tf < t → ¬ M6.IsFarTime K.Cpr K.q D.z.im x.1 y.1 t)
    (hmom : M6.blockMoment G x y ≤ K.Cmom * M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 y.1)
    (hbf : M6.IsFarTime K.Cpr K.q D.z.im x.1 y.1 t →
      matOpNorm (brL (noise D.S t G x y)) ≤ K.CB * K.Cop ^ 2 * heightLength (1 - t) D.z.im ^ 2 *
          M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 y.1 ∧
        matOpNorm (brR (noise D.S t G x y)) ≤ K.CB * K.Cop ^ 2 * heightLength (1 - t) D.z.im ^ 2 *
          M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 y.1 ∧
        (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 8 (brL (noise D.S t G x y)) ≤ K.CB * K.Cmom *
          heightLength (1 - t) D.z.im ^ 2 * M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 y.1 ∧
        (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 8 (brR (noise D.S t G x y)) ≤ K.CB * K.Cmom *
          heightLength (1 - t) D.z.im ^ 2 * M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 y.1)
    (hbn : ¬ M6.IsFarTime K.Cpr K.q D.z.im x.1 y.1 t →
      matOpNorm (brL (noise D.S t G x y)) ≤ K.CB * K.Cop ^ (3 / 2 : ℝ) * heightLength (1 - t) D.z.im ∧
        matOpNorm (brR (noise D.S t G x y)) ≤ K.CB * K.Cop ^ (3 / 2 : ℝ) * heightLength (1 - t) D.z.im ∧
        (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 8 (brL (noise D.S t G x y)) ≤
          K.CB * K.Cmom ^ (3 / 4 : ℝ) * heightLength (1 - t) D.z.im ∧
        (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 8 (brR (noise D.S t G x y)) ≤
          K.CB * K.Cmom ^ (3 / 4 : ℝ) * heightLength (1 - t) D.z.im)
    (hsc : ∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (noise D.S t G x y ι *ᵥ ψ')‖ ^ 2 ≤ K.CB * K.Cop ^ 4 / M *
        ∑ w : Λ, M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 w.1 *
          M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) w.1 y.1)
    (hdr : matOpNorm (∑ b : Root Λ, block (rootDrift D.S t G b) x y) ≤ K.CqB / (M : ℝ) ^ 2 *
      min (heightLength (1 - t) D.z.im ^ (3 / 2 : ℝ))
        (heightLength (1 - t) D.z.im ^ 2 * profile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 y.1)) :
    Bounds D K x y t G := by
  have hlen : D.len t = heightLength (1 - t) D.z.im := D.len_eq htT
  have e : ∀ a b : Λ, prof D K t a b = M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) a.1 b.1 := by
    intro a b
    unfold prof
    rw [hlen]
  refine ⟨by rw [e]; exact hmom, fun ψ ψ' h1 h2 => by simp only [e]; exact hsc ψ ψ' h1 h2,
    by rw [hlen]; exact hdr, ?_, ?_⟩
  · rw [e, hlen]
    rcases le_or_gt K.Tf t with h | h
    · exact Or.inl h
    · obtain ⟨-, -, h1, h2⟩ := hbf (hfar h)
      exact Or.inr ⟨h1, h2⟩
  · rw [hlen]
    rcases le_or_gt t K.Tf with h | h
    · exact Or.inl h
    · obtain ⟨-, -, h1, h2⟩ := hbn (hnear h)
      exact Or.inr ⟨h1, h2⟩

end QD.M6Moment
