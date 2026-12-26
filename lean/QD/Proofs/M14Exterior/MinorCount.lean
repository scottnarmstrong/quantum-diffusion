module

public import QD.Lib.CountFrames
public import QD.Proofs.M14Exterior.Transfer
public import QD.Proofs.M14Exterior.Entry

/-!
# Lemma 19.6, Step 4: from a count on a site to a good eigenframe of the minor

proof of Lemma 19.6. A count `q ≤ #{eigenvalues of (Im G)_{XX} ≥ τ}` gives `q - p` orthonormal eigenvectors of
the compression of `Im G'` to the kept coordinates of `X` with eigenvalues at least `τ`, when `2|D| ≤ p ≤ q`
(`frameOK_of_count`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M14Exterior

open QD.Lib.ImaginaryTools QD.Lib.CountFrames

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The count passes to a good eigenframe of the minor.** -/
lemma frameOK_of_count {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) (D X : Finset ι) {τ : ℝ}
    {q p : ℕ} (hp : 2 * D.card ≤ p) (hpq : p ≤ q)
    (hq : q ≤ eigCountAtLeast (compress (matImPart (matResolvent H z)) X) τ) :
    FrameOK D (keptOf D X) z τ (q - p) H := by
  obtain ⟨V, hV, dv, hdv, hAV⟩ := exists_frame_of_count ((isHermitian_matImPart _).submatrix _) hq
  obtain ⟨W, hW, hform⟩ := exists_minor_frame hH hz D X hp hpq V hV dv hdv hAV
  have hcnt := count_of_isometry ((isHermitian_matImPart _).submatrix _) W hW hform
  obtain ⟨F, hF, d, hd, hAF⟩ := exists_frame_of_count ((isHermitian_matImPart _).submatrix _) hcnt
  exact ⟨F, hF, d, hd, hAF⟩

end QD.M14Exterior
