module

public import QD.Proofs.M14Exterior.MinorCount
public import QD.Proofs.M14Exterior.Glue

/-!
# Lemma 19.6, Step 2: the count passes to the region with the ball cut off

proof of Lemma 19.6 ("On the subspace giving the count, impose `P_𝖢 v = P_𝖢 G⁰ v = 0`. This loses at most
`2M|𝖢|` dimensions. The output then solves the equation on the remaining graph, so `Im Y` for the resulting `Ω` has at least
`(k_out + 3)M` eigenvalues at least `J^{-ν_*}`."). A count `q` of `Im G` on the orbitals `X` gives the count `q - 2|D|` of
`Im Y`, where `Y` is the compression to any `Ω ⊇ X \ D` off `D` of the resolvent of `H` with the couplings between `D` and
its complement cut (`count_decouple`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M14Exterior

open QD.Lib.ImaginaryTools

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma matImPart_apply' (A : Matrix ι ι ℂ) (a b : ι) :
    matImPart A a b = (2 * Complex.I)⁻¹ * (A a b - star (A b a)) := by
  simp [matImPart, Matrix.sub_apply, Matrix.conjTranspose_apply]

/-- **Step 2.** -/
lemma count_decouple {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) (D X Ω : Finset ι)
    (hXΩ : X \ D ⊆ Ω) {τ : ℝ} {q : ℕ} (hq : q ≤ eigCountAtLeast (compress (matImPart (matResolvent H z)) X) τ) :
    q - 2 * D.card ≤ eigCountAtLeast (matImPart (compressedResolvent (decouple D H) z Ω)) τ := by
  obtain ⟨V, hV, dv, hdv, hAV⟩ := QD.Lib.CountFrames.exists_frame_of_count
    ((isHermitian_matImPart _).submatrix _) hq
  by_cases hp : 2 * D.card ≤ q
  · obtain ⟨W, hW, hform⟩ := exists_minor_frame hH hz D X le_rfl hp V hV dv hdv hAV
    have hcnt := QD.Lib.CountFrames.count_of_isometry ((isHermitian_matImPart _).submatrix _) W hW hform
    set A := matImPart (matResolvent (decouple D H) z) with hA
    have hAh : A.IsHermitian := isHermitian_matImPart _
    have hAB : ∀ a b : (Dᶜ : Finset ι), A (Function.Embedding.subtype _ a) (Function.Embedding.subtype _ b) =
        matImPart (matResolvent (compress H Dᶜ) z) a b := by
      intro a b
      rw [hA, matImPart_apply', matImPart_apply']
      simp only [Function.Embedding.subtype_apply]
      rw [resolvent_decouple D hH hz a b, resolvent_decouple D hH hz b a]
      rfl
    have hmap := eigCountAtLeast_compress_map hAh (Function.Embedding.subtype _)
      (matImPart (matResolvent (compress H Dᶜ) z)) hAB (keptOf D X) τ
    have hsub : (keptOf D X).map (Function.Embedding.subtype _) ⊆ Ω := by
      intro r hr
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hr
      refine hXΩ (Finset.mem_sdiff.2 ⟨(Finset.mem_filter.1 hs).2, ?_⟩)
      have := s.2
      rw [Finset.mem_compl] at this
      exact this
    refine (hcnt.trans_eq hmap).trans ((eigCountAtLeast_compress_mono hAh hsub τ).trans_eq ?_)
    rw [hA]
    exact congrArg (fun B => eigCountAtLeast B τ) (matImPart_submatrix _ _).symm
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    exact Nat.zero_le _

end QD.M14Exterior
