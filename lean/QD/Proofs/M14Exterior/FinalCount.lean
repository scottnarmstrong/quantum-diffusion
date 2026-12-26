module

public import QD.Lib.PrincipalMinors
public import QD.Lib.PosProducts

/-!
# Lemma 19.6, end of Step 3: a large principal minor gives the count

Source: ("By interlacing and Proposition 9.3, the eigenvalues above one in this
compression have product at most `J^{ν_* M}`. Hence fewer than `M/8` eigenvalues are below `J^{-ν_e}`"). If
`det W_{II} > ς(W) τ^m`, at most `m - 1` eigenvalues of `W_{II}` are below `τ` (`count_of_minor`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M14Exterior

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An eigenvalue at least `τ` gives the count. -/
lemma le_count_of_le_eigDesc {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.PosSemidef) {τ : ℝ}
    {r : ℕ} (hr : r ≤ Fintype.card n) (h : τ ≤ eigDesc A r) : r ≤ eigCountAtLeast A τ := by
  classical
  unfold eigCountAtLeast
  have hsub : Finset.range r ⊆ (Finset.range (Fintype.card n)).filter fun j => τ ≤ eigDesc A (j + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h.trans ?_⟩
    exact (QD.Lib.PosProducts.eigDesc_nonneg_antitone hA (Nat.le_add_left 1 j) (by omega) hr).2
  simpa using Finset.card_le_card hsub

/-- **The count from a large principal minor.** -/
lemma count_of_minor (hI : QD.CauchyInterlacing.Stmt) {W : Matrix ι ι ℂ} (hW : W.PosSemidef) (I : Finset ι) {m : ℕ}
    (hm : m < I.card) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hbig : varsigma W * τ ^ m < (principalMinor W I).re) :
    I.card - m ≤ eigCountAtLeast (compress W I) τ := by
  by_contra hcon
  push Not at hcon
  have hsmall : eigDesc (compress W I) (I.card - m) < τ := by
    by_contra h
    push Not at h
    have hc : I.card - m ≤ Fintype.card I := by rw [Fintype.card_coe]; omega
    exact absurd (le_count_of_le_eigDesc (hW.submatrix _) hc h) (not_le.2 hcon)
  have := QD.Lib.PrincipalMinors.principalMinor_le_of_small hI hW I (r := I.card - m) (M := m) (by omega)
    (Nat.sub_add_cancel hm.le).le
    hτ0 hτ1 hsmall
  linarith

end QD.M14Exterior
