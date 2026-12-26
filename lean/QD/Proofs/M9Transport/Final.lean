module

public import QD.Proofs.M9Transport.ChainDet
public import QD.Proofs.M9Transport.CompareBound
public import QD.Lib.BranchRegularity.Limit
public import QD.Defs.M8.Setup

/-!
# Lemma 14.8: the upper bounds of (13.3) pass to a smaller matrix (proof of Lemma 14.8)

"Order preserves the upper bounds in (13.3) and the diagonal bound when available." For `0 ⪯ Y ⪯ ι Y₀ ιᴴ` on the final cube,
the sum of the squared block traces, `Tr Y²` and the block norms are at most those of `Y₀` on the first cube.
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace QD.M9Transport

variable {M : ℕ} {Λs Λb : Finset (Fin 3 → ℤ)}

lemma block_push_subSite (h : Λs ⊆ Λb) (A : Matrix (Λs × Fin M) (Λs × Fin M) ℂ) (x y : Λs) :
    block (push h A) (subSite h x) (subSite h y) = block A x y := by
  ext a b
  exact push_apply_emb h A (x, a) (y, b)

lemma posSemidef_block {σ : Type*} [Fintype σ] {A : Matrix (σ × Fin M) (σ × Fin M) ℂ} (hA : A.PosSemidef) (x : σ) :
    (block A x x).PosSemidef :=
  hA.submatrix fun a => (x, a)

lemma block_sub {σ : Type*} (A B : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) :
    block (B - A) x x = block B x x - block A x x := rfl

lemma trace_re_nonneg {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef) : 0 ≤ A.trace.re :=
  re_nonneg_of_nonneg hA.trace_nonneg

/-- `0 ⪯ A ⪯ B` gives `‖A‖ ≤ ‖B‖`. -/
lemma matOpNorm_le_of_le {A B : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef) (h : (B - A).PosSemidef) :
    matOpNorm A ≤ matOpNorm B := by
  rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm, QD.Lib.BranchRegularity.matOpNorm_eq_norm]
  refine CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_ ?_
  · rw [Matrix.le_iff]; exact h
  · rw [Matrix.nonneg_iff_posSemidef]; exact hA

/-- **The upper bounds pass to `Y`** (proof of Lemma 14.8). -/
lemma final_clauses (h : Λs ⊆ Λb) {Q : Finset (Fin 3 → ℤ)} (hQ : Q ⊆ Λs) {Y₀ : Matrix (Λs × Fin M) (Λs × Fin M) ℂ}
    {Y : Matrix (Λb × Fin M) (Λb × Fin M) ℂ} (hYp : Y.PosSemidef) (hle : (push h Y₀ - Y).PosSemidef) :
    ∑ x ∈ Finset.univ.filter (fun x : Λb => x.1 ∈ Q), ((block Y x x).trace.re) ^ 2 ≤
        ∑ x ∈ Finset.univ.filter (fun x : Λs => x.1 ∈ Q), ((block Y₀ x x).trace.re) ^ 2 ∧
      (Y * Y).trace.re ≤ (Y₀ * Y₀).trace.re ∧
      ∀ C : ℝ, M8.BoxDiagBound C Q Y₀ → M8.BoxDiagBound C Q Y := by
  have hblk : ∀ x : Λb, (block (push h Y₀) x x - block Y x x).PosSemidef := fun x => by
    rw [← block_sub]; exact posSemidef_block hle x
  have hsite : ∀ x : Λb, ∀ hx : x.1 ∈ Q, subSite h ⟨x.1, hQ hx⟩ = x := fun x _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · have e : ∑ x ∈ Finset.univ.filter (fun x : Λb => x.1 ∈ Q), ((block (push h Y₀) x x).trace.re) ^ 2 =
        ∑ x ∈ Finset.univ.filter (fun x : Λs => x.1 ∈ Q), ((block Y₀ x x).trace.re) ^ 2 := by
      refine Finset.sum_bij' (fun x hx => (⟨x.1, hQ (Finset.mem_filter.1 hx).2⟩ : Λs))
        (fun y _ => subSite h y) (fun x hx => ?_) (fun y hy => ?_) (fun x _ => rfl) (fun y _ => rfl) (fun x hx => ?_)
      · simpa using (Finset.mem_filter.1 hx).2
      · simpa [subSite] using (Finset.mem_filter.1 hy).2
      · have hxQ := (Finset.mem_filter.1 hx).2
        conv_lhs => rw [← hsite x hxQ]
        rw [block_push_subSite]
    rw [← e]
    refine Finset.sum_le_sum fun x _ => ?_
    have h0 := trace_re_nonneg (posSemidef_block hYp x)
    have h1 := trace_re_le (hblk x)
    exact pow_le_pow_left₀ h0 h1 2
  · have h1 := trace_sq_re_le hYp hle
    rwa [push_mul, trace_push] at h1
  · intro C hC x hx
    refine (matOpNorm_le_of_le (posSemidef_block hYp x) (hblk x)).trans ?_
    rw [← hsite x hx, block_push_subSite]
    exact hC _ hx

end QD.M9Transport
