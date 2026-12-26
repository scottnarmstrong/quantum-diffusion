module

public import QD.Defs.M1.Transforms
public import QD.Lib.ContinuationMap

/-!
# Library: the Ward pair under continuation, and the transfer on `Δ𝟙 + τv`

 `wardPair_continuation` uses `QD.Lib.ContinuationMap.continuation_swap` for the
two forms of the continuation.
-/

public section

open scoped Matrix

namespace QD.Lib.WardContinuation

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma continuation_mulVec (S : Matrix n n ℝ) (δ : ℝ) (X : Matrix n n ℂ) (u u' v : n → ℂ)
    (h : IsUnit (1 - (δ : ℂ) • (X * cplx S))) (hX : X *ᵥ u = v) (hu : u' = u - (δ : ℂ) • (cplx S *ᵥ v)) :
    continuation S δ X *ᵥ u' = v := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 h
  have h1 : X *ᵥ u' = (1 - (δ : ℂ) • (X * cplx S)) *ᵥ v := by
    rw [hu, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hX, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec]
  rw [continuation, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd,
    Matrix.one_mulVec]

lemma wardPair_continuation (S : Matrix n n ℝ) (hS : (cplx S)ᵀ = cplx S) (s s' : ℝ) (Δ : ℂ) (v : n → ℂ)
    (X : Matrix n n ℂ) (hw : WardPair S (1 - s) Δ v X) (h : IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S))) :
    WardPair S (1 - s') Δ v (continuation S (s' - s) X) := by
  have h2 := QD.Lib.ContinuationMap.continuation_swap S (s' - s) X h
  have hu : (fun x => Δ + (((1 - s' : ℝ) : ℂ) • (cplx S *ᵥ v)) x) =
      (fun x => Δ + (((1 - s : ℝ) : ℂ) • (cplx S *ᵥ v)) x) - ((s' - s : ℝ) : ℂ) • (cplx S *ᵥ v) := by
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  refine ⟨continuation_mulVec S _ X _ _ v h hw.1 hu, ?_⟩
  have hT : IsUnit (1 - ((s' - s : ℝ) : ℂ) • (Xᵀ * cplx S)) := by
    have := (Matrix.isUnit_transpose _).2 h2.1
    rwa [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul, hS] at this
  have htr : (continuation S (s' - s) X)ᵀ = continuation S (s' - s) Xᵀ := by
    rw [h2.2, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.transpose_mul, hS, continuation]
  rw [htr]
  exact continuation_mulVec S _ Xᵀ _ _ v hT hw.2 hu

/-- `𝓕_τ(Δ𝟙 + τv) = 𝓕_τᵗ(Δ𝟙 + τv) = Δ𝟙` (§5.6). -/
lemma transfer_mulVec_gap {S : Matrix n n ℝ} {X : Matrix n n ℂ} {τ : ℝ} {Δ : ℂ} {v : n → ℂ}
    (hS : (cplx S)ᵀ = cplx S) (hW : WardPair S τ Δ v X)
    (hN : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S)))) :
    transfer S τ X *ᵥ (Δ • 1 + (τ : ℂ) • v) = Δ • 1 ∧ (transfer S τ X)ᵀ *ᵥ (Δ • 1 + (τ : ℂ) • v) = Δ • 1 := by
  set N := 1 + (τ : ℂ) • (X * (1 - cplx S)) with hNdef
  set q : n → ℂ := Δ • 1 + (τ : ℂ) • (cplx S *ᵥ v) with hq
  set u : n → ℂ := Δ • 1 + (τ : ℂ) • v with hu
  have hXq : X *ᵥ q = v ∧ Xᵀ *ᵥ q = v := by
    have e : q = fun x => Δ + ((τ : ℂ) • (cplx S *ᵥ v)) x := by
      funext x
      simp [hq]
    rw [e]
    exact hW
  have hdet : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det _).1 hN
  have hLv : (1 - cplx S) *ᵥ v = v - cplx S *ᵥ v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have huq : u = q + (τ : ℂ) • ((1 - cplx S) *ᵥ v) := by
    rw [hLv, hu, hq]
    module
  have hrest : u - (τ : ℂ) • v = Δ • 1 := add_sub_cancel_right _ _
  constructor
  · have h1 : ((τ : ℂ) • X) *ᵥ u = N *ᵥ ((τ : ℂ) • v) := by
      rw [huq, hNdef, Matrix.smul_mulVec, Matrix.mulVec_add, hXq.1, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec_smul, smul_add]
    rw [transfer, ← hNdef, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, hrest]
  · have hNq : Nᵀ *ᵥ q = u := by
      rw [hNdef, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_sub, Matrix.transpose_one, hS, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, hXq.2, huq]
    have hdet' : IsUnit Nᵀ.det := by rwa [Matrix.det_transpose]
    have h2 : Nᵀ⁻¹ *ᵥ u = q := by
      rw [← hNq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet', Matrix.one_mulVec]
    rw [transfer, ← hNdef, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_smul,
      Matrix.transpose_nonsing_inv, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, h2,
      Matrix.smul_mulVec, hXq.2, hrest]

end QD.Lib.WardContinuation
