module

public import QD.Proofs.M8Tail.DualIto
public import QD.Lib.Ito
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The orientation of a test (proof of Lemma 13.9)

"The same bound holds for the transpose": (13.24) is tested in both orientations, `op A = Aᵀ` for `tr = true`. The
transposed process `𝒳(G, G*)ᵀ` is the image of `𝒳(G, G*)` under the real-linear map `trLin true` of the entries, so it is an
Itô process with the transposed noise and drift (`ito_map`: the inputs of `dual_ito` are kept by any linear map). This gives
the transposed dual pairing without a second Itô computation. `opM_mul_mul`: `(XSX)ᵀ = XᵀSXᵀ` for symmetric `S`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.M8Tail

section Op

variable {σ : Type*}

/-- The orientation of a test: `Aᵀ` if `tr`, else `A` (the `op` of `RowBound`). -/
def opM (tr : Bool) (A : Matrix σ σ ℂ) : Matrix σ σ ℂ := if tr = true then Aᵀ else A

@[simp] lemma opM_false (A : Matrix σ σ ℂ) : opM false A = A := rfl

@[simp] lemma opM_true (A : Matrix σ σ ℂ) : opM true A = Aᵀ := rfl

lemma opM_sub (tr : Bool) (A B : Matrix σ σ ℂ) : opM tr (A - B) = opM tr A - opM tr B := by
  cases tr <;> simp

lemma opM_add (tr : Bool) (A B : Matrix σ σ ℂ) : opM tr (A + B) = opM tr A + opM tr B := by
  cases tr <;> simp

lemma opM_mul_mul [Fintype σ] (tr : Bool) (A B : Matrix σ σ ℂ) (hB : Bᵀ = B) :
    opM tr (A * B * A) = opM tr A * B * opM tr A := by
  cases tr
  · simp
  · simp only [opM_true, Matrix.transpose_mul, hB, Matrix.mul_assoc]

/-- `opM` on the entries, as a real-linear map. -/
def trLin (tr : Bool) : (σ → σ → ℂ) →ₗ[ℝ] (σ → σ → ℂ) where
  toFun A := Matrix.of.symm (opM tr (Matrix.of A))
  map_add' A B := by
    funext x y
    cases tr <;> rfl
  map_smul' r A := by
    funext x y
    cases tr <;> rfl

lemma trLin_apply (tr : Bool) (A : Matrix σ σ ℂ) : trLin tr (Matrix.of.symm A) = Matrix.of.symm (opM tr A) := rfl

end Op

section Map

variable {Ω κ σ : Type} [Fintype κ] [Fintype σ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : MeasureTheory.Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ}

/-- **The inputs of `dual_ito` are kept by a linear map of the entries.** -/
theorem ito_map (L : (σ → σ → ℂ) →ₗ[ℝ] (σ → σ → ℂ)) {s₀ : ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    {X NX DX : ℝ≥0 → Ω → σ → σ → ℂ} {B : κ → ℝ≥0 → Ω → σ → σ → ℂ} (hX : IsStronglyProgressive ℱ X)
    (hN : IsItoIntegral P ℱ W B NX)
    (hD : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => DX s.toNNReal ω) volume (s₀ : ℝ) t)
    (hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      X t ω = X s₀ ω + (NX t ω - NX s₀ ω) + timeIntegral (fun s => DX s ω) s₀ t) :
    IsStronglyProgressive ℱ (fun t ω => L (X t ω)) ∧
      IsItoIntegral P ℱ W (fun i s ω => L (B i s ω)) (fun t ω => L (NX t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => L (DX s.toNNReal ω)) volume (s₀ : ℝ) t) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
        L (X t ω) = L (X s₀ ω) + (L (NX t ω) - L (NX s₀ ω)) + timeIntegral (fun s => L (DX s ω)) s₀ t := by
  set Lc := LinearMap.toContinuousLinearMap L with hLc
  have hL : ∀ A, Lc A = L A := fun _ => rfl
  refine ⟨fun i => Lc.continuous.comp_stronglyMeasurable (hX i), QD.Lib.Ito.isItoIntegral_linearMap hN L, ?_, ?_⟩
  · filter_upwards [hD] with ω h t
    exact ⟨Lc.integrable_comp (h t).1, Lc.integrable_comp (h t).2⟩
  · filter_upwards [hD, hdec] with ω h1 h2 t ht1 ht2
    rw [h2 t ht1 ht2, map_add, map_add, map_sub]
    congr 1
    unfold timeIntegral
    rw [← hL, ← Lc.intervalIntegral_comp_comm (h1 t)]
    rfl

end Map

end QD.M8Tail
