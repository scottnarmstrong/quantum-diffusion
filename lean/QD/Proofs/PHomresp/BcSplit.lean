module

public import QD.Proofs.PHomresp.CorrLift
public import QD.Proofs.PHomresp.SigPart

/-!
# Proposition 16.3: the stationary form against `q`, split into its parts

`⟨p', B_J q⟩ = ∑_{x,i'} conj(p'_{i'}) G_{i'} + (Σ-part) + (Y-part) + (commutators)` (`sesq_statFormB_split`), from the rows on `q`
(`capply_qField`): the main residual `Aeᵢ + ∂*·Σᵢ` gives the `A`-part (`gA`) and the `Σ`-part (`sigTerm`, with the lattice
tensors `Sᵢ(x) = Σᵢ(τ_x ω)`).
-/

@[expose] public section

open scoped ComplexConjugate Matrix

namespace QD.PHomresp


variable {M : ℕ} {sol : UpperSolMap M} {E J : ℝ} {ω : Input M} {Λ : Finset Site}

open QD.Lib.StatField

/-- The `Y`-part. -/
noncomputable def yTerm (Λ : Finset Site) (r : ℝ) (Ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (Y : Fin 3 → Input M → Option (Fin 3) → ℝ) (ω : Input M)
    (p' : CField) : ℂ :=
  ∑ x ∈ Λ, ∑ c, conj (p' x c) * ∑ i, psiD r Ψ i x * (Y i (inputShift x ω) c : ℂ)

/-- The commutator part. -/
noncomputable def commTerm (Λ : Finset Site) (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (r : ℝ) (Ψ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (v w : Fin 3 → Input M → ℝ) (p' : CField) : ℂ :=
  ∑ x ∈ Λ, ∑ c, conj (p' x c) * ∑ i, commC sol E J ω (psiD r Ψ i) (liftField (ptOf v w i) ω) x c

/-- The lattice tensors `Sᵢ(x) = Σᵢ(τ_x ω)`. -/
def sigLat (Sig : Fin 3 → Input M → Fin 3 → Fin 3 → ℝ) (ω : Input M) : Fin 3 → Site → Fin 3 → Fin 3 → ℝ :=
  fun i x => Sig i (inputShift x ω)

lemma mulVec_single_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i i' : Fin 3) : (A *ᵥ Pi.single i 1) i' = A i' i := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

lemma tensorDiv_lat (Sig : Fin 3 → Input M → Fin 3 → Fin 3 → ℝ) (i i' : Fin 3) (x : Site) :
    tensorDiv inputShift (Sig i) (inputShift x ω) i' =
      ∑ k, (sigLat Sig ω i (x - coordVec k) k i' - sigLat Sig ω i x k i') := by
  simp only [tensorDiv, sigLat, shift_shift, sub_eq_add_neg]

lemma qField_supp {r : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (Vc Wc : Fin 3 → Site → ℝ) (hvan : ∀ x i, psiD r Ψ i x ≠ 0 → IsInner Λ x) :
    ∀ x ∉ Λ, ∀ c, qField r Ψ Vc Wc x c = 0 := fun x hx c => Finset.sum_eq_zero fun i _ => by
  have : psiD r Ψ i x = 0 := by
    by_contra h
    exact hx (hvan x i h).1
  rw [this, zero_mul]

/-- **The split of the stationary form against `q`.** -/
theorem sesq_statFormB_split {R : ℕ} (hs : ∀ x a y b, statKernel sol E J ω x a y b = statKernel sol E J ω y b x a)
    (hrange : ∀ x a y b, (R : ℝ) < (supDist x y : ℝ) → statKernel sol E J ω x a y b = 0)
    (hcov : ∀ z x a y b, statKernel sol E J (inputShift z ω) x a y b = statKernel sol E J ω (x + z) a (y + z) b)
    (r : ℝ) (Ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (v w : Fin 3 → Input M → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (Sig : Fin 3 → Input M → Fin 3 → Fin 3 → ℝ) (Y : Fin 3 → Input M → Option (Fin 3) → ℝ)
    (hres : ∀ i ω' c, statApply sol E J (ptOf v w i) ω' c = mainRes A Sig i ω' c + Y i ω' c)
    (hvan : ∀ x i, psiD r Ψ i x ≠ 0 → IsInner Λ x) (p' : CField) (hp' : ∀ x ∉ Λ, ∀ c, p' x c = 0) :
    sesq (statFormB sol E J ω) p' (qField r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω)) =
      (∑ x ∈ Λ, ∑ i', conj (p' x (some i')) * gA A r Ψ i' x) + sigTerm Λ r Ψ (sigLat Sig ω) p' +
        yTerm Λ r Ψ Y ω p' + commTerm Λ sol E J ω r Ψ v w p' := by
  rw [sesq_statFormB_eq hs hp' (qField_supp _ _ hvan)]
  simp only [capply_qField hrange hcov r Ψ v w A Sig Y hres]
  unfold sigTerm yTerm commTerm
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib, Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
  simp only [mainRes]
  simp only [Finset.sum_add_distrib, mul_add, gA, Finset.mul_sum, mulVec_single_apply, tensorDiv_lat]
  push_cast
  simp only [zero_add, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
    Complex.star_def]
  simp only [mul_assoc, mul_comm, mul_left_comm]
  ring

end QD.PHomresp
