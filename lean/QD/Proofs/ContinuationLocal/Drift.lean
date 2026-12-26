module

public import QD.Proofs.ContinuationLocal.Second
public import QD.Proofs.ContinuationLocal.UCurve
public import QD.Proofs.ContinuationLocal.DriftAlgebra
public import QD.Proofs.ContinuationLocal.Identity

/-!
# Lemma 11.3, Step 1: zero sums of the root drift of `C°_{τ'}`

The drift of the state `(v, 𝒴)` at the root `b` is the velocity in the root variation `u`
plus half the accelerations along `H + tV_ι`, `ι ∈ 𝒜(b)`. The zero sums hold along each of these curves, so the first and second
order cancellations give the zero sums of the root drift of `C°_{τ'}`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix ComplexConjugate
open QD.Lib.TraceCalculus QD.Lib.ContinuationMap

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The Itô drift cancels once the first-order and the second-order cancellations hold. -/
lemma itoRootDrift_zero {E F κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Φ : E → F) (L : F →L[ℝ] ℂ) (p d e : E) (A : Finset κ) (q a : κ → E)
    (hι : ∀ ι ∈ A, L (fderiv ℝ (fderiv ℝ Φ) p (q ι) (q ι) + fderiv ℝ Φ p (a ι)) = 0)
    (he : L (fderiv ℝ Φ p e) = 0) (hd : d = e + (1 / 2 : ℝ) • ∑ ι ∈ A, a ι) :
    L (M7.itoRootDrift Φ p d A q) = 0 := by
  have h : L (M7.itoRootDrift Φ p d A q) = L (fderiv ℝ Φ p e) +
      (1 / 2 : ℝ) • ∑ ι ∈ A, L (fderiv ℝ (fderiv ℝ Φ) p (q ι) (q ι) + fderiv ℝ Φ p (a ι)) := by
    simp only [M7.itoRootDrift, hd, map_add, map_smul, map_sum, Finset.sum_add_distrib, smul_add]
    abel
  rw [h, he, Finset.sum_eq_zero hι, smul_zero, add_zero]

/-- The algebra of the continued drift: `𝓡(A + ½∑Y + δ∑ N S 𝓡 N)𝓡' = 𝓡A𝓡' + ½∑(2δ 𝓡 N S 𝓡 N 𝓡' + 𝓡 Y 𝓡')`. -/
lemma cont_drift_algebra {κ : Type*} (T : Finset κ) (R R' A C : Matrix Λ Λ ℂ) (N Y : κ → Matrix Λ Λ ℂ) (δ : ℝ) :
    R * (A + (1 / 2 : ℝ) • ∑ ι ∈ T, Y ι + (δ : ℂ) • ∑ ι ∈ T, N ι * C * R * N ι) * R' =
      R * A * R' + (1 / 2 : ℝ) • ∑ ι ∈ T, (((2 * δ : ℝ) : ℂ) • (R * N ι * C * R * N ι * R') + R * Y ι * R') := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    Finset.smul_sum, Finset.sum_add_distrib, smul_add, Matrix.mul_assoc, ← Complex.coe_smul]
  push_cast
  have hc : (1 / 2 : ℂ) * (2 * (δ : ℂ)) = δ := by ring
  simp only [smul_smul, hc]
  abel

/-- The drift of the state at the root `b`: the velocity in the root variation plus half the accelerations along the
directions of `b`. -/
theorem contPointRootDrift_eq (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x) (s s' : ℝ)
    (z₁ z₂ : ℂ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₁ g₂ : Λ → ℂ) (b : Root Λ) {φ₁ φ₂ : State Λ M → Λ → ℂ}
    {Ψ₁ Ψ₂ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ}
    (hF₁ : ShiftFormulas (S - s • S) (rootMatrix S b) z₁ φ₁ Ψ₁ (baseState H)) (h0₁ : φ₁ (baseState H) = g₁)
    (hF₂ : ShiftFormulas (S - s • S) (rootMatrix S b) z₂ φ₂ Ψ₂ (baseState H)) (h0₂ : φ₂ (baseState H) = g₂)
    (hX : IsUnit (1 - ((s' - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)ᴴ *
      cplx S))) :
    M7.contPointRootDrift S s s' (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)ᴴ b =
      ((2 * Complex.I)⁻¹ • (fderiv ℝ φ₁ (baseState H) (1, 0) - star (fderiv ℝ φ₂ (baseState H) (1, 0))),
        Matrix.of.symm (contFactorLeft S (s' - s) (Matrix.of (pairConjL (Ψ₁ (baseState H)) (Ψ₂ (baseState H)))) *
          (Matrix.of (pairConjL (Ψ₁ (baseState H)) (fderiv ℝ Ψ₂ (baseState H) (1, 0)) +
              pairConjL (fderiv ℝ Ψ₁ (baseState H) (1, 0)) (Ψ₂ (baseState H))) -
            Matrix.of (pairConjL (Ψ₁ (baseState H)) (Ψ₂ (baseState H))) * cplx (rootMatrix S b) *
              Matrix.of (pairConjL (Ψ₁ (baseState H)) (Ψ₂ (baseState H)))) *
          contFactorRight S (s' - s) (Matrix.of (pairConjL (Ψ₁ (baseState H)) (Ψ₂ (baseState H)))))) +
      (1 / 2 : ℝ) • ∑ ι ∈ M7.directionSet b,
        pairAcc S s s' φ₁ φ₂ Ψ₁ Ψ₂ (baseState H) (0, Matrix.of.symm (direction S ι)) := by
  obtain ⟨e₁, t₁, fu₁, Fu₁, f₁⟩ := formulas_base hF₁ h0₁
  obtain ⟨e₂, t₂, fu₂, Fu₂, f₂⟩ := formulas_base hF₂ h0₂
  set x₀ := baseState H with hx₀
  set G₁ := shiftedResolvent H S s z₁ g₁ with hG₁
  set Ĝ₂ := shiftedResolvent H S s z₂ g₂ with hĜ₂
  set P := rootMatrix S b with hP
  have e₁' : Ψ₁ x₀ = Matrix.of.symm G₁ := e₁
  have e₂' : Ψ₂ x₀ = Matrix.of.symm Ĝ₂ := e₂
  have hpc : pairConjL (Ψ₁ x₀) (Ψ₂ x₀) = Matrix.of.symm (twoRes G₁ Ĝ₂ᴴ) := by
    rw [pairConjL_apply, e₁', e₂']
    rfl
  have hXo : Matrix.of (pairConjL (Ψ₁ x₀) (Ψ₂ x₀)) = twoRes G₁ Ĝ₂ᴴ := by rw [hpc]; rfl
  have hmem : (s, pairConjL (Ψ₁ x₀) (Ψ₂ x₀)) ∈ contSet S s' := by
    simp only [contSet, Set.mem_ofPred_eq, hpc]
    exact hX
  have hswap := fun δ X h => continuation_swap (n := Λ) S δ X h
  set w : CubeDirection Λ M → State Λ M := fun ι => (0, Matrix.of.symm (direction S ι)) with hw
  -- the second derivatives of the two resolvents
  set f2₁ : CubeDirection Λ M → Λ → ℂ := fun ι => fderiv ℝ (fderiv ℝ φ₁) x₀ (w ι) (w ι) with hf2₁
  set f2₂ : CubeDirection Λ M → Λ → ℂ := fun ι => fderiv ℝ (fderiv ℝ φ₂) x₀ (w ι) (w ι) with hf2₂
  set D₁ : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ι =>
    Matrix.of (fderiv ℝ (fderiv ℝ Ψ₁) x₀ (w ι) (w ι)) with hD₁
  set D₂ : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ι =>
    Matrix.of (fderiv ℝ (fderiv ℝ Ψ₂) x₀ (w ι) (w ι)) with hD₂
  set U₁ := Matrix.of (fderiv ℝ Ψ₁ x₀ (1, 0)) with hU₁
  set U₂ := Matrix.of (fderiv ℝ Ψ₂ x₀ (1, 0)) with hU₂
  have g₁t : ∀ ι, f2₁ ι = traceSolve S s G₁ *ᵥ ((2 : ℝ) • siteTraces (G₁ * modDirection S s G₁ (direction S ι) * G₁ *
      modDirection S s G₁ (direction S ι) * G₁)) := fun ι => (f₁ (direction S ι)).2.2.1
  have g₂t : ∀ ι, f2₂ ι = traceSolve S s Ĝ₂ *ᵥ ((2 : ℝ) • siteTraces (Ĝ₂ * modDirection S s Ĝ₂ (direction S ι) * Ĝ₂ *
      modDirection S s Ĝ₂ (direction S ι) * Ĝ₂)) := fun ι => (f₂ (direction S ι)).2.2.1
  have hfu₁ : fderiv ℝ φ₁ x₀ (1, 0) = -(traceSolve S s G₁ *ᵥ siteTraces (G₁ * orbDiag (cplx P *ᵥ siteTraces G₁) * G₁)) := by
    rw [fu₁, ← t₁]
  have hfu₂ : fderiv ℝ φ₂ x₀ (1, 0) = -(traceSolve S s Ĝ₂ *ᵥ siteTraces (Ĝ₂ * orbDiag (cplx P *ᵥ siteTraces Ĝ₂) * Ĝ₂)) := by
    rw [fu₂, ← t₂]
  obtain ⟨rt₁, rd₁⟩ := rootGenerator S hS hsymm s G₁ b _ hfu₁ f2₁ g₁t
  obtain ⟨rt₂, rd₂⟩ := rootGenerator S hS hsymm s Ĝ₂ b _ hfu₂ f2₂ g₂t
  have h₁ : rootDrift S s G₁ b = U₁ + (1 / 2 : ℝ) • ∑ ι ∈ M7.directionSet b, D₁ ι := by
    rw [rd₁, hU₁, Fu₁, ← t₁]
    congr 2
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [hD₁]
    exact (congrArg Matrix.of (f₁ (direction S ι)).2.2.2).symm
  have h₂ : rootDrift S s Ĝ₂ b = U₂ + (1 / 2 : ℝ) • ∑ ι ∈ M7.directionSet b, D₂ ι := by
    rw [rd₂, hU₂, Fu₂, ← t₂]
    congr 2
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [hD₂]
    exact (congrArg Matrix.of (f₂ (direction S ι)).2.2.2).symm
  have hpair := pairRootDrift_eq S hS hsymm s G₁ Ĝ₂ b U₁ U₂ D₁ D₂ h₁ h₂
  dsimp only at hpair
  have d₁ : ∀ ι, fderiv ℝ Ψ₁ x₀ (w ι) = Matrix.of.symm (-(G₁ * modDirection S s G₁ (direction S ι) * G₁)) :=
    fun ι => (f₁ (direction S ι)).2.1
  have d₂ : ∀ ι, fderiv ℝ Ψ₂ x₀ (w ι) = Matrix.of.symm (-(Ĝ₂ * modDirection S s Ĝ₂ (direction S ι) * Ĝ₂)) :=
    fun ι => (f₂ (direction S ι)).2.1
  set R := contFactorLeft S (s' - s) (twoRes G₁ Ĝ₂ᴴ) with hR
  set R' := contFactorRight S (s' - s) (twoRes G₁ Ĝ₂ᴴ) with hR'
  obtain ⟨N, hN⟩ : ∃ N : CubeDirection Λ M → Matrix Λ Λ ℂ, ∀ ι, N ι = pairNoise S s G₁ Ĝ₂ᴴ ι := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : CubeDirection Λ M → Matrix Λ Λ ℂ, ∀ ι, Y ι = twoRes G₁ (D₂ ι)ᴴ +
      twoRes (-(G₁ * modDirection S s G₁ (direction S ι) * G₁)) (-(Ĝ₂ * modDirection S s Ĝ₂ (direction S ι) * Ĝ₂))ᴴ +
      (twoRes (-(G₁ * modDirection S s G₁ (direction S ι) * G₁)) (-(Ĝ₂ * modDirection S s Ĝ₂ (direction S ι) * Ĝ₂))ᴴ +
        twoRes (D₁ ι) Ĝ₂ᴴ) := ⟨_, fun _ => rfl⟩
  have hNι : ∀ ι, Matrix.of (pairConjL (Ψ₁ x₀) (fderiv ℝ Ψ₂ x₀ (w ι)) + pairConjL (fderiv ℝ Ψ₁ x₀ (w ι)) (Ψ₂ x₀)) =
      N ι := by
    intro ι
    rw [hN, d₁, d₂, e₁', e₂', ← Matrix.of_add_of, of_pairConjL, of_pairConjL]
    simp only [Equiv.apply_symm_apply, pairNoise]
    rw [resolventNoise_conjTranspose, add_comm]
    rfl
  have hYι : ∀ ι, Matrix.of (pairConjL (Ψ₁ x₀) (fderiv ℝ (fderiv ℝ Ψ₂) x₀ (w ι) (w ι)) +
      pairConjL (fderiv ℝ Ψ₁ x₀ (w ι)) (fderiv ℝ Ψ₂ x₀ (w ι)) +
      (pairConjL (fderiv ℝ Ψ₁ x₀ (w ι)) (fderiv ℝ Ψ₂ x₀ (w ι)) +
        pairConjL (fderiv ℝ (fderiv ℝ Ψ₁) x₀ (w ι) (w ι)) (Ψ₂ x₀))) = Y ι := by
    intro ι
    rw [hY, d₁, d₂, e₁', e₂', ← Matrix.of_add_of, ← Matrix.of_add_of, ← Matrix.of_add_of]
    simp only [of_pairConjL, Equiv.apply_symm_apply]
    rfl
  have hacc : ∀ ι, (pairAcc S s s' φ₁ φ₂ Ψ₁ Ψ₂ x₀ (w ι)).2 = Matrix.of.symm
      (((2 * (s' - s) : ℝ) : ℂ) • (R * N ι * cplx S * R * N ι * R') + R * Y ι * R') := by
    intro ι
    simp only [pairAcc]
    rw [fderiv_fderiv_contMap S s' hswap _ hmem, fderiv_contMap S s' hswap _ hmem]
    dsimp only
    rw [hNι, hYι, hXo, Complex.ofReal_zero, zero_smul, sub_zero]
    rfl
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, pairAcc]
    change traceGap (rootTraceDrift S s G₁ b) (rootTraceDrift S s Ĝ₂ᴴ b) =
      (2 * Complex.I)⁻¹ • (fderiv ℝ φ₁ x₀ (1, 0) - star (fderiv ℝ φ₂ x₀ (1, 0))) +
        (1 / 2 : ℝ) • ∑ ι ∈ M7.directionSet b, (2 * Complex.I)⁻¹ • (f2₁ ι - star (f2₂ ι))
    rw [rootTraceDrift_conjTranspose, rt₁, rt₂, traceGap_eq_smul]
    simp only [star_add, star_smul, star_trivial, star_sum]
    simp only [smul_sub, smul_add, Finset.smul_sum, Finset.sum_sub_distrib, ← Complex.coe_smul, smul_smul,
      mul_comm (2 * Complex.I)⁻¹]
    abel
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum]
    rw [Finset.sum_congr rfl fun ι _ => hacc ι]
    have hU : Matrix.of (pairConjL (Ψ₁ x₀) (fderiv ℝ Ψ₂ x₀ (1, 0)) + pairConjL (fderiv ℝ Ψ₁ x₀ (1, 0)) (Ψ₂ x₀)) =
        twoRes G₁ U₂ᴴ + twoRes U₁ Ĝ₂ᴴ := by
      rw [← Matrix.of_add_of, of_pairConjL, of_pairConjL, e₁', e₂']
      simp only [Equiv.apply_symm_apply]
      rfl
    rw [hU, hXo]
    change Matrix.of.symm (R * (pairRootDrift S s G₁ Ĝ₂ᴴ b + ((s' - s : ℝ) : ℂ) • ∑ ι ∈ M7.directionSet b,
      pairNoise S s G₁ Ĝ₂ᴴ ι * cplx S * R * pairNoise S s G₁ Ĝ₂ᴴ ι) * R') = _
    rw [hpair]
    simp only [← hN, ← hY]
    rw [cont_drift_algebra]
    rfl

end QD.ContinuationLocal
