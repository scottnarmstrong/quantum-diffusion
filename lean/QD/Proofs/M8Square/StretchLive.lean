module

public import QD.Proofs.M8Square.StretchPack
public import QD.Proofs.M8Square.ClausePath

/-!
# Lemma 13.10: the free path stays in the set of the stop up to the clause stop
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Matrix

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.BranchSel

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type}

lemma clausePath_eq_freePath {S : Matrix Λ Λ ℝ} {ℓ ℓin : ℝ} {W' What : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    {Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ω : Ω} (hoff : ∀ i t, W' i t ω = What i t ω) (sa : ℝ)
    (t : ℝ≥0) : clausePath S ℓ ℓin W' What Ytilde sa t ω = freePath S ℓ ℓin What Ytilde sa t ω := by
  simp only [clausePath, freePath, Real.toNNReal_coe, hermitianBM, hoff]

lemma continuous_freePath {S : Matrix Λ Λ ℝ} {ℓ ℓin : ℝ} {W' What : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    {Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ω : Ω} (hoff : ∀ i t, W' i t ω = What i t ω)
    (hWc : ∀ i, Continuous fun t => W' i t ω) (sa : ℝ) :
    Continuous fun t : ℝ≥0 => freePath S ℓ ℓin What Ytilde sa t ω := by
  simp only [freePath, hermitianBM, ← hoff]
  exact (continuous_finsetSum _ fun _ _ => (Complex.continuous_ofReal.comp (hWc _)).smul continuous_const).add
    continuous_const

/-- **The free path stays in the set of the stop up to the clause stop** (see the module docstring). -/
theorem freePath_mem_stretchF (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin A' : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ}
    (hL : 1 ≤ ℓin) (hCq : 0 ≤ Cpr * qin * ℓin) (hq : 0 ≤ qin) (hη : ∀ j, 0 < M8.eta ℓ j)
    (hη1 : ∀ j ≤ M8.jFin ℓ ℓin, M8.eta ℓ j ≤ 1) (hEA : |√(M8.finTime ℓ) * E| ≤ A') (hA2 : A' < 2) (hμ : μ ≤ 3) {n : ℕ}
    (hRb : M8.radius ℓin + ℓin ^ (-0.01 : ℝ) ≤ M8.radius ℓin ^ 2)
    (hRi : (M8.radius ℓin ^ 2)⁻¹ ≤ (M8.radius ℓin)⁻¹ - ℓin ^ (-0.01 : ℝ))
    (hlog : Real.log ((n : ℝ) + M) ≤ M8.radius ℓin) (hθ : ℓin ^ (-0.01 : ℝ) ≤ (M8.radius ℓin ^ 2)⁻¹ / 10)
    {sa sb : ℝ≥0} (hb1 : (sb : ℝ) ≤ 1)
    (hhn : ∀ j ≤ M8.jFin ℓ ℓin, ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → heightLength (1 - u) (M8.eta ℓ j) ≤ n)
    (hhL : ∀ j ≤ M8.jFin ℓ ℓin, ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → ℓin / 2 ≤ heightLength (1 - u) (M8.eta ℓ j))
    (hFc : IsClosed (stretchF (Λ := Λ) (M := M) c E ℓ ℓin μ n sa sb))
    {What W' : LatticeDirection M → ℝ≥0 → Ω → ℝ} {Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ω : Ω}
    (hoff : ∀ i t, W' i t ω = What i t ω) (hWc : ∀ i, Continuous fun t => W' i t ω)
    (hYH : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian)
    (hinit : M8.InitialEstimate (walkMatrix c Λ) 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs
      (hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin)))
    (hg : ∀ j ≤ M8.jFin ℓ ℓin, IsUpperSolution (hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin)) (walkMatrix c Λ)
      (M8.startTime ℓin) (M8.param E ℓ j)
      (branchSel (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin))))
    {τω : ℝ≥0} (hτb : τω ≤ sb)
    (hcl : ∀ u : ℝ≥0, sa ≤ u → u < τω → clauseW c 𝒬 E ℓ ℓin μ qpol qstar W' What Ytilde sa u ω)
    (hstart : ((sa : ℝ), (M8.comparisonPath ℓ ℓin (hatPath (walkMatrix c Λ) What ω) (Ytilde ω) sa :
        Λ × Fin M → Λ × Fin M → ℂ),
      (hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) ∈ stretchF c E ℓ ℓin μ n sa sb) :
    ∀ t : ℝ≥0, sa ≤ t → t ≤ τω → ((t : ℝ), (freePath (walkMatrix c Λ) ℓ ℓin What Ytilde sa t ω :
        Λ × Fin M → Λ × Fin M → ℂ),
      (hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) ∈ stretchF c E ℓ ℓin μ n sa sb := by
  have hH₀ : hermitianBM (walkMatrix c Λ) W' (M8.startTime ℓin).toNNReal ω =
      hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin) := by
    simp only [hatPath, hermitianBM, hoff]
  have hbefore : ∀ t : ℝ≥0, sa ≤ t → t < τω → ((t : ℝ), (freePath (walkMatrix c Λ) ℓ ℓin What Ytilde sa t ω :
        Λ × Fin M → Λ × Fin M → ℂ),
      (hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) ∈
        stretchF c E ℓ ℓin μ n sa sb := fun t hst htτ => by
    have h := hcl t hst htτ
    rw [clauseW, hH₀, clausePath_eq_freePath hoff] at h
    have hHt : (freePath (walkMatrix c Λ) ℓ ℓin What Ytilde sa t ω).IsHermitian :=
      (isHermitian_hermitianBM _ What _ ω).add ((isHermitian_comparisonPath hL
        (fun _ => isHermitian_hermitianBM _ What _ ω) hYH sa).sub (isHermitian_hermitianBM _ What _ ω))
    exact hF_stretchF hstab hc0 hc1 hbox hc hdeg hM hL hCq hq hη hη1 hEA hA2 hμ hRb hRi hlog hθ hb1 hhn hhL t _ _ _ hst
      (NNReal.coe_lt_coe.2 (htτ.trans_le hτb)) hHt (isHermitian_hermitianBM _ What _ ω) hinit hg h
  intro t hst htτ
  rcases htτ.lt_or_eq with hlt | rfl
  · exact hbefore t hst hlt
  rcases hst.lt_or_eq with hlt' | rfl
  · have hcont : Continuous fun t : ℝ≥0 => ((t : ℝ), (freePath (walkMatrix c Λ) ℓ ℓin What Ytilde sa t ω :
        Λ × Fin M → Λ × Fin M → ℂ),
        (hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) :=
      NNReal.continuous_coe.prodMk ((continuous_freePath hoff hWc sa).prodMk continuous_const)
    have hmem : t ∈ closure (Ico sa t) := by
      rw [closure_Ico hlt'.ne]
      exact right_mem_Icc.2 hlt'.le
    have h := map_mem_closure hcont hmem (t := stretchF c E ℓ ℓin μ n sa sb) fun u hu => hbefore u hu.1 hu.2
    rw [hFc.closure_eq] at h
    exact h
  · rw [freePath_start]
    exact hstart

end QD.M8Square
