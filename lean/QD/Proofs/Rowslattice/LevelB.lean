module

public import QD.Proofs.Rowslattice.KappaB
public import QD.Proofs.Rowslattice.DofB

/-!
# Proposition 18.2, piece (b) at one level: the bound at every point from `goodSet`, the limit coefficients and the derivatives

proof of Proposition 18.2. `point_bound` is `observed_le_of_goodSet` with its coefficient hypothesis `hκ` discharged:
* `Cont4`: the conclusion of x.rows-continuum (4) at one test (the derivative bounds of `Ψ` in `κ` and in `D`, constant `K`, for
  `Re κ ≥ θ`), giving `RowSolDeriv` (`rowSolDeriv_of_cont4`) and `‖Ψ‖ ≤ K` (`norm_rowSolutionPair_le`);
* the matrices: the target's `D` and the mesh matrix `Dof E'` are each within `e₀` of `(2v_*/ρ_M) a_M` at their energies ((17.6)),
  and `(a_M, ρ_M)` moves by at most `eₑ` between energies at distance `≤ r^{-10}` ((17.7)), so `matOpNorm_diffusionMatrixJ_sub_le`
  bounds `‖Dof E' - D‖`;
* the parameters: the mesh pair is within `2r^{-20}` of the signed pair (`norm_sub_signedParam_le`), and `Re(r²Δ) ≥ θ` for both.
-/

@[expose] public section

open scoped ComplexConjugate Matrix

namespace QD.Rowslattice

open QD.Lib.ResolventLimit

variable {M : ℕ}

/-- The conclusion of x.rows-continuum (4) at one test `f`, with `θ = J^{-ν₁}` and `K = C J^{6ν₁}` there. -/
def Cont4 (lo hi θ K : ℝ) (f : R3 → ℝ) : Prop :=
  ∀ D : Matrix (Fin 3) (Fin 3) ℝ, D.IsSymm → IsLoewnerBetween lo hi D →
  ∀ κ : ℂ, θ ≤ κ.re → ∀ u : R3,
    DifferentiableAt ℝ (rowSolution D κ f) u ∧
    DifferentiableAt ℂ (fun κ' => rowSolution D κ' f u) κ ∧
    ‖rowSolution D κ f u‖ + ‖fderiv ℝ (rowSolution D κ f) u‖ + ‖deriv (fun κ' => rowSolution D κ' f u) κ‖ ≤ K ∧
    ∀ W : Matrix (Fin 3) (Fin 3) ℝ, W.IsSymm →
      DifferentiableAt ℝ (fun t : ℝ => rowSolution (D + t • W) κ f u) 0 ∧
      ‖deriv (fun t : ℝ => rowSolution (D + t • W) κ f u) 0‖ ≤ K * matOpNorm W

lemma rowSolDeriv_of_cont4 {lo hi θ K : ℝ} {f : R3 → ℝ} (h : Cont4 lo hi θ K f) (u : R3) :
    RowSolDeriv lo hi θ K f u := by
  intro D hD hDl κ hκ
  obtain ⟨-, h1, h2, h3⟩ := h D hD hDl κ hκ u
  refine ⟨h1, le_trans ?_ h2, h3⟩
  have := norm_nonneg (rowSolution D κ f u)
  have := norm_nonneg (fderiv ℝ (rowSolution D κ f) u)
  linarith

lemma norm_rowSolutionPair_le {lo hi θ K r : ℝ} {f : R3 → ℝ} (h : Cont4 lo hi θ K f) (hK : 0 ≤ K)
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.IsSymm) (hDl : IsLoewnerBetween lo hi D) {z₁ z₂ : ℂ}
    (hθ : IsOppositePair z₁ z₂ → θ ≤ ((r : ℂ) ^ 2 * rowDelta z₁ z₂).re) (u : R3) :
    ‖rowSolutionPair D r z₁ z₂ f u‖ ≤ K := by
  unfold rowSolutionPair
  by_cases ho : IsOppositePair z₁ z₂
  · rw [ite_eq_left ho]
    obtain ⟨-, -, h2, -⟩ := h D hD hDl _ (hθ ho) u
    have := norm_nonneg (fderiv ℝ (rowSolution D ((r : ℂ) ^ 2 * rowDelta z₁ z₂) f) u)
    have := norm_nonneg (deriv (fun κ' => rowSolution D κ' f u) ((r : ℂ) ^ 2 * rowDelta z₁ z₂))
    linarith
  · rw [ite_eq_right ho, norm_zero]
    exact hK

lemma norm_sub_signedParam_le {z w : ℂ} {ρ : ℝ} (h1 : |w.re - z.re| ≤ ρ) (h2 : |w.im - (|z.im|)| ≤ ρ) :
    ‖z - M13.signedParam (upOf z) w‖ ≤ 2 * ρ := by
  have e1 : ‖z - M13.signedParam (upOf z) w‖ =
      ‖M13.signedParam (upOf z) (upperOf z) - M13.signedParam (upOf z) w‖ := by rw [signedParam_upperOf]
  rw [e1, norm_signedParam_sub]
  refine (norm_sub_le_re_im _ _).trans ?_
  rw [upperOf_re, upperOf_im, abs_sub_comm, abs_sub_comm |z.im|]
  linarith

lemma re_r2_rowDelta {r : ℝ} {z₁ z₂ : ℂ} {η : ℝ} (ho : IsOppositePair z₁ z₂) (h₁ : |z₁.im| = η) (h₂ : |z₂.im| = η) :
    ((r : ℂ) ^ 2 * rowDelta z₁ z₂).re = r ^ 2 * η := by
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, re_rowDelta ho, h₁, h₂]
  ring

/-- **Piece (b) at one point** of the assertion: the bound by the total mesh error. -/
lemma point_bound {h : Mat M} {r J ν₁ a b η₀ ε δ ηl θ F K Lb lo hi e₀ eₑ ρlo Ka m : ℝ} {S W : Finset Site}
    {Lf : List (R3 → ℝ)} {Dof : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {aM : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ρM : ℝ → ℝ}
    (hh : h ∈ goodSet M (meshQ r J ν₁ (energyMesh a b r) S W Lf Dof) ((r ^ 2)⁻¹) η₀ ε a b δ S)
    (hr : 2 ≤ r) (hJ : 1 ≤ J) (hν₁ : 0 < ν₁) (hab : a ≤ b) (hη₀ : 0 < η₀)
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ)
    {E : ℝ} (hE : E ∈ Set.Icc a b) {z₁ z₂ : ℂ} (hpair : IsRowPair r J ν₁ E z₁ z₂)
    (hηl : 0 < ηl) (hηl' : ηl + (r ^ 20)⁻¹ ≤ (r ^ 2)⁻¹ * J ^ (-ν₁)) (hθ : θ ≤ r ^ 2 * ηl)
    {f : R3 → ℝ} (hf : f ∈ Lf) (hfF : ∀ w, ‖(((sampleScaled r f w : ℝ)) : ℂ)‖ ≤ F)
    (hW : ∀ w ∉ W, (((sampleScaled r f w : ℝ)) : ℂ) = 0) {x y : Site} (hx : x ∈ S) (hy : y ∈ S)
    (hc4 : Cont4 lo hi θ K f) (hK : 0 ≤ K)
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hDs : D.IsSymm) (hDl : IsLoewnerBetween lo hi D)
    (hDe : matOpNorm (D - diffusionMatrixOf (vStarReal E) (ρM E) (aM E)) ≤ e₀)
    (hDof : ∀ E' ∈ Set.Icc a b, (Dof E').IsSymm ∧ IsLoewnerBetween lo hi (Dof E') ∧
      matOpNorm (Dof E' - diffusionMatrixOf (vStarReal E') (ρM E') (aM E')) ≤ e₀)
    (hen : ∀ E' ∈ Set.Icc a b, |E - E'| ≤ (r ^ 10)⁻¹ → matOpNorm (aM E' - aM E) + |ρM E' - ρM E| ≤ eₑ)
    (hlo : 0 < ρlo) (hρ : ∀ E' ∈ Set.Icc a b, ρlo ≤ ρM E') (ha : matOpNorm (aM E) ≤ Ka) (hm : 0 < m)
    (hmE : ∀ E' ∈ Set.Icc a b, m ≤ 4 - E' ^ 2)
    (hlag : ∀ E' ∈ Set.Icc a b, ∃ B₁ B₂ : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ E' x y B₁ ∧
      IsBoundaryBlock Φ E' y x B₂ ∧ matOpNorm ((2 * Complex.I)⁻¹ • (B₁ - B₂ᴴ)) ≤ Lb)
    {Bxy Byx : Matrix (Fin M) (Fin M) ℂ} (hBxy : IsBoundaryBlock Φ E x y Bxy) (hByx : IsBoundaryBlock Φ E y x Byx) :
    matOpNorm (((r : ℂ) ^ 2)⁻¹ • siteBlock M (Φ (fun s => ((s : ℂ) - z₂)⁻¹) ∘L
        siteMultiplier M (fun w => (((sampleScaled r f w : ℝ)) : ℂ)) ∘L Φ (fun s => ((s : ℂ) - z₁)⁻¹)) x y -
        rowSolutionPair D r z₁ z₂ f (r⁻¹ • Site.toE x) • ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ))) ≤
      ε + (r ^ 2)⁻¹ * (M * ((W.card * M : ℝ) * (F * ((4 * (r ^ 20)⁻¹) * (ηl⁻¹ ^ 3))))) +
        (K * (r ^ 2 * (2 * (r ^ 20)⁻¹)) +
          K * (e₀ + e₀ + (2 / ρlo * eₑ + 2 * Ka * ((r ^ 10)⁻¹ / √m / ρlo + eₑ / ρlo ^ 2)))) * (Lb + δ) +
        K * (M * ((r ^ 10)⁻¹ * (η₀⁻¹ * η₀⁻¹))) + K * δ := by
  obtain ⟨η, hη, hz₁, hz₂, hp, hη₁, hη₂⟩ := hpair
  have hr0 : 0 < r := by linarith
  have hηlη : ηl + (r ^ 20)⁻¹ ≤ η := by
    refine hηl'.trans ?_
    rw [inv_mul_le_iff₀ (by positivity)]
    exact hη₁
  have hηl0 : ηl ≤ η := by have : (0 : ℝ) < (r ^ 20)⁻¹ := by positivity
                           linarith
  have hθη : θ ≤ r ^ 2 * η := hθ.trans (by gcongr)
  have hΨ := norm_rowSolutionPair_le hc4 hK hDs hDl (r := r)
    (fun ho => by rw [re_r2_rowDelta ho hz₁ hz₂]; exact hθη) (r⁻¹ • Site.toE x)
  have hd := rowSolDeriv_of_cont4 hc4 (r⁻¹ • Site.toE x)
  have he₂ : 0 ≤ K * (r ^ 2 * (2 * (r ^ 20)⁻¹)) +
      K * (e₀ + e₀ + (2 / ρlo * eₑ + 2 * Ka * ((r ^ 10)⁻¹ / √m / ρlo + eₑ / ρlo ^ 2))) := by
    have he₀ : 0 ≤ e₀ := (by unfold matOpNorm; exact norm_nonneg _ : (0 : ℝ) ≤ matOpNorm _).trans hDe
    have heₑ : 0 ≤ eₑ := (add_nonneg (by unfold matOpNorm; exact norm_nonneg _) (abs_nonneg _)).trans
      (hen E hE (by rw [sub_self, abs_zero]; positivity))
    have hKa : 0 ≤ Ka := (by unfold matOpNorm; exact norm_nonneg _ : (0 : ℝ) ≤ matOpNorm _).trans ha
    positivity
  refine observed_le_of_goodSet hh hr hJ hν₁ hab hη₀ hΦ hE hη hz₁ hz₂ hp hη₁ hη₂ hηl hηlη hf hfF hW hx hy hΨ
    (fun E' hE' hEE' w₁ w₂ hw hw' hwη hw₁r hw₂r => ?_) he₂ hlag hBxy hByx
  obtain ⟨hDs', hDl', hDe'⟩ := hDof E' hE'
  have hDD := matOpNorm_diffusionMatrixJ_sub_le hDe hDe' (hen E' hE' hEE') hlo (hρ E hE) (hρ E' hE') ha hm (hmE E hE)
    (hmE E' hE')
  have hDD' : matOpNorm (Dof E' - D) ≤ e₀ + e₀ + (2 / ρlo * eₑ + 2 * Ka * ((r ^ 10)⁻¹ / √m / ρlo + eₑ / ρlo ^ 2)) := by
    refine hDD.trans ?_
    have hKa : 0 ≤ Ka := (by unfold matOpNorm; exact norm_nonneg _ : (0 : ℝ) ≤ matOpNorm _).trans ha
    rw [abs_sub_comm] at hEE'
    gcongr
  have hw₁η : ηl ≤ w₁.im := by
    have := (abs_le.1 hwη).1
    linarith
  exact norm_kappa_sub_le hd hK hDs hDs' hDl hDl' hDD' hz₁ hz₂ hη hw hw' hθη (hθ.trans (by gcongr))
    (norm_sub_signedParam_le hw₁r (by rw [hz₁]; exact hwη))
    (norm_sub_signedParam_le hw₂r (by rw [hz₂, ← hw']; exact hwη))

end QD.Rowslattice
