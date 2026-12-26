module

public import QD.Proofs.Rowslattice.LevelB
public import QD.Proofs.Rowslattice.Support

/-!
# Proposition 18.2, piece (b): the assertion of the proposition at one level and one calculus

proof of Proposition 18.2. `level_assertion` is the part of the assertion of `QD.Rowslattice.Stmt` after
`∀ Φ, IsBorelCalculus … → ∀ j, IsLevelOf … →`, for a matrix `h` of `goodSet` (sites `S = siteBall (C_supp r)`, multiplier support
`W = siteBall (r J^{ν₁})`, `F = J^{ν₁}`), from:
* Proposition 17.2: the limit coefficients `(a_M, ρ_M)` (`IsCoeffLimit`, for the existence of `𝒟_{M,J}(E)`), the (17.6) error `e₀`
  and the
  (17.7) change `eₑ`, `ρ_M ≥ ρlo`, `‖a_M‖ ≤ K_a`;
* x.rows-continuum (2) (Loewner bounds of every `𝒟_{M,J}(E)`) and (4) (`Cont4` for every listed test);
* the matrices `Dof E'` of the mesh (each a `𝒟_{M,J}(E')`);
* the boundary blocks with `‖[Im B]_{xy}‖ ≤ L_b` at every energy (x.lag-event);
* the numerical condition: the total error of `point_bound` is at most `J^{-ν₂/10}`.
-/

@[expose] public section

open scoped ComplexConjugate Matrix

namespace QD.Rowslattice

open QD.Lib.ResolventLimit

variable {M : ℕ}

lemma isSymm_of_isDiffusionMatrixJ {P : MeasureTheory.Measure (Input M)} {sol : UpperSolMap M} {E J : ℝ}
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : IsDiffusionMatrixJ P sol E J D) : D.IsSymm := by
  obtain ⟨A, hA, rfl⟩ := hD
  unfold diffusionMatrixOf
  exact hA.1.smul _

/-- **The assertion at one level and one calculus** on `goodSet`. -/
lemma level_assertion {h : Mat M} {μc : MeasureTheory.Measure Cond} {B : ℝ} {j r : ℕ}
    {ν₁ ν₂ a b η₀ ε δ ηl θ K Lb lo hi e₀ eₑ ρlo Ka m Csupp : ℝ} {Lf : List (R3 → ℝ)}
    {Dof : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {aM : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ρM : ℝ → ℝ}
    (hh : h ∈ goodSet M (meshQ r (lengthJ M B j) ν₁ (energyMesh a b r) (siteBall (Csupp * r))
      (siteBall (r * lengthJ M B j ^ ν₁)) Lf Dof) ((r ^ 2)⁻¹) η₀ ε a b δ (siteBall (Csupp * r)))
    (hr : 2 ≤ (r : ℝ)) (hJ : 1 ≤ lengthJ M B j) (hν₁ : 0 < ν₁) (hab : a ≤ b) (hη₀ : 0 < η₀)
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ)
    (hηl : 0 < ηl) (hηl' : ηl + ((r : ℝ) ^ 20)⁻¹ ≤ ((r : ℝ) ^ 2)⁻¹ * lengthJ M B j ^ (-ν₁))
    (hθ : θ ≤ (r : ℝ) ^ 2 * ηl)
    (hLf : ∀ f ∈ Lf, tsupport f ⊆ Metric.closedBall 0 (lengthJ M B j ^ ν₁) ∧
      (∀ u, ‖f u‖ ≤ lengthJ M B j ^ ν₁) ∧ Cont4 lo hi θ K f) (hK : 0 ≤ K)
    (hlim : ∀ E ∈ Set.Icc a b, IsCoeffLimit μc M B E (aM E) (ρM E))
    (hlimit : ∀ E ∈ Set.Icc a b, ∀ (sol : UpperSolMap M) (A : Matrix (Fin 3) (Fin 3) ℝ),
      IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol →
      IsCoeffMatrixJ (inputLaw μc) sol E (lengthJ M B j) A →
      matOpNorm (diffusionMatrixOf (vStarReal E) (massJ (inputLaw μc) sol E (lengthJ M B j)) A -
        diffusionMatrixOf (vStarReal E) (ρM E) (aM E)) ≤ e₀)
    (hLw : ∀ E ∈ Set.Icc a b, ∀ sol : UpperSolMap M,
      IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol →
      ∀ D : Matrix (Fin 3) (Fin 3) ℝ, IsDiffusionMatrixJ (inputLaw μc) sol E (lengthJ M B j) D →
        IsLoewnerBetween lo hi D)
    (hDof : ∀ E' ∈ Set.Icc a b, (Dof E').IsSymm ∧ IsLoewnerBetween lo hi (Dof E') ∧
      matOpNorm (Dof E' - diffusionMatrixOf (vStarReal E') (ρM E') (aM E')) ≤ e₀)
    (hen : ∀ E ∈ Set.Icc a b, ∀ E' ∈ Set.Icc a b, |E - E'| ≤ ((r : ℝ) ^ 10)⁻¹ →
      matOpNorm (aM E' - aM E) + |ρM E' - ρM E| ≤ eₑ)
    (hlo : 0 < ρlo) (hρ : ∀ E' ∈ Set.Icc a b, ρlo ≤ ρM E') (ha : ∀ E ∈ Set.Icc a b, matOpNorm (aM E) ≤ Ka)
    (hm : 0 < m) (hmE : ∀ E' ∈ Set.Icc a b, m ≤ 4 - E' ^ 2)
    (hlag : ∀ E' ∈ Set.Icc a b, ∀ x y : Site, Site.norm x ≤ Csupp * r → Site.norm y ≤ Csupp * r →
      ∃ B₁ B₂ : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ E' x y B₁ ∧
        IsBoundaryBlock Φ E' y x B₂ ∧ matOpNorm ((2 * Complex.I)⁻¹ • (B₁ - B₂ᴴ)) ≤ Lb)
    (hnum : ε + ((r : ℝ) ^ 2)⁻¹ * (M * (((siteBall (r * lengthJ M B j ^ ν₁)).card * M : ℝ) *
        (lengthJ M B j ^ ν₁ * ((4 * ((r : ℝ) ^ 20)⁻¹) * (ηl⁻¹ ^ 3))))) +
        (K * ((r : ℝ) ^ 2 * (2 * ((r : ℝ) ^ 20)⁻¹)) +
          K * (e₀ + e₀ + (2 / ρlo * eₑ + 2 * Ka * (((r : ℝ) ^ 10)⁻¹ / √m / ρlo + eₑ / ρlo ^ 2)))) * (Lb + δ) +
        K * (M * (((r : ℝ) ^ 10)⁻¹ * (η₀⁻¹ * η₀⁻¹))) + K * δ ≤ lengthJ M B j ^ (-(ν₂ / 10))) :
    let J := lengthJ M B j
    ∀ E ∈ Set.Icc a b,
      ∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf J) (auxParam E J) sol →
        (∃ D : Matrix (Fin 3) (Fin 3) ℝ, IsDiffusionMatrixJ (inputLaw μc) sol E J D) ∧
        ∀ D : Matrix (Fin 3) (Fin 3) ℝ, IsDiffusionMatrixJ (inputLaw μc) sol E J D →
        ∀ z₁ z₂ : ℂ, IsRowPair r J ν₁ E z₁ z₂ →
        ∀ f ∈ Lf,
        ∀ x y : Site, Site.norm x ≤ Csupp * r → Site.norm y ≤ Csupp * r →
          ∃ Bxy Byx : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ E x y Bxy ∧ IsBoundaryBlock Φ E y x Byx ∧
            let T : Hil M →L[ℂ] Hil M := Φ (fun s => ((s : ℂ) - z₂)⁻¹) ∘L
              siteMultiplier M (fun z => ((sampleScaled (r : ℝ) f z : ℝ) : ℂ)) ∘L Φ (fun s => ((s : ℂ) - z₁)⁻¹)
            matOpNorm (((r : ℂ) ^ 2)⁻¹ • siteBlock M T x y -
                rowSolutionPair D r z₁ z₂ f ((r : ℝ)⁻¹ • Site.toE x) • ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ))) ≤
              J ^ (-(ν₂ / 10)) := by
  intro J E hE sol hsol
  refine ⟨exists_isDiffusionMatrixJ (hlim E hE) j hsol, fun D hD z₁ z₂ hpair f hf x y hx hy => ?_⟩
  obtain ⟨Bxy, Byx, hBxy, hByx, -⟩ := hlag E hE x y hx hy
  refine ⟨Bxy, Byx, hBxy, hByx, ?_⟩
  obtain ⟨hsupp, hbd, hc4⟩ := hLf f hf
  have hr0 : (0 : ℝ) < r := by linarith
  have hDe : matOpNorm (D - diffusionMatrixOf (vStarReal E) (ρM E) (aM E)) ≤ e₀ := by
    obtain ⟨A, hA, rfl⟩ := hD
    exact hlimit E hE sol A hsol hA
  have k := point_bound hh hr hJ hν₁ hab hη₀ hΦ hE hpair hηl hηl' hθ hf
    (fun w => by rw [Complex.norm_real]; exact hbd _) (fun w hw => sampleScaled_eq_zero hr0 hsupp hw)
    (mem_siteBall.2 hx) (mem_siteBall.2 hy) hc4 hK (isSymm_of_isDiffusionMatrixJ hD) (hLw E hE sol hsol D hD) hDe hDof
    (fun E' hE' h' => hen E hE E' hE' h') hlo hρ (ha E hE) hm hmE (fun E' hE' => hlag E' hE' x y hx hy) hBxy hByx
  have hc : ((r : ℂ) ^ 2)⁻¹ = ((((r : ℝ) : ℂ)) ^ 2)⁻¹ := by push_cast; rfl
  intro T
  rw [hc]
  exact k.trans hnum

end QD.Rowslattice
