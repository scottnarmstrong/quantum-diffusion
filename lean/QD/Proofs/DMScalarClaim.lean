module

public import QD.Statements.P1.DMScalarClaim
public import QD.Statements.M11.PDecay
public import QD.Statements.Exist.ExistHamLaw
public import UnboundedSpectral.Statements.BorelCalculusUnique
public import QD.Proofs.DMScalarClaim.Hessian
public import QD.Lib.GoodGaussian

/-!
# Text claim `DMScalarClaim`: for Wegner's orbital model `𝒟_M(E)` is a multiple of the identity

§4.1. For constant conductances every signed permutation `Q` of the coordinates preserves
the law of `c`, hence that of `H`, and the coefficient matrix satisfies `∑ a_{ij} ∂_i∂_j(ψ∘Q)(0) = ∑ a_{ij} ∂_i∂_jψ(0)` for every
test `ψ` (`QD.DMScalarClaim.sum_secondPartial_comp`). With the probes `ψ = x_k x_l χ` (`QD.Lib.HessianProbe`) this reads
`s_k s_l a_{τk,τl} = a_{kl}` for the symmetric `a = a_M`: reflections of one coordinate make `a_M` diagonal, exchanges of two
coordinates make its diagonal constant. Hence `𝒟_M(E) = (2v_*/ρ_M) a_M = d_M(E) Id_3`.

The inputs Proposition 16.2, `ExistHamLaw` and `UnboundedSpectral.BorelCalculusUnique` are not used: the decaying solution is
given by its
Fourier multiplier (`QD.Lib.DecayingSolution`), and the resolvent is identified with a measurable function of the matrix through
the truncations (`QD.Lib.ResolventLimit`).
-/

@[expose] public section

open MeasureTheory UnboundedSpectral QD.Lib.SignedInvol QD.Lib.HessianProbe

namespace QD.DMScalarClaim

/-- The reflection of the coordinate `k`. -/
def refl (k : Fin 3) : Invol where
  τ := Equiv.refl _
  s i := if i = k then -1 else 1
  invol _ := rfl
  sign i := by
    by_cases h : i = k
    · exact Or.inr (ite_eq_left h)
    · exact Or.inl (ite_eq_right h)
  sign_invol _ := rfl

/-- The exchange of the coordinates `i` and `j`. -/
def swp (i j : Fin 3) : Invol where
  τ := Equiv.swap i j
  s _ := 1
  invol _ := Equiv.swap_apply_self _ _ _
  sign _ := Or.inl rfl
  sign_invol _ := rfl

lemma probe_comp (g : Invol) (k l : Fin 3) :
    probe 1 k l ∘ g.lin = probe ((g.s k * g.s l : ℤ) : ℂ) (g.τ k) (g.τ l) := by
  funext x
  simp only [Function.comp_apply, probe, g.lin_apply, cutoff_norm_eq (g.lin.norm_map x)]
  push_cast
  ring

lemma sum_secondPartial_probe (a : Matrix (Fin 3) (Fin 3) ℝ) (c : ℂ) (k l : Fin 3) :
    ∑ i, ∑ j, (a i j : ℂ) * secondPartial (probe c k l) i j 0 = c * ((a l k + a k l : ℝ) : ℂ) := by
  simp only [secondPartial_probe]
  fin_cases k <;> fin_cases l <;> simp [Fin.sum_univ_three] <;> ring

variable {M : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → Mat M}
  {Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

/-- `s_k s_l a_{τk,τl} = a_{kl}` for the symmetric coefficient matrix. -/
lemma coeff_symm {κ : ℝ} (hH : Measurable H) (hlaw : P.map H = hamLaw M (constCond κ))
    (hgood : ∀ᵐ w ∂P, QD.Lib.ResolventLimit.Good (H w) ∧ IsBorelCalculus (hamOp (H w)).closure (Φ w)) (g : Invol)
    {E : ℝ} (hv : 0 < vStarReal E) {a : Matrix (Fin 3) (Fin 3) ℝ} {ρ : ℝ} (hc : AreLimitCoefficients P Φ E a ρ)
    (k l : Fin 3) : ((g.s k * g.s l : ℤ) : ℝ) * a (g.τ k) (g.τ l) = a k l := by
  have h := sum_secondPartial_comp hH hlaw hgood g hv hc (contDiff_probe 1 k l) (hasCompactSupport_probe 1 k l)
  rw [probe_comp, sum_secondPartial_probe, sum_secondPartial_probe] at h
  have hs : ∀ i j, a j i = a i j := fun i j => by simpa using hc.1.isHermitian.apply i j
  rw [hs (g.τ k) (g.τ l), hs k l, one_mul] at h
  have h' : ((((g.s k * g.s l : ℤ) : ℝ) * a (g.τ k) (g.τ l) : ℝ) : ℂ) = ((a k l : ℝ) : ℂ) := by
    push_cast at h ⊢
    linear_combination h / 2
  exact_mod_cast h'

omit [IsProbabilityMeasure P] in
/-- The almost sure facts used: the matrix is good and `Φ` is its Borel calculus. -/
lemma ae_good {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 12) (hH : Measurable H) (hlaw : P.map H = hamLaw M (constCond κ))
    (hΦ : ∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (Φ w)) :
    ∀ᵐ w ∂P, QD.Lib.ResolventLimit.Good (H w) ∧ IsBorelCalculus (hamOp (H w)).closure (Φ w) := by
  have hB : ∀ x y, walk (constCond κ) x y ≤ 1 := by
    intro x y
    unfold walk
    split_ifs
    · simp only [Cond.degree, constCond, Fin.sum_univ_three]
      linarith
    · unfold Cond.bond constCond
      simp only [Fin.sum_univ_three]
      split_ifs <;> linarith
  have h := QD.Lib.GoodGaussian.ae_good_hamLaw_of_walk_le (M := M) (constCond κ) hB
  rw [← hlaw] at h
  filter_upwards [ae_of_ae_map hH.aemeasurable h, hΦ] with w h1 h2
  exact ⟨h1, h2⟩

end QD.DMScalarClaim

open QD.DMScalarClaim in
theorem QD.DMScalarClaim.proof : QD.PDecay.Stmt → QD.ExistHamLaw.Stmt → UnboundedSpectral.BorelCalculusUnique.Stmt →
    QD.DMScalarClaim.Stmt := by
  intro _ _ _ κ hκ hκ' M Ω _ P _ H hW Φ hΦ E hE1 hE2 D hD
  obtain ⟨a, ρ, hc, rfl⟩ := hD
  have hv : 0 < vStarReal E := by
    rw [QD.Lib.RandomLocalCore.vStarReal_eq]
    have : 0 < 4 - E ^ 2 := by nlinarith
    positivity
  have hgood := ae_good hκ hκ' hW.1 hW.2 hΦ
  have hs := fun g k l => coeff_symm hW.1 hW.2 hgood g hv hc k l
  have hoff : ∀ k l, k ≠ l → a k l = 0 := by
    intro k l hkl
    have h := hs (refl k) k l
    simp only [refl, Equiv.refl_apply, ite_eq_right (Ne.symm hkl)] at h
    push_cast at h
    linarith
  have h11 : a 1 1 = a 0 0 := by
    have h := hs (swp 0 1) 0 0
    simp only [swp, Equiv.swap_apply_left] at h
    push_cast at h
    linarith
  have h22 : a 2 2 = a 0 0 := by
    have h := hs (swp 0 2) 0 0
    simp only [swp, Equiv.swap_apply_left] at h
    push_cast at h
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, h11, h22, hoff 0 1 (by decide), hoff 0 2 (by decide),
      hoff 1 0 (by decide), hoff 1 2 (by decide), hoff 2 0 (by decide), hoff 2 1 (by decide)]
